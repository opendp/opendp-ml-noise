"""Functional keyed JAX interface for the bounded normalized K2 mechanism."""
import struct

import jax
from jax.custom_batching import custom_vmap
import numpy as np

from . import _native, secure_random


def _bits(value):
    # Static integer attributes preserve binary64 public parameters even
    # with jax_enable_x64 disabled.
    return np.int64(struct.unpack("=q", struct.pack("=d", value))[0])


def _device():
    # Reject multi-device execution even while tracing. This deliberately
    # requires one visible CUDA device until a joint sharding contract exists.
    try:
        devices = jax.devices("gpu")
    except RuntimeError as exc:
        raise NotImplementedError("NVIDIA CUDA required") from exc
    if len(devices) != 1 or devices[0].process_index != jax.process_index():
        raise NotImplementedError("exactly one visible, local CUDA device required")
    return devices[0]


def gaussian(key, centers, *, scale: float, clip: float, precision: int = 11):
    """Release float32 noise-added centers using one fresh secret key.

    Public parameters must be static under transformations. Pass keys as
    dynamic arguments. Supports jit/scan and sequential vmap with separate
    keys on one visible CUDA device. No CPU fallback or differentiation.
    """
    raw = secure_random._key_data(key)
    if not isinstance(centers, (jax.Array, jax.core.Tracer)):
        raise TypeError("centers must be a jax.Array")
    if centers.dtype not in (np.dtype("float32"), np.dtype("float64")):
        raise TypeError("centers must have dtype float32 or float64")
    if isinstance(centers, jax.core.Tracer) and not isinstance(key, jax.core.Tracer):
        raise ValueError("pass keys as dynamic arguments; vmap requires one distinct key per draw")
    device = _device()
    for value in (raw, centers):
        if not isinstance(value, jax.core.Tracer):
            if not value.is_fully_addressable or value.devices() != {device}:
                raise ValueError("key and centers must reside on the local CUDA device")
    params = _native.profile(scale=scale, clip=clip, precision=precision)
    _native.register_jax()
    layout = tuple(range(centers.ndim))

    # Consume via a standard JAX primitive before unwrapping the private
    # child. This participates in opt-in jax.debug_key_reuse checks.
    raw = secure_random._consume(key)

    @custom_vmap
    def draw(words, x):
        return jax.ffi.ffi_call(
            f"opendp_kernels_gaussian_f{8 * x.dtype.itemsize}",
            jax.ShapeDtypeStruct(x.shape, np.float32),
            has_side_effect=False, input_layouts=((0,), layout),
            output_layouts=layout, vmap_method="sequential",
        )(words, x, sigma_bits=_bits(params.scale), clip_bits=_bits(params.clip),
          precision=np.int32(params.precision))

    @draw.def_vmap
    def draw_batched(axis_size, in_batched, words, x):
        key_batched, centers_batched = in_batched
        if not key_batched:
            raise ValueError("vmap requires one distinct key per draw; split the key first")
        if centers_batched:
            return jax.lax.map(lambda pair: draw(pair[0], pair[1]), (words, x)), True
        return jax.lax.map(lambda child: draw(child, x), words), True

    return draw(raw, centers)
