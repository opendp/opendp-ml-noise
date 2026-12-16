"""One private native ABI shared by both framework adapters."""
from dataclasses import dataclass
import ctypes
import math
from pathlib import Path
from threading import Lock

_LOCK = Lock()
_LIB = None
_JAX_REGISTERED = False


def _load_locked():
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(str(Path(__file__).with_name("libopendp_kernels_native.so")))
        lib.gml_profile.argtypes = [ctypes.c_double, ctypes.c_double, ctypes.c_uint32]
        lib.gml_profile.restype = ctypes.c_double
        lib.gml_sample_cuda.argtypes = [
            ctypes.c_void_p, ctypes.c_uint, ctypes.c_void_p, ctypes.c_size_t,
            ctypes.c_double, ctypes.c_double, ctypes.c_uint32, ctypes.c_void_p,
        ]
        lib.gml_sample_cuda.restype = ctypes.c_int
        _LIB = lib
    return _LIB


@dataclass(frozen=True)
class Profile:
    scale: float
    clip: float
    precision: int
    multiplier: float

    @property
    def effective_scale(self):
        return self.multiplier / math.sqrt(2 * math.log(2))

    @property
    def pitch(self):
        return math.ldexp(self.multiplier, -self.precision)


def profile(*, scale: float, clip: float, precision: int = 11) -> Profile:
    """Validate public parameters before launching a sampler."""
    scale, clip = float(scale), float(clip)
    if type(precision) is not int or not 1 <= precision <= 41:
        raise ValueError("precision must be an integer in [1, 41]")
    if not math.isfinite(scale) or scale <= 0 or not math.isfinite(clip) or clip < 0:
        raise ValueError("scale must be positive finite and clip nonnegative finite")
    with _LOCK:
        a = _load_locked().gml_profile(scale, clip, precision)
    if a <= 0:
        raise ValueError("public parameters outside the bounded K2 profile")
    return Profile(scale, clip, precision, a)


def sample(centers, bits, out, n, params, stream):
    with _LOCK:
        lib = _load_locked()
    code = lib.gml_sample_cuda(centers, bits, out, n, params.scale,
                               params.clip, params.precision, stream)
    if code:
        raise RuntimeError("gaussian invocation failed")


def register_jax():
    global _JAX_REGISTERED
    import jax.ffi
    with _LOCK:
        lib = _load_locked()
        if not _JAX_REGISTERED:
            for bits in (32, 64):
                jax.ffi.register_ffi_target(
                    f"opendp_kernels_gaussian_f{bits}", jax.ffi.pycapsule(getattr(lib, f"GmlGaussianF{bits}")),
                    platform="CUDA", api_version=1)
            _JAX_REGISTERED = True
