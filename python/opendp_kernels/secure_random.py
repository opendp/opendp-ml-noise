"""Typed JAX keys backed by domain-separated ChaCha20.

Create a secret root on the host, outside transformations. As with JAX's
other PRNGs, every derived key must be used for at most one random draw.
"""
import math
import secrets

import jax
import jax.numpy as jnp
import numpy as np
from jax.extend.random import define_prng_impl

# Distinct nonce words; SAMPLE is used by derive_sampler_schedule in native/detail/entropy.h.
_SPLIT, _FOLD, _BITS, _SAMPLE = 1, 2, 3, 4


def _rotl(x, n):
    return (x << np.uint32(n)) | (x >> np.uint32(32 - n))


def _quarter(a, b, c, d):
    a = a + b
    d = _rotl(d ^ a, 16)
    c = c + d
    b = _rotl(b ^ c, 12)
    a = a + b
    d = _rotl(d ^ a, 8)
    c = c + d
    b = _rotl(b ^ c, 7)
    return a, b, c, d


def _block(key, counter, domain):
    # RFC 8439, 32-bit modular arithmetic. Four vectors of four words,
    # diagonal rounds are column rounds with rotated rows.
    initial = jnp.concatenate((jnp.array([0x61707865, 0x3320646e,
                                          0x79622d32, 0x6b206574], jnp.uint32),
                               key, jnp.stack((jnp.uint32(counter),
                                               jnp.uint32(domain),
                                               jnp.uint32(0), jnp.uint32(0)))))
    def double_round(_, state):
        a, b, c, d = _quarter(*state)
        a, b, c, d = _quarter(a, jnp.roll(b, -1), jnp.roll(c, -2), jnp.roll(d, -3))
        return jnp.stack((a, jnp.roll(b, 1), jnp.roll(c, 2), jnp.roll(d, 3)))
    state = jax.lax.fori_loop(0, 10, double_round, initial.reshape(4, 4))
    return state.reshape(16) + initial


def _blocks(key, n, domain):
    if n > 2**32:
        raise ValueError("ChaCha20 counter capacity exceeded")
    return jax.vmap(lambda i: _block(key, i, domain))(jnp.arange(n, dtype=jnp.uint32))


def _seed(seed):
    raise TypeError("create a secret key with secure_random.key(), not an integer seed")


def _split(key, shape):
    n = math.prod(shape)
    return _blocks(key, n, _SPLIT)[:, :8].reshape((*shape, 8))


def _fold_in(key, data):
    return _block(key, jnp.uint32(data), _FOLD)[:8]


def _random_bits(key, bit_width, shape):
    n = math.prod(shape)
    if bit_width not in (8, 16, 32, 64):
        raise ValueError("unsupported random bit width")
    per = 2 if bit_width == 64 else 1
    words = _blocks(key, (n * per + 15) // 16, _BITS).reshape(-1)[:n * per]
    if bit_width == 64:
        values = words[::2].astype(jnp.uint64) | (words[1::2].astype(jnp.uint64) << 32)
    else:
        values = words.astype({8: jnp.uint8, 16: jnp.uint16, 32: jnp.uint32}[bit_width])
    return values.reshape(shape)


_IMPL = define_prng_impl(key_shape=(8,), seed=_seed, split=_split,
                         fold_in=_fold_in, random_bits=_random_bits,
                         name="opendp_kernels_chacha20", tag="gml_chacha20")


def key(*, device=None):
    """Create a 256-bit secret root from the OS; call outside JAX transforms."""
    # JAX 0.9 trace guard: never freeze OS entropy as a compiled constant.
    if not jax.core.trace_ctx.is_top_level():
        raise RuntimeError("create a secure root key outside JAX transformations")
    words = np.frombuffer(secrets.token_bytes(32), dtype="<u4").astype(np.uint32)
    return jax.random.wrap_key_data(jax.device_put(words, device), impl=_IMPL)


def _key_data(key):
    dtype = getattr(key, "dtype", None)
    if (dtype is None or not jax.dtypes.issubdtype(dtype, jax.dtypes.prng_key)
            or key.shape != () or jax.random.key_impl(key) != _IMPL):
        raise TypeError("expected one opendp_kernels secure typed key")
    return jax.random.key_data(key)


def _consume(key):
    _key_data(key)  # require this implementation, not a raw or ordinary key
    # Standard JAX split consumes the input in experimental key-reuse checks.
    # The private child is never returned or reused by the caller.
    return jax.random.key_data(jax.random.split(key, 1)[0])

