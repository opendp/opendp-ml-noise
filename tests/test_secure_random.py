import numpy as np
import pytest

jax = pytest.importorskip("jax")
import jax.numpy as jnp
from opendp_kernels import secure_random as rng


def test_chacha_known_answer():
    # ChaCha20 zero key, zero nonce, counter zero.
    expected = bytes.fromhex(
        "76b8e0ada0f13d90405d6ae55386bd28bdd219b8a08ded1aa836efcc8b770dc7d"
        "a41597c5157488d7724e03fb8d84a376a43b8f41518a11cc387b669b2ee6586")
    actual = jax.jit(rng._block)(jnp.zeros(8, jnp.uint32), 0, 0)
    assert np.asarray(actual, dtype="<u4").tobytes() == expected


def test_jax_key_operations():
    key = jax.random.wrap_key_data(jnp.arange(8, dtype=jnp.uint32), impl=rng._IMPL)
    split = jax.random.split(key, (2, 3))
    np.testing.assert_array_equal(jax.random.key_data(split),
        jax.random.key_data(jax.jit(lambda k: jax.random.split(k, (2, 3)))(key)))
    assert np.unique(np.asarray(jax.random.key_data(split)).reshape(6, 8), axis=0).shape[0] == 6
    folded = jax.vmap(lambda i: jax.random.fold_in(key, i))(jnp.arange(6))
    assert not np.array_equal(jax.random.key_data(split).reshape(6, 8), jax.random.key_data(folded))
    assert jax.random.split(key, 0).shape == (0,)
    assert jax.random.bits(key, (0,)).shape == (0,)
    for dtype in (jnp.uint8, jnp.uint16, jnp.uint32):
        assert jax.random.bits(key, (17,), dtype=dtype).dtype == dtype
    def step(k, _):
        k, child = jax.random.split(k)
        return k, jax.random.key_data(child)
    _, draws = jax.jit(lambda k: jax.lax.scan(step, k, None, length=4))(key)
    assert np.unique(np.asarray(draws), axis=0).shape[0] == 4
    with pytest.raises(TypeError):
        rng._key_data(jax.random.key(42))
    with pytest.raises(TypeError):
        rng._key_data(split)


def test_os_root_cannot_be_traced():
    assert rng._key_data(rng.key()).shape == (8,)
    with pytest.raises(RuntimeError, match="outside"):
        jax.jit(rng.key)()


def test_integer_seed_and_reuse():
    with pytest.raises(TypeError, match="secret key"):
        jax.random.key(42, impl=rng._IMPL)
    with jax.debug_key_reuse(True):
        key = rng.key()
        rng._consume(key)
        with pytest.raises(jax.errors.KeyReuseError):
            rng._consume(key)


def test_native_sampler_key_vector():
    # Same independent vector as native host_chacha_check.cpp. The sampler
    # consumes the full eight words, not a truncated master key.
    leaf = jnp.array([0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
                      0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c], jnp.uint32)
    expected = [0x92f2f876, 0x1ae3466b, 0xd9f68996, 0x03096e40,
                0x236f5b7d, 0xc869e681, 0x66eecd32, 0x1b214709]
    np.testing.assert_array_equal(rng._block(leaf, 0, rng._SAMPLE)[:8], expected)
