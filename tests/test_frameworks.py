import pytest


def test_torch_cuda():
    torch = pytest.importorskip("torch")
    if not torch.cuda.is_available() or torch.version.hip is not None:
        pytest.skip("NVIDIA CUDA required")
    from opendp_kernels.torch import gaussian
    x = torch.zeros((3, 5), device="cuda", dtype=torch.float32).T
    y = gaussian(x, scale=1, clip=4)
    assert y.shape == x.shape and y.dtype == torch.float32 and y.device == x.device
    assert torch.isfinite(y).all()
    assert torch.count_nonzero(gaussian(x, scale=1, clip=0)) == 0
    x[0, 0] = float("nan")
    with pytest.raises(RuntimeError):
        gaussian(x, scale=1, clip=4)
    with pytest.raises(ValueError):
        gaussian(x, scale=1, clip=1e9)


def test_jax_cuda():
    jax = pytest.importorskip("jax")
    import jax.numpy as jnp
    import numpy as np
    try:
        devices = jax.devices("gpu")
        if len(devices) != 1:
            pytest.skip("one visible CUDA device required")
        device = devices[0]
    except (RuntimeError, IndexError):
        pytest.skip("NVIDIA CUDA required")
    from opendp_kernels.jax import gaussian
    from opendp_kernels import secure_random
    x = jax.device_put(jnp.zeros((32, 16), dtype=jnp.float32), device)
    root = jax.device_put(jax.random.wrap_key_data(jnp.arange(8, dtype=jnp.uint32),
                          impl=secure_random._IMPL), device)
    keys = jax.random.split(root, 4)
    # Reuse only in this deterministic conformance test.
    draw = lambda k, a: gaussian(k, a, scale=1, clip=4)
    y = draw(keys[0], x)
    assert y.shape == x.shape and y.dtype == jnp.float32 and y.devices() == {device}
    assert np.isfinite(np.asarray(y)).all()
    np.testing.assert_array_equal(y, jax.jit(draw)(keys[0], x))
    assert not np.array_equal(y, draw(keys[1], x))
    mapped = jax.jit(jax.vmap(draw, in_axes=(0, None)))(keys, x)
    np.testing.assert_array_equal(mapped, jnp.stack([draw(k, x) for k in keys]))
    with pytest.raises(ValueError, match="one distinct key"):
        jax.vmap(draw, in_axes=(None, 0))(keys[0], jnp.stack([x, x]))
    captured = keys[0]
    with pytest.raises(ValueError, match="dynamic arguments"):
        jax.jit(lambda a: draw(captured, a))(x)
    def step(k, _):
        k, leaf = jax.random.split(k)
        return k, draw(leaf, x)
    _, samples = jax.jit(lambda k: jax.lax.scan(step, k, None, length=3))(root)
    assert not np.array_equal(samples[0], samples[1])
    assert not np.asarray(gaussian(keys[2], x, scale=1, clip=0)).any()
    with pytest.raises(ValueError):
        gaussian(keys[3], x, scale=1, clip=1e9)
    with pytest.raises(TypeError):
        gaussian(jax.random.key(123), x, scale=1, clip=4)
