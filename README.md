# OpenDP Kernels

OpenDP Kernels provides accelerator kernels for differentially private
training libraries such as [Opacus](https://github.com/pytorch/opacus) and
[JAX Privacy](https://github.com/google-deepmind/jax_privacy). It currently
has one: a Gaussian noise sampler for CUDA devices, which samples exactly from
a finite, bounded law on a lattice, using ChaCha20 as the source of randomness.

## Status

> [!WARNING]
> **Research prototype only. Do not use this software to protect private data
> or rely on its outputs for privacy guarantees.**

## Building from source

The build requires Linux, Python 3.11+, CUDA 12.4+, CMake 3.24+ and an NVIDIA
GPU. Install CUDA builds of PyTorch and JAX, then run:

```sh
pip install '.[torch,jax]'
```

The default CUDA architectures are 80 and 90; set `CMAKE_CUDA_ARCHITECTURES`
for others.

## Usage

Inputs are dense CUDA float32 or float64 tensors with finite entries, and the
output is float32 on the same device. `scale` is the standard deviation of the
noise, `clip` bounds each coordinate, and `precision` (1 to 41, default 11)
sets the spacing of the output lattice.

```python
from opendp_kernels.torch import gaussian

noisy = gaussian(centers, scale=1.0, clip=100.0)
```

Each PyTorch call draws a fresh key from the operating system. JAX instead
takes an explicit key, which must be created outside any transformation:

```python
import jax
from opendp_kernels import secure_random
from opendp_kernels.jax import gaussian

key = secure_random.key()
key, leaf = jax.random.split(key)
noisy = gaussian(leaf, centers, scale=1.0, clip=100.0)
```

The caller must use each leaf key once and keep keys secret: pass them as
arguments rather than compiled constants. Ordinary JAX keys are rejected.
The JAX adapter currently requires exactly one visible CUDA device.

A call either returns the complete vector or raises an exception. Autograd,
CUDA graphs and multiple devices are not supported.

## Privacy

[docs/PRIVACY.md](docs/PRIVACY.md) proves zero-concentrated differential
privacy for independent, uniform random bits. Replacing them with ChaCha20
output adds a computational assumption. Side channels such as timing are
outside the guarantee.

The [Lean formalization](lean/README.md) checks this proof, and that Lean
transcriptions of the host code sample the specified law. It does not cover the
match between the transcriptions and the C++ or CUDA code.

## Testing

The host tests need no GPU:

```sh
cmake -S . -B build/host -DGML_BUILD_CUDA=OFF -DGML_BUILD_TESTS=ON -DCMAKE_BUILD_TYPE=Release
cmake --build build/host
ctest --test-dir build/host
pytest tests/test_secure_random.py
```

With a GPU, repeat this in a separate build directory with
`-DGML_BUILD_CUDA=ON`, and run `pytest tests/test_frameworks.py` after
installing the package.

## Documentation

- [Privacy specification](docs/PRIVACY.md)
- [Acceptance law](docs/K2-LAW.md)
- [Subsampling](docs/SUBSAMPLING.md)
- [Lean formalization](lean/README.md)
