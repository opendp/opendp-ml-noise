"""Eager, single-device PyTorch adapter. No autograd or RNG seed API."""
import torch

from . import _native


def gaussian(centers: torch.Tensor, *, scale: float, clip: float,
             precision: int = 11) -> torch.Tensor:
    """Release a fresh float32 CUDA tensor of the same shape and device."""
    if not isinstance(centers, torch.Tensor):
        raise TypeError("centers must be a torch.Tensor")
    if centers.device.type != "cuda" or torch.version.hip is not None:
        raise NotImplementedError("NVIDIA CUDA tensors only")
    if centers.layout != torch.strided or centers.dtype not in (torch.float32, torch.float64):
        raise TypeError("centers must be dense float32 or float64")
    if centers.requires_grad:
        raise ValueError("detach centers before sampling")
    if torch.compiler.is_compiling() or torch.jit.is_tracing() or torch.jit.is_scripting():
        raise NotImplementedError("compiled PyTorch sampling is not supported")
    params = _native.profile(scale=scale, clip=clip, precision=precision)
    with torch.cuda.device(centers.device):
        x = centers.resolve_neg().contiguous()
        out = torch.empty(x.shape, dtype=torch.float32, device=x.device)
        _native.sample(x.data_ptr(), 8 * x.element_size(), out.data_ptr(),
                       x.numel(), params, torch.cuda.current_stream(x.device).cuda_stream)
    return out
