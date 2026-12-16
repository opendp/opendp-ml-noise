#include "runtime.h"
#include "detail/entropy.h"
#include <xla/ffi/api/ffi.h>
#include <algorithm>
#include <cstring>
#include <limits>

namespace ffi = xla::ffi;
namespace {
double from_bits(int64_t bits) {
    double x;
    std::memcpy(&x, &bits, sizeof(x));
    return x;
}
struct DeviceGuard {
    int previous = -1;
    bool changed = false;
    bool select(int device) {
        if (cudaGetDevice(&previous) != cudaSuccess) return false;
        if (previous == device) return true;
        changed = cudaSetDevice(device) == cudaSuccess;
        return changed;
    }
    ~DeviceGuard() { if (changed) (void)cudaSetDevice(previous); }
};
template<ffi::DataType T, unsigned Bits>
ffi::Error sample(cudaStream_t stream, int64_t sigma_bits, int64_t clip_bits,
    int32_t precision, ffi::Buffer<ffi::U32> key,
    ffi::Buffer<T> x, ffi::ResultBuffer<ffi::F32> y) {
    const auto kd = key.dimensions();
    if (kd.size() != 1 || kd[0] != 8)
        return ffi::Error::InvalidArgument("expected eight key words");
    const auto a = x.dimensions(), b = y->dimensions();
    if (a.size() != b.size() || !std::equal(a.begin(), a.end(), b.begin()))
        return ffi::Error::InvalidArgument("gaussian shape mismatch");
    size_t n = 1;
    for (auto d : a) {
        if (d < 0 || (d && n > std::numeric_limits<size_t>::max() / size_t(d)))
            return ffi::Error::InvalidArgument("invalid tensor size");
        n *= size_t(d);
    }
    DeviceGuard guard;
    cudaPointerAttributes ka{};
    if (cudaPointerGetAttributes(&ka, key.typed_data()) != cudaSuccess ||
        ka.type != cudaMemoryTypeDevice || !guard.select(ka.device))
        return ffi::Error::Internal("gaussian device selection failed");
    uint32_t words[8]{};
    cudaStreamCaptureStatus capture;
    if (cudaStreamIsCapturing(stream, &capture) != cudaSuccess ||
        capture != cudaStreamCaptureStatusNone)
        return ffi::Error::Internal("gaussian does not support CUDA graph capture");
    if (n && (cudaMemcpyAsync(words, key.typed_data(), sizeof(words),
                              cudaMemcpyDeviceToHost, stream) != cudaSuccess ||
              cudaStreamSynchronize(stream) != cudaSuccess)) {
        rg::secure_zero(words, sizeof(words));
        return ffi::Error::Internal("gaussian key transfer failed");
    }
    const int err = gml_sample_cuda_keyed(x.typed_data(), Bits, y->typed_data(), n,
        from_bits(sigma_bits), from_bits(clip_bits), uint32_t(precision), stream, words);
    rg::secure_zero(words, sizeof(words));
    if (err) return ffi::Error::Internal("gaussian invocation failed");
    return ffi::Error::Success();
}
ffi::Error f32(cudaStream_t s, int64_t a, int64_t c, int32_t p,
    ffi::Buffer<ffi::U32> key, ffi::Buffer<ffi::F32> x, ffi::ResultBuffer<ffi::F32> y) {
    return sample<ffi::F32,32>(s,a,c,p,key,x,y);
}
ffi::Error f64(cudaStream_t s, int64_t a, int64_t c, int32_t p,
    ffi::Buffer<ffi::U32> key, ffi::Buffer<ffi::F64> x, ffi::ResultBuffer<ffi::F32> y) {
    return sample<ffi::F64,64>(s,a,c,p,key,x,y);
}
}
XLA_FFI_DEFINE_HANDLER_SYMBOL(GmlGaussianF32, f32,
    ffi::Ffi::Bind().Ctx<ffi::PlatformStream<cudaStream_t>>()
        .Attr<int64_t>("sigma_bits").Attr<int64_t>("clip_bits").Attr<int32_t>("precision")
        .Arg<ffi::Buffer<ffi::U32>>().Arg<ffi::Buffer<ffi::F32>>().Ret<ffi::Buffer<ffi::F32>>());
XLA_FFI_DEFINE_HANDLER_SYMBOL(GmlGaussianF64, f64,
    ffi::Ffi::Bind().Ctx<ffi::PlatformStream<cudaStream_t>>()
        .Attr<int64_t>("sigma_bits").Attr<int64_t>("clip_bits").Attr<int32_t>("precision")
        .Arg<ffi::Buffer<ffi::U32>>().Arg<ffi::Buffer<ffi::F64>>().Ret<ffi::Buffer<ffi::F32>>());
