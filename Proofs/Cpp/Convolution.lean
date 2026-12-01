import Proofs.Cpp.Gen.Convolution
import Proofs.Cpp.Convolution.ConvLL

/-! # `convolution` (library/fps/convolution.hpp)

The public theorems, one per function (the proofs are in `Proofs/Cpp/Convolution/`). `mint = cp::ModInt<m>` with a
prime `m < 2^31`; `V x` says the stored value is below `m` and `z x : ZMod m` is the residue. `conv a b n m k` is the
linear convolution `Σ a i * b (k - i)` and `iconv a b k` the integer one. The transform length `bit_ceil(n + m - 1)`
must divide `m - 1` (the C++ asserts it). -/

namespace Proofs.Cpp.Convolution.Spec

-- compile-time helpers
alias pow_mod_constexpr := Proofs.Cpp.Convolution.pow_mod_constexpr_spec
alias primitive_root_constexpr := Proofs.Cpp.Convolution.primitive_root_constexpr_spec
alias primitive_root := Proofs.Cpp.Convolution.primitive_root_triple
alias countr_zero_constexpr := Proofs.Cpp.Convolution.countr_zero_constexpr_spec
-- fft_info's constructor: the roots and the rate tables
alias fft_info := Proofs.Cpp.Convolution.init_spec
-- the transforms: evaluation at the bit-reversed powers of a primitive 2^h-th root, and its inverse up to 2^h
alias butterfly := Proofs.Cpp.Convolution.butterfly_spec
alias butterfly_inv := Proofs.Cpp.Convolution.butterfly_inv_spec
-- the convolutions
alias convolution_naive := Proofs.Cpp.Convolution.convolution_naive_spec
alias convolution_fft := Proofs.Cpp.Convolution.convolution_fft_spec
alias convolution_rvalue := Proofs.Cpp.Convolution.convolution_rvalue_spec
alias convolution := Proofs.Cpp.Convolution.convolution_vec_vec_spec
alias convolution_ll := Proofs.Cpp.Convolution.convolution_ll_spec

end Proofs.Cpp.Convolution.Spec
