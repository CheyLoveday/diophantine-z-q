import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.Print
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.Specialize
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.PointCount
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.Adapter
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.LocalFactor
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.AdapterLv
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.SchemeForm
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.SchemeFormAll

/-!
# Lane R3 of the restricted-converse row campaign

* `Faltings/Print.lean`: the printed form `Faltings1983Kor2TateQ` of Faltings 1983, Korollar 2,
  iii ⇒ i, at `K = ℚ` for elliptic curves.
* `Faltings/Specialize.lean`: Frobenius on `T_ℓ` at a prime of good integral reduction.
* `Faltings/PointCount.lean`: the reduction and the prime coefficient of Mathlib's `L`-function.
* `Faltings/Adapter.lean`: `faltingsIsogeny_of_kor2Tate`, the consumed row
  `Faltings1983Kor2EllipticQ` from the printed form and `TateThm2`.
* `Faltings/LocalFactor.lean`: the print-quantifier form `Faltings1983Kor2TateQLv` (one
  Frobenius `F_v` at some place above each prime) and `faltings1983Kor2TateQ_of_lv`, from the
  existence of Frobenius elements.
* `Faltings/AdapterLv.lean`: `faltingsIsogeny_of_kor2TateLv`, the consumed row from the
  print-quantifier form and `TateThm2`.
* `Faltings/SchemeForm.lean`: the geometric, print-quantifier form `Faltings1983Kor2SchemeQ`
  (conclusion: a dominant morphism of the projective cubics sending `O` to `O`), its link to
  Tau Ceti's isogenies, and `faltingsIsogeny_of_kor2Scheme`. The one-choice hypothesis of this
  file and of `Faltings/LocalFactor.lean` is kept as a record only: at a bad prime a single
  choice of Frobenius does not determine Faltings' local factor.
* `Faltings/SchemeFormAll.lean`: `Faltings1983Kor2SchemeQAll`, the hypothesis of
  `Faltings1983Kor2TateQ` (every place, every Frobenius) with the geometric conclusion, and
  `faltingsIsogeny_of_kor2SchemeAll`, the consumed row from it and `TateThm2`.
-/
