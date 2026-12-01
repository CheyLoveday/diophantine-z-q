import ZInQKernel.Contrib.OneProof.Ms7E21.Arith
import ZInQKernel.Contrib.OneProof.Ms7E21.Leaves
import ZInQKernel.Contrib.OneProof.Ms7E21.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E21.Dictionary
import ZInQKernel.Contrib.OneProof.Ms7E21.Satisfiability

/-!
# Step R5: Waldspurger's theorem and the auxiliary even twist

* `Arith.lean`: the positive splitting character `D₁` and `χ_{D₁}(-N) = 1` (PROVED).
* `Leaves.lean`: `WaldspurgerW` (PRINT, curve form, `χ = 1` allowed) and `WaldspurgerWNontrivial`.
* `Adapter.lean`: `waldspurgerNontrivial_of_W`, `bfhNonvanishingPos_of_W_li`,
  `bfhNonvanishingPos_of_W`, `bfhNonvanishing_of_W` (PROVED).
* `Dictionary.lean`: the automorphic print `WaldspurgerThm5` and the dictionary rows
  (`NewformRep`, `RepRows`, `AtkinLehnerLi` over `IsLiNewform`); `liHecke_dictionary`,
  `isLiNewform_of_newform`, `liEulerProduct`, `newform_euler_split`, `twist_euler_split`,
  `epsHalf_mul_newformSign`, `epsHalf_twist_mul`, `waldspurgerW_of_dictionary`,
  `bfhNonvanishingPos_of_dictionary` (PROVED).
* `Satisfiability.lean`: concrete checks at `ℓ = 11` and `N = 37` (PROVED).
-/
