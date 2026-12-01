import ZInQKernel.Contrib.OneProof.Ms7E20.Local.FiniteExtension
import ZInQKernel.Contrib.OneProof.Ms7E20.Local.MilneForm
import ZInQKernel.Contrib.OneProof.Ms7E20.Global.EulerTC
import ZInQKernel.Contrib.OneProof.Ms7E20.Global.MilneKS
import ZInQKernel.Contrib.OneProof.Ms7E20.LocalCompletion.Ostrowski
import ZInQKernel.Contrib.OneProof.Ms7E20.LocalCompletion.Audit
import ZInQKernel.Contrib.OneProof.Ms7E20.FixedLevel.InertiaST
import ZInQKernel.Contrib.OneProof.Ms7E20.Dictionary.ResidueChar
import ZInQKernel.Contrib.OneProof.Ms7E20.Dictionary.GoodReduction

/-!
# Lane E20: steps behind E17's printed leaves

* `Local/FiniteExtension`, `Local/MilneForm`: L0 (a finite extension of `ℚ_p` is a nonarchimedean
  local field) and R (its valuation ring is the integral closure of `ℤ_p`); Milne ADT I.2.1, I.2.3,
  I.2.8 stated over nonarchimedean local fields, with adapters to E17's leaves and their consumers.
* `Global/EulerTC`, `Global/MilneKS`: Milne ADT I.5.1 narrowed to totally complex fields, and
  Milne's `K_S` equal to `unramifiedOutside K S` (KS).
* `LocalCompletion/Ostrowski`, `LocalCompletion/Audit`: row 44 (`LocalCompletionPrint`) proved
  with no print.
* `FixedLevel/InertiaST`: Serre–Tate's inertia group equals the kernel of `urRes` (B2), and the
  Serre–Tate leaf with that inertia group.
* `Dictionary/ResidueChar`, `Dictionary/GoodReduction`: residue characteristic and perfectness at a
  finite place (B4); unit discriminant iff nonsingular reduction for both good-reduction encodings,
  and the elementary form of the reduction type (D1, D3).
-/
