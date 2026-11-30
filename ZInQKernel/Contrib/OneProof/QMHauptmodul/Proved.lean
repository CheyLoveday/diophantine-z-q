import ZInQKernel.OneProof.H.TailZ18
import ZInQKernel.Contrib.OneProof.ThetaModularityM46
import ZInQKernel.Contrib.OneProof.ThetaDirect.Valence
import ZInQKernel.Contrib.OneProof.ValenceCocompact
import ZInQKernel.Contrib.OneProof.GammaStarArea

/-!
# The theta quotient is a Hauptmodul of `Γ*\ℍ` with the CM values `0`, `∞`, `−16/27`

`HDec.PkgI1.QMHauptmodul` says: on the QM locus, `j_θ = 3779136(∏θ_m)⁴/(Σθ_m⁸)⁵ ∘ Ω` extends to a
continuous `f : ℍ → ℂ ∪ {∞}` whose fibres are the `Γ*`-orbits, which is surjective, and which takes
the value `0` at the CM points of discriminant `−4`, `∞` at those of discriminant `−3` and `−16/27`
at those of discriminant `−24`.

Every input of the existing reduction is now proved, so the Prop is a theorem:
* `QMHauptmodulBase3` (the Hauptmodul property and the value `−16/27` at the order-2 point) from
  Igusa's theta modularity, the valence formula for cocompact Fuchsian groups, Shimizu's covolume of
  `𝒪¹` and the value of the theta quotient at the discriminant `−24` point, computed from theta
  series through the singular modulus `k₆`;
* the pole at `i√3` (`base2_of_base3`) from the valence bound for `Γ*`, which follows from the
  valence formula for `Γ*`;
* the zero at `√2 + i` from the vanishing of the even theta constant of characteristic
  `((1,1),(0,0))` at the product matrix `Ω(√2 + i)` (`qmHauptmodul_of_base2`);
* the passage from one CM point to all CM points of each discriminant, which form one `Γ*`-orbit.
-/

set_option autoImplicit false

namespace ZInQ.Contrib.QMHauptmodul

/-- `QMHauptmodulBase3`: the Hauptmodul property of the theta quotient on `Γ*` and its value
`−16/27` at the fixed point of `ι(2j + ij)`. -/
theorem qmHauptmodulBase3_proved : HDec.LeafQCheck.HM.QMHauptmodulBase3 :=
  HDec.LeafQCheck.HM.QMSplit.qmHauptmodulBase3_of_leaves GapTheta.thetaModularity_proof
    ValenceCocompact.valenceFormulaCocompactEq_proof
    HDec.GammaStarArea.shimizuCovolumeO1_proof CM24.igusaCMValue24

/-- **`QMHauptmodul`**: the theta quotient is a Hauptmodul of `Γ*\ℍ`, with value `0` at the CM
points of discriminant `−4`, a pole at those of discriminant `−3` and value `−16/27` at those of
discriminant `−24`. -/
theorem qmHauptmodul_proved : HDec.PkgI1.QMHauptmodul :=
  HDec.LeafQCheck.HM.qmHauptmodul_of_base2
    (HDec.LeafQCheck.HM.base2_of_base3 GapTheta.thetaModularity_proof
      HDec.LeafQCheck.gammaStarGen_proof
      (HDec.LeafQCheck.VB.valenceBound_of_formula HDec.ThetaDirect.valenceGS)
      qmHauptmodulBase3_proved)

end ZInQ.Contrib.QMHauptmodul
