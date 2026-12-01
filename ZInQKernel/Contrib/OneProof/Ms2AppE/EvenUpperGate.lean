import ZInQKernel.Contrib.OneProof.Ms2AppE.Assembly32
import ZInQKernel.Contrib.OneProof.RC.Wiring.EvenUpper3

/-!
# The even upper bound's (3.2) clause at the fixed level

Manuscript Proposition `ex:sec7-even-upper` (tex 2295–2341) uses (3.2) of Proposition
`ex:sec7-even-scalar` (tex 1832–1844) for binary families with fixed local squareclasses at the
curve's own level (tex 1836–1837, 1864–1869). `EvenUpperRC11Inputs W` (`RC/Wiring/EvenUpper3.lean`)
asks for (3.2) at an existential level `N₀`; here it is supplied at the fixed level `N` of the curve
by the genuine App. E chain (`evenScalar32_of_genuine`), for every normalization `L` agreeing with
`W.Lstar`. The other two clauses ((3.3a) at the units and the realized cubes) are inputs owned by
other lanes, taken here at the same level `N`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Wiring

/-- **`EvenUpperRC11Inputs` with (3.2) from the genuine App. E chain at the fixed level `N`.**
PROVED from `evenScalar32_of_genuine`. -/
theorem evenUpperRC11Inputs_of_genuine {ℓ : ℕ} (W : WData ℓ) [(Ecurve ℓ).IsElliptic] {N : ℕ}
    (hN : N ≠ 0) (unitSym : ℤ → Prop) (C₀ : ℤ)
    (h33a : ∀ p, unitSym p → p ≠ 0 ∧ W.Lstar p ≠ 0 ∧
      padicValRat 2 (W.Lstar p) ≤ 2 * ZInQ.Manuscript.RC.omega p + C₀)
    (hI : ∀ L : RC.Even.CentralNormalization (Ecurve ℓ), L.Lstar = W.Lstar →
      AppEGenuineInputs (Ecurve ℓ) N hN L)
    (hcubes : ∀ d : ℤ, d ≠ 0 → W.Partitionable d →
      Z2Corank (selmerTwoPower (ZInQ.Manuscript.RC.Etw ℓ d)) 0 →
      ∀ b : ℕ, ∃ fam : RC.Even.BinaryFamily N, b ≤ fam.b ∧ fam.h 0 = d ∧
        ∀ x, x ≠ 0 → unitSym (fam.h x)) :
    EvenUpperRC11Inputs W :=
  ⟨unitSym, C₀, N, h33a, fun L hL => evenScalar32_of_genuine hN (hI L hL), hcubes⟩

end ZInQ.Manuscript.Ms2AppE
