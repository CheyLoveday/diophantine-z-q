import ZInQKernel.Contrib.OneProof.Ms7E6.Assembly
import ZInQKernel.Contrib.OneProof.Ms7E6.Reg.Coord

/-!
# The reduced (3.5) inputs with the regularity inputs split

Manuscript `diophantine_zq.tex`, the paragraph "Height-one regularity, including quadratic
specializations" of the proof of Proposition `ex:limits-uniform-lower-bound` (tex 4976–5200).

The field `IR` of `Eq35InputsE6` asks `RegPrimeInputs` at every instance and every height-one prime
`𝔭 ≠ (2)`. **`Eq35InputsE6.ofSplit`** (definition) builds the reduced inputs with `IR` from the split
form: an integral model of an address limit whose coordinate is the package's (`CoordModelR`, the
identification, isolated) and the Galois-side fields over it (`GaloisR`), through `IR_of_split`.

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.OneProof.Ms3Interface (OuterPinnedLarge)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}
  {hN : newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ≠ 0}

/-- **The reduced (3.5) inputs from the base, the calibration inputs, the split regularity inputs
and the outer input.** Kind: definition. -/
def Eq35InputsE6.ofSplit (B : E6Base W pr hN) (cE : ℕ) (vL G₀ : ℤ) (hvL : 0 ≤ vL)
    (hmov : ZInQ.Contrib.OneProof.Ms3Eq35.RIMovingInputsT B.Q cE)
    (hin : ∀ r : RingInstance W,
      Nonempty (ZInQ.Contrib.OneProof.Ms3Eq35.CalRIInputs W vL G₀ r.h r.k
        (B.Q.toRetained.toPackage.uprim r)))
    (IS : ∀ (r : RingInstance W) (P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda) [P.IsPrime],
      P.height = 1 → P ≠ Ideal.span {2} →
        ∃ M : CoordModelR B.Q.toRetained r P, Nonempty (GaloisR M))
    (houtL : ∀ A, OuterPinnedLarge B.Q.toRetained.toPackage A) : Eq35InputsE6 W pr hN where
  base := B
  cE := cE
  vL := vL
  G₀ := G₀
  hvL := hvL
  hmov := hmov
  hin := hin
  IR := IR_of_split B.Q.toRetained IS
  houtL := houtL

end ZInQ.Contrib.OneProof.Ms7E6
