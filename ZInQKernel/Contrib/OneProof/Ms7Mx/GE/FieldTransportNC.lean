import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FieldTransport
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Pres

/-!
# G-E, field transport at the no-chain inputs: `C.K ≃ₐ[ℚ] ℚ(√k)`

The coefficient field `C.K` of the no-chain inputs carries a generator `r` with `r² = k`
(`NoChainInputs.r`, `hr`, `hgen`); with `k < 0` (the final companion) this is
`fieldEquivOf` of `FieldTransport`.

* **`fieldEquivNC`** (definition), **`fieldEquivNC_sqrt`** (PROVED): `C.K ≃ₐ[ℚ] QuadraticField k`,
  sending `r` to `√k`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs)
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.GenuineSelmerW (sqrtQF)

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- The generator's square in the form of `fieldEquivOf` (PROVED). -/
theorem noChain_hr' (I : NoChainInputs (D := D) (x := x) G) :
    I.r ^ 2 = algebraMap ℚ C.K ((D.kfin : ℤ) : ℚ) := by
  rw [I.hr, map_intCast]

/-- **`C.K ≃ₐ[ℚ] ℚ(√k)` at the no-chain inputs** (definition). -/
def fieldEquivNC (I : NoChainInputs (D := D) (x := x) G) (hk : D.kfin < 0) :
    C.K ≃ₐ[ℚ] QuadraticField D.kfin :=
  fieldEquivOf hk (noChain_hr' I) I.hgen

/-- **It sends the generator to `√k`** (PROVED). -/
theorem fieldEquivNC_sqrt (I : NoChainInputs (D := D) (x := x) G) (hk : D.kfin < 0) :
    fieldEquivNC I hk I.r = sqrtQF D.kfin :=
  fieldEquivOf_sqrt hk (noChain_hr' I) I.hgen

end ZInQ.Contrib.OneProof.Ms7Mx.GE
