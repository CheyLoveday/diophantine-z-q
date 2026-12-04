import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FibreClassTwist
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.TwistAt
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.GenusSqrt

/-!
# G-E: non-vacuity of the new types and binders

For every type and hypothesis binder that G-E introduces, a witness that it is inhabited. Where
the data are abstract, the witness is at a concrete instance or at a canonical choice. Binders
taken from main (`HeegnerPointData.NormRelations`, `FullAnchor`, `Admissible`, the no-chain
inputs, `FibreStageInputs`, `FibreCochainComparison`) are main's and are not re-typed here.

* `KumH1χ` (new quotient type): `kumH1χ_nonempty`;
* the square-root binders `hs : s² = a`, `hs0 : s ≠ 0` of `sqrtChar`/`chiF`/`basePointχ`/
  `twistedStageAt`: `sqrt_inputs_nonvacuous` (concrete, `ℚ`); at an address,
  `exists_sqrt_hx_active` (`GenusSqrt`, PROVED from the headline's quadratic field);
* the division-point binder `hdiv` of `kummerMapχ`/`hzcls_fibreχ`/`fibreStageInputsχ`:
  `hdiv_nonvacuous` (at `incl = 0`);
* the isolated `Prop` `E2TraceCoherenceχ`: `e2TraceCoherenceχ_nonvacuous` (at `incl = id`).

Kinds: PROVED (logical consistency only).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open NumberField IsDedekindDomain

attribute [local instance] ptSAction

/-- **`KumH1χ` is inhabited** (PROVED). -/
theorem kumH1χ_nonempty (G Pt : Type) [Group G] [AddCommGroup Pt] [DistribMulAction G Pt]
    (χ : G →* ℤˣ) (n : ℕ) : Nonempty (KumH1χ G Pt χ n) :=
  ⟨0⟩

/-- **The square-root binders are satisfiable** (PROVED, concrete: `s = a = 1` over `ℚ`). -/
theorem sqrt_inputs_nonvacuous : ∃ (s a : ℚ), s ^ 2 = algebraMap ℚ ℚ a ∧ s ≠ 0 :=
  ⟨1, 1, by simp, one_ne_zero⟩

/-- `sqrtChar` at the concrete instance (definition). -/
def sqrtCharWitness : (ℚ ≃ₐ[ℚ] ℚ) →* ℤˣ :=
  sqrtChar (1 : ℚ) (1 : ℚ) (by simp) one_ne_zero

/-- **The division-point binder is satisfiable** (PROVED, at `incl = 0`). -/
theorem hdiv_nonvacuous {Gp Pt : Type} [AddCommGroup Gp] [AddCommGroup Pt] (n : ℕ) :
    ∀ X : Gp, ∃ Y : Pt, (n : ℤ) • Y = (0 : Gp →+ Pt) X :=
  fun _ => ⟨0, by simp⟩

section Coh

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.MsHeegnerStages

attribute [local instance] acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily}

/-- **The isolated coherence `Prop` is satisfiable** (PROVED, at `incl = id`). -/
theorem e2TraceCoherenceχ_nonvacuous (t : ℕ) (I : E2ChainInputsS P t) :
    E2TraceCoherenceχ t I (AddMonoidHom.id _)
      (actualTraceχ (MonoidHom.id (Acoef (t + 1))ˣ) (chiG P (t + 1)) (I.actualPt 0)) :=
  rfl

end Coh

end ZInQ.Contrib.OneProof.Ms7Mx.GE
