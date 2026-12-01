import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage

/-!
# The stage data of (4.5) from fibre stages on a `U`-large set of retained stages

Manuscript `diophantine_zq.tex`, tex 3912–3921 ((4.5) at the stages `i`, retained along the
ultrafilter) and tex 4401–4406.

`PackageStages45.ofStageFibres` asks for fibre inputs at every retained stage. Its field `hstage`
is read only along `U`, so fibre inputs on any `U`-large subset of the retained stages suffice.

* **`stagesOfFibresOn`** (PROVED, a constructor): the stage data of (4.5) on the package's stage
  models from fibre inputs on a `U`-large subset `G'` of the retained stages; off `G'` the Kummer
  coordinates and witnesses are `0` (the convention of `ofStageFibres` off the retained stages);
* `stagesOfFibresOn_stage` (PROVED, `rfl`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.Limits
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

open Classical in
/-- **The stage data of (4.5) from fibre stages on a `U`-large subset of the retained stages**
(tex 3912–3921, 4401–4406): as `PackageStages45.ofStageFibres`, with the fibre inputs given only
at the stages of `G' ⊆ G`, `U`-large. PROVED (a constructor; same proof). -/
def stagesOfFibresOn {Gp : Type} [AddCommGroup Gp] {Pt : Gp}
    (Q : StageChainsS P h28 hI hInj G HC) (U : Ultrafilter ℕ) {G' : Set ℕ} (hsub : G' ⊆ G)
    (hG' : ∀ᶠ s in (U : Filter ℕ), s ∈ G') (L : ℤ) (hL : L ≠ 0) (stage : ℕ → SplitNormStage Pt)
    (I : ∀ s (hs : s ∈ G'), FibreStageInputs Pt L Q (hsub hs))
    (hS : ∀ s (hs : s ∈ G'), (I s hs).S = stage s) :
    PackageStages45 Q.mats U Pt where
  L := L
  hL := hL
  stage := stage
  jay := fun s a => if hs : s ∈ G' then
    (I s hs).toRetained.jay (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a) else 0
  vv := fun s => if hs : s ∈ G' then Classical.choose (I s hs).toRetained.exists_witness else 0
  hstage := hG'.mono fun s hs a => by
    have h := Classical.choose_spec (I s hs).toRetained.exists_witness
      (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a)
    simp only [hs, ↓reduceDIte]
    generalize Classical.choose (I s hs).toRetained.exists_witness = v at h ⊢
    have hrow : ((I s hs).toRetained.dC *ᵥ v) (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a) =
        (stageD0 Q.mats s *ᵥ v) a := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => by rw [FibreStageInputs.toRetained_dC]
    have hSa : (I s hs).toRetained.S.a = (stage s).a := by
      change (I s hs).S.a = _
      rw [hS s hs]
    rw [FibreStageInputs.toRetained_zeta, hrow, hSa] at h
    exact h

/-- Its stages are the given ones (PROVED, `rfl`). -/
theorem stagesOfFibresOn_stage {Gp : Type} [AddCommGroup Gp] {Pt : Gp}
    (Q : StageChainsS P h28 hI hInj G HC) (U : Ultrafilter ℕ) {G' : Set ℕ} (hsub : G' ⊆ G)
    (hG' : ∀ᶠ s in (U : Filter ℕ), s ∈ G') (L : ℤ) (hL : L ≠ 0) (stage : ℕ → SplitNormStage Pt)
    (I : ∀ s (hs : s ∈ G'), FibreStageInputs Pt L Q (hsub hs))
    (hS : ∀ s (hs : s ∈ G'), (I s hs).S = stage s) (s : ℕ) :
    (stagesOfFibresOn Q U hsub hG' L hL stage I hS).stage s = stage s :=
  rfl

end ZInQ.Contrib.OneProof.Ms4Final
