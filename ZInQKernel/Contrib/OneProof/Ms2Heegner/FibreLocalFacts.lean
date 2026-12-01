import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreLocalStage

/-!
# The two local facts as the fields of the fibre stage inputs

Manuscript `diophantine_zq.tex`, tex 3917–3918: "The equality in global cohomology lifts to the
Selmer cone because the local degree-zero maps are onto and the degree-one maps inject."

`FibreStageInputs` lists the two local facts `honto`, `hinj` of the fibre `t = 0` of the stage
complex `C_∅` as fields. They are PROVED for every staged presentation and every stage
(`stageFibre_honto`, `stageFibre_hinj`); this file restates them at a retained stage `s ∈ G` of a
package, in exactly the types of the two fields.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.MsHeegnerStages

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The field `honto` of `FibreStageInputs` at a retained stage** (tex 3917–3918). PROVED. -/
theorem FibreStageInputs.honto_proved (_Q : StageChainsS P h28 hI hInj G HC) {s : ℕ}
    (_hs : s ∈ G) :
    ∀ c : (stageFibreData P s).L.X 0, (stageFibreData P s).L.d 0 1 rfl c = 0 →
      ∃ w : (stageFibreData P s).U.X 0, (stageFibreData P s).U.d 0 1 rfl w = 0 ∧
        (stageFibreData P s).ι.f 0 0 rfl w = c :=
  stageFibre_honto P s

/-- **The field `hinj` of `FibreStageInputs` at a retained stage** (tex 3917–3918). PROVED. -/
theorem FibreStageInputs.hinj_proved (_Q : StageChainsS P h28 hI hInj G HC) {s : ℕ}
    (_hs : s ∈ G) :
    ∀ u : (stageFibreData P s).U.X 1, (stageFibreData P s).U.d 1 2 rfl u = 0 →
      (∃ c : (stageFibreData P s).L.X 0,
        (stageFibreData P s).ι.f 1 1 rfl u = (stageFibreData P s).L.d 0 1 rfl c) →
      ∃ w : (stageFibreData P s).U.X 0, (stageFibreData P s).U.d 0 1 rfl w = u :=
  stageFibre_hinj P s

/-- **The proved `honto` has exactly the type of the field** (any value of the field is equal to it,
by proof irrelevance). PROVED. -/
theorem FibreStageInputs.honto_eq {Gp : Type} [AddCommGroup Gp] {Pt : Gp} {L : ℤ}
    {Q : StageChainsS P h28 hI hInj G HC} {s : ℕ} {hs : s ∈ G} (I : FibreStageInputs Pt L Q hs) :
    I.honto = FibreStageInputs.honto_proved Q hs :=
  rfl

/-- **The proved `hinj` has exactly the type of the field**. PROVED. -/
theorem FibreStageInputs.hinj_eq {Gp : Type} [AddCommGroup Gp] {Pt : Gp} {L : ℤ}
    {Q : StageChainsS P h28 hI hInj G HC} {s : ℕ} {hs : s ∈ G} (I : FibreStageInputs Pt L Q hs) :
    I.hinj = FibreStageInputs.hinj_proved Q hs :=
  rfl

end ZInQ.Contrib.OneProof.Ms2Heegner
