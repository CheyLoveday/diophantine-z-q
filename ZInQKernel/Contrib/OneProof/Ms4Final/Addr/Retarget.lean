import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Core

/-!
# Retargeting an address core to base data with the same final `k`

The staged presentation, lane E2's chain inputs, the staged chains and the retained models of one
address read the base data only through `D.kfin` (the presentation's fields `hr`, `split`; the
chain inputs' fields `hk0`, `hksq`, `hk4`, `hk3`). So an address core over `D` is, field by field,
an address core over any datum with the same `kfin`:

* `retargetP`, `retargetI`, `retargetPre` (definitions), with the two field identities
  `retargetPre_hz0`, `retargetPre_hzR` (PROVED): the presentation, the chain inputs and the chains
  over `{ D' with kfin := D.kfin }`;
* **`AddrCore.retarget`** (definition): the core over `{ D' with kfin := D.kfin }`;
* **`AddrCore.uPrimLim_retarget`**, **`AddrCore.uTildeLim_retarget`** (PROVED, `rfl`): the limit
  coordinates are unchanged.

This is what makes the coordinates definable before the base data that carries them: a core over
one datum gives the coordinates, and the same core, retargeted, gives the address package over the
datum carrying them (`Ms4Final.Addr.Base`). Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open NumberField IsDedekindDomain IsLocalRing
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8 residualCohomologyAt)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective
  genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The presentation over a datum with the same `kfin`**: the same fields (definition). -/
abbrev retargetP (P : StagedPresentation C D F x Ψ.toFamily) (D' : RCData ℓ) :
    StagedPresentation C { D' with kfin := D.kfin } F x Ψ.toFamily := { P with }

/-- **Lane E2's chain inputs over the retargeted presentation**: the same fields
(definition). -/
def retargetI (P : StagedPresentation C D F x Ψ.toFamily) (D' : RCData ℓ) {t : ℕ}
    (I : E2ChainInputsS P t) : E2ChainInputsS (retargetP P D') t := { I with }

/-- The stage classes of the retargeted inputs are those of the inputs (PROVED). -/
theorem retargetHC (P : StagedPresentation C D F x Ψ.toFamily) (D' : RCData ℓ) {Gs : Set ℕ}
    (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t) (s : ℕ) (h : s ∈ Gs) (i : ℕ) :
    ((e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) s h).g i) =
      ((e2ProviderOnS P I s h).g i) := by
  cases s <;> rfl

/-- The field `hzR` of the retargeted chains (PROVED, from `hzR`). -/
theorem retargetPre_hzR {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (P : StagedPresentation C D F x Ψ.toFamily)
    [dec : ∀ s, DecidableEq (Places C.K (P.S₀ s))] (D' : RCData ℓ) {Gs : Set ℕ}
    (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (pre : StageChainsS P h28 hI genuineCochainsInjective_proved Gs (e2ProviderOnS P I))
    (s : ℕ) (h : s ∈ Gs) (i : ℕ) :
    (pre.gs s h).zR i = presClass C.K ((retargetP P D').S₀ s) ((retargetP P D').S s)
      (famM (retargetP P D') s) (famConds (retargetP P D') s) ((retargetP P D').place s)
      (famX (retargetP P D') s) (famEU (retargetP P D') s) s
      (chainT (retargetP P D').pidx (i + 1))
      ((e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) s h).gx (i + 1))
      ((e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) s h).ux
        (i + 1)) := by
  cases s
  · have hg : (e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) 0 h).gx
          (i + 1) = (e2ProviderOnS P I 0 h).gx (i + 1) := rfl
    have hu : (e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) 0 h).ux
          (i + 1) = (e2ProviderOnS P I 0 h).ux (i + 1) := rfl
    rw [hg, hu]
    exact pre.hzR 0 h i
  · exact pre.hzR _ h i

/-- The field `hz0` of the retargeted chains (PROVED, from `hz0`). -/
theorem retargetPre_hz0 {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (P : StagedPresentation C D F x Ψ.toFamily)
    [dec : ∀ s, DecidableEq (Places C.K (P.S₀ s))] (D' : RCData ℓ) {Gs : Set ℕ}
    (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (pre : StageChainsS P h28 hI genuineCochainsInjective_proved Gs (e2ProviderOnS P I))
    (s : ℕ) (h : s ∈ Gs) :
    (pre.gs s h).st0.z = presClass C.K ((retargetP P D').S₀ s) ((retargetP P D').S s)
      (famM (retargetP P D') s) (famConds (retargetP P D') s) ((retargetP P D').place s)
      (famX (retargetP P D') s) (famEU (retargetP P D') s) s ∅
      ((e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) s h).gx 0)
      ((e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) s h).ux 0) := by
  have hg : (e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) s h).gx 0 =
      (e2ProviderOnS P I s h).gx 0 := by cases s <;> rfl
  have hu : (e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht)) s h).ux 0 =
      (e2ProviderOnS P I s h).ux 0 := by cases s <;> rfl
  rw [hg, hu]
  exact pre.hz0 s h

/-- **The staged chains over the retargeted presentation**: the same data (definition). -/
def retargetPre {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (P : StagedPresentation C D F x Ψ.toFamily)
    [dec : ∀ s, DecidableEq (Places C.K (P.S₀ s))] (D' : RCData ℓ) {Gs : Set ℕ}
    (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (pre : StageChainsS P h28 hI genuineCochainsInjective_proved Gs (e2ProviderOnS P I)) :
    @StageChainsS ℓ _ C _ F x _ (retargetP P D') dec h28 hI genuineCochainsInjective_proved Gs
      (e2ProviderOnS (retargetP P D') (fun t ht => retargetI P D' (I t ht))) where
  hpos := pre.hpos
  m0 := pre.m0
  m1 := pre.m1
  m2 := pre.m2
  gs := pre.gs
  hz0 := retargetPre_hz0 P D' I pre
  hzR := retargetPre_hzR P D' I pre
  R := pre.R
  he := pre.he
  hR := pre.hR
  hP := pre.hP
  hfrob := pre.hfrob

namespace AddrCore

variable {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}

/-- The staged complexes of a retargeted presentation are those of the presentation. PROVED
(`rfl`). -/
theorem stagedCx_retargetP (P : StagedPresentation C D F x Ψ.toFamily) (D' : RCData ℓ) (s : ℕ)
    (T : Finset P.ι) : stagedCx (retargetP P D') s T = stagedCx P s T :=
  rfl

/-- The rank field of a retargeted core (PROVED, the field `hmin` of the core). -/
theorem retarget_hmin (A : AddrCore C D F x Ψ U hU h28 hI) (D' : RCData ℓ) (s : ℕ)
    (h : s ∈ A.Gs) (i : Fin 4) :
    haveI : NeZero s := ⟨(A.pre.hpos s h).ne'⟩
    A.r i = Module.finrank (ResidueField (StageRing s))
      (residualCohomologyAt (stagedCx (retargetP A.P D') s
        (chainT (retargetP A.P D').pidx (retargetP A.P D').ps.length)) (i : ℤ)) := by
  rw [stagedCx_retargetP]
  exact A.hmin s h i

/-- **The core over a datum with the same `kfin`**: every field transported field by field.
Kind: definition. -/
def retarget (A : AddrCore C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    AddrCore C { D' with kfin := D.kfin } F x Ψ U hU h28 hI where
  P := retargetP A.P D'
  dec := A.dec
  Gs := A.Gs
  I := fun t ht => retargetI A.P D' (A.I t ht)
  hgood := A.hgood
  hG := A.hG
  pre := retargetPre A.P D' A.I A.pre
  r := A.r
  RM := A.RM
  hmin := retarget_hmin A D'
  σB := A.σB
  S₁ := A.S₁
  hS₁ := A.hS₁
  hsub := A.hsub
  hpidx := A.hpidx
  hpl := A.hpl
  hlam0 := fun hps s h => by
    obtain ⟨R, hR⟩ := A.hlam0 hps s h
    exact ⟨{ R with }, hR⟩

/-- **Retargeting keeps the primitive coordinate.** PROVED. -/
theorem uPrimLim_retarget (A : AddrCore C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uPrimLim = A.uPrimLim := by
  unfold AddrCore.uPrimLim StageChainsS.limV
  congr 1

/-- Retargeting keeps the end value. PROVED. -/
theorem uNilLim_retarget (A : AddrCore C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uNilLim = A.uNilLim := by
  unfold AddrCore.uNilLim StageChainsS.limV
  congr 1

/-- Retargeting keeps the retained end coordinate. PROVED. -/
theorem uRetLim_retarget (A : AddrCore C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uRetLim = A.uRetLim := by
  unfold AddrCore.uRetLim
  congr 1

/-- **Retargeting keeps the corrected coordinate.** PROVED. -/
theorem uTildeLim_retarget (A : AddrCore C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uTildeLim = A.uTildeLim := by
  unfold AddrCore.uTildeLim
  rw [uNilLim_retarget, uRetLim_retarget]
  rfl

end AddrCore

end ZInQ.Contrib.OneProof.Ms4Final
