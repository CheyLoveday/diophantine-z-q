import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.ChainE10

/-!
# Joint witness (C)+(D): the chain addresses

The step data with a scaled retention chain (`StepGap.scale`) give stage chain data equal to the
data of the step data with every functional scaled (`Joint.relamAll`). Hence, for the address core
`Ms4Repair.addrCoreOf … (chainGapOf h28 hI Q) σB`:

* **`addrCore_uPrimLim_scale`** (PROVED): `u′` scales by `t`;
* **`addrCore_uRetLim_scale`** (PROVED): the retained coordinate scales by `t`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

open NumberField IsDedekindDomain
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.Ms7E10 (RetentionChain StepGap lamROf lamPOf st0Of)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}

section Steps

variable {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))]
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

omit [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))] in
/-- The relaxed functionals of a scaled retention chain. PROVED. -/
theorem lamROf_scale (Rc : RetentionChain P G) (a : ∀ s, StageRing s) (s : ℕ) (h : s ∈ G) :
    lamROf (scaleChain Rc a) s h = fun i => a s • lamROf Rc s h i := by
  funext i
  by_cases hi : i < P.ps.length
  · exact lamROf_scale_lt Rc a s h i hi
  · simp only [lamROf, hi, ↓reduceDIte]
    exact LinearMap.ext fun _ => (smul_zero (a s)).symm

omit [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))] in
/-- The primitive functional of a scaled retention chain. PROVED. -/
theorem lamPOf_scale (Rc : RetentionChain P G) (a : ∀ s, StageRing s) (s : ℕ) (h : s ∈ G)
    (i : ℕ) (hi : i < P.ps.length) :
    lamPOf (scaleChain Rc a) s h i hi = a s • lamPOf Rc s h i hi := by
  show pairedFun ((scaleChain Rc a).R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QP
      ((scaleChain Rc a).R s h i hi).tr ((scaleChain Rc a).R s h i hi).zP = _
  rw [scaleChain_R]
  exact pairedFun_smul (Rc.R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QP
    (Rc.R s h i hi).tr (Rc.R s h i hi).zP (a s)

variable {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}

/-- Staged steps with a replaced functional of `C_∅` and replaced relaxed functionals. PROVED. -/
theorem toChainM_stagedSteps_relam {s : ℕ} (hs : 0 < s) (m0 m1 m2 : ℕ)
    (st : CMState m0 m1 m2 (stagedCx P s ∅) 0) (L : (stagedCx P s ∅).X 2 →ₗ[StageRing s] StageRing
        s)
    (hL : L ∘ₗ (stagedCx P s ∅).d 1 2 rfl = 0)
    (zR : ∀ i, (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 1)
    (hzR : ∀ i, (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl (zR i) = 0)
    (lamR lamR' : ∀ i, (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 2 →ₗ[StageRing s]
      StageRing s)
    (hlamR : ∀ i, lamR i ∘ₗ (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl = 0)
    (hlamR' : ∀ i, lamR' i ∘ₗ (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl = 0) :
    GenuineStageSteps.toChainM h28 hI hInj
        (stagedSteps P hs m0 m1 m2 { st with lam := L, hlam := hL } zR hzR lamR' hlamR') =
      relam (GenuineStageSteps.toChainM h28 hI hInj (stagedSteps P hs m0 m1 m2 st zR hzR lamR
          hlamR))
        L hL lamR' hlamR' :=
  rfl

omit [∀ s, DecidableEq (SelmerComplex.Places C.K (P.S₀ s))] in
/-- The model of `C_∅` of the scaled step data. PROVED. -/
theorem st0Of_scale (Q : StepGap P G HC) (a : ∀ s, StageRing s) (hne : 0 < P.ps.length) (s : ℕ)
    (h : s ∈ G) :
    st0Of (StepGap.scale Q a) hne s h =
      { st0Of Q hne s h with
        lam := lamPOf (scaleChain Q.chain a) s h 0 hne
        hlam := (scaleChain Q.chain a).closedP0 s h hne } :=
  rfl

/-- **The primitive coordinate of the stage chains of the scaled step data is `t` times that of
the step data.** PROVED. -/
theorem toInputs_limV_scale (Q : StepGap P G HC) (hpos : ∀ s ∈ G, 0 < s) (hne : 0 < P.ps.length)
    (t : LamI) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) :
    (StepGap.toInputs (h28 := h28) (hI := hI) (hInj := hInj)
        (StepGap.scale Q fun s => Ideal.Quotient.mk (stageIdeal s) t) hpos hne).toChains.limV
        U hU hG 0 =
      lamToF t * (StepGap.toInputs (h28 := h28) (hI := hI) (hInj := hInj) Q hpos hne).toChains.limV
        U hU hG 0 := by
  unfold StageChainsS.limV StageChainsS.mats
  refine limit_chainV_relam'
    (Cx := fun s => genCx C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s)
      (famEU P s) s)
    (Ex := fun s => genSw C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s)
      (famEU P s) s)
    (m0 := Q.models.m0) (m1 := Q.models.m1) (m2 := Q.models.m2) (pidx := P.pidx)
    (n := P.ps.length) G
    (fun s h => GenuineStageSteps.toChainM h28 hI hInj
      ((StepGap.toInputs (h28 := h28) (hI := hI) (hInj := hInj) Q hpos hne).toChains.gs s h))
    t _ _ _ _ _ (funext fun s => funext fun h => ?_) hU _ _
  exact (toChainM_stagedSteps_relam (h28 := h28) (hI := hI) (hInj := hInj) (hpos s h)
      Q.models.m0 Q.models.m1 Q.models.m2 (st0Of Q hne s h)
      (lamPOf (scaleChain Q.chain fun s => Ideal.Quotient.mk (stageIdeal s) t) s h 0 hne)
      ((scaleChain Q.chain fun s => Ideal.Quotient.mk (stageIdeal s) t).closedP0 s h hne)
      (ZInQ.Contrib.OneProof.Ms7E10.zROf (HC := HC) s h) (fun i => Q.closed.all s h (i + 1))
      (lamROf Q.chain s h) (lamROf (scaleChain Q.chain fun s => Ideal.Quotient.mk (stageIdeal s)
          t) s h)
      (ZInQ.Contrib.OneProof.Ms7E10.lamROf_closed Q.chain s h)
      (ZInQ.Contrib.OneProof.Ms7E10.lamROf_closed _ s h)).trans
    (relam_congr _ (lamPOf_scale Q.chain _ s h 0 hne) _ _ (lamROf_scale Q.chain _ s h) _ _)

/-- **The retained end coordinate of the stage chains of the scaled step data is `t` times that
of the step data.** PROVED. -/
theorem toInputs_retainedEnd_scale (Q : StepGap P G HC) (hpos : ∀ s ∈ G, 0 < s)
    (hne : 0 < P.ps.length) (t : LamI) {B0 B1 B2 B3 : Type} [Fintype B0] [Fintype B1] [Fintype B2]
    [Fintype B3] [DecidableEq B0] [DecidableEq B1] [DecidableEq B2] [DecidableEq B3]
    (RM : ∀ s, s ∈ G → RetainedModel (stagedCx P s (chainT P.pidx P.ps.length)) B0 B1 B2 B3)
    (bw bw' : ∀ s i : ℕ, (stagedCx P s (insert (P.pidx i) (chainT P.pidx i))).X 0)
    (μ μ' : ∀ s i : ℕ, (stagedCx P s (chainT P.pidx i)).X 3 →ₗ[StageRing s] StageRing s)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (f : FrobSeq LamI) (hs) (hs') (σB : (B0 ⊕ Unit) ⊕ B2 ≃ B1 ⊕ B3 ⊕ Unit) :
    retainedEndCoord G (fun s h => GenuineStageSteps.toChainM h28 hI hInj
        ((StepGap.toInputs (h28 := h28) (hI := hI) (hInj := hInj)
          (StepGap.scale Q fun s => Ideal.Quotient.mk (stageIdeal s) t) hpos hne).toChains.gs s h))
        RM bw' μ' hU hG f hs' σB =
      lamToF t * retainedEndCoord G (fun s h => GenuineStageSteps.toChainM h28 hI hInj
        ((StepGap.toInputs (h28 := h28) (hI := hI) (hInj := hInj) Q hpos hne).toChains.gs s h))
        RM bw μ hU hG f hs σB := by
  refine retainedEndCoord_relam'
    (Cx := fun s => genCx C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s)
      (famEU P s) s)
    (Ex := fun s => genSw C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s)
      (famEU P s) s)
    (m0 := Q.models.m0) (m1 := Q.models.m1) (m2 := Q.models.m2) (pidx := P.pidx)
    (n := P.ps.length) G
    (fun s h => GenuineStageSteps.toChainM h28 hI hInj
      ((StepGap.toInputs (h28 := h28) (hI := hI) (hInj := hInj) Q hpos hne).toChains.gs s h))
    t bw bw' μ μ' _ (funext fun s => funext fun h => ?_) RM hU hG f hs hs' σB
  exact (toChainM_stagedSteps_relam (h28 := h28) (hI := hI) (hInj := hInj) (hpos s h)
      Q.models.m0 Q.models.m1 Q.models.m2 (st0Of Q hne s h)
      (lamPOf (scaleChain Q.chain fun s => Ideal.Quotient.mk (stageIdeal s) t) s h 0 hne)
      ((scaleChain Q.chain fun s => Ideal.Quotient.mk (stageIdeal s) t).closedP0 s h hne)
      (ZInQ.Contrib.OneProof.Ms7E10.zROf (HC := HC) s h) (fun i => Q.closed.all s h (i + 1))
      (lamROf Q.chain s h) (lamROf (scaleChain Q.chain fun s => Ideal.Quotient.mk (stageIdeal s)
          t) s h)
      (ZInQ.Contrib.OneProof.Ms7E10.lamROf_closed Q.chain s h)
      (ZInQ.Contrib.OneProof.Ms7E10.lamROf_closed _ s h)).trans
    (relam_congr _ (lamPOf_scale Q.chain _ s h 0 hne) _ _ (lamROf_scale Q.chain _ s h) _ _)

end Steps

/-- **The primitive coordinate of the address core of the scaled step data is `t` times that of
the address core of the step data.** PROVED. -/
theorem addrCore_uPrimLim_scale {F : Family} {x : Addr F.b}
    {Gc : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    {I : Ms4Address.PresentationInputs (D := D) (x := x) Gc}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {M : Ms4Address.ModelData I U}
    {cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    {print : ZInQ.Manuscript.RC.PrintsArith.CCLThm2_15AppliedWithUnits
      (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) C.K
      (ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) C.K cp
        emb κ)}
    {hcf : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D}
    {hrk : ∀ t : ℕ, ¬ ((Gc.r (t + 1) : ℕ) : ℤ) ∣ D.kfin}
    (Q : ZInQ.Contrib.OneProof.Ms7E10.AddrStepGap I M cp emb κ print hcf hrk)
    (σB : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit) (t : LamI) :
    (Ms4Repair.addrCoreOf (hU := hU) I M cp emb κ print hcf hrk
      (ZInQ.Contrib.OneProof.Ms7E10.chainGapOf h28 hI
        (StepGap.scale Q fun s => Ideal.Quotient.mk (stageIdeal s) t)) σB).uPrimLim =
      lamToF t * (Ms4Repair.addrCoreOf (hU := hU) I M cp emb κ print hcf hrk
        (ZInQ.Contrib.OneProof.Ms7E10.chainGapOf h28 hI Q) σB).uPrimLim := by
  classical
  unfold Ms4Final.AddrCore.uPrimLim
  exact toInputs_limV_scale Q _ _ t hU _

/-- **The retained coordinate of the address core of the scaled step data is `t` times that of
the address core of the step data.** PROVED. -/
theorem addrCore_uRetLim_scale {F : Family} {x : Addr F.b}
    {Gc : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    {I : Ms4Address.PresentationInputs (D := D) (x := x) Gc}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {M : Ms4Address.ModelData I U}
    {cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ}
    {κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    {print : ZInQ.Manuscript.RC.PrintsArith.CCLThm2_15AppliedWithUnits
      (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) C.K
      (ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) C.K cp
        emb κ)}
    {hcf : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D}
    {hrk : ∀ t : ℕ, ¬ ((Gc.r (t + 1) : ℕ) : ℤ) ∣ D.kfin}
    (Q : ZInQ.Contrib.OneProof.Ms7E10.AddrStepGap I M cp emb κ print hcf hrk)
    (σB : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit) (t : LamI) :
    (Ms4Repair.addrCoreOf (hU := hU) I M cp emb κ print hcf hrk
      (ZInQ.Contrib.OneProof.Ms7E10.chainGapOf h28 hI
        (StepGap.scale Q fun s => Ideal.Quotient.mk (stageIdeal s) t)) σB).uRetLim =
      lamToF t * (Ms4Repair.addrCoreOf (hU := hU) I M cp emb κ print hcf hrk
        (ZInQ.Contrib.OneProof.Ms7E10.chainGapOf h28 hI Q) σB).uRetLim := by
  classical
  unfold Ms4Final.AddrCore.uRetLim
  exact (congrArg (fun y => _ * y)
    (toInputs_retainedEnd_scale Q _ _ t _ _ _ _ _ hU _ _ _ _ σB)).trans (mul_left_comm _ _ _)

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
