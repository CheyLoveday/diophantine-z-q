import ZInQKernel.Contrib.OneProof.NOSNarrowChain
import ZInQKernel.Contrib.OneProof.VonKanelJ1.LiveBridge

/-! # The live chain with von Känel's Lemma 4.1 (part 1 of 9)

Copies of the declarations of the live chain under `HDec.HSyn.sixContactMin_of_open110` that
carry the Javanpeykar row, each with the suffix `_vk` (bundles and theorems), in the original
namespaces. The row is the field `vonKanelLemma41Print` (von Känel, Lemma 4.1) in place of
`javanpeykarThm111An` and `javanpeykarBound`. At the gen-8 hand-off
(`researchLeaves7_of_open8_hf_eb_sf_u_y3c_nos_ds_vk`) it gives the field
`j1 : G0Split.JavanpeykarJ1` through `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`, in place of
`r18`, and the non-CM branch reads `r.j1` where it applied `javanpeykarJ1_of_le`. Each copied
block keeps the scope and options of its source block (named in its `-- copied from` line); the
originals are unchanged.
-/

-- copied from ZInQKernel/Contrib/OneProof/NOSNarrowChain.lean:27
--   (HDec.HSyn.ResearchLeaves3EBU_y3cNOS)
section
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option autoImplicit false
noncomputable section
namespace HDec.HSyn
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
open scoped MatrixGroups ModularForm
/-- **The research-level leaves, without placeholders** (g0-assemble2; see above). -/
structure _root_.HDec.HSyn.ResearchLeaves3EBU_y3cNOS_vk : Prop where
  /-- R1 (a), (c), (d), `π₀(X₆) = 1` (rv-blueprints Q4), R1 at level one, R2 with biconditional CM
  clauses (Q5) and R5 on points of `X₆`, on one `Y₃`, `X₆` (leaf-qm-fp, repaired by leaf-adopt).
  Premise (rv-qm-polar Lemma P): for a QM pair `(A, ι)` in characteristic 0 there is exactly one
  principal polarization whose Rosati involution is `x ↦ μ⁻¹x̄μ` on `ι(𝒪)` (`μ = 2j + ij`, the
  type fixed by the PEL datum); see the definition. Checked by model reviews (rv-qm-polar), no
  human review. -/
  r1r2 : _root_.HDec.LeafAdopt.R1R2fpRepW_y3c
  -- (g0-assemble2) `r1an : R01b_ComplexUniformization` (an `opaque` placeholder) removed: unused;
  -- its concrete family form is `GluePieces3.r1bFamily` (fibre-qm-period).
  /-- R1(d), Shimura reciprocity, object form (leaf-qm-fp; premise Lemma P, rv-qm-polar). -/
  r1rec : LeafQM.AV.R1rec
  r4 : PkgI1.ThetaModularity
  /-- R5(ii), González–Rotger Thm 5.12, fields of moduli (= rv-blueprints' R5fpStrong, Q2;
  premise Lemma P, rv-qm-polar). -/
  r5 : True
  /-- fold34-eichler (eichler-bound): the upper bound `#CM(R) ≤ 2^{b(R)} h(R)` (`GR56.R5fpCountLe`), the only
  half of González–Rotger's count that the chain reads (`FS5NoCM.nocm_on_witness_le`); replaces this generation's
  count field of the same name. -/
  r5count : _root_.GR56.R5fpCountLe
  r6 : _root_.HDec.D2A6.R6U
  r9a : PkgI3.FaltingsSemisimple
  r9b : PkgI3.FaltingsTate
  r10 : PkgI4.DeRhamComparison
  /-- R11 (Berger) and R12 (Pan) enter through their joint consequence: Pan's theorem with "de Rham
  at `p`" in place of "potentially semistable at `p`" (pkg-I4). `B_st` is not needed by the glue.
  Both theorems remain separate leaves in the count. -/
  r11r12 : PkgI4.PanBerger
  r13 : PkgI4.EigenformHT
  r14 : EigenformRepExists
  r15 : DeligneSerreConseq
  /-- R16, Eichler–Shimura in `J₁(N)`, existential form for every `K_N` model (leaf-modcurves). -/
  r16 : LeafModCurves.R16_EichlerShimuraJ1'
  -- (g0-assemble2) `r17 : R17_Carayol` (an `opaque` placeholder) removed: unused; its concrete form
  -- is `GluePieces3.carayolR17` (`LadicCond.CarayolR17'`).
  /-- The bound the non-CM branch reads, `G0Split.JavanpeykarJ1` (stable Faltings height of `J₁(N)`
    at most `13·10⁶·N¹²`), from von Känel's Lemma 4.1 by
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`; replaces `r18`. -/
  j1 : _root_.HDec.HSyn.G0Split.JavanpeykarJ1
  /-- R19-R21 over def-faltings' `stableFaltingsHeight`. Its value is `⊤` (no metrized model) or
  the stable Faltings height in Faltings' normalization, so R19-R21 are true for the definition;
  they say something only together with `h5` (`StableHeightFinite`), which is where a defect of
  the definition would surface, as a false leaf (rv-leaves48, `RvLeaves48D`). -/
  r19 : ZInQ.DefFaltings.R19_GaudronRemond
  r21 : ZInQ.DefFaltings.R21_Bost
  /-- R22, Pazuki's upper half, over all uniformizations and period matrices (leaf-push2). -/
  r22 : ZInQ.LeafPush2.R22_Pazuki
  /-- H5's finiteness half (rv-blueprints F2): the stable height is finite (g0-assemble2: the
  other half, `NeronModelMinimal`, is proved by h5-glue, `ZInQ.H5Glue.neronModelMinimal`). -/
  h5fin : ZInQ.DefFaltings.StableHeightFinite
end HDec.HSyn
end
end

-- copied from ZInQKernel/Contrib/OneProof/NOSNarrowChain.lean:88
--   (HDec.HSyn.ResearchLeaves3EBU_y3cNOS.h5)
section
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option autoImplicit false
noncomputable section
namespace HDec.HSyn
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
open scoped MatrixGroups ModularForm
/-- H5 from its finiteness half and h5-glue's `NeronModelMinimal`. -/
theorem _root_.HDec.HSyn.ResearchLeaves3EBU_y3cNOS_vk.h5 (r :
    _root_.HDec.HSyn.ResearchLeaves3EBU_y3cNOS_vk) : LeafAdopt.H5 :=
  ⟨r.h5fin, ZInQ.H5Glue.neronModelMinimal⟩
end HDec.HSyn
end
end

-- copied from ZInQKernel/Contrib/OneProof/NOSNarrowChain.lean:102
--   (HDec.HSyn.G0RevIsog.reverseIsogeny_of_leaves3_eb_u_y3c_nos)
section
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option autoImplicit false
noncomputable section
namespace HDec.HSyn.G0RevIsog
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
theorem _root_.HDec.HSyn.G0RevIsog.reverseIsogeny_of_leaves3_eb_u_y3c_nos_vk (r :
    _root_.HDec.HSyn.ResearchLeaves3EBU_y3cNOS_vk) (hDimF : G0Split.DimFinite) :
    G0Split.ReverseIsogeny :=
  reverseIsogeny_of_exists (isogenyReverseExists_of_r19 r.r19 r.h5.1 hDimF)
end HDec.HSyn.G0RevIsog
end
end

-- copied from ZInQKernel/Contrib/OneProof/NOSNarrowChain.lean:360
--   (HDec.HSyn.G0AssembleMod.newformLeaves_of3_hf_pz_eb_u_y3c_nos)
section
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option autoImplicit false
noncomputable section
namespace HDec.HSyn.G0AssembleMod
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry
open G0ModField
theorem _root_.HDec.HSyn.G0AssembleMod.newformLeaves_of3_hf_pz_eb_u_y3c_nos_vk (r :
    _root_.HDec.HSyn.ResearchLeaves3EBU_y3cNOS_vk) (t : TextbookLeavesHFPZ)
    (hCar : LadicCond.CarayolR17') : G0ModNewform.NewformLeaves :=
  ⟨C9Rhof.eigenformTwist_of_hsyn t.t24, t.t25, C9Rhof.eigenformRepExists_of_hsyn r.r14, r.r16,
    hCar, r.r9a, r.r9b, t.t26, C9Rhof.frobeniusDense_of_hsyn t.frobeniusDense,
    TSkolemKW.C10.brauerNesbittChar0'⟩
end HDec.HSyn.G0AssembleMod
end
end

-- copied from ZInQKernel/Contrib/OneProof/NOSNarrowChain.lean:384
--   (HDec.HSyn.G0Split.hom_of_common3_hf_pz_eb_u_y3c_nos)
section
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option autoImplicit false
noncomputable section
namespace HDec.HSyn.G0Split
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open _root_.ZInQ ZInQ ZInQ.JHeight LeafQM.AV ZInQ.DefFaltings
theorem _root_.HDec.HSyn.G0Split.hom_of_common3_hf_pz_eb_u_y3c_nos_vk (r :
    _root_.HDec.HSyn.ResearchLeaves3EBU_y3cNOS_vk) (t : TextbookLeavesHFPZ) {K : Type} [Field K]
    [NumberField K] (A J : PkgI3.AbVar K) (h : CommonConstituent A J) :
    ∃ f : PkgI3.AbVar.Hom A J, f ≠ 0 := by
  obtain ⟨ℓ, _, E, _, _, U, U', e, hU, he⟩ := h
  exact PkgI3.E1_exists_hom_ne_zero r.r9a r.r9b t.t26 semisimpleBaseChange A J ℓ E U U' hU e he
end HDec.HSyn.G0Split
end
end

-- copied from ZInQKernel/Contrib/OneProof/NOSNarrowChain.lean:3330
--   (HDec.CMBranch.nonCMBranch_of_u_y3c_nos)
section
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option autoImplicit false
noncomputable section
namespace HDec.CMBranch
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open _root_.ZInQ ZInQ ZInQ.JHeight HDec.LeafQM.AV HDec.ZInQ.DefFaltings
open HSyn HSyn.G0Split
open scoped Quaternion TensorProduct
/-- cm-branch's `_root_.HDec.CMBranch.nonCMBranch_of_y3c` on `_root_.HDec.HSyn.ResearchLeaves3EBU_y3cNOS` (`_root_.HDec.HSyn.G0Split.hom_of_common3_hf_pz_eb_y3c` -> d2a6b's
`_root_.HDec.HSyn.G0Split.hom_of_common3_hf_pz_eb_u_y3c_nos`; the other fields read are the same). -/
theorem _root_.HDec.CMBranch.nonCMBranch_of_u_y3c_nos_vk (r :
    _root_.HDec.HSyn.ResearchLeaves3EBU_y3cNOS_vk) (t : HSyn.TextbookLeavesHFPZ)
    (hDimF : DimFinite) (hDim : DimBaseChange) (hPMH : ZInQ.H5Neron.ProductModelHeight)
    (hBC : StableHeightBaseChange) (hProdE : ProductExists) (hRev : ReverseIsogeny)
    (hThetaPt : ThetaPointOfFibre) (hCopies : HSyn.HeightCopiesAgree)
    (hSimp : FibreSimpleNC) (hMod : ModularConstituentNC) (h20 : R20Lower) : NonCMBranch := by
  have hAdd : HeightAdditivity := heightAdditivity_of_h5neron t.t41 r.h5.2 hPMH
  have hR22 : R22_PazukiConcrete := r22Concrete_of r.r22 hCopies
  intro Y Φ π h1 h2 hfib u hu hNC
  obtain ⟨y, P, hP, hy⟩ := hfib (OnePoint.some (algebraMap ℚ LeafQM.AV.Qbar (ZInQ.JHeight.Jmap u)))
  obtain ⟨L, emb, A, N, J, hiso, hN0, hJ1, hNQ, hdQ, hCC⟩ := hMod Y Φ π h1 h2 u hu hNC y P hP hy
  have hFib : FibreOver Y Φ π u L A := ⟨emb, y, P, hP, hy, hiso⟩
  have hA2 : A.dim = 2 := model_dim hDim emb A P.A hiso P.surface
  have hfin := r.h5.1
  have hx : ZInQ.DefFaltings.stableFaltingsHeight A = ZInQ.DefFaltings.faltingsHeight A :=
    (ZInQ.DefFaltings.faltingsHeight_coe hfin A).symm
  obtain ⟨K', z, hF1, hPaz⟩ := thetaPazuki hR22 hThetaPt Y Φ π h1 h2 u hu L A hFib hA2 _ hx
  refine ⟨K', z, ZInQ.DefFaltings.faltingsHeight A, hF1, hPaz, ?_⟩
  obtain ⟨f, hf⟩ := _root_.HDec.HSyn.G0Split.hom_of_common3_hf_pz_eb_u_y3c_nos_vk r t _ _ hCC
  obtain ⟨Z, g, hisoZ⟩ := t.t8 L.K _ _ (hSimp Y Φ π h1 h2 u hu hNC L A hFib) f hf
  obtain ⟨Pr, φ, hφ, hPprod, hdims⟩ :=
    isogenousProduct hDimF hProdE hRev L.K _ _ _ f g hisoZ
  obtain ⟨gJ, hgJ, hgN⟩ := dim_J1_le_of5 t34Le N hN0 J hJ1
  have hJLd : (((LeafAdopt.abVarEquiv ℚ).symm J).baseChange L.K).dim = (gJ : WithBot ℕ∞) :=
    (hDim ℚ L.K ((LeafAdopt.abVarEquiv ℚ).symm J)).trans hgJ
  have hALd : A.dim = ((2 : ℕ) : WithBot ℕ∞) := by rw [hA2]; rfl
  obtain ⟨gZ, hZd, hsum⟩ := hdims 2 gJ hALd hJLd
  have hxJ : ZInQ.DefFaltings.stableFaltingsHeight
      (((LeafAdopt.abVarEquiv ℚ).symm J).baseChange L.K) =
      ZInQ.DefFaltings.faltingsHeight ((LeafAdopt.abVarEquiv ℚ).symm J) := by
    rw [hBC ℚ L.K ((LeafAdopt.abVarEquiv ℚ).symm J)]
    exact (ZInQ.DefFaltings.faltingsHeight_coe hfin _).symm
  have hyP := (ZInQ.DefFaltings.faltingsHeight_coe hfin Pr).symm
  have hzZ := (ZInQ.DefFaltings.faltingsHeight_coe hfin ((LeafAdopt.abVarEquiv L.K).symm Z)).symm
  have hadd := hAdd L.K Pr A ((LeafAdopt.abVarEquiv L.K).symm Z) hPprod _ _ _ hx hzZ hyP
  have hJb := r.j1 N hN0 J hJ1 gJ hgJ (by omega) _
    (ZInQ.DefFaltings.faltingsHeight_coe hfin _).symm
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hgN' : (gJ : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hgN
  exact transfer_core r.r19 h20 r.r21 (((LeafAdopt.abVarEquiv ℚ).symm J).baseChange L.K) Pr A
    ((LeafAdopt.abVarEquiv L.K).symm Z) gJ gZ hJLd hZd (by omega) (by omega) φ hφ _ _ _ _ hxJ hyP
    hzZ hadd hN1 hNQ hJb hgN' hdQ
end HDec.CMBranch
end
end
