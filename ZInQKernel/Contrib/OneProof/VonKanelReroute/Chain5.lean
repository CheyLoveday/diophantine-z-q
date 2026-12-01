import ZInQKernel.Contrib.OneProof.VonKanelReroute.Chain4
import ZInQKernel.Contrib.OneProof.CMjReroute.Chain1

/-! # The live chain with von Känel's Lemma 4.1 (part 5 of 9)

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

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:37
--   (HDec.HSyn.sixContactMin_of_open4_cm_u_c8_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn
open CategoryTheory AlgebraicGeometry G0Split
/-- cm-branch's `_root_.HDec.HSyn.sixContactMin_of_open4_cm_y3c` on the live chain's bundles at
  this generation (`_root_.HDec.HSyn.OpenResearchLeaves2EBU_y3cNOSDS`:
R6 = `D2A6.R6U`; `_root_.HDec.HSyn.OpenAddedLeaves4PZC8_y3c`: `c8` for the Weil-pairing fields):
the manuscript's CM branch (L581-631)
in place of FS5 (NoCM) in fold-c8's `sixContactMin_of_open4_hf_pz_eb_u_c8`. -/
theorem _root_.HDec.HSyn.sixContactMin_of_open4_cm_u_c8_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.OpenResearchLeaves2EBU_y3cNOSDS_vk) (t : OpenTextbookLeaves4HFPZ)
    (l : _root_.HDec.HSyn.OpenAddedLeaves4PZC8_y3c) (g : OpenGlue4) (h20 : G0Split.R20Lower) (hYu
        : QMLattice.YuB6Alg)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM)
    (hSplit : CMBranch.CMjReroute.CMFibreSplitBL) (hF : CMBranch.FowlerProp27)
    (hPG : CMBranch.CMPotentialGood) (h62 : CMBranch.CMHeight62) (hRP : CMBranch.ReducedCMPeriod)
    (hAddU : CMBranch.HeightAdditivityUpper) : ZInQ.SixContactMin :=
  let t2 := textbookLeaves2_of_open3_hf_pz (textbookLeaves3_of_open4_hf_pz t)
  let r3 := _root_.HDec.HSyn.researchLeaves3_of_open2_eb_u_y3c_nos_ds_vk r
  let t3 := textbookLeaves_of_open2_hf_pz t2
  have hMob : LeafQM.AV.Pin.MobiusGlue := mobiusGlue_of_t5' t.t5
  have hFSNC : CMBranch.FibreSimpleNC :=
    CMBranch.fibreSimpleNC_of_pieces_hf hYu
      (G0FibreSimple.endDivisionDescent_of G0FibreSimple.baseChangeFaithful_proof
        (G0FibreSimple.isogenyDescends_of G0FibreSimple.finiteDescends_proof))
      (G0FibreSimple.endDivisionOfSchemeIso_of_rigidity G0FibreSimple.rigidityHom)
      (G0FibreSimple.end0Division_of_homFree_hf t3.t6 mulIsogeny_proved)
      (G0FibreSimple.centralizerOfMatrixEnd0_of_homFree_hf t3.t6)
  have hModNC : CMBranch.ModularConstituentNC :=
    HSyn.modularConstituentNC_of_field_hf_pz t3
      (G0ModField.fibreCoverExists_of_propTSAll' t.t5
        (_root_.HDec.HSyn.propTSAll_of_pieces3_y3c r.r1r2 t.t5 l.y3Connected l.qmAutCard
            l.serreRigidity3 l.alFixedPoints
          chartProper_proved4 chartQuasiFinite_proved4 g.heckeVertWitness)
              unramifiedConjugates_proved)
      (G0ModField.KernelField.kernelFieldExistsNC_of_split_hf_u_nos t.t6
          _root_.NOSNarrow.nosForward_proof r.r6 t.t5 hYu
        G0ModField.KernelField.oMaximal endTransport_proved conjIsogMaps_proved3)
      UnramTate.unramifiedSup_mf
      (_root_.HDec.HSyn.G0AssembleMod.afterG7NC_of3_hf_pz_eb_u_c8_y3c_nos_ds_vk r3 t3
        ⟨burnsideAbsIrred_proved3,
          g9Glue_of_deRhamComparisonHT r.r10,
          G0Galois.g10Glue_of_conjTwist
            (G0Galois.conjTwistNontrivial_of_leaves t.t5 (tateModuleFree_of_t5' t.t5) t.t35
              (HomUnify.homLinearLift_of_corr t.homLatticeCorr)),
          G0Galois.g12Weight_of_senTwist l.senTwist l.finiteImageHT,
          l.c8,
          G0AssembleMod.resQFiniteIndex⟩
        (g9GlueNoT23_of_deRhamComparisonHT r.r10)
        (G0ModNewform.dirichletOfFinite_of_t17 t17_proved) r.r17
        Swan.swanIndependent_proved Swan.swanIntegral_proved
        Swan.adaptedExists_proved
        (HSyn.modelG3G6NC_of_leaves3U_nos hFSNC _root_.NOSNarrow.nosForward_proof r.r6 t.t5)
        (G0AssembleMod.linkedTateDataNC_of_local t.t7
          (HSyn.linkedTateLocalNC_of_leaves3_hf_u r.r6 t.t5 (tateModuleFree_of_t5' t.t5)
            (abVarSpreadsOut_of_ega4 l.egaIV_8_8_2_ii l.egaIV_8_10_5_xii l.egaIV_17_7_8_ii)
            (properSmoothGenConnected_of_zariski4 l.zariskiConnectedness)
            t.t4 t.t3 hFSNC t.t6 hYu)))
  have hDimF : DimFinite := G0Split.dimFinite
  have hDim : DimBaseChange := G0Split.dimBaseChange
  have hPMH : ZInQ.H5Neron.ProductModelHeight := ZInQ.ProductHeight.productModelHeight_of_splits
      productUnifSplits_proved
      (ZInQ.UnifDims.productMetrizationOfProductUnif_of_tangentDim t.t35 tangentDimAtOrigin_proved3)
  have hBC : StableHeightBaseChange := G0StableBC.stableHeightBaseChange_of_hodgeLine
      (ZInQ.HeightBC.g0_hodgeLine_iff.mpr (ZInQ.HeightBC.hodgeLineBaseChange_of_glue4
        hodgeBCInjective_proved3 cotangentSpanBC_proved omegaBaseChange_proved3
        uniformizationLiftAnalytic_proved))
  have hProdE : ProductExists := G0Product.productExists
  have hRev : ReverseIsogeny := _root_.HDec.HSyn.G0RevIsog.reverseIsogeny_of_leaves3_eb_u_y3c_nos_vk
      r3 G0Split.dimFinite
  have hThetaPt : ThetaPointOfFibre := G0Split.ThetaPt.ThetaSplit.thetaPointOfFibre_of_qm_atQM
      (_root_.HDec.HSyn.G0Split.FibreQM.fibreQMPeriod_main_rep_y3c r.r1r2 hMob l.qmHauptmodul
        t.t35 t2.t11a l.qmClassNumberOne (r.r1b r.r1r2)
            (_root_.HDec.HSyn.periodMapGlue_of_leaves4_y3c r.r1r2 t.t5 t.homLatticeCorr
            l.cmDescends)
        hauptmodulUnique_proved4
        (qmDenZeroCM3_of_leaves4 r.r4 l.gammaStarGen l.valenceBoundGammaStar) cPtsTransport_proved3)
      (hθ l.qmHauptmodul)
  have hCopies : HeightCopiesAgree := G0HeightCopies.heightCopiesAgree
  CMBranch.sixContactMin_of_branches (_root_.LeafQM.AV.exists_fibre_object_y3c
      (_root_.HDec.LeafAdopt.R1R2fp_of_rep_y3c r3.r1r2))
    (_root_.HDec.CMBranch.nonCMBranch_of_u_y3c_nos_vk r3 t3 hDimF hDim hPMH hBC hProdE hRev hThetaPt
        hCopies hFSNC hModNC h20)
    (CMBranch.CMjReroute.cmBranchOut_of_bl r3.h5.1 hDim (thetaPazuki (r22Concrete_of r3.r22
        hCopies) hThetaPt)
      hSplit hF hPG h62 hRP hAddU r3.r19 h20)
end HDec.HSyn
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:128
--   (HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn
/-- The base: CMBranchUC8's `_root_.HDec.HSyn.sixContactMin_of_open4_cm_u_c8_y3c_nos_ds_cmj` (the
  manuscript's CM branch, L581-631, on the live
bundles) with `ReducedCMPeriod` and `HeightAdditivityUpper` proved from the textbook fields `t35`,
`homLatticeCorr`,
`t11b` (cm-branch2) and `CoxProperLattice` proved (cox-lattice). -/
theorem _root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.OpenResearchLeaves2EBU_y3cNOSDS_vk) (t : OpenTextbookLeaves4HFPZ)
    (l : _root_.HDec.HSyn.OpenAddedLeaves4PZC8_y3c) (g : OpenGlue4) (h20 : G0Split.R20Lower) (hYu
        : QMLattice.YuB6Alg)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.sixContactMin_of_open4_cm_u_c8_y3c_nos_ds_cmj_vk r t l g h20 hYu hθ
      c.cmFibreSplit
      c.fowlerProp27
    c.cmPotentialGood c.cmHeight62
    (CMBranch.reducedCMPeriod_of_leaves t.t35 t.homLatticeCorr t.t11b
        CMBranch.coxProperLattice_proof)
    (CMBranch.heightAdditivityUpper_of_t35 t.t35)
end HDec.HSyn
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:163
--   (HDec.HSyn.sixContactMin_of_open6_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
/-- `sixContactMin_of_open6_hf_pz_eb_u_c8` with the base switched to the manuscript's CM branch
  (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.sixContactMin_of_open6_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.OpenResearchLeaves5EBU_y3cNOSDS_vk) (t : OpenTextbookLeaves6HF)
    (l : _root_.HDec.HSyn.OpenAddedLeaves6PZC8_y3c) (g : OpenGlue6) (h20 : G0Split.R20Lower) (hYu
        : QMLattice.YuB6Alg)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.researchLeaves2_of_open5_eb_u_y3c_nos_ds_vk r)
      (_root_.HDec.HSyn.textbookLeaves4_of_open6_hf_pz_c8_y3c t l)
      (_root_.HDec.HSyn.addedLeaves4_of_open6_hf_pz_eb_u_c8_y3c_nos_ds_vk r t l)
    (_root_.HDec.HSyn.glue4_of_open6_hf_pz_eb_u_c8_y3c_nos_ds_vk r t l g) h20 hYu hθ
end HDec.HSyn
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:194
--   (HDec.HSyn.sixContactMin_of_open7_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
/-- `sixContactMin_of_open7_hf_pz_eb_u_c8` with the base switched to the manuscript's CM branch
  (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.sixContactMin_of_open7_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.OpenResearchLeaves7EBU_y3cNOSDS_vk) (t : OpenTextbookLeaves7HF) (l :
    _root_.HDec.HSyn.OpenAddedLeaves7PZC8_y3c)
    (g : OpenGlue7) (h20 : G0Split.R20Lower) (hYu : QMLattice.YuB6Alg)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.sixContactMin_of_open6_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.researchLeaves5_of_open7_pz_eb_u_c8_y3c_nos_ds_vk r l)
      (_root_.HDec.HSyn.textbookLeaves6_of_open7_hf_pz_c8_y3c t l)
      (_root_.HDec.HSyn.addedLeaves6_of_open7_hf_pz_eb_u_c8_y3c_nos_ds_vk r t l)
    (glue6_of_open7 g) h20 hYu hθ
end HDec.HSyn
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:225
--   (HDec.HSyn.GR9.sixContactMin_of_open8_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
/-- `sixContactMin_of_open8_hf_pz_eb_sf_u_c8` with the base switched to the manuscript's CM branch
  (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open8_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves8EBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves8HF) (l :
    _root_.HDec.HSyn.OpenAddedLeaves8PZC8_y3c)
    (g : OpenGlue7) (hF5 : _root_.ZInQ.HeightSplit.FaltingsLemma5BCLower) (hYu : QMLattice.YuB6Alg)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.sixContactMin_of_open7_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.researchLeaves7_of_open8_hf_eb_sf_u_y3c_nos_ds_vk r t)
      (textbookLeaves7_of_open8_hf t)
      (_root_.HDec.HSyn.GR9.addedLeaves7_of_open8_pz_eb_sf_u_c8_y3c_nos_ds_vk r l) g
    (_root_.HDec.HSyn.GR9.r20Lower_of8_hf_eb_sf_u_y3c_nos_ds_vk r t hF5) hYu hθ
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:256
--   (HDec.HSyn.GR9.sixContactMin_of_open9_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits
/-- `sixContactMin_of_open9_hf_pz_eb_sf_u_c8` with the base switched to the manuscript's CM branch
  (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open9_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves9EBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves9HF) (l :
    _root_.HDec.HSyn.OpenAddedLeaves8PZC8_y3c)
    (g : OpenGlue7) (hF5 : _root_.ZInQ.HeightSplit.FaltingsLemma5BCLower) (hYu : QMLattice.YuB6Alg)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open8_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.researchLeaves8_of_open9_hf_eb_sf_u_y3c_nos_ds_vk r t)
      (textbookLeaves8_of_open9_hf t) l g hF5 hYu hθ
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:284
--   (HDec.HSyn.GR9.sixContactMin_of_open10_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open10_hf_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open10_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves9EBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    _root_.HDec.HSyn.OpenAddedLeaves8PZC8_y3c)
    (g : OpenGlue7) (hF5 : _root_.ZInQ.HeightSplit.FaltingsLemma5BCLower) (hYu : QMLattice.YuB6Alg)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open9_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r
      (textbookLeaves9_of_open10_hf t) l g hF5 hYu hθ
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:311
--   (HDec.HSyn.GR9.sixContactMin_of_open11_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open11_hf_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open11_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves9EBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    _root_.HDec.HSyn.OpenAddedLeaves9PZC8_y3c)
    (g : OpenGlue7) (hF5 : _root_.ZInQ.HeightSplit.FaltingsLemma5BCLower) (hYu : QMLattice.YuB6Alg)
    (hY3 : TSHecke.Y3Connected)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open10_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r t
      (_root_.HDec.HSyn.addedLeaves8_of_open9_pz_c8_y3c l hY3) g hF5 hYu hθ
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:339
--   (HDec.HSyn.GR9.sixContactMin_of_open17_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open17_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open17_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves14GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves12PZC8)
    (g : OpenGlue7) (hYu : QMLattice.YuB6Alg) (h6 : _root_.HDec.D2A6.R6U)
    (hSS : _root_.ZInQ.SSFaltings.SemistableReductionThmIF)
    (hY3 : TSHecke.Y3Connected)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open11_hf_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.researchLeaves9_of_open14_hf_gm_pz_eb_sf_u_c8_y3c_nos_ds_vk r t l h6
          hSS)
      t (_root_.HDec.HSyn.GR9.addedLeaves9_of_open14_hf_gm_pz_eb_sf_u_c8_y3c_nos_ds_vk r t l) g
    (_root_.ReductSplit.faltingsLemma5BCLower_final _root_.GapHeight.faltingsLemma5Lower) hYu hY3 hθ
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:372
--   (HDec.HSyn.GR9.sixContactMin_of_open18_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory Opposite
open scoped CategoryTheory.MonObj
/-- `sixContactMin_of_open18_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open18_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves14GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves13PZC8)
    (g : OpenGlue7) (hYu : QMLattice.YuB6Alg) (h6 : _root_.HDec.D2A6.R6U)
    (hSS : _root_.ZInQ.SSFaltings.SemistableReductionThmIF)
    (hY3 : TSHecke.Y3Connected)
    (hθ : PkgI1.QMHauptmodul → G0Split.ThetaPt.ThetaSplit.ThetaRatiosAtQM) (c :
        _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open17_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r t
      (addedLeaves12_of_open13_pz_c8 l) g hYu h6 hSS hY3 hθ
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:401
--   (HDec.HSyn.GR9.sixContactMin_of_open19_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open19_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open19_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves15GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves13PZC8) (g : OpenGlue7) (hYu : QMLattice.YuB6Alg)
    (h6 : _root_.HDec.D2A6.R6U)
    (hSS : _root_.ZInQ.SSFaltings.SemistableReductionThmIF)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open18_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves14_of_OpenResearchLeaves15_gm_eb_sf_u_y3c_nos_ds_vk r)
      t l g hYu h6 hSS hY3
    HDec.ThetaDirect.thetaRatiosAtQM_of_qmHauptmodul
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:431
--   (HDec.HSyn.GR9.sixContactMin_of_open20_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open20_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open20_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves16GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves14PZC8) (g : OpenGlue7) (hYu : QMLattice.YuB6Alg)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open19_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves15_of_OpenResearchLeaves16_gm_eb_sf_u_y3c_nos_ds_vk r)
      t (openAddedLeaves13_of_OpenAddedLeaves14_pz_c8 l) g hYu
    (_root_.HDec.HSyn.GR9.raynaudCriterionNF_of14_hf_gm_eb_sf_u_y3c_nos_ds_vk
      (_root_.HDec.HSyn.GR9.openResearchLeaves14_of_OpenResearchLeaves15_gm_eb_sf_u_y3c_nos_ds_vk
          (_root_.HDec.HSyn.GR9.openResearchLeaves15_of_OpenResearchLeaves16_gm_eb_sf_u_y3c_nos_ds_vk
          r)) t)
    (_root_.HDec.HSyn.GR9.ss1_ss3_of14NF_hf_gm_pz_eb_sf_u_c8_y3c_nos_ds_vk
        (_root_.HDec.HSyn.GR9.openResearchLeaves14_of_OpenResearchLeaves15_gm_eb_sf_u_y3c_nos_ds_vk
        (_root_.HDec.HSyn.GR9.openResearchLeaves15_of_OpenResearchLeaves16_gm_eb_sf_u_y3c_nos_ds_vk
        r)) t
      (addedLeaves12_of_open13_pz_c8 (openAddedLeaves13_of_OpenAddedLeaves14_pz_c8 l))) hY3
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:467
--   (HDec.HSyn.GR9.sixContactMin_of_open21_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open21_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open21_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves17GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves14PZC8) (g : OpenGlue7) (hYu : QMLattice.YuB6Alg)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open20_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves16_of_OpenResearchLeaves17_gm_eb_sf_u_y3c_nos_ds_vk r)
      t l g hYu hY3
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:494
--   (HDec.HSyn.GR9.sixContactMin_of_open22_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open22_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open22_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves18GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves14PZC8) (g : OpenGlue7) (hYu : QMLattice.YuB6Alg)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open21_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves17_of_OpenResearchLeaves18_gm_eb_sf_u_y3c_nos_ds_vk r)
      t l g hYu hY3
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:521
--   (HDec.HSyn.GR9.sixContactMin_of_open23_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open23_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open23_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves19GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves14PZC8) (g : OpenGlue7) (hYu : QMLattice.YuB6Alg)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open22_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves18_of_OpenResearchLeaves19_gm_eb_sf_u_y3c_nos_ds_vk r)
      t l g hYu hY3
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:548
--   (HDec.HSyn.GR9.sixContactMin_of_open24_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open24_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open24_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves19GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves15PZC8) (g : OpenGlue7)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open23_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r t
      (openAddedLeaves14_of_OpenAddedLeaves15_hf_pz_c8 l t) g
    (QMLattice.yuB6Alg_of' t.uniformizationLeafAll t.gagaMorphism t.mumfordTorsionAlgClosed) hY3
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:575
--   (HDec.HSyn.GR9.sixContactMin_of_open25_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open25_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open25_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves19GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves10HF) (l :
    OpenAddedLeaves16PZC8) (g : OpenGlue7)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open24_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r t
      (openAddedLeaves15_of_OpenAddedLeaves16_pz_c8 l) g hY3
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:601
--   (HDec.HSyn.GR9.sixContactMin_of_open26_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open26_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open26_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves19GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves16PZC8) (g : OpenGlue7)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open25_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r
      (openTextbookLeaves10_of_OpenTextbookLeaves11_hf t) l g hY3
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:627
--   (HDec.HSyn.GR9.sixContactMin_of_open27_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open27_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open27_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves20GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves16PZC8) (g : OpenGlue7)
    (hY3 : TSHecke.Y3Connected) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
        ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open26_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves19_of_OpenResearchLeaves20_hf_gm_eb_sf_u_y3c_nos_ds_vk
      r t) t l g hY3
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:654
--   (HDec.HSyn.GR9.sixContactMin_of_open28_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open28_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open28_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves21GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves17PZC8) (g : OpenGlue7) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open27_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves20_of_OpenResearchLeaves21_hf_gm_eb_sf_u_y3c_nos_ds_vk
      r t) t (openAddedLeaves16_of_OpenAddedLeaves17_pz_c8 l) g
    (_root_.DCY3Used.y3Connected_of_ab_gl (_root_.LeafQM.AV.R1UnivRigid.qmFamilyGroupLaw_of_dvr
        r.mumfordGroupLaw)
      (_root_.DCY3Used.y3ConnectedAb_of_U r.shimuraMainThmIDeligneY3AbU))
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:683
--   (HDec.HSyn.GR9.sixContactMin_of_open29_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open29_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open29_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves22GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves17PZC8) (g : OpenGlue7) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open28_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves21_of_OpenResearchLeaves22_hf_gm_eb_sf_u_y3c_nos_ds_vk
      r t) t l g
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:709
--   (HDec.HSyn.GR9.sixContactMin_of_open30_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open30_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open30_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves23GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves17PZC8) (g : OpenGlue7) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open29_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves22_of_OpenResearchLeaves23_gm_eb_sf_u_y3c_nos_ds_vk r)
      t l g
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:735
--   (HDec.HSyn.GR9.sixContactMin_of_open31_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open31_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open31_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves24GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves17PZC8) (g : OpenGlue7) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open30_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves23_of_OpenResearchLeaves24_hf_gm_eb_sf_u_y3c_nos_ds_vk
      r t) t l g
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:761
--   (HDec.HSyn.GR9.sixContactMin_of_open32_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open32_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open32_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves25GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves17PZC8) (g : OpenGlue7) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open31_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves24_of_OpenResearchLeaves25_gm_eb_sf_u_y3c_nos_ds_vk r)
      t l g
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:787
--   (HDec.HSyn.GR9.sixContactMin_of_open33_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open33_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open33_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves25GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves17PZC8)
    (g : OpenGlue8) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open32_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r
      t l
      (_root_.HDec.HSyn.GR9.openGlue7_of_OpenGlue8_hf_gm_pz_eb_sf_u_c8_y3c_nos_ds_vk r t l g)
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:812
--   (HDec.HSyn.GR9.sixContactMin_of_open34_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open34_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open34_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves26GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves11HF) (l :
    OpenAddedLeaves17PZC8) (g : OpenGlue8) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open33_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves25_of_OpenResearchLeaves26_hf_gm_eb_sf_u_y3c_nos_ds_vk
      r t) t l g
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:838
--   (HDec.HSyn.GR9.sixContactMin_of_open35_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open35_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open35_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves26GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves12HF) (l :
    OpenAddedLeaves17PZC8) (g : OpenGlue8) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open34_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r
      (openTextbookLeaves11_of_OpenTextbookLeaves12_hf t) l g
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:863
--   (HDec.HSyn.GR9.sixContactMin_of_open36_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open36_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open36_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves26GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves12HF) (l :
    OpenAddedLeaves17PZC8) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open35_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c) r
      t l
      openGlue8_proof
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:887
--   (HDec.HSyn.GR9.sixContactMin_of_open37_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
/-- `sixContactMin_of_open37_hf_gm_pz_eb_sf_u_c8` with the base switched to the manuscript's CM
  branch (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open37_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves27GMEBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves13HF) (l :
    OpenAddedLeaves18PZC8) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) : ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open36_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
      (_root_.HDec.HSyn.GR9.openResearchLeaves26_of_OpenResearchLeaves27_gm_eb_sf_u_y3c_nos_ds_vk r)
      (openTextbookLeaves12_of_OpenTextbookLeaves13_hf t)
      (openAddedLeaves17_of_OpenAddedLeaves18_pz_c8 l)
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:914
--   (HDec.HSyn.GR9.sixContactMin_of_open45_pz_eb_sf_u_hm_cm_y3c_nos_ds_cmj)
section
set_option linter.style.haveILetI false
noncomputable section
namespace HDec.HSyn.GR9
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option linter.all false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField
open PkgI2 (IsAbelianVariety IsInertia HasGoodReduction)
set_option linter.unusedVariables false
set_option linter.unusedVariables false
/-- `sixContactMin_of_open45_pz_eb_sf_u_hm` with the base switched to the manuscript's CM branch
  (`_root_.HDec.HSyn.sixContactMin_of_open4_hf_pz_eb_u_c8_cm_y3c_nos_ds_cmj`); generated by
  `scratch/fold-cm/gen/mk_top_live.py`. -/
theorem _root_.HDec.HSyn.GR9.sixContactMin_of_open45_pz_eb_sf_u_hm_cm_y3c_nos_ds_cmj_vk (r :
    _root_.HDec.HSyn.GR9.OpenResearchLeaves31EBSFU_y3cNOSDS_vk) (t : OpenTextbookLeaves16)
    (hP : _root_.ZInQ.Contrib.AVB1.PoincareComplement) (c8 :
        _root_.HDec.G0Galois.C8Conrad.C8Inputs) (c : _root_.HDec.CMBranch.CMjReroute.CMInputs3BL) :
    ZInQ.SixContactMin :=
  _root_.HDec.HSyn.GR9.sixContactMin_of_open37_hf_gm_pz_eb_sf_u_c8_cm_y3c_nos_ds_cmj_vk (c := c)
    (_root_.HDec.HSyn.GR9.openResearchLeaves27_of_OpenResearchLeaves28_gm_eb_sf_u_y3c_nos_ds_vk
      (_root_.HDec.HSyn.GR9.openResearchLeaves28_of_OpenResearchLeaves29_gm_eb_sf_u_y3c_nos_ds_vk
          (_root_.HDec.HSyn.GR9.openResearchLeaves29GM_of_OpenResearchLeaves31_eb_sf_u_y3c_nos_ds_vk
          r)))
    (openTextbookLeaves13HF_of_open16_P t r.neronSchemeExtensionDedekind hP)
    (openAddedLeaves18_hm c8)
end HDec.HSyn.GR9
end
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:938
--   (HDec.HSyn.OpenResearchLeaves63NOSDSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves62` without `x6CoarseModuliIdeal`, `elkiesX6StarEveryIdeal`
  and with
  `y3ToP1j`, `heckeSqrtBranchAny` (fold-cm, y3-x6b on the CM-branch route); `OpenResearchLeaves61`
  without `gonzalezRotgerThm512X6RCF` (read by no theorem of the CM-branch route) and with the
five CM-branch inputs (`CMBranch.CMjReroute.CMInputs3BL`; fold-cm, the CM-branch package: the
manuscript's CM
branch, L581-631). -/
structure OpenResearchLeaves63NOSDSCMJ_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), pp. 513-514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1
    that is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- R12 (pb-p1, fold-b105). Pan, J. Amer. Math. Soc. 35 (2022), Theorem 1.0.4 (=
    arXiv:1901.07166v2 Thm 1.0.4 p. 5 with Conj. 1.0.1 p. 2; the manuscript cites this arXiv
    version), p >= 5, printed form with 'potentially semi-stable in the sense of Fontaine' in
    Fontaine's dimension form (Brinon-Conrad §5.2 pp. 67-68, Thm 9.3.5 p. 148) over the image in
    B_dR of Brinon-Conrad's B_st (Def. 9.2.3 p. 138, abstract; embedded pp. 140-142 with log p =
    0; injective by Thm 9.2.10 p. 143, not proved in Lean), A_cris p. 128 with its image in B_dR^+
    p. 129, on a model V = E^n (model-independent: PstModel.localIsPstF_iff_forall); otherwise as
    pb-fix3's PanPrintedP. Replaces panPrintedP (with bergerSurveyF: r11r12 by
    HDec.PkgI4.PanDict.panBerger_of_F). -/
  panPrintedF : _root_.HDec.PkgI4.PanDict.PanPrintedF
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
    K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
    characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS),
    every prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic
    Frobenius sigma at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda},
    DS Exercise 9.5.2(a)) has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda.
    Statement = aftate-fix2's AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff,
    Iff.rfl); it implies r16-close's glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- Fontaine, as printed by Berger, An introduction to the theory of p-adic representations
    (Geometric aspects of Dwork theory, de Gruyter 2004; arXiv math/0210184v1) section II.5.1, p.
    19: the Tate modules of abelian varieties are de Rham, i.e. dim_K D_dR(V_p(A)) = dim_{Q_p}
    V_p(A) with D_dR(V) = (B_dR (x)_{Q_p} V)^{G_K} a K-space through K -> Kbar -> B_dR^+. Lean
    form: A over a finite F/Q_p, G_F acting through gfToGqp (image G_{F'}, F' the image of F in
    Qbar_p, so the print's K is F'), D_dR = DeRhamPrint.Direct.ddrF an F'-space through iotaF : F'
    -> Qbar_p -> B_dR^+ -> B_dR, the unique theta-compatible lift (iotaPlusF_unique),
    G_F-invariant (bdrAct_iotaF). Equivalent to the old field deRhamVpAbVarPrinted by the tower
    law (deRhamVpAbVarPrinted_of_direct and its converse, proved). Berger's B_dR = B_dR^+[1/t]
    matched by DeRhamPrint.TDict.bdREquivAwayT -/
  deRhamVpAbVarDirect : _root_.DeRhamPrint.Direct.DeRhamVpAbVarDirect
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
    embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level,
    l | N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda}
    / Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l,
    with either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight
    +1) or (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1),
    the multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product,
    the print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor
    C_l(w))^G = htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual
    and the coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- Faltings, Endlichkeitssaetze fuer abelsche Varietaeten ueber Zahlkoerpern, Invent. Math. 73
    (1983), 349-366 (bibliography faltings1983, diophantine_zq.tex L11084-11086), §3, p. 354 (page
    read 11-17): the height of a semiabelian scheme does not change under extension of the base
    field; read for Neron models, which needs N'^0 = (N^0)_{R'} under semistability (SGA 7 IX Cor.
    3.3 / BLR 7.4/3, cited neither there nor in the manuscript; that content is part of this
    leaf). Stated over the kernel's objects (ZInQ.SSFaltings.FaltingsSemistableHeightBC): if the
    Neron model N of A_L over O_L is semistable (height-split's IsSemistable), the Neron model N'
    of A_{L'} for L'/L finite has N'.height = N.height (metrized Hodge line, Faltings'
    normalization (i/2)^g, degree normalized). The manuscript uses it uncited at L596-598 ('This
    extension does not change its stable Faltings height') and throughout through the stable
    height (L598, L876). A consequence of SS2 (faltingsSemistableHeightBC_of_ss2). With Raynaud's
    criterion (SemistableReductionThmIF, proved) it gives the height rows R18, R19, R21, R22,
    StableHeightFinite and R20's lower half (Contrib/OneProof/SSFaltings.lean) in place of SGA 7
    IX Cor. 3.3 (ss-faltings). -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- ELLIOT (provenance (a): the uncited sentence of diophantine_zq.tex L817-818, 'Its wild
    inertia acts trivially on each V_l(A) with l != p'), stated at a finite place of a number
    field (SZRaynaud.ElliotWildInertiaTrivial): semistable reduction in Silverberg-Zarhin's sense
    implies every wild inertia element acts trivially on T_l(A), l invertible. True and standard
    (SGA 7 IX 3.5 with wild inertia pro-p; SZRaynaud.elliot_of_semistableUnipotent), but the
    manuscript cites nothing. With silverbergZarhinThm35 it gives D2 (d2a6-reroute:
    Contrib/OneProof/D2WildNF.lean) and replaces sga7_IX_3_5_ForwardGeom_Def34. -/
  elliotWildInertiaTrivial : _root_.SZRaynaud.ElliotWildInertiaTrivial
  /-- R11 (pb-p1, fold-b105). Berger's theorem (Invent. Math. 148 (2002), Theoreme 0.7 = Cor.
    5.22 in the author copy (Theoreme 0.8 there is Sen's theorem) = Theoreme 0.6 = Theoreme 5.19
    of arXiv:math/0102179v3; journal locator UNVERIFIED) in the printed form of
    Brinon-Conrad Thm 9.3.5 p. 148 ('only if' half): potentially semistable over the image in B_dR
    of Brinon-Conrad's B_st (as above), dimension form (Brinon-Conrad §5.2 pp. 67-68), for a de
    Rham p-adic representation V = E^n of G_Qp. Replaces bergerPrintedVT. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5; Milne,
    Introduction to Shimura varieties, sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B =
    (2,-3|Q), stated as the print states it, for every witness (Y, Phi) of the printed fine-moduli
    clause list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly
    the print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for
    every g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*,
    h_A) = (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab
    for the classical topology, O acting by functoriality, the complex structure of Lie A through
    a holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's
    reciprocity law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), printed form over the printed semistability: Gaudron-Remond,
    Polarisations et isogenies, Duke Math. J. 163 (2014), 2057-2108, section 9, proof of Lemme
    9.1, p. 2098 (read by the locator audit, locators R21; cited by the manuscript at
    diophantine_zq.tex L894-895, step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a
    number field, Faltings' original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS
    (semistable reduction as printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS
    (strictly stronger: -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
    BostGR9.gaudronRemondSec9LowerAnSS_of_bostLowerBoundAnSS); consumed through
    BostGR9.gaudronRemondSec9LowerAn_of_ss, BostGR9.sec9Printed_of_an,
    BostGR9.grBostBound_of_sec9Printed and BostGR9.r21_of_grBost' (R21). -/
  gaudronRemondSec9LowerAnSS : _root_.ZInQ.BostGR9.GaudronRemondSec9LowerAnSS
  /-- Gaudron-Remond, Duke Math. J. 163 (2014) Thm 1.4 (p. 2060; kappa p. 2058; read by the
    audit), over the stable height with the metric on A_tau(C)^an (r3-residual) and semistable
    reduction as printed (identity component of the special fibre semi-abelian over k(p) and over
    k(p)bar; semistab-assembly). GaudronRemondThm14An verbatim with IsSemistableRes replaced by
    IsSemistablePrinted; it implies GaudronRemondThm14An (gaudronRemondThm14An_of_ss). -/
  gaudronRemondThm14AnSS : _root_.ZInQ.SemistabAssembly.GaudronRemondThm14AnSS
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- Silverberg-Zarhin, Semistable reduction and torsion subgroups of abelian varieties, Ann.
    Inst. Fourier 45 (1995), 403-420, Theorem 3.5, p. 406 (Raynaud's criterion as
    diophantine_zq.tex L816 cites it; the manuscript's bibliography L11077): over any field with a
    discrete valuation, n >= 3 not divisible by the residue characteristic, the n-torsion defined
    over the field itself (the print allows an unramified extension), then semistable reduction in
    Silverberg-Zarhin's sense (section 3, p. 405): the identity component of the special fibre
    over the residue field of every Neron model is an extension of an abelian variety by a torus,
    not necessarily split (DictModels.RaynaudOr.IsSemistableResT). Replaces raynaudSemistableSHOr
    (SGA 7 IX 4.7, not in the manuscript's bibliography): its specialization to strictly henselian
    DVRs, left disjunct (SZRaynaud.raynaudSemistableSHOr_of_sz35). The step to the kernel's
    semistability (geometric fibre, split torus) is SZRaynaud.isSemistable_of_sz (Stacks 04KV,
    proved) -/
  silverbergZarhinThm35 : _root_.SZRaynaud.SilverbergZarhinThm35
  /-- y3-route-a, the manuscript's own conclusion (diophantine_zq.tex L473-477; one object: the
    integral model X35/G5 of Y3 with its universal family): the moduli problem of abelian surfaces
    with an action of the maximal order O of B = (2,-3|Q) and full O-linear level-3 structure
    (QMAbSchemeP: at every geometric point eta : O/3O = A_s[3], i.e. a section of Isom_O(O/3O,
    A[3])) is represented on locally noetherian Z[1/30]-schemes by a proper smooth curve over
    Z[1/30] with a universal QMAbSchemeP; its generic fibre is Y3 (proved:
    Y3RouteA.y3RepresentableQ_of_z30 gives Y3Audit.Y3RepresentableQ). Manuscript derivation:
    Buzzard, Duke Math. J. 87 (1997) Thm 2.1 and Cor. 2.3 at V1(5) over Z[1/30] (L443-446); full
    five-marking (L447-449); the finite etale sheaf Isom_O(O/3O, A[3]), nonempty on geometric
    fibres since the Tate lattice is free of rank one over O_3 (L449-462); free action of G5 =
    (O/5O)^x by torsion-freeness of 1 + 3M4(Z3) (L465-472); quotient X35/G5 and descent of the
    universal abelian scheme with polarization, O-action and three-marking (L472-477). Weaker than
    the manuscript: proper for projective, locally noetherian universe-0 bases, no polarization
    (equivalent through the canonical principal polarization, relative Lemma P: ON THE SPOT, not
    proved in the tree). Implies Y3Fix.Y3FineModuliAbP (Y3RouteA.y3FineModuliAbP_of_z30). -/
  y3FullThreeRepZ30 : _root_.Y3RouteA.Y3FullThreeRepZ30
  /-- carirr-refold, consequence of Darmon-Diamond-Taylor 1997 Thm 3.1 (proved:
    CarayolRefold.frob_of_DDT31 from carirr-odd's transcription CarayolDDT.CarayolDDT31), with the
    Frobenius clause in the normalization the manuscript reads off Carayol 1986 Theoreme (A)
    (diophantine_zq.tex L9784-9796): for a printed newform f (Tau Ceti Newform N 2, psi = f.chi)
    with number field K_f and a place lambda | l, a continuous rho : G_Q -> GL_2(K_{f,lambda})
    that is irreducible (Ribet 1977), unramified at p not dividing N l with arithmetic Frobenius
    of trace a_p and determinant p psi(p) (polynomial X^2 - a_p X + p psi(p)), and with codim
    V^{I_p} + integral_0^infty codim V^{G_p^u} du = v_p(N) at every p != l (Carayol Thm A +
    conductor of local Langlands + Casselman 1973 Thm 1; packaged in DDT 3.1). Oddness is proved
    from the Frobenius determinant (CarayolRefold.odd_of_frobDet, one Chebotarev element).
    Carayol's own form (sigma_lambda(pi)|G_{Q_p} <-> pi_p under local Langlands) has no Lean form
    (no pi_{f,p}, Weil-Deligne representations or local Langlands in Lean). Replaces
    carayolThmAIrr. -/
  carayolThmAFrob : _root_.CarayolRefold.CarayolThmAFrob
  /-- r16-thm1 (round 2), kept in r16-thm1b: the bridge B-Sh. Shimura's standard model of X_1(N)
    over Q with its Q-rational Hecke correspondences xi_p and diamond operators <d> is the
    kernel's model: for every X with IsX1Gen, a rational point and Jacobian J, there are
    endomorphisms T_p, <d> of J over Q acting on classes of the points x_tau by the double-coset
    formulas IsHeckeT, IsDiamond (pinned by AfTateLam.HeckePin). Same statement as
    AfTateLam.HeckeJ1DS (heckeJ1DS_of_bSh). Split (r16-thm1b section 3): (B2) rationality of the
    Hecke ring over Q on Shimura's model is printed in Shimura 1973 p. 526 (AI page read, no
    citation on the page); (B3) a Q-rational correspondence induces an endomorphism of J over Q
    (standard); left ON THE SPOT: (B1) the kernel's IsX1Gen model is Shimura's standard model
    (defined in Shimura 1971, which the 1973 print cites) and (B4) Shimura's xi_p, <d> act on the
    classes of the x_tau by DS's double-coset formulas (convention dictionary). -/
  bShStandardModel : _root_.R16Thm1.BShStandardModel
  /-- cm-branch (GLUE, open): A8 at a CM fibre and the matrix units (diophantine_zq.tex L520-562,
    L581-586). -/
  cmFibreSplit : _root_.HDec.CMBranch.CMjReroute.CMFibreSplitBL
  /-- cm-branch (leaf, printed form, pending review): Fowler, Math. Proc. Cambridge Philos. Soc.
    180 (2026), Prop. 2.7 (L588-590). -/
  fowlerProp27 : _root_.HDec.CMBranch.FowlerProp27
  /-- cm-branch (leaf, ELLIOT-literature, pending review): CM elliptic curves have potentially
    good reduction (L596-597). -/
  cmPotentialGood : _root_.HDec.CMBranch.CMPotentialGood
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
  /-- y3-x6 (glue, open): sgr-direct's `HeckeSqrtBranchAny` (for a triple with R1fp, R1hecke, R2fp
    and a Galois `E/ℚ(X)` with the normalization chart, `E ∋ √(c(27X + 16))`, `c ∈ ℚ^×`), formerly
    derived from Elkies' model of `X₆`; on the `Y₃` route it is the quadratic subcover of `Y₃ →
    P¹_j` ramified over `−16/27` and `∞` (the branch indices `4, 6, 2` at L421-422;
    docs/research/y3-x6.md §4). The step from the branch data to a global square root is the
    on-the-spot argument of y3-x6 §4 (not in the manuscript, which gives only the local equation
    at L521-526). -/
  heckeSqrtBranchAny : _root_.SGRDirect.HeckeSqrtBranchAny
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:1175
--   (HDec.HSyn.OpenResearchLeaves64NOSDSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves63NOSDSCMJ` without `heckeSqrtBranchAny` (hecke-sqrt). -/
structure OpenResearchLeaves64NOSDSCMJ_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), pp. 513-514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1
    that is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- R12 (pb-p1, fold-b105). Pan, J. Amer. Math. Soc. 35 (2022), Theorem 1.0.4 (=
    arXiv:1901.07166v2 Thm 1.0.4 p. 5 with Conj. 1.0.1 p. 2; the manuscript cites this arXiv
    version), p >= 5, printed form with 'potentially semi-stable in the sense of Fontaine' in
    Fontaine's dimension form (Brinon-Conrad §5.2 pp. 67-68, Thm 9.3.5 p. 148) over the image in
    B_dR of Brinon-Conrad's B_st (Def. 9.2.3 p. 138, abstract; embedded pp. 140-142 with log p =
    0; injective by Thm 9.2.10 p. 143, not proved in Lean), A_cris p. 128 with its image in B_dR^+
    p. 129, on a model V = E^n (model-independent: PstModel.localIsPstF_iff_forall); otherwise as
    pb-fix3's PanPrintedP. Replaces panPrintedP (with bergerSurveyF: r11r12 by
    HDec.PkgI4.PanDict.panBerger_of_F). -/
  panPrintedF : _root_.HDec.PkgI4.PanDict.PanPrintedF
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
    K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
    characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS),
    every prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic
    Frobenius sigma at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda},
    DS Exercise 9.5.2(a)) has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda.
    Statement = aftate-fix2's AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff,
    Iff.rfl); it implies r16-close's glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- Fontaine, as printed by Berger, An introduction to the theory of p-adic representations
    (Geometric aspects of Dwork theory, de Gruyter 2004; arXiv math/0210184v1) section II.5.1, p.
    19: the Tate modules of abelian varieties are de Rham, i.e. dim_K D_dR(V_p(A)) = dim_{Q_p}
    V_p(A) with D_dR(V) = (B_dR (x)_{Q_p} V)^{G_K} a K-space through K -> Kbar -> B_dR^+. Lean
    form: A over a finite F/Q_p, G_F acting through gfToGqp (image G_{F'}, F' the image of F in
    Qbar_p, so the print's K is F'), D_dR = DeRhamPrint.Direct.ddrF an F'-space through iotaF : F'
    -> Qbar_p -> B_dR^+ -> B_dR, the unique theta-compatible lift (iotaPlusF_unique),
    G_F-invariant (bdrAct_iotaF). Equivalent to the old field deRhamVpAbVarPrinted by the tower
    law (deRhamVpAbVarPrinted_of_direct and its converse, proved). Berger's B_dR = B_dR^+[1/t]
    matched by DeRhamPrint.TDict.bdREquivAwayT -/
  deRhamVpAbVarDirect : _root_.DeRhamPrint.Direct.DeRhamVpAbVarDirect
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
    embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level,
    l | N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda}
    / Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l,
    with either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight
    +1) or (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1),
    the multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product,
    the print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor
    C_l(w))^G = htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual
    and the coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- Faltings, Endlichkeitssaetze fuer abelsche Varietaeten ueber Zahlkoerpern, Invent. Math. 73
    (1983), 349-366 (bibliography faltings1983, diophantine_zq.tex L11084-11086), §3, p. 354 (page
    read 11-17): the height of a semiabelian scheme does not change under extension of the base
    field; read for Neron models, which needs N'^0 = (N^0)_{R'} under semistability (SGA 7 IX Cor.
    3.3 / BLR 7.4/3, cited neither there nor in the manuscript; that content is part of this
    leaf). Stated over the kernel's objects (ZInQ.SSFaltings.FaltingsSemistableHeightBC): if the
    Neron model N of A_L over O_L is semistable (height-split's IsSemistable), the Neron model N'
    of A_{L'} for L'/L finite has N'.height = N.height (metrized Hodge line, Faltings'
    normalization (i/2)^g, degree normalized). The manuscript uses it uncited at L596-598 ('This
    extension does not change its stable Faltings height') and throughout through the stable
    height (L598, L876). A consequence of SS2 (faltingsSemistableHeightBC_of_ss2). With Raynaud's
    criterion (SemistableReductionThmIF, proved) it gives the height rows R18, R19, R21, R22,
    StableHeightFinite and R20's lower half (Contrib/OneProof/SSFaltings.lean) in place of SGA 7
    IX Cor. 3.3 (ss-faltings). -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- ELLIOT (provenance (a): the uncited sentence of diophantine_zq.tex L817-818, 'Its wild
    inertia acts trivially on each V_l(A) with l != p'), stated at a finite place of a number
    field (SZRaynaud.ElliotWildInertiaTrivial): semistable reduction in Silverberg-Zarhin's sense
    implies every wild inertia element acts trivially on T_l(A), l invertible. True and standard
    (SGA 7 IX 3.5 with wild inertia pro-p; SZRaynaud.elliot_of_semistableUnipotent), but the
    manuscript cites nothing. With silverbergZarhinThm35 it gives D2 (d2a6-reroute:
    Contrib/OneProof/D2WildNF.lean) and replaces sga7_IX_3_5_ForwardGeom_Def34. -/
  elliotWildInertiaTrivial : _root_.SZRaynaud.ElliotWildInertiaTrivial
  /-- R11 (pb-p1, fold-b105). Berger's theorem (Invent. Math. 148 (2002), Theoreme 0.7 = Cor.
    5.22 in the author copy (Theoreme 0.8 there is Sen's theorem) = Theoreme 0.6 = Theoreme 5.19
    of arXiv:math/0102179v3; journal locator UNVERIFIED) in the printed form of
    Brinon-Conrad Thm 9.3.5 p. 148 ('only if' half): potentially semistable over the image in B_dR
    of Brinon-Conrad's B_st (as above), dimension form (Brinon-Conrad §5.2 pp. 67-68), for a de
    Rham p-adic representation V = E^n of G_Qp. Replaces bergerPrintedVT. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5; Milne,
    Introduction to Shimura varieties, sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B =
    (2,-3|Q), stated as the print states it, for every witness (Y, Phi) of the printed fine-moduli
    clause list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly
    the print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for
    every g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*,
    h_A) = (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab
    for the classical topology, O acting by functoriality, the complex structure of Lie A through
    a holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's
    reciprocity law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), printed form over the printed semistability: Gaudron-Remond,
    Polarisations et isogenies, Duke Math. J. 163 (2014), 2057-2108, section 9, proof of Lemme
    9.1, p. 2098 (read by the locator audit, locators R21; cited by the manuscript at
    diophantine_zq.tex L894-895, step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a
    number field, Faltings' original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS
    (semistable reduction as printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS
    (strictly stronger: -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
    BostGR9.gaudronRemondSec9LowerAnSS_of_bostLowerBoundAnSS); consumed through
    BostGR9.gaudronRemondSec9LowerAn_of_ss, BostGR9.sec9Printed_of_an,
    BostGR9.grBostBound_of_sec9Printed and BostGR9.r21_of_grBost' (R21). -/
  gaudronRemondSec9LowerAnSS : _root_.ZInQ.BostGR9.GaudronRemondSec9LowerAnSS
  /-- Gaudron-Remond, Duke Math. J. 163 (2014) Thm 1.4 (p. 2060; kappa p. 2058; read by the
    audit), over the stable height with the metric on A_tau(C)^an (r3-residual) and semistable
    reduction as printed (identity component of the special fibre semi-abelian over k(p) and over
    k(p)bar; semistab-assembly). GaudronRemondThm14An verbatim with IsSemistableRes replaced by
    IsSemistablePrinted; it implies GaudronRemondThm14An (gaudronRemondThm14An_of_ss). -/
  gaudronRemondThm14AnSS : _root_.ZInQ.SemistabAssembly.GaudronRemondThm14AnSS
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- Silverberg-Zarhin, Semistable reduction and torsion subgroups of abelian varieties, Ann.
    Inst. Fourier 45 (1995), 403-420, Theorem 3.5, p. 406 (Raynaud's criterion as
    diophantine_zq.tex L816 cites it; the manuscript's bibliography L11077): over any field with a
    discrete valuation, n >= 3 not divisible by the residue characteristic, the n-torsion defined
    over the field itself (the print allows an unramified extension), then semistable reduction in
    Silverberg-Zarhin's sense (section 3, p. 405): the identity component of the special fibre
    over the residue field of every Neron model is an extension of an abelian variety by a torus,
    not necessarily split (DictModels.RaynaudOr.IsSemistableResT). Replaces raynaudSemistableSHOr
    (SGA 7 IX 4.7, not in the manuscript's bibliography): its specialization to strictly henselian
    DVRs, left disjunct (SZRaynaud.raynaudSemistableSHOr_of_sz35). The step to the kernel's
    semistability (geometric fibre, split torus) is SZRaynaud.isSemistable_of_sz (Stacks 04KV,
    proved) -/
  silverbergZarhinThm35 : _root_.SZRaynaud.SilverbergZarhinThm35
  /-- y3-route-a, the manuscript's own conclusion (diophantine_zq.tex L473-477; one object: the
    integral model X35/G5 of Y3 with its universal family): the moduli problem of abelian surfaces
    with an action of the maximal order O of B = (2,-3|Q) and full O-linear level-3 structure
    (QMAbSchemeP: at every geometric point eta : O/3O = A_s[3], i.e. a section of Isom_O(O/3O,
    A[3])) is represented on locally noetherian Z[1/30]-schemes by a proper smooth curve over
    Z[1/30] with a universal QMAbSchemeP; its generic fibre is Y3 (proved:
    Y3RouteA.y3RepresentableQ_of_z30 gives Y3Audit.Y3RepresentableQ). Manuscript derivation:
    Buzzard, Duke Math. J. 87 (1997) Thm 2.1 and Cor. 2.3 at V1(5) over Z[1/30] (L443-446); full
    five-marking (L447-449); the finite etale sheaf Isom_O(O/3O, A[3]), nonempty on geometric
    fibres since the Tate lattice is free of rank one over O_3 (L449-462); free action of G5 =
    (O/5O)^x by torsion-freeness of 1 + 3M4(Z3) (L465-472); quotient X35/G5 and descent of the
    universal abelian scheme with polarization, O-action and three-marking (L472-477). Weaker than
    the manuscript: proper for projective, locally noetherian universe-0 bases, no polarization
    (equivalent through the canonical principal polarization, relative Lemma P: ON THE SPOT, not
    proved in the tree). Implies Y3Fix.Y3FineModuliAbP (Y3RouteA.y3FineModuliAbP_of_z30). -/
  y3FullThreeRepZ30 : _root_.Y3RouteA.Y3FullThreeRepZ30
  /-- carirr-refold, consequence of Darmon-Diamond-Taylor 1997 Thm 3.1 (proved:
    CarayolRefold.frob_of_DDT31 from carirr-odd's transcription CarayolDDT.CarayolDDT31), with the
    Frobenius clause in the normalization the manuscript reads off Carayol 1986 Theoreme (A)
    (diophantine_zq.tex L9784-9796): for a printed newform f (Tau Ceti Newform N 2, psi = f.chi)
    with number field K_f and a place lambda | l, a continuous rho : G_Q -> GL_2(K_{f,lambda})
    that is irreducible (Ribet 1977), unramified at p not dividing N l with arithmetic Frobenius
    of trace a_p and determinant p psi(p) (polynomial X^2 - a_p X + p psi(p)), and with codim
    V^{I_p} + integral_0^infty codim V^{G_p^u} du = v_p(N) at every p != l (Carayol Thm A +
    conductor of local Langlands + Casselman 1973 Thm 1; packaged in DDT 3.1). Oddness is proved
    from the Frobenius determinant (CarayolRefold.odd_of_frobDet, one Chebotarev element).
    Carayol's own form (sigma_lambda(pi)|G_{Q_p} <-> pi_p under local Langlands) has no Lean form
    (no pi_{f,p}, Weil-Deligne representations or local Langlands in Lean). Replaces
    carayolThmAIrr. -/
  carayolThmAFrob : _root_.CarayolRefold.CarayolThmAFrob
  /-- r16-thm1 (round 2), kept in r16-thm1b: the bridge B-Sh. Shimura's standard model of X_1(N)
    over Q with its Q-rational Hecke correspondences xi_p and diamond operators <d> is the
    kernel's model: for every X with IsX1Gen, a rational point and Jacobian J, there are
    endomorphisms T_p, <d> of J over Q acting on classes of the points x_tau by the double-coset
    formulas IsHeckeT, IsDiamond (pinned by AfTateLam.HeckePin). Same statement as
    AfTateLam.HeckeJ1DS (heckeJ1DS_of_bSh). Split (r16-thm1b section 3): (B2) rationality of the
    Hecke ring over Q on Shimura's model is printed in Shimura 1973 p. 526 (AI page read, no
    citation on the page); (B3) a Q-rational correspondence induces an endomorphism of J over Q
    (standard); left ON THE SPOT: (B1) the kernel's IsX1Gen model is Shimura's standard model
    (defined in Shimura 1971, which the 1973 print cites) and (B4) Shimura's xi_p, <d> act on the
    classes of the x_tau by DS's double-coset formulas (convention dictionary). -/
  bShStandardModel : _root_.R16Thm1.BShStandardModel
  /-- cm-branch (GLUE, open): A8 at a CM fibre and the matrix units (diophantine_zq.tex L520-562,
    L581-586). -/
  cmFibreSplit : _root_.HDec.CMBranch.CMjReroute.CMFibreSplitBL
  /-- cm-branch (leaf, printed form, pending review): Fowler, Math. Proc. Cambridge Philos. Soc.
    180 (2026), Prop. 2.7 (L588-590). -/
  fowlerProp27 : _root_.HDec.CMBranch.FowlerProp27
  /-- cm-branch (leaf, ELLIOT-literature, pending review): CM elliptic curves have potentially
    good reduction (L596-597). -/
  cmPotentialGood : _root_.HDec.CMBranch.CMPotentialGood
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:1398
--   (HDec.HSyn.openResearchLeaves63_of_OpenResearchLeaves64_nos_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- `OpenResearchLeaves63NOSDSCMJ` from `OpenResearchLeaves64NOSDSCMJ`: `heckeSqrtBranchAny` by the
  contributions. -/
theorem openResearchLeaves63_of_OpenResearchLeaves64_nos_ds_cmj_vk (n :
    OpenResearchLeaves64NOSDSCMJ_vk) :
    OpenResearchLeaves63NOSDSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  deRhamVpAbVarDirect := n.deRhamVpAbVarDirect
  modularHTCoeff := n.modularHTCoeff
  faltingsSemistableHeightBC := n.faltingsSemistableHeightBC
  elliotWildInertiaTrivial := n.elliotWildInertiaTrivial
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  bShStandardModel := n.bShStandardModel
  cmFibreSplit := n.cmFibreSplit
  fowlerProp27 := n.fowlerProp27
  cmPotentialGood := n.cmPotentialGood
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
  heckeSqrtBranchAny := _root_.SGRDirect.heckeSqrtBranchAny_proof n.y3ToP1j
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:1438
--   (HDec.HSyn.OpenResearchLeaves65DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves64` without `neronOggShafarevichSep` (nos-narrow). -/
structure OpenResearchLeaves65DSCMJ_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), pp. 513-514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1
    that is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- R12 (pb-p1, fold-b105). Pan, J. Amer. Math. Soc. 35 (2022), Theorem 1.0.4 (=
    arXiv:1901.07166v2 Thm 1.0.4 p. 5 with Conj. 1.0.1 p. 2; the manuscript cites this arXiv
    version), p >= 5, printed form with 'potentially semi-stable in the sense of Fontaine' in
    Fontaine's dimension form (Brinon-Conrad §5.2 pp. 67-68, Thm 9.3.5 p. 148) over the image in
    B_dR of Brinon-Conrad's B_st (Def. 9.2.3 p. 138, abstract; embedded pp. 140-142 with log p =
    0; injective by Thm 9.2.10 p. 143, not proved in Lean), A_cris p. 128 with its image in B_dR^+
    p. 129, on a model V = E^n (model-independent: PstModel.localIsPstF_iff_forall); otherwise as
    pb-fix3's PanPrintedP. Replaces panPrintedP (with bergerSurveyF: r11r12 by
    HDec.PkgI4.PanDict.panBerger_of_F). -/
  panPrintedF : _root_.HDec.PkgI4.PanDict.PanPrintedF
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
    K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
    characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS),
    every prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic
    Frobenius sigma at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda},
    DS Exercise 9.5.2(a)) has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda.
    Statement = aftate-fix2's AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff,
    Iff.rfl); it implies r16-close's glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- Fontaine, as printed by Berger, An introduction to the theory of p-adic representations
    (Geometric aspects of Dwork theory, de Gruyter 2004; arXiv math/0210184v1) section II.5.1, p.
    19: the Tate modules of abelian varieties are de Rham, i.e. dim_K D_dR(V_p(A)) = dim_{Q_p}
    V_p(A) with D_dR(V) = (B_dR (x)_{Q_p} V)^{G_K} a K-space through K -> Kbar -> B_dR^+. Lean
    form: A over a finite F/Q_p, G_F acting through gfToGqp (image G_{F'}, F' the image of F in
    Qbar_p, so the print's K is F'), D_dR = DeRhamPrint.Direct.ddrF an F'-space through iotaF : F'
    -> Qbar_p -> B_dR^+ -> B_dR, the unique theta-compatible lift (iotaPlusF_unique),
    G_F-invariant (bdrAct_iotaF). Equivalent to the old field deRhamVpAbVarPrinted by the tower
    law (deRhamVpAbVarPrinted_of_direct and its converse, proved). Berger's B_dR = B_dR^+[1/t]
    matched by DeRhamPrint.TDict.bdREquivAwayT -/
  deRhamVpAbVarDirect : _root_.DeRhamPrint.Direct.DeRhamVpAbVarDirect
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
    embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level,
    l | N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda}
    / Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l,
    with either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight
    +1) or (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1),
    the multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product,
    the print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor
    C_l(w))^G = htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual
    and the coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- Faltings, Endlichkeitssaetze fuer abelsche Varietaeten ueber Zahlkoerpern, Invent. Math. 73
    (1983), 349-366 (bibliography faltings1983, diophantine_zq.tex L11084-11086), §3, p. 354 (page
    read 11-17): the height of a semiabelian scheme does not change under extension of the base
    field; read for Neron models, which needs N'^0 = (N^0)_{R'} under semistability (SGA 7 IX Cor.
    3.3 / BLR 7.4/3, cited neither there nor in the manuscript; that content is part of this
    leaf). Stated over the kernel's objects (ZInQ.SSFaltings.FaltingsSemistableHeightBC): if the
    Neron model N of A_L over O_L is semistable (height-split's IsSemistable), the Neron model N'
    of A_{L'} for L'/L finite has N'.height = N.height (metrized Hodge line, Faltings'
    normalization (i/2)^g, degree normalized). The manuscript uses it uncited at L596-598 ('This
    extension does not change its stable Faltings height') and throughout through the stable
    height (L598, L876). A consequence of SS2 (faltingsSemistableHeightBC_of_ss2). With Raynaud's
    criterion (SemistableReductionThmIF, proved) it gives the height rows R18, R19, R21, R22,
    StableHeightFinite and R20's lower half (Contrib/OneProof/SSFaltings.lean) in place of SGA 7
    IX Cor. 3.3 (ss-faltings). -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- ELLIOT (provenance (a): the uncited sentence of diophantine_zq.tex L817-818, 'Its wild
    inertia acts trivially on each V_l(A) with l != p'), stated at a finite place of a number
    field (SZRaynaud.ElliotWildInertiaTrivial): semistable reduction in Silverberg-Zarhin's sense
    implies every wild inertia element acts trivially on T_l(A), l invertible. True and standard
    (SGA 7 IX 3.5 with wild inertia pro-p; SZRaynaud.elliot_of_semistableUnipotent), but the
    manuscript cites nothing. With silverbergZarhinThm35 it gives D2 (d2a6-reroute:
    Contrib/OneProof/D2WildNF.lean) and replaces sga7_IX_3_5_ForwardGeom_Def34. -/
  elliotWildInertiaTrivial : _root_.SZRaynaud.ElliotWildInertiaTrivial
  /-- R11 (pb-p1, fold-b105). Berger's theorem (Invent. Math. 148 (2002), Theoreme 0.7 = Cor.
    5.22 in the author copy (Theoreme 0.8 there is Sen's theorem) = Theoreme 0.6 = Theoreme 5.19
    of arXiv:math/0102179v3; journal locator UNVERIFIED) in the printed form of
    Brinon-Conrad Thm 9.3.5 p. 148 ('only if' half): potentially semistable over the image in B_dR
    of Brinon-Conrad's B_st (as above), dimension form (Brinon-Conrad §5.2 pp. 67-68), for a de
    Rham p-adic representation V = E^n of G_Qp. Replaces bergerPrintedVT. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5; Milne,
    Introduction to Shimura varieties, sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B =
    (2,-3|Q), stated as the print states it, for every witness (Y, Phi) of the printed fine-moduli
    clause list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly
    the print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for
    every g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*,
    h_A) = (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab
    for the classical topology, O acting by functoriality, the complex structure of Lie A through
    a holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's
    reciprocity law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), printed form over the printed semistability: Gaudron-Remond,
    Polarisations et isogenies, Duke Math. J. 163 (2014), 2057-2108, section 9, proof of Lemme
    9.1, p. 2098 (read by the locator audit, locators R21; cited by the manuscript at
    diophantine_zq.tex L894-895, step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a
    number field, Faltings' original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS
    (semistable reduction as printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS
    (strictly stronger: -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
    BostGR9.gaudronRemondSec9LowerAnSS_of_bostLowerBoundAnSS); consumed through
    BostGR9.gaudronRemondSec9LowerAn_of_ss, BostGR9.sec9Printed_of_an,
    BostGR9.grBostBound_of_sec9Printed and BostGR9.r21_of_grBost' (R21). -/
  gaudronRemondSec9LowerAnSS : _root_.ZInQ.BostGR9.GaudronRemondSec9LowerAnSS
  /-- Gaudron-Remond, Duke Math. J. 163 (2014) Thm 1.4 (p. 2060; kappa p. 2058; read by the
    audit), over the stable height with the metric on A_tau(C)^an (r3-residual) and semistable
    reduction as printed (identity component of the special fibre semi-abelian over k(p) and over
    k(p)bar; semistab-assembly). GaudronRemondThm14An verbatim with IsSemistableRes replaced by
    IsSemistablePrinted; it implies GaudronRemondThm14An (gaudronRemondThm14An_of_ss). -/
  gaudronRemondThm14AnSS : _root_.ZInQ.SemistabAssembly.GaudronRemondThm14AnSS
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- Silverberg-Zarhin, Semistable reduction and torsion subgroups of abelian varieties, Ann.
    Inst. Fourier 45 (1995), 403-420, Theorem 3.5, p. 406 (Raynaud's criterion as
    diophantine_zq.tex L816 cites it; the manuscript's bibliography L11077): over any field with a
    discrete valuation, n >= 3 not divisible by the residue characteristic, the n-torsion defined
    over the field itself (the print allows an unramified extension), then semistable reduction in
    Silverberg-Zarhin's sense (section 3, p. 405): the identity component of the special fibre
    over the residue field of every Neron model is an extension of an abelian variety by a torus,
    not necessarily split (DictModels.RaynaudOr.IsSemistableResT). Replaces raynaudSemistableSHOr
    (SGA 7 IX 4.7, not in the manuscript's bibliography): its specialization to strictly henselian
    DVRs, left disjunct (SZRaynaud.raynaudSemistableSHOr_of_sz35). The step to the kernel's
    semistability (geometric fibre, split torus) is SZRaynaud.isSemistable_of_sz (Stacks 04KV,
    proved) -/
  silverbergZarhinThm35 : _root_.SZRaynaud.SilverbergZarhinThm35
  /-- y3-route-a, the manuscript's own conclusion (diophantine_zq.tex L473-477; one object: the
    integral model X35/G5 of Y3 with its universal family): the moduli problem of abelian surfaces
    with an action of the maximal order O of B = (2,-3|Q) and full O-linear level-3 structure
    (QMAbSchemeP: at every geometric point eta : O/3O = A_s[3], i.e. a section of Isom_O(O/3O,
    A[3])) is represented on locally noetherian Z[1/30]-schemes by a proper smooth curve over
    Z[1/30] with a universal QMAbSchemeP; its generic fibre is Y3 (proved:
    Y3RouteA.y3RepresentableQ_of_z30 gives Y3Audit.Y3RepresentableQ). Manuscript derivation:
    Buzzard, Duke Math. J. 87 (1997) Thm 2.1 and Cor. 2.3 at V1(5) over Z[1/30] (L443-446); full
    five-marking (L447-449); the finite etale sheaf Isom_O(O/3O, A[3]), nonempty on geometric
    fibres since the Tate lattice is free of rank one over O_3 (L449-462); free action of G5 =
    (O/5O)^x by torsion-freeness of 1 + 3M4(Z3) (L465-472); quotient X35/G5 and descent of the
    universal abelian scheme with polarization, O-action and three-marking (L472-477). Weaker than
    the manuscript: proper for projective, locally noetherian universe-0 bases, no polarization
    (equivalent through the canonical principal polarization, relative Lemma P: ON THE SPOT, not
    proved in the tree). Implies Y3Fix.Y3FineModuliAbP (Y3RouteA.y3FineModuliAbP_of_z30). -/
  y3FullThreeRepZ30 : _root_.Y3RouteA.Y3FullThreeRepZ30
  /-- carirr-refold, consequence of Darmon-Diamond-Taylor 1997 Thm 3.1 (proved:
    CarayolRefold.frob_of_DDT31 from carirr-odd's transcription CarayolDDT.CarayolDDT31), with the
    Frobenius clause in the normalization the manuscript reads off Carayol 1986 Theoreme (A)
    (diophantine_zq.tex L9784-9796): for a printed newform f (Tau Ceti Newform N 2, psi = f.chi)
    with number field K_f and a place lambda | l, a continuous rho : G_Q -> GL_2(K_{f,lambda})
    that is irreducible (Ribet 1977), unramified at p not dividing N l with arithmetic Frobenius
    of trace a_p and determinant p psi(p) (polynomial X^2 - a_p X + p psi(p)), and with codim
    V^{I_p} + integral_0^infty codim V^{G_p^u} du = v_p(N) at every p != l (Carayol Thm A +
    conductor of local Langlands + Casselman 1973 Thm 1; packaged in DDT 3.1). Oddness is proved
    from the Frobenius determinant (CarayolRefold.odd_of_frobDet, one Chebotarev element).
    Carayol's own form (sigma_lambda(pi)|G_{Q_p} <-> pi_p under local Langlands) has no Lean form
    (no pi_{f,p}, Weil-Deligne representations or local Langlands in Lean). Replaces
    carayolThmAIrr. -/
  carayolThmAFrob : _root_.CarayolRefold.CarayolThmAFrob
  /-- r16-thm1 (round 2), kept in r16-thm1b: the bridge B-Sh. Shimura's standard model of X_1(N)
    over Q with its Q-rational Hecke correspondences xi_p and diamond operators <d> is the
    kernel's model: for every X with IsX1Gen, a rational point and Jacobian J, there are
    endomorphisms T_p, <d> of J over Q acting on classes of the points x_tau by the double-coset
    formulas IsHeckeT, IsDiamond (pinned by AfTateLam.HeckePin). Same statement as
    AfTateLam.HeckeJ1DS (heckeJ1DS_of_bSh). Split (r16-thm1b section 3): (B2) rationality of the
    Hecke ring over Q on Shimura's model is printed in Shimura 1973 p. 526 (AI page read, no
    citation on the page); (B3) a Q-rational correspondence induces an endomorphism of J over Q
    (standard); left ON THE SPOT: (B1) the kernel's IsX1Gen model is Shimura's standard model
    (defined in Shimura 1971, which the 1973 print cites) and (B4) Shimura's xi_p, <d> act on the
    classes of the x_tau by DS's double-coset formulas (convention dictionary). -/
  bShStandardModel : _root_.R16Thm1.BShStandardModel
  /-- cm-branch (GLUE, open): A8 at a CM fibre and the matrix units (diophantine_zq.tex L520-562,
    L581-586). -/
  cmFibreSplit : _root_.HDec.CMBranch.CMjReroute.CMFibreSplitBL
  /-- cm-branch (leaf, printed form, pending review): Fowler, Math. Proc. Cambridge Philos. Soc.
    180 (2026), Prop. 2.7 (L588-590). -/
  fowlerProp27 : _root_.HDec.CMBranch.FowlerProp27
  /-- cm-branch (leaf, ELLIOT-literature, pending review): CM elliptic curves have potentially
    good reduction (L596-597). -/
  cmPotentialGood : _root_.HDec.CMBranch.CMPotentialGood
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:1664
--   (HDec.HSyn.openResearchLeaves64NOS_of_OpenResearchLeaves65_ds_cmj)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- Pass the retained fields into the copied chain. -/
theorem openResearchLeaves64NOS_of_OpenResearchLeaves65_ds_cmj_vk (n :
    OpenResearchLeaves65DSCMJ_vk) :
    OpenResearchLeaves64NOSDSCMJ_vk where
  r9a := n.r9a
  r9b := n.r9b
  pazukiCor13Upper := n.pazukiCor13Upper
  neronSchemeExtensionDedekind := n.neronSchemeExtensionDedekind
  dsThm966Printed := n.dsThm966Printed
  panPrintedF := n.panPrintedF
  afCharpolyDS965 := n.afCharpolyDS965
  deRhamVpAbVarDirect := n.deRhamVpAbVarDirect
  modularHTCoeff := n.modularHTCoeff
  faltingsSemistableHeightBC := n.faltingsSemistableHeightBC
  elliotWildInertiaTrivial := n.elliotWildInertiaTrivial
  bergerSurveyF := n.bergerSurveyF
  deligneCanonicalModelY3EveryPrint := n.deligneCanonicalModelY3EveryPrint
  gaudronRemondSec9LowerAnSS := n.gaudronRemondSec9LowerAnSS
  gaudronRemondThm14AnSS := n.gaudronRemondThm14AnSS
  vonKanelLemma41Print := n.vonKanelLemma41Print
  silverbergZarhinThm35 := n.silverbergZarhinThm35
  y3FullThreeRepZ30 := n.y3FullThreeRepZ30
  carayolThmAFrob := n.carayolThmAFrob
  bShStandardModel := n.bShStandardModel
  cmFibreSplit := n.cmFibreSplit
  fowlerProp27 := n.fowlerProp27
  cmPotentialGood := n.cmPotentialGood
  cmHeight62 := n.cmHeight62
  y3ToP1j := n.y3ToP1j
end HSyn
end HDec
end

-- copied from ZInQKernel/Contrib/OneProof/CMjReroute/Chain1.lean:1704
--   (HDec.HSyn.OpenResearchLeaves66DSCMJ)
section
set_option linter.style.haveILetI false
namespace HDec
namespace HSyn
/-- cmj-reroute copy without the fields `cmjDegreePrint` and `cmjDegree` (the degree of a singular
  modulus is not read on this route), with `cmFibreSplit` carrying the bound `card Pic(R0) <= 324`
  of a sub-order. `OpenResearchLeaves65DSCMJ` without `deRhamVpAbVarDirect`, `cmFibreSplit` (pr106
  + cm-port2). -/
structure OpenResearchLeaves66DSCMJ_vk : Prop where
  r9a : _root_.PkgI3.FaltingsSemisimple
  r9b : _root_.PkgI3.FaltingsTate
  /-- height-split, H-18: the upper half of Pazuki 2012 Cor. 1.3(2), replaces `r22`. -/
  pazukiCor13Upper : _root_.ZInQ.HeightSplit.PazukiCor13Upper
  /-- group-law-dvr + goodmodel-iso, printed form: Bosch-Lutkebohmert-Raynaud, Neron models, 1.4
    Thm 3 over an affine Dedekind scheme (existence half; numbers UNVERIFIED). Gives GIT 6.14 over
    a DVR (GoodModelIso.mumfordGroupLawDVR_of_dedekind, with the comparison glue NeronGoodModelIso
    proved) and the textbook field neronSchemeExtensionExists (its case D = O_L,
    neronSchemeExtensionExists_of_dedekind). Replaces mumfordGroupLawConn. -/
  neronSchemeExtensionDedekind : _root_.ZInQ.Contrib.GroupLawNeron.NeronSchemeExtensionDedekind
  /-- Deligne-Serre, Formes modulaires de poids 1, Ann. Sci. ENS (4) 7 (1974), Thm 4.1 with
    (4.1.1), pp. 513-514, as printed: for f != 0 a (cusp) form of type (1, eps) with eps(-1) = -1
    that is an eigenvector of the T_p, p not dividing N, with eigenvalues a_p (Tau Ceti
    EigenformAwayFromLevel N 1, no normalization a_1 = 1), a continuous rho : G_Q -> GL_2(C) with
    finite image, unramified outside N, with tr rho(Frob_p) = a_p (the T_p-eigenvalue F.eigenvalue
    p) and det rho(Frob_p) = eps(p). The coefficient form a_p = coeff g p (from a_1 = 1) and
    eps(-1) = -1 (parity lemma, TauCeti Parity.lean:113) are glue in
    DSThm966EV.dsThm966_of_printed (coeff-fix). -/
  dsThm966Printed : _root_.DSThm966EV.DSThm966Printed
  /-- R12 (pb-p1, fold-b105). Pan, J. Amer. Math. Soc. 35 (2022), Theorem 1.0.4 (=
    arXiv:1901.07166v2 Thm 1.0.4 p. 5 with Conj. 1.0.1 p. 2; the manuscript cites this arXiv
    version), p >= 5, printed form with 'potentially semi-stable in the sense of Fontaine' in
    Fontaine's dimension form (Brinon-Conrad §5.2 pp. 67-68, Thm 9.3.5 p. 148) over the image in
    B_dR of Brinon-Conrad's B_st (Def. 9.2.3 p. 138, abstract; embedded pp. 140-142 with log p =
    0; injective by Thm 9.2.10 p. 143, not proved in Lean), A_cris p. 128 with its image in B_dR^+
    p. 129, on a model V = E^n (model-independent: PstModel.localIsPstF_iff_forall); otherwise as
    pb-fix3's PanPrintedP. Replaces panPrintedP (with bergerSurveyF: r11r12 by
    HDec.PkgI4.PanDict.panBerger_of_F). -/
  panPrintedF : _root_.HDec.PkgI4.PanDict.PanPrintedF
  /-- r16-det: Diamond-Shurman Thm 9.6.5 at k = 2 for the Section 9.5 realization on A_f, over
    K_{f,lambda}, universal over A_f. For every (A, pi, theta) that is DS's A_f (afShimura's
    characterization, for any X, generators, P0, Jacobian and Hecke operators as in heckeJ1DS),
    every prime l and every place lambda | l of K_f: for p not dividing N l every arithmetic
    Frobenius sigma at p acting on V_lambda = K_lambda (x)_{Q_l (x) K_f} V_l(A) (rho_{f,lambda},
    DS Exercise 9.5.2(a)) has characteristic polynomial X^2 - a_p X + chi(p) p over K_lambda.
    Statement = aftate-fix2's AfTateLam.AfTateDSLambda verbatim (AfTateLam.afCharpolyDS965_iff,
    Iff.rfl); it implies r16-close's glue AfDetLambda (AfTateLam.afDetLambda_of_ds965). -/
  afCharpolyDS965 : _root_.AfTateLam.AfCharpolyDS965
  /-- R13, printed existence form over a finite coefficient field (htnew-assembly): for a prime l,
    embeddings iota_C, iota_L and a Tau Ceti newform f of weight k >= 2 and level N (every level,
    l | N included), there are a finite extension E of Q_l inside Qbar_l (the print's K_{f,lambda}
    / Kato's F_lambda, embedded) and a continuous rho : G_Q -> GL_2(E), unramified outside N l,
    with either (arithmetic Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight
    +1) or (geometric Frobenius trace a_p and Hodge-Tate weights {0, k-1}, cyclotomic weight -1),
    the multiplicity of w being dim_E (V tensor_{Q_l} C_l(-+w))^{G_{Q_l}} (Mathlib tensor product,
    the print's definition). Replaces modularHTPrinted: the assembly lemma dim_E (V tensor
    C_l(w))^G = htMult(rho dual, -w) (trace-form isomorphism V tensor C_l = Hom(E^n, C_l)), HTDual
    and the coefficient extension E in Qbar_l are proved in Lean (ModularHTCoeff.lean). -/
  modularHTCoeff : _root_.HTNewAssembly.ModularHTCoeff
  /-- Faltings, Endlichkeitssaetze fuer abelsche Varietaeten ueber Zahlkoerpern, Invent. Math. 73
    (1983), 349-366 (bibliography faltings1983, diophantine_zq.tex L11084-11086), §3, p. 354 (page
    read 11-17): the height of a semiabelian scheme does not change under extension of the base
    field; read for Neron models, which needs N'^0 = (N^0)_{R'} under semistability (SGA 7 IX Cor.
    3.3 / BLR 7.4/3, cited neither there nor in the manuscript; that content is part of this
    leaf). Stated over the kernel's objects (ZInQ.SSFaltings.FaltingsSemistableHeightBC): if the
    Neron model N of A_L over O_L is semistable (height-split's IsSemistable), the Neron model N'
    of A_{L'} for L'/L finite has N'.height = N.height (metrized Hodge line, Faltings'
    normalization (i/2)^g, degree normalized). The manuscript uses it uncited at L596-598 ('This
    extension does not change its stable Faltings height') and throughout through the stable
    height (L598, L876). A consequence of SS2 (faltingsSemistableHeightBC_of_ss2). With Raynaud's
    criterion (SemistableReductionThmIF, proved) it gives the height rows R18, R19, R21, R22,
    StableHeightFinite and R20's lower half (Contrib/OneProof/SSFaltings.lean) in place of SGA 7
    IX Cor. 3.3 (ss-faltings). -/
  faltingsSemistableHeightBC : _root_.ZInQ.SSFaltings.FaltingsSemistableHeightBC
  /-- ELLIOT (provenance (a): the uncited sentence of diophantine_zq.tex L817-818, 'Its wild
    inertia acts trivially on each V_l(A) with l != p'), stated at a finite place of a number
    field (SZRaynaud.ElliotWildInertiaTrivial): semistable reduction in Silverberg-Zarhin's sense
    implies every wild inertia element acts trivially on T_l(A), l invertible. True and standard
    (SGA 7 IX 3.5 with wild inertia pro-p; SZRaynaud.elliot_of_semistableUnipotent), but the
    manuscript cites nothing. With silverbergZarhinThm35 it gives D2 (d2a6-reroute:
    Contrib/OneProof/D2WildNF.lean) and replaces sga7_IX_3_5_ForwardGeom_Def34. -/
  elliotWildInertiaTrivial : _root_.SZRaynaud.ElliotWildInertiaTrivial
  /-- R11 (pb-p1, fold-b105). Berger's theorem (Invent. Math. 148 (2002), Theoreme 0.7 = Cor.
    5.22 in the author copy (Theoreme 0.8 there is Sen's theorem) = Theoreme 0.6 = Theoreme 5.19
    of arXiv:math/0102179v3; journal locator UNVERIFIED) in the printed form of
    Brinon-Conrad Thm 9.3.5 p. 148 ('only if' half): potentially semistable over the image in B_dR
    of Brinon-Conrad's B_st (as above), dimension form (Brinon-Conrad §5.2 pp. 67-68), for a de
    Rham p-adic representation V = E^n of G_Qp. Replaces bergerPrintedVT. -/
  bergerSurveyF : _root_.HDec.PkgI4.PanDict.BergerSurveyF
  /-- Shimura 1967 Main Theorem I in Deligne's form (Sem. Bourbaki 389, sections 4-5; Milne,
    Introduction to Shimura varieties, sections 5-8 and 12-14) for Y3 = Sh_K3(B^x, H^pm), B =
    (2,-3|Q), stated as the print states it, for every witness (Y, Phi) of the printed fine-moduli
    clause list Y3Fix.R1fpPropsAbP: Psi : H^pm x (B (x) A_f)^x -> Y(C) onto with fibres exactly
    the print's double cosets B^x \ (H^pm x G(A_f) / K3) (DCRelPM); holomorphic in tau in H for
    every g; at [tau, u], u in O-hat^x (L_u = O), the abelian surface A with (H_1(A, Z), iota_*,
    h_A) = (O, left multiplication, h_tau) in genuine form (IsHodgeH1Print: H_1 = pi_1(A(C), 0)^ab
    for the classical topology, O acting by functoriality, the complex structure of Lie A through
    a holomorphic homomorphism e = exp_A o L, right multiplication by J_tau); Shimura's
    reciprocity law at CM points of H (conventions existential). Equivalent to the old field
    deligneCanonicalModelY3EveryH (Y3Hodge.print_iff_deligneH, both directions proved: restriction
    to H by exists_upper and dcRelPM_iff, retraction H^pm -> H by mu = 1+i, H_1 dictionary
    print_iff_hodge). Consequence form: bijective and holomorphic in place of the biholomorphism,
    moduli clause at O-hat^x without polarization (exists and is unique: Y3Hodge.lemmaP_H1, Lemma
    P on the genuine H_1) and level structure, reciprocity at CM points of H -/
  deligneCanonicalModelY3EveryPrint : _root_.Y3Hodge.DeligneCanonicalModelY3EveryPrint
  /-- bost-gr9 (fold-b112), printed form over the printed semistability: Gaudron-Remond,
    Polarisations et isogenies, Duke Math. J. 163 (2014), 2057-2108, section 9, proof of Lemme
    9.1, p. 2098 (read by the locator audit, locators R21; cited by the manuscript at
    diophantine_zq.tex L894-895, step E4): h_F(A) >= -(3/2) dim A for every abelian variety over a
    number field, Faltings' original normalization, over ZInQ.SemistabAssembly.IsAnStableHeightSS
    (semistable reduction as printed, as gaudronRemondThm14AnSS). Replaces bostLowerBoundAnSS
    (strictly stronger: -(g/2) log(2 pi^2), BostGR9.sec9_bound_lt_bost; it implies the leaf,
    BostGR9.gaudronRemondSec9LowerAnSS_of_bostLowerBoundAnSS); consumed through
    BostGR9.gaudronRemondSec9LowerAn_of_ss, BostGR9.sec9Printed_of_an,
    BostGR9.grBostBound_of_sec9Printed and BostGR9.r21_of_grBost' (R21). -/
  gaudronRemondSec9LowerAnSS : _root_.ZInQ.BostGR9.GaudronRemondSec9LowerAnSS
  /-- Gaudron-Remond, Duke Math. J. 163 (2014) Thm 1.4 (p. 2060; kappa p. 2058; read by the
    audit), over the stable height with the metric on A_tau(C)^an (r3-residual) and semistable
    reduction as printed (identity component of the special fibre semi-abelian over k(p) and over
    k(p)bar; semistab-assembly). GaudronRemondThm14An verbatim with IsSemistableRes replaced by
    IsSemistablePrinted; it implies GaudronRemondThm14An (gaudronRemondThm14An_of_ss). -/
  gaudronRemondThm14AnSS : _root_.ZInQ.SemistabAssembly.GaudronRemondThm14AnSS
  /-- von Känel, Forum Math. Sigma 9 (2021), e39, Lemma 4.1, p. 8
    (`VonKanelJ1.vonKanelLemma41Print`): the bound for the stable Faltings height of `J₁(N)`
    (its second bound). Replaces the Javanpeykar row; read at the gen-8 hand-off through
    `VonKanelJ1.javanpeykarJ1_of_vonKanelLemma41F`. -/
  vonKanelLemma41Print : _root_.VonKanelJ1.vonKanelLemma41Print
  /-- Silverberg-Zarhin, Semistable reduction and torsion subgroups of abelian varieties, Ann.
    Inst. Fourier 45 (1995), 403-420, Theorem 3.5, p. 406 (Raynaud's criterion as
    diophantine_zq.tex L816 cites it; the manuscript's bibliography L11077): over any field with a
    discrete valuation, n >= 3 not divisible by the residue characteristic, the n-torsion defined
    over the field itself (the print allows an unramified extension), then semistable reduction in
    Silverberg-Zarhin's sense (section 3, p. 405): the identity component of the special fibre
    over the residue field of every Neron model is an extension of an abelian variety by a torus,
    not necessarily split (DictModels.RaynaudOr.IsSemistableResT). Replaces raynaudSemistableSHOr
    (SGA 7 IX 4.7, not in the manuscript's bibliography): its specialization to strictly henselian
    DVRs, left disjunct (SZRaynaud.raynaudSemistableSHOr_of_sz35). The step to the kernel's
    semistability (geometric fibre, split torus) is SZRaynaud.isSemistable_of_sz (Stacks 04KV,
    proved) -/
  silverbergZarhinThm35 : _root_.SZRaynaud.SilverbergZarhinThm35
  /-- y3-route-a, the manuscript's own conclusion (diophantine_zq.tex L473-477; one object: the
    integral model X35/G5 of Y3 with its universal family): the moduli problem of abelian surfaces
    with an action of the maximal order O of B = (2,-3|Q) and full O-linear level-3 structure
    (QMAbSchemeP: at every geometric point eta : O/3O = A_s[3], i.e. a section of Isom_O(O/3O,
    A[3])) is represented on locally noetherian Z[1/30]-schemes by a proper smooth curve over
    Z[1/30] with a universal QMAbSchemeP; its generic fibre is Y3 (proved:
    Y3RouteA.y3RepresentableQ_of_z30 gives Y3Audit.Y3RepresentableQ). Manuscript derivation:
    Buzzard, Duke Math. J. 87 (1997) Thm 2.1 and Cor. 2.3 at V1(5) over Z[1/30] (L443-446); full
    five-marking (L447-449); the finite etale sheaf Isom_O(O/3O, A[3]), nonempty on geometric
    fibres since the Tate lattice is free of rank one over O_3 (L449-462); free action of G5 =
    (O/5O)^x by torsion-freeness of 1 + 3M4(Z3) (L465-472); quotient X35/G5 and descent of the
    universal abelian scheme with polarization, O-action and three-marking (L472-477). Weaker than
    the manuscript: proper for projective, locally noetherian universe-0 bases, no polarization
    (equivalent through the canonical principal polarization, relative Lemma P: ON THE SPOT, not
    proved in the tree). Implies Y3Fix.Y3FineModuliAbP (Y3RouteA.y3FineModuliAbP_of_z30). -/
  y3FullThreeRepZ30 : _root_.Y3RouteA.Y3FullThreeRepZ30
  /-- carirr-refold, consequence of Darmon-Diamond-Taylor 1997 Thm 3.1 (proved:
    CarayolRefold.frob_of_DDT31 from carirr-odd's transcription CarayolDDT.CarayolDDT31), with the
    Frobenius clause in the normalization the manuscript reads off Carayol 1986 Theoreme (A)
    (diophantine_zq.tex L9784-9796): for a printed newform f (Tau Ceti Newform N 2, psi = f.chi)
    with number field K_f and a place lambda | l, a continuous rho : G_Q -> GL_2(K_{f,lambda})
    that is irreducible (Ribet 1977), unramified at p not dividing N l with arithmetic Frobenius
    of trace a_p and determinant p psi(p) (polynomial X^2 - a_p X + p psi(p)), and with codim
    V^{I_p} + integral_0^infty codim V^{G_p^u} du = v_p(N) at every p != l (Carayol Thm A +
    conductor of local Langlands + Casselman 1973 Thm 1; packaged in DDT 3.1). Oddness is proved
    from the Frobenius determinant (CarayolRefold.odd_of_frobDet, one Chebotarev element).
    Carayol's own form (sigma_lambda(pi)|G_{Q_p} <-> pi_p under local Langlands) has no Lean form
    (no pi_{f,p}, Weil-Deligne representations or local Langlands in Lean). Replaces
    carayolThmAIrr. -/
  carayolThmAFrob : _root_.CarayolRefold.CarayolThmAFrob
  /-- r16-thm1 (round 2), kept in r16-thm1b: the bridge B-Sh. Shimura's standard model of X_1(N)
    over Q with its Q-rational Hecke correspondences xi_p and diamond operators <d> is the
    kernel's model: for every X with IsX1Gen, a rational point and Jacobian J, there are
    endomorphisms T_p, <d> of J over Q acting on classes of the points x_tau by the double-coset
    formulas IsHeckeT, IsDiamond (pinned by AfTateLam.HeckePin). Same statement as
    AfTateLam.HeckeJ1DS (heckeJ1DS_of_bSh). Split (r16-thm1b section 3): (B2) rationality of the
    Hecke ring over Q on Shimura's model is printed in Shimura 1973 p. 526 (AI page read, no
    citation on the page); (B3) a Q-rational correspondence induces an endomorphism of J over Q
    (standard); left ON THE SPOT: (B1) the kernel's IsX1Gen model is Shimura's standard model
    (defined in Shimura 1971, which the 1973 print cites) and (B4) Shimura's xi_p, <d> act on the
    classes of the x_tau by DS's double-coset formulas (convention dictionary). -/
  bShStandardModel : _root_.R16Thm1.BShStandardModel
  /-- cm-branch (leaf, printed form, pending review): Fowler, Math. Proc. Cambridge Philos. Soc.
    180 (2026), Prop. 2.7 (L588-590). -/
  fowlerProp27 : _root_.HDec.CMBranch.FowlerProp27
  /-- cm-branch (leaf, ELLIOT-literature, pending review): CM elliptic curves have potentially
    good reduction (L596-597). -/
  cmPotentialGood : _root_.HDec.CMBranch.CMPotentialGood
  /-- cm-branch (leaf, consequence form, pending review): Barquero-Sanchez et al., Res. Number
    Theory 3 (2017), Eq. (6.2) (L600-605). -/
  cmHeight62 : _root_.HDec.CMBranch.CMHeight62
  /-- y3-p1j (leaf, kind consequence, flag ELLIOT): the manuscript's map `Y₃ → P¹_j`
    (diophantine_zq.tex L420-440; normalizer quotient cited to Baba–Granath and Lin–Yang at
    L420-422): on every fine witness, `π : Y → P¹` with fibres = `Aut 𝒪`-twist classes, CM values
    `0, ∞, −16/27` exactly at discriminants `−4, −3, −24`, onto `P¹(ℚ̄)`, fibres of at most 324
    points (`Y3P1j.Y3ToP1j`). -/
  y3ToP1j : _root_.Y3P1j.Y3ToP1j
end HSyn
end HDec
end
