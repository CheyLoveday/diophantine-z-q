import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroStaged
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.ConductorOne

/-!
# Base zero with the anchored Heegner stages and the fibre stages of the package

Manuscript `diophantine_zq.tex`: Lemma `ex:arith-base-zero` (tex 4330–4376) with the retained
boundary (4.5) (tex 3895–3921) built from

* the split norm relation (4.1) at `(1, r_i)` for the anchored CM points (tex 2914–2936; the PRINT
  Cai–Chen–Liu, Trans. AMS 370 (2018), Thm 2.15, p. 3730, as `CCLThm2_15AppliedWithUnits`,
  unit factor one), at the family's own moving primes `r_i` (`splitNormStageOfPrint_Ecurve`);
  the specified point is the descended conductor-one trace `anchorBasePoint` of the same anchored
  datum (tex 2915–2917, 4345: "the unaveraged ring-class point");
* the retained stages of (4.5) on the fibre `t = 0` of the package's own stage complexes, with the
  package's own retained models (`FibreStageInputs`, `PackageStages45.ofStageFibres`).

* `BaseZeroModelGA pkg hF` (data): the anchored print, the moving-prime admissibility of the
  family's moving primes (`hr6`, `hrs`: the moving prime is outside `6 N D_K` and split in `K`,
  tex 2920–2921, 3912–3916), the conductor-one Heegner data of the anchored point, the Kummer complex
  and the central comparison, `ι`, the fixed multiplier `L`, the fibre inputs at the retained
  stages with the anchored split-norm stage (`hS`), and the class-level Kummer comparison;
* `BaseZeroModelGA.stages` (definition): the stage data of (4.5) on the package's stage models;
* `BaseZeroModelGA.toGS` (definition), **`BaseZeroModelGA.uPrim_zero_of_torsion`** and
  **`BaseZeroLeafGA.toText`** (PROVED): Lemma 8.11 and the current leaf.

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

omit [(Ecurve ℓ).IsElliptic] in
/-- The moving prime of the family at the stage `s` is nonzero (it is prime). -/
theorem movingPrime_neZero {K : Type} [Field K] [NumberField K] {Q : Finset ℕ}
    (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (s : ℕ) : NeZero (Ψ.r s) :=
  ⟨(Ψ.r_prime s).ne_zero⟩

/-- **The anchored split-norm stage at the family's moving prime `r_s`** ((4.1) at `(1, r_s)`,
tex 2924–2932): `splitNormStageOfPrint_Ecurve` of the anchored print at `r_s`. Definition. -/
def anchorStage {K : Type} [Field K] [NumberField K] {Q : Finset ℕ}
    (Ψ : GenuineFamilyMovingCharacter K ℓ Q) {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
    (hP : CCLThm2_15AppliedWithUnits (Ecurve ℓ) K (FullAnchor (Ecurve ℓ) K cp emb κ))
    (hu : cclUnitFactor K 1 = 1)
    (hr6 : ∀ s, ¬ Ψ.r s ∣ 6 * CST.newformLevel (Ecurve ℓ) * (discr K).natAbs)
    (hrs : ∀ s, jacobiSym (discr K) (Ψ.r s) = 1) (s : ℕ) :
    SplitNormStage (anchorBasePoint (printDatum_anchor hP hu)) :=
  haveI := movingPrime_neZero Ψ s
  splitNormStageOfPrint_Ecurve hP hu (Ψ.r s) (Ψ.r_prime s) (hr6 s) (hrs s)

/-- **The base-zero model over the pinned package with the anchored Heegner stages and the fibre
stages** (tex 4330–4376, 3895–3921, 2914–2936). Kind: definition (data). -/
structure BaseZeroModelGA (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  /-- the modular parametrization data of the anchor -/
  cp : CSTParam (Ecurve ℓ)
  /-- the complex embedding of the anchor -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the identification of the algebraic closures -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  /-- PRINT: Cai–Chen–Liu, Thm 2.15, through the parametrization with the full anchor -/
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)
  /-- the unit factor is one (`𝒪_K^× = {±1}`, tex 2920–2922) -/
  hu : cclUnitFactor pkg.C.K 1 = 1
  /-- the conductor-one Heegner data of the anchored point -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K
    (anchorBasePoint (printDatum_anchor print hu))
  /-- the moving primes are outside `6 N D_K` (tex 2920–2921) -/
  hr6 : ∀ s, ¬ (pkg.fam Co Ce F hF).Ψ.r s ∣ 6 * CST.newformLevel (Ecurve ℓ) * (discr pkg.C.K).natAbs
  /-- the moving primes split in `K` (tex 3912–3916) -/
  hrs : ∀ s, jacobiSym (discr pkg.C.K) ((pkg.fam Co Ce F hF).Ψ.r s) = 1
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- the central comparison of the package's step-0 central fibre with `K₀` (Lemma 8.8) -/
  central : CentralKummerDims (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)
    (kummerK0 ‹_› pkg.C.K S hFull)
  /-- the degree-one central comparison `ι` (tex 3952–3966) -/
  iota : kummerH1Q ‹_› pkg.C.K S hFull →ₗ[ℚ_[2]]
    (cD1 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m1 0 → ℚ_[2])
  /-- its values are central cycles -/
  hcyc : ∀ x, (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1 *ᵥ iota x = 0
  /-- it is injective into the central cohomology -/
  hiota : ∀ x, (∃ w, iota x = (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w) →
    x = 0
  /-- the fixed multiplier of Proposition `ex:arith-finite-heegner` -/
  L : ℤ
  /-- `L ≠ 0` -/
  hL : L ≠ 0
  /-- the fibre inputs of (4.5) at the retained stages -/
  fibre : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    FibreStageInputs (anchorBasePoint (printDatum_anchor print hu)) L
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs
  /-- their split-norm stage is the anchored one at the moving prime -/
  hS : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    (fibre s hs).S = anchorStage (pkg.fam Co Ce F hF).Ψ print hu hr6 hrs s
  /-- the limit Kummer coordinates of the anchored point represent `ι(c_K(P))` up to a central
  boundary (tex 3961–3968) -/
  hkappa : ∃ w : Fin (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0 → ℚ_[2],
    toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG L hL
        (anchorStage (pkg.fam Co Ce F hF).Ψ print hu hr6 hrs) fibre hS).jay) =
      iota (ratKummer ‹_› pkg.C.K S hFull hdiv (anchorBasePoint (printDatum_anchor print hu))) +
        (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w

namespace BaseZeroModelGA

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroModelGA pkg hF)

/-- The specified point: the anchored conductor-one trace (tex 2915–2917, 4345). -/
abbrev P : (curveOver ℓ pkg.C.K).toAffine.Point :=
  anchorBasePoint (printDatum_anchor M.print M.hu)

/-- **The stage data of (4.5) on the package's own stage models** (tex 3912–3921): the anchored
split-norm stages at the moving primes and the fibre stages at the retained stages.
Definition. -/
def stages : PackageStages45 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats
    (pkg.fam Co Ce F hF).U M.P :=
  PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
    (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG M.L M.hL
    (anchorStage (pkg.fam Co Ce F hF).Ψ M.print M.hu M.hr6 M.hrs) M.fibre M.hS

/-- The stage at `s` is the anchored split-norm stage at the moving prime `r_s`. PROVED. -/
theorem stages_stage (s : ℕ) :
    M.stages.stage s = anchorStage (pkg.fam Co Ce F hF).Ψ M.print M.hu M.hr6 M.hrs s := rfl

/-- **The model as a `BaseZeroModelGS`** (definition). -/
def toGS : BaseZeroModelGS pkg hF where
  P := M.P
  heegner := M.heegner
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  stages := M.stages
  hkappa := M.hkappa

/-- **Lemma 8.11 at the anchored point, if it is torsion** (tex 4345–4369). PROVED. -/
theorem uPrim_zero_of_torsion (hP : IsOfFinAddOrder M.P) :
    ∃ a : LambdaT, IsTExpansion (ιF a) (W.toRCData.uPrim F 0) ∧ rhoT a = 0 :=
  M.toGS.uPrim_zero_of_torsion hP

end BaseZeroModelGA

/-- **The base-zero leaf with the anchored stages** (tex 4330–4376). Kind: definition. -/
def BaseZeroLeafGA (pkg : GenuineSelmerPackageK W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (BaseZeroModelGA pkg hF)

/-- **The leaf gives the current leaf** `BaseZeroLeafInputsText` (tex 4330–4376). PROVED. -/
theorem BaseZeroLeafGA.toText {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGA pkg) :
    BaseZeroLeafInputsText W.toRCData :=
  BaseZeroLeafGS.toText fun hSel hk Co Ce F hF =>
    (h hSel hk Co Ce F hF).map BaseZeroModelGA.toGS

end ZInQ.Contrib.OneProof.MsHeegnerStages
