import ZInQKernel.Contrib.OneProof.Ms2Heegner.AnchorHeegnerData
import ZInQKernel.Contrib.OneProof.Ms2Heegner.ConductorOneOrbit
import ZInQKernel.Contrib.OneProof.Ms2Heegner.RingClassOne

/-!
# Base zero on the package's stages: the anchored model with derived Heegner data, and the
# coherence of the stagewise Heegner inputs

Manuscript `diophantine_zq.tex`: Lemma `ex:arith-base-zero` (tex 4330–4376), the retained boundary
(4.5) (tex 3895–3925) and the point relations (4.1) with one choice of CM points for all conductors
(tex 2914–2936: "Choose the CM points `x_d ∈ X₀(N)(H_d)` by compatible proper ideal lattices and the
fixed orientations at `N`").

## The coherence of the stagewise inputs (`StageE2Coherent`)

At a retained stage `t + 1` of the address `x = 0`, the package's class of `C_∅` is lane E2's class
of the actual Heegner point of conductor `d = (I t h).d` (`E2ChainInputsS.g 0`), built from the
stage's own parametrization, embeddings, printed leaf and anchored datum (`E2ChainInputsS.cp`,
`emb`, `κ`, `print`, `datum`). The text's (4.5) at the base (tex 3912–3916) compares this class with
the Kummer class of `L · W_{r_i}`, `W_{r_i} = Tr y_{r_i}`, and the cycle `j_i` with the Kummer class
of `P = Tr y_1`, for one set of CM points. In the form needed this is:

* the base conductor of the stage is the moving prime, `(I t h).d = r_{t+1}`;
* the stage's parametrization, embedding of `ℚ̄`, identification `ℚ̄ ≃ K̄` are the anchor's;
* the stage's anchored Heegner points are the anchor's: `(I t h).datum.y n = (printDatum …).y n`.

`StageE2Coherent` states this (definition; NOT assumed anywhere). It is a property of how the
package chooses its stagewise data; the text makes one choice for all stages (tex 2914–2917).
By the printed orientation leaf `GrossHeegnerOrbitOrientation` the last clause is needed only up to
`Gal(H_n/K)`-conjugacy at a common orientation (the traces then agree), but the package records no
orientation, so the clause is stated for the points themselves.

## The anchored model with derived Heegner data (`BaseZeroInputsN10`)

`BaseZeroModelGA` (the anchored model of base zero) has the fields `hu` (the unit factor of
Cai–Chen–Liu is one) and `heegner` (`HeegnerDataSqrt` of the anchored point). Both are derived
here:

* `hu` from the companion conditions of any retained stage's inputs (`unitFactor_eq_one_of_sqrt`);
* `heegner` from the anchor (`heegnerDataSqrt_of_staged`): the conductor-one point of the height
  formula is the anchored point `anchorBasePoint`, with the anchor's newform, lattice and scale, the
  anchored Heegner form and the embedding `ι ∘ embQ`; only the splitting of the primes of `2N` in
  `K` (tex 2720–2722) is asked.

* `BaseZeroInputsN10 pkg hF` (data): the fields of `BaseZeroModelGA` without `hu` and `heegner`,
  with the splitting of the primes of `2N`;
* **`BaseZeroInputsN10.toGA`** (definition), **`baseZeroLeafGS_of_N10`** (PROVED): the leaf
  `BaseZeroLeafGS pkg` used by the final theorem (`MsRetarget.FinalGS`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-! ### A retained stage of the address `0` exists -/

/-- **Some stage `t + 1` is retained at the address `0`** (PROVED): the retained stages are
`U`-many for a nonprincipal ultrafilter, hence nonempty, and they are positive. -/
theorem exists_retained (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ∃ t : ℕ, t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs := by
  obtain ⟨s, hs⟩ := ((pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG).exists
  have hpos := (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.hpos s hs
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  exact ⟨t, hs⟩

/-- One retained stage of the address `0` (definition: a choice). -/
def retainedT (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : ℕ :=
  Classical.choose (exists_retained pkg hF)

theorem retainedT_mem (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    retainedT pkg hF + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs :=
  Classical.choose_spec (exists_retained pkg hF)

/-- The lane-E2 inputs of that stage (definition). -/
def retainedI (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    E2ChainInputsS (pkg.toGenuineSelmerPackage.at_ hF 0).P (retainedT pkg hF) :=
  (pkg.toGenuineSelmerPackage.at_ hF 0).I _ (retainedT_mem pkg hF)

/-- **The unit factor of Cai–Chen–Liu is one over the package's field** (PROVED from the
companion conditions of a retained stage and `K = ℚ(√k)`; tex 2920–2922). -/
theorem pkg_unitFactor_eq_one (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : cclUnitFactor pkg.C.K 1 = 1 :=
  unitFactor_eq_one_of_sqrt (pkg.toGenuineSelmerPackage.at_ hF 0).P.hr
    (pkg.toGenuineSelmerPackage.at_ hF 0).P.hgen (retainedI pkg hF).hk0 (retainedI pkg hF).hksq
    (retainedI pkg hF).hk4 (retainedI pkg hF).hk3

/-- **The conductor-one Heegner data of the anchored point over the package's field** (PROVED
from the anchor, the companion conditions of a retained stage and the splitting of the primes of
`2N`; tex 2720–2722, 2914–2917, 4330–4346). -/
theorem pkg_heegner (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K}
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ))
    (hsplit : ∀ q : ℕ, q.Prime → q ∣ CST.newformLevel (Ecurve ℓ) → CST.SplitsIn pkg.C.K q)
    (h2 : CST.SplitsIn pkg.C.K 2) :
    HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K
      (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF))) :=
  heegnerDataSqrt_of_staged ‹_› (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF))
    (pkg.toGenuineSelmerPackage.at_ hF 0).P.hr (pkg.toGenuineSelmerPackage.at_ hF 0).P.hgen
    (retainedI pkg hF).hk0 (retainedI pkg hF).hksq (retainedI pkg hF).hk4 (retainedI pkg hF).hk3
    hsplit h2

/-! ### The coherence of the stagewise Heegner inputs -/

/-- **The retained stages' Heegner inputs are the anchor's** (definition of a statement about the
package's data; NOT assumed anywhere; tex 2914–2917, 3912–3916): at every retained stage `t + 1`
of the address `0`, the base conductor is the moving prime `r_{t+1}`, the parametrization, the
embedding of `ℚ̄` and the identification `ℚ̄ ≃ K̄` are the anchor's, and the anchored Heegner points
are the anchor's. -/
structure StageE2Coherent (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)) :
    Prop where
  /-- the base conductor of the stage `t + 1` is the moving prime `r_{t+1}` -/
  d_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).d = (pkg.fam Co Ce F hF).Ψ.r (t + 1)
  /-- the stage's parametrization is the anchor's -/
  cp_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).cp = cp
  /-- the stage's complex embedding is the anchor's -/
  emb_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).emb = emb
  /-- the stage's identification of the algebraic closures is the anchor's -/
  κ_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).κ = κ
  /-- the stage's anchored Heegner points are the anchor's -/
  y_eq : ∀ t (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs) (n : ℕ),
    ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).datum.y n =
      (printDatum print (pkg_unitFactor_eq_one pkg hF)).y n

/-! ### The anchored model with derived `hu` and `heegner` -/

/-- **The inputs of base zero after N10** (tex 4330–4376, 3895–3925, 2914–2936): the fields of
`BaseZeroModelGA` without `hu` (derived, `pkg_unitFactor_eq_one`) and `heegner` (derived,
`pkg_heegner`), with the splitting of the primes of `2N` in `K` (tex 2720–2722). Kind: definition
(data). -/
structure BaseZeroInputsN10 (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  /-- the modular parametrization data of the anchor -/
  cp : CSTParam (Ecurve ℓ)
  /-- the complex embedding of the anchor -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the identification of the algebraic closures -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  /-- PRINT: Cai–Chen–Liu, Thm 2.15, through the parametrization with the full anchor -/
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)
  /-- the primes of the level split in `K` (tex 2720–2722) -/
  hsplitN : ∀ q : ℕ, q.Prime → q ∣ CST.newformLevel (Ecurve ℓ) → CST.SplitsIn pkg.C.K q
  /-- `2` splits in `K` (tex 2720–2722) -/
  hsplit2 : CST.SplitsIn pkg.C.K 2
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
    FibreStageInputs (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF))) L
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs
  /-- their split-norm stage is the anchored one at the moving prime -/
  hS : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    (fibre s hs).S = anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF) hr6
      hrs s
  /-- the limit Kummer coordinates of the anchored point represent `ι(c_K(P))` up to a central
  boundary (tex 3961–3968) -/
  hkappa : ∃ w : Fin (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0 → ℚ_[2],
    toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG L hL
        (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF) hr6 hrs) fibre
        hS).jay) =
      iota (ratKummer ‹_› pkg.C.K S hFull hdiv
        (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF)))) +
        (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w

/-- **The anchored model from the inputs after N10** (definition): `hu` by
`pkg_unitFactor_eq_one`, `heegner` by `pkg_heegner`. -/
def BaseZeroInputsN10.toGA {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroInputsN10 pkg hF) :
    BaseZeroModelGA pkg hF where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  print := M.print
  hu := pkg_unitFactor_eq_one pkg hF
  heegner := pkg_heegner pkg hF M.print M.hsplitN M.hsplit2
  hr6 := M.hr6
  hrs := M.hrs
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  L := M.L
  hL := M.hL
  fibre := M.fibre
  hS := M.hS
  hkappa := M.hkappa

/-- **The base-zero leaf of the final theorem from the inputs after N10** (PROVED):
`BaseZeroLeafGS pkg` (the leaf `PostLeavesMSGS.base_zero` of `MsRetarget.FinalGS`). -/
theorem baseZeroLeafGS_of_N10 {pkg : GenuineSelmerPackageK W}
    (h : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
        Nonempty (BaseZeroInputsN10 pkg hF)) :
    BaseZeroLeafGS pkg := fun hSel hk Co Ce F hF =>
  (h hSel hk Co Ce F hF).map fun M => M.toGA.toGS

end ZInQ.Contrib.OneProof.Ms2Heegner
