import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Realization
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroStaged
import ZInQKernel.Contrib.OneProof.MsRetarget.Eq35Stagewise
import ZInQKernel.Contrib.OneProof.MsRetarget.ClearingStagewise

/-!
# The consumers of Lemma 8.8's central comparison, fed by a central Selmer complex

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986)
and its uses: the base-zero lemma (`ex:arith-base-zero`, tex 4330–4376, "the retained boundary
(4.5) makes the specialization of the actual cycle `z` zero", tex 4345–4348), (3.5) at the ring
instances (tex 2441–2446), and the clearing comparison (5.7c) at `t = 0` (tex 5251–5353).

Each consumer asks for a realization `CentralRealization C K₀` of a central fibre `C` by the
ordinary rational Kummer complex `K₀`. Here each is fed by `CentralSelmer C (kummerSelQ …)`
(`Realization.lean`): the realization is then built with no free isomorphism, `i` the change of
local conditions after G1 and `fₙ` induced by the retract of `R₀` onto the model.

* `tiedLift` (definition) and `tiedLift_spec`, `tiedLift_cycle`, `tiedLift_inj`,
  `tiedLift_represent` (PROVED): a linear lift of a degree-one isomorphism `e : V ≃ matH1 C` to
  cycles, injective into the central cohomology, and any cycle of class `e y` is the lift of `y`
  plus a central boundary;
* `KummerCentralK0` (definition): `CentralSelmer` relative to the Kummer data of `kummerK0`;
  `KummerCentralK0.toRealization` (definition);
* base zero: `BaseZeroInputsSel pkg hF` (definition, data), **`BaseZeroInputsSel.toGS`**
  (definition: the model `BaseZeroModelGS`, with `central`, `ι`, `hcyc`, `hiota`, `hkappa` derived),
  `BaseZeroLeafGSSel pkg` (definition) and **`BaseZeroLeafGSSel.toGS`** (PROVED: it gives
  `BaseZeroLeafGS pkg`), `BaseZeroLeafGSSel.toText` (PROVED);
* (3.5): `CentralComparisonSel pkg r` (definition) and **`CentralComparisonSel.toComparison`**
  (PROVED); `Eq35StagewiseInputsSel`, **`Eq35LeafStagewiseSel.toLeaf`**, `toTarget` (PROVED);
* clearing: **`clearingCentral_of_sel`** (PROVED): the field `central` of `ClearingModelS` from
  `KummerCentralK0 (oldFibre core) …`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.MsLemma88 (CentralRealization centralKummerDims_of_realization)
open ZInQ.Contrib.OneProof.GenuineSelmerB (matH1 kummerK0 kummerH1Q ratKummer CentralKummerDims)

/-! ### A lift of the degree-one isomorphism to cycles -/

section Tied

variable {K : Type} [Field K] {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  {V : Type*} [AddCommGroup V] [Module K V]

/-- The class map from the cycles of degree one to `matH1 C`. -/
abbrev clsMap (C : FourCx K ι0 ι1 ι2 ι3) :=
  Submodule.mkQ ((LinearMap.range C.d0.mulVecLin).comap (LinearMap.ker C.d1.mulVecLin).subtype)

/-- **A lift of a degree-one isomorphism to cycles** (tex 3952–3962): a linear section of the
class map composed with `e`. All such lifts agree up to central boundaries
(`tiedLift_represent`). Definition. -/
def tiedLift (C : FourCx K ι0 ι1 ι2 ι3) (e : V ≃ₗ[K] matH1 C) : V →ₗ[K] (ι1 → K) :=
  (LinearMap.ker C.d1.mulVecLin).subtype ∘ₗ
    (Classical.choose (LinearMap.exists_rightInverse_of_surjective (clsMap C)
      (Submodule.range_mkQ _))) ∘ₗ e.toLinearMap

theorem tiedLift_spec (C : FourCx K ι0 ι1 ι2 ι3) (e : V ≃ₗ[K] matH1 C) (x : V) :
    ∃ h : tiedLift C e x ∈ LinearMap.ker C.d1.mulVecLin,
      (Submodule.Quotient.mk ⟨tiedLift C e x, h⟩ : matH1 C) = e x := by
  set σ := Classical.choose (LinearMap.exists_rightInverse_of_surjective (clsMap C)
    (Submodule.range_mkQ _))
  have hσ := Classical.choose_spec (LinearMap.exists_rightInverse_of_surjective (clsMap C)
    (Submodule.range_mkQ _))
  refine ⟨(σ (e x)).2, ?_⟩
  exact LinearMap.congr_fun hσ (e x)

/-- The lift takes values in central cycles (the field `hcyc`). PROVED. -/
theorem tiedLift_cycle (C : FourCx K ι0 ι1 ι2 ι3) (e : V ≃ₗ[K] matH1 C) (x : V) :
    C.d1 *ᵥ tiedLift C e x = 0 :=
  (tiedLift_spec C e x).1

/-- The lift is injective into the central cohomology (the field `hiota`). PROVED. -/
theorem tiedLift_inj (C : FourCx K ι0 ι1 ι2 ι3) (e : V ≃ₗ[K] matH1 C) (x : V)
    (h : ∃ w, tiedLift C e x = C.d0 *ᵥ w) : x = 0 := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hc, hcls⟩ := tiedLift_spec C e x
  have h0 : (Submodule.Quotient.mk ⟨tiedLift C e x, hc⟩ : matH1 C) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨w, hw.symm⟩
  rw [h0] at hcls
  exact e.injective (hcls.symm.trans e.map_zero.symm)

/-- **A cycle of class `e y` is the lift of `y` plus a central boundary** (tex 3961–3968).
PROVED. -/
theorem tiedLift_represent (C : FourCx K ι0 ι1 ι2 ι3) (e : V ≃ₗ[K] matH1 C) (y : V)
    (v : ι1 → K) (hv : v ∈ LinearMap.ker C.d1.mulVecLin)
    (hcls : (Submodule.Quotient.mk ⟨v, hv⟩ : matH1 C) = e y) :
    ∃ w, v = tiedLift C e y + C.d0 *ᵥ w := by
  obtain ⟨hc, hcls'⟩ := tiedLift_spec C e y
  have heq : (Submodule.Quotient.mk ⟨v, hv⟩ : matH1 C) = Submodule.Quotient.mk ⟨_, hc⟩ :=
    hcls.trans hcls'.symm
  rw [Submodule.Quotient.eq] at heq
  obtain ⟨w, hw⟩ := heq
  refine ⟨w, ?_⟩
  have hw' : C.d0 *ᵥ w = v - tiedLift C e y := hw
  rw [hw']
  abel

end Tied

/-! ### Central Selmer data for the Kummer complex of the base-zero core -/

section K0

open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)

variable {ℓ : ℕ} {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]

/-- **Central-fibre Selmer data relative to the Kummer data of `kummerK0`** (tex 3951–3962).
Definition. -/
abbrev KummerCentralK0 (C : FourCx ℚ_[2] ι0 ι1 ι2 ι3)
    (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)) :=
  haveI := isElliptic_curveOver hE K
  CentralSelmer C (kummerSelQ S (curveOver ℓ K) hFull)

/-- The realization of `C` by `kummerK0` (G1, then the comparison). Definition. -/
def KummerCentralK0.toRealization {C : FourCx ℚ_[2] ι0 ι1 ι2 ι3}
    {hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic} {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))}
    {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)}
    (Z : KummerCentralK0 C hE K S hFull) : CentralRealization C (kummerK0 hE K S hFull) :=
  haveI := isElliptic_curveOver hE K
  CentralSelmer.toRealization Z (kummerK0Iso hE K S hFull)

end K0

/-! ### Base zero -/

section BaseZero

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8 ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroModelGS BaseZeroLeafGS PackageStages45 toQ)
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The base-zero inputs with the central comparison given by a central Selmer complex**
(tex 4330–4376, 3895–3968). Fields: the Heegner point and the Kummer support as in
`BaseZeroModelGS`; `sel`, the central fibre of the package's step-0 model as a rational Selmer
complex retracting onto the model, with the change of conditions from the Kummer data (Lemma 8.8);
the dimensions `(0,1,1,0)` of `Hⁱ(K₀)` (full Selmer corank one, tex 4350–4352); the stages of
(4.5); and `hjay`: the limit Kummer coordinates of `P` are a central cycle whose class is the
image of the rational Kummer class of `P` under the realization (tex 3961–3968,
"`c(iP) = q c_K(P)`"). Definition (data). -/
structure BaseZeroInputsSel (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  /-- the conductor-one Heegner point over the package's field -/
  P : (curveOver ℓ pkg.C.K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K P
  /-- the support of the Kummer complex -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- the central fibre as a rational Selmer complex retracting onto the step-0 model -/
  sel : KummerCentralK0 (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q) ‹_› pkg.C.K S
    hFull
  /-- `dim H⁰(K₀) = 0` -/
  dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 0) = 0
  /-- `dim H¹(K₀) = 1` -/
  dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 1) = 1
  /-- `dim H²(K₀) = 1` -/
  dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 2) = 1
  /-- `dim H³(K₀) = 0` -/
  dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 3) = 0
  /-- the retained boundaries (4.5) on the package's own address-0 stage models -/
  stages : PackageStages45 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats
    (pkg.fam Co Ce F hF).U P
  /-- the limit Kummer coordinates are a central cycle of class `e₁(c_K(P))` -/
  hjay : ∃ hc : toQ (ulimVec (pkg.fam Co Ce F hF).U stages.jay) ∈
      LinearMap.ker (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ : matH1 (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q))
      = sel.toRealization.e1 (ratKummer ‹_› pkg.C.K S hFull hdiv P)

namespace BaseZeroInputsSel

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroInputsSel pkg hF)

/-- **The base-zero model with the central comparison realized** (tex 4330–4376, 3895–3968):
`central` from the dimensions and the realization; `ι` the lift of the realization's degree-one
isomorphism; `hcyc`, `hiota` from the lift; `hkappa` from `hjay`. Definition. -/
def toGS : BaseZeroModelGS pkg hF where
  P := M.P
  heegner := M.heegner
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := centralKummerDims_of_realization M.dim0 M.dim1 M.dim2 M.dim3 M.sel.toRealization
  iota := tiedLift _ M.sel.toRealization.e1
  hcyc := tiedLift_cycle _ M.sel.toRealization.e1
  hiota := tiedLift_inj _ M.sel.toRealization.e1
  stages := M.stages
  hkappa := by
    obtain ⟨hc, hcls⟩ := M.hjay
    exact tiedLift_represent _ M.sel.toRealization.e1 _ _ hc hcls

end BaseZeroInputsSel

/-- **The base-zero leaf with the central comparison given by central Selmer complexes**
(tex 4330–4376). Kind: definition. -/
def BaseZeroLeafGSSel (pkg : GenuineSelmerPackageK W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (BaseZeroInputsSel pkg hF)

/-- **It gives the base-zero leaf `BaseZeroLeafGS`** (the field `central` of base zero
discharged from the central Selmer data). PROVED. -/
theorem BaseZeroLeafGSSel.toGS {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGSSel pkg) :
    BaseZeroLeafGS pkg :=
  fun hSel hk Co Ce F hF => (h hSel hk Co Ce F hF).map BaseZeroInputsSel.toGS

/-- It gives the current leaf `BaseZeroLeafInputsText`. PROVED. -/
theorem BaseZeroLeafGSSel.toText {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGSSel pkg) :
    BaseZeroLeafInputsText W.toRCData :=
  h.toGS.toText

end BaseZero

/-! ### (3.5) at the ring instances -/

section Eq35

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.CalPoint (GlobalDivisionTowers rationalKummerClass)
open ZInQ.Contrib.OneProof.MsRetarget

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Lemma 8.8 at the ring instance `r`, by a central Selmer complex** (tex 3895–3986): as
`CentralComparison pkg r`, with the realization given by `KummerCentral (riFibre pkg r) S E' hFull`
(the central fibre of the inner-limit model as a rational Selmer complex retracting onto the model,
with the change of conditions from the Kummer data). Kind: definition. -/
def CentralComparisonSel (pkg : RingInstancePackage W) (r : RingInstance W) : Prop :=
  ∃ (E' : WeierstrassCurve (pkg.inst r).data.P.K) (_ : E'.IsElliptic)
    (_ : DecidableEq (pkg.inst r).data.P.K)
    (S : Set (HeightOneSpectrum (𝓞 (pkg.inst r).data.P.K)))
    (hFull : ∀ n : ℕ, FullTorsion (pkg.inst r).data.P.K S E' (2 ^ n))
    (hdiv : GlobalDivisionTowers S E')
    (Z : KummerCentral (riFibre pkg r) S E' hFull)
    (Pt : E'.toAffine.Point) (m : ℚ_[2]),
    E' = (ZInQ.Manuscript.RC.Etw ℓ r.h).baseChange (pkg.inst r).data.P.K ∧
      Z.toRealization.e1 (m • rationalKummerClass S E' hFull hdiv Pt) = riClass pkg r

/-- **It gives `CentralComparison pkg r`.** PROVED. -/
theorem CentralComparisonSel.toComparison {pkg : RingInstancePackage W} {r : RingInstance W}
    (h : CentralComparisonSel pkg r) : CentralComparison pkg r := by
  obtain ⟨E', hE', hD, S, hFull, hdiv, Z, Pt, m, hE, hcls⟩ := h
  refine ⟨E', hE', hD, S, hFull, hdiv, KummerCentral.toRealization Z, Pt, m, hE, ?_⟩
  convert hcls using 0

/-- **The stagewise (3.5) inputs with the central comparison by central Selmer complexes.**
Kind: definition. -/
structure Eq35StagewiseInputsSel (pkg : RingInstancePackage W) : Prop where
  central : ∀ r, CentralComparisonSel pkg r
  h46 : ∃ C₀ : ℤ, ∀ r, Eq46At W C₀ r (pkg.uprim r)
  hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, OuterPinnedNoGen pkg A

/-- They give `Eq35StagewiseInputs`. PROVED. -/
theorem Eq35StagewiseInputsSel.toInputs {pkg : RingInstancePackage W}
    (h : Eq35StagewiseInputsSel pkg) : Eq35StagewiseInputs pkg :=
  ⟨fun r => (h.central r).toComparison, h.h46, h.hreg, h.hout⟩

/-- The stagewise (3.5) leaf with the central comparison by central Selmer complexes.
Kind: definition. -/
def Eq35LeafStagewiseSel (W : WData ℓ) : Prop :=
  ∃ pkg : RingInstancePackage W, Eq35StagewiseInputsSel pkg

/-- **It gives the stagewise leaf `Eq35LeafStagewise`** (the Lemma 8.8 clause discharged from the
central Selmer data). PROVED. -/
theorem Eq35LeafStagewiseSel.toLeaf (h : Eq35LeafStagewiseSel W) : Eq35LeafStagewise W :=
  let ⟨pkg, hin⟩ := h
  ⟨pkg, hin.toInputs⟩

/-- It gives (3.5). PROVED. -/
theorem Eq35LeafStagewiseSel.toTarget (h : Eq35LeafStagewiseSel W) : Eq35Target W :=
  h.toLeaf.toTarget

end Eq35

/-! ### Clearing: (5.7c) at `t = 0` -/

section Clearing

open ZInQ.Contrib.OneProof.MsRetarget (oldFibre)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (FullCore)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)

/-- **The field `central` of the stagewise clearing data** ((5.7c) at `t = 0`, tex 5251–5353)
from central Selmer data for the central fibre of the augmented old complex. PROVED. -/
theorem clearingCentral_of_sel {ℓ : ℕ} (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic)
    {Qn : Type} [Fintype Qn] [DecidableEq Qn] {b dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) (K : Type) [Field K] [NumberField K]
    (Sk : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K Sk (curveOver ℓ K) (2 ^ n))
    (Z : KummerCentralK0 (oldFibre core) hE K Sk hFull) :
    Nonempty (CentralRealization (oldFibre core) (kummerK0 hE K Sk hFull)) :=
  ⟨Z.toRealization⟩

end Clearing

end ZInQ.Contrib.OneProof.Ms2CentralFibre
