import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroAnchored
import ZInQKernel.Contrib.OneProof.RC.Height.ArtinG2

/-!
# Base zero over a pinned package from the anchored stages

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376), with the retained
boundary (4.5) (tex 3895–3921) and the conductor-one Heegner data (tex 4330–4346, 2914–2936).

The field `base_zero : BaseZeroLeafGS pkg` asks, for every final family, a `BaseZeroModelGS`.
The lane's anchored model `BaseZeroModelGA` gives one (`BaseZeroModelGA.toGS`). Here two of the
anchored model's fields are discharged from smaller facts:

* `heegner` (the conductor-one Heegner data of the anchored trace `anchorBasePoint`) is PROVED
  from the anchor itself (`pkg2_heegnerDataSqrt_of_anchor`): the newform data of the anchor's
  parametrization, the anchored Heegner form (`exists_anchored_form`), the point `y_1`
  (`anchorPt_spec`) and the trace (`anchorBasePoint_spec`), given the field facts of `K`;
* `hu` (the unit factor `u_1 = 1`) is PROVED from `[K : ℚ] = 2` and `disc K < −4`
  (`cclUnitFactor_eq_one_of_discr_lt`);
* the field facts of the package's field `C.K` are PROVED from the pin `C.K ≃ ℚ(√k)`
  (`GenuineSelmerPackageK.field_facts`) and the arithmetic of the final `k` (`k < 0` squarefree,
  `k ≡ 1 (mod 8)`), except the splitting of the primes of `2N`, which is the isolated interface
  gap `pkg2Gap_split` (the lane proves it for the object `SqrtField k`, not for `C.K`).

Contents:

* `pkg2_base_zero_of_GA` (PROVED): `BaseZeroLeafGA pkg → BaseZeroLeafGS pkg`;
* `Pkg2FieldInputs`, `pkg2Gap_split` (definitions); `pkg2_discr`, `pkg2_discr_lt`,
  `pkg2_finrank`, `pkg2_sqrt`, `pkg2_totallyComplex` (PROVED);
* `pkg2_heegnerDataSqrt_of_anchor`, `pkg2_heegner`, `pkg2_hu` (PROVED);
* `Pkg2AnchoredInputs pkg hF hu` (data): the anchored model without `heegner`;
  `Pkg2AnchoredInputs.toGA` (definition);
* `Pkg2BaseZeroInputs pkg` (data) and **`pkg2_base_zero`** (PROVED): the field from them.

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open Matrix Filter NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST
  ZInQ.Contrib.OneProof.GenuineSelmerB ZInQ.Contrib.OneProof.GenuineSelmerW
  ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3E2.NormCochain
  ZInQ.Contrib.OneProof.MsHeegnerStages TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Manuscript.RC.Limits (ulimVec)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open Classical

/-! ### The conductor-one Heegner data of the anchored point -/

/-- **The conductor-one Heegner data of the anchored trace** (tex 4330–4346, 2914–2936):
the newform data are those of the anchor's parametrization `cp`, the Heegner form is the anchored
one (`exists_anchored_form`), the embedding is `emb ∘ embQ`, the point is `y_1` (`anchorPt_spec`)
and the trace is `anchorBasePoint_spec`. PROVED from the displayed field facts of `K`. -/
theorem pkg2_heegnerDataSqrt_of_anchor {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {K : Type} [Field K]
    [NumberField K] {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData (Ecurve ℓ)}
    (hA : FullAnchor (Ecurve ℓ) K cp emb κ D) (k : ℚ) (hK2 : Module.finrank ℚ K = 2)
    (hKc : IsTotallyComplex K) (hD : discr K < -4)
    (hsplit : ∀ p : ℕ, p.Prime → p ∣ newformLevel (Ecurve ℓ) → SplitsIn K p)
    (h2 : SplitsIn K 2) (t : K) (ht : t ∉ (algebraMap ℚ K).range)
    (htk : t ^ 2 = algebraMap ℚ K k) :
    HeegnerDataSqrt (Ecurve ℓ) hE k K (anchorBasePoint hA) := by
  obtain ⟨A₀, B₀, C₀, hH, h₀⟩ := exists_anchored_form hA
  refine ⟨cp.f, cp.hf, cp.Lat, cp.hLat, cp.hCM, cp.κ, cp.hκ, hK2, hKc, by omega, by omega,
    hsplit, A₀, B₀, C₀, hH, emb.comp (embQ κ (ringField K 1)),
    anchorPt hA 1 (Nat.coprime_one_left _), ?_, anchorBasePoint_spec hA, h2, t, ht, htk⟩
  rw [← Point.map_map, anchorPt_spec]
  exact h₀

/-! ### The field facts of the package's field -/

/-- **The arithmetic of the final `k`** (tex 2720, 2747–2781): `k < 0`, squarefree,
`k ≡ 1 (mod 4)`, and a unit square at every prime of `2N` (the hypotheses of `sqrtField_facts`;
the fields `hk0`, `hksq`, `hk4`, `hk2N` of an odd instance). Kind: definition (data, a `Prop`). -/
structure Pkg2FieldInputs {ℓ : ℕ} (W : WData ℓ) : Prop where
  hk0 : W.toRCData.kfin < 0
  hksq : Squarefree W.toRCData.kfin
  hk4 : W.toRCData.kfin % 4 = 1
  hk2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → UnitSquareAt p W.toRCData.kfin

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Interface gap: splitting in the package's field** (tex 2720, 4330–4346). The lane proves
that the primes of `2N` split in the object `SqrtField k` (`sqrtField_facts`, through the integral
element `θ = (1 + √k)/2` of `SqrtField k`); `HeegnerDataSqrt` over the package asks it for the
package's field `C.K`, which is only pinned to `QuadraticField k` (`pkg.pin`). Kind: definition of
the missing bridge (NOT assumed anywhere but as a hypothesis). -/
def pkg2Gap_split (pkg : GenuineSelmerPackageK W) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → UnitSquareAt p W.toRCData.kfin) →
    ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → SplitsIn pkg.C.K p

/-- `disc C.K = k` (PROVED from the pin and `Companion.discr_eq_of_sq`). -/
theorem pkg2_discr (pkg : GenuineSelmerPackageK W) (h : Pkg2FieldInputs W) :
    discr pkg.C.K = W.toRCData.kfin := by
  obtain ⟨α, hK2, hα, -⟩ := pkg.field_facts h.hk0
  exact Companion.discr_eq_of_sq hK2 h.hksq h.hk4 (by have := h.hk0; omega) hα

/-- `disc C.K < −4` (PROVED: `disc C.K = k`, `k ≡ 1 (mod 8)` from the unit square at `2`). -/
theorem pkg2_discr_lt (pkg : GenuineSelmerPackageK W) (h : Pkg2FieldInputs W) :
    discr pkg.C.K < -4 := by
  rw [pkg2_discr pkg h]
  have h8 := (h.hk2N 2 Nat.prime_two (dvd_mul_right 2 _)).2.1 rfl
  have := h.hk0
  omega

/-- `[C.K : ℚ] = 2` (PROVED from the pin). -/
theorem pkg2_finrank (pkg : GenuineSelmerPackageK W) (h : Pkg2FieldInputs W) :
    Module.finrank ℚ pkg.C.K = 2 :=
  (pkg.field_facts h.hk0).choose_spec.1

/-- A square root `t ∈ C.K \ ℚ` of `k` (PROVED from the pin). -/
theorem pkg2_sqrt (pkg : GenuineSelmerPackageK W) (h : Pkg2FieldInputs W) :
    ∃ t : pkg.C.K, t ∉ (algebraMap ℚ pkg.C.K).range ∧
      t ^ 2 = algebraMap ℚ pkg.C.K (W.toRCData.kfin : ℚ) := by
  obtain ⟨α, -, hα, hsq⟩ := pkg.field_facts h.hk0
  have hα' : α ^ 2 = algebraMap ℚ pkg.C.K (W.toRCData.kfin : ℚ) := by
    rw [hα, map_intCast]
  refine ⟨α, ?_, hα'⟩
  rintro ⟨r, rfl⟩
  rw [← map_pow] at hα'
  exact hsq ⟨r, by rw [← (algebraMap ℚ pkg.C.K).injective hα', sq]⟩

/-- `C.K` is totally complex (PROVED: it contains a square root of `k < 0`). -/
theorem pkg2_totallyComplex (pkg : GenuineSelmerPackageK W) (h : Pkg2FieldInputs W) :
    IsTotallyComplex pkg.C.K := by
  obtain ⟨t, -, ht⟩ := pkg2_sqrt pkg h
  exact NumberField.isTotallyComplex_of_sq_ratCast_of_neg ht (by exact_mod_cast h.hk0)

/-- **The unit factor `u_1 = 1`** for the package's field (tex 2920–2922; PROVED by
`cclUnitFactor_eq_one_of_discr_lt`). -/
theorem pkg2_hu (pkg : GenuineSelmerPackageK W) (h : Pkg2FieldInputs W) :
    cclUnitFactor pkg.C.K 1 = 1 :=
  cclUnitFactor_eq_one_of_discr_lt (pkg2_finrank pkg h) (pkg2_discr_lt pkg h)

/-- **The conductor-one Heegner data of the anchored trace over the package's field**
(tex 4330–4346). PROVED from the field inputs and the splitting bridge. -/
theorem pkg2_heegner (pkg : GenuineSelmerPackageK W) (h : Pkg2FieldInputs W)
    (hgap : pkg2Gap_split pkg) {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K} {D : HeegnerPointData (Ecurve ℓ)}
    (hA : FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ D) :
    HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K (anchorBasePoint hA) := by
  obtain ⟨t, ht, htk⟩ := pkg2_sqrt pkg h
  have hs := hgap h.hk2N
  exact pkg2_heegnerDataSqrt_of_anchor hA _ (pkg2_finrank pkg h) (pkg2_totallyComplex pkg h)
    (pkg2_discr_lt pkg h) (fun p hp hpN => hs p hp (dvd_mul_of_dvd_right hpN 2))
    (hs 2 Nat.prime_two (dvd_mul_right 2 _)) t ht htk

/-! ### The anchored model without its Heegner data -/

/-- **The anchored base-zero inputs over the pinned package** (tex 4330–4376, 3895–3921,
2914–2936): the fields of `BaseZeroModelGA` at a given unit-factor proof `hu`, without the
Heegner data (supplied by `pkg2_heegner`). Kind: definition (data). -/
structure Pkg2AnchoredInputs (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hu : cclUnitFactor pkg.C.K 1 = 1) : Type 1 where
  /-- the modular parametrization data of the anchor -/
  cp : CSTParam (Ecurve ℓ)
  /-- the complex embedding of the anchor -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the identification of the algebraic closures -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  /-- PRINT: Cai–Chen–Liu, Thm 2.15, through the parametrization with the full anchor -/
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)
  /-- the moving primes are outside `6 N D_K` (tex 2920–2921) -/
  hr6 : ∀ s, ¬ (pkg.fam Co Ce F hF).Ψ.r s ∣
    6 * CST.newformLevel (Ecurve ℓ) * (discr pkg.C.K).natAbs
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

/-- **The anchored model from the inputs and the Heegner data** (definition). -/
def Pkg2AnchoredInputs.toGA {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {hu : cclUnitFactor pkg.C.K 1 = 1}
    (I : Pkg2AnchoredInputs pkg hF hu)
    (heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K
      (anchorBasePoint (printDatum_anchor I.print hu))) :
    BaseZeroModelGA pkg hF where
  cp := I.cp
  emb := I.emb
  κ := I.κ
  print := I.print
  hu := hu
  heegner := heegner
  hr6 := I.hr6
  hrs := I.hrs
  S := I.S
  hFull := I.hFull
  hdiv := I.hdiv
  central := I.central
  iota := I.iota
  hcyc := I.hcyc
  hiota := I.hiota
  L := I.L
  hL := I.hL
  fibre := I.fibre
  hS := I.hS
  hkappa := I.hkappa

/-! ### The field `base_zero` -/

/-- **The field from the anchored leaf** (PROVED: `BaseZeroModelGA.toGS`). -/
theorem pkg2_base_zero_of_GA {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGA pkg) :
    BaseZeroLeafGS pkg := fun hSel hk Co Ce F hF =>
  (h hSel hk Co Ce F hF).map BaseZeroModelGA.toGS

/-- **The inputs of the field `base_zero`** (tex 4330–4376): the arithmetic of the final `k`, the
splitting bridge, and, for every final family, the anchored inputs at the proved unit factor.
Kind: definition (data). -/
structure Pkg2BaseZeroInputs (pkg : GenuineSelmerPackageK W) : Type 1 where
  /-- the arithmetic of the final `k` -/
  field : Pkg2FieldInputs W
  /-- the splitting bridge for the package's field -/
  split : pkg2Gap_split pkg
  /-- the anchored inputs at every final family -/
  anchored : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (Pkg2AnchoredInputs pkg hF (pkg2_hu pkg field))

/-- **The field `base_zero : BaseZeroLeafGS pkg`** (tex 4330–4376). PROVED from the inputs:
the Heegner data by `pkg2_heegner`, the unit factor by `pkg2_hu`, then
`BaseZeroModelGA.toGS`. -/
theorem pkg2_base_zero {pkg : GenuineSelmerPackageK W} (I : Pkg2BaseZeroInputs pkg) :
    BaseZeroLeafGS pkg :=
  pkg2_base_zero_of_GA fun hSel hk Co Ce F hF =>
    (I.anchored hSel hk Co Ce F hF).map fun A =>
      A.toGA (pkg2_heegner pkg I.field I.split (printDatum_anchor A.print _))

end ZInQ.Contrib.OneProof.Ms2Final
