import ZInQKernel.Contrib.CloudB3E2Norm.H20DictFields
import ZInQKernel.Contrib.OneProof.RC.BaseZeroAssembly.Boundary45
import ZInQKernel.Contrib.OneProof.BaseZeroLeaf.GaloisDescent
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.PointTransport
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.GaloisLayers

/-!
# One finite stage of the Heegner class at the base, from the anchored Heegner data

Manuscript `diophantine_zq.tex`: the point relations (4.1) (tex 2914–2936), the retained boundary
(4.5) and its use at the base (tex 3893–3920, 4330–4348). At the base `h = 1`, `d = 1`, for a
moving prime `r` split in `K`, (4.1) reads `Tr_{H_r/H_1} y_r = (a_r − σ_r − σ_r⁻¹) y_1`; the
specified point is `P = Tr_{H_1/K} y_1` (unaveraged) and the weighted point is
`W = Tr_{H_r/K} y_r`.

This file builds `SplitNormStage P` from an anchored datum `D` (`FullAnchor`) with its norm
relations `D.NormRelations` (the content of Cai–Chen–Liu, Trans. AMS 370 (2018), Theorem 2.15,
p. 3730, through the modular parametrization: UNREAD here, used only through its printed form).

## The fields of the stage

The ring class fields `H_n = ringClassField (conductorOrder K n)` live in `Kˢ`; the datum's fields
`D.H n ⊆ ℚ̄` are their images under `κ⁻¹ : K̄ ≃ ℚ̄` (field `FullAnchor.field`). The library has
no statement `H_1 ⊆ H_r`; the stage is therefore taken over the compositum `F_r = H_1 H_r ⊆ Kˢ`
(which is `H_r` once `H_1 ⊆ H_r`, `stageField_eq_of_le`). Nothing else changes: `F_r/K` is finite
abelian (`IsAbelianGalois.sup`), `Δ = Gal(F_r/K)`, `N = Gal(F_r/H_1)`.

## Contents (every declaration PROVED or a definition)

* `embQ`: `H ⊆ Kˢ ⊆ K̄ ≃ ℚ̄`; `anchorPt`: the point of `E(H_n)` read off `D.y n`.
* `anchorBasePoint`: the descended trace `P ∈ E(K)` of `y_1` over `Gal(H_1/K)`
  (`anchorBasePoint_spec`).
* `liftQ`: the element of `Gal(F_r/K)` induced by `g ∈ G_ℚ` fixing `K`; `relGal_bij`: `liftQ`
  is a bijection from `D.relGal 1 r` onto `N`.
* `splitNormStageOfAnchor`: the stage, with `hnorm` from the split clause of `D.NormRelations`.
* `splitNormStageOfAnchor_a`, `_y1`, `_yr`, `_frob`, `_W`, `_weightedPoint`: the pins
  (`a = a_r`, `y_1`, `y_r`, `σ|_{H_1}` is the Artin symbol of a prime above `r`,
  `W = Tr_{F_r/K} y_r`, `W = (a_r − 2) P`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Manuscript.RC.BaseZeroAssembly
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields NumberField
open WeierstrassCurve WeierstrassCurve.Affine IntermediateField

open Classical

variable {K : Type} [Field K] [NumberField K]

/-! ### The fields -/

variable (K) in
/-- The ring class field `H_n` of `ℤ + n𝒪_K`, inside `Kˢ`. Kind: definition. -/
abbrev ringField (n : ℕ) [NeZero n] : IntermediateField K (SeparableClosure K) :=
  ringClassField (conductorOrder K n)

variable (K) in
/-- The field of the stage at the moving conductor `r`: the compositum `H_1 H_r` (equal to `H_r`
when `H_1 ⊆ H_r`). Kind: definition. -/
abbrev stageField (r : ℕ) [NeZero r] : IntermediateField K (SeparableClosure K) :=
  ringField K 1 ⊔ ringField K r

variable (K) in
/-- **The inclusion `H_1 ⊆ H_r` of ring class fields** (definition of a statement the library does
not provide; NOT assumed anywhere: the stage is built over `H_1 H_r` instead). It is the
order-reversing behaviour of ring class fields in the conductor (Cox, *Primes of the Form
x² + ny²*, §9, UNREAD); through `globalClassField_orderReversing` it reduces to the inclusion of
the kernels of the ring-class quotients of `ℤ + r𝒪_K` and `ℤ + 𝒪_K`. -/
def RingClassOneLe (r : ℕ) [NeZero r] : Prop :=
  ringField K 1 ≤ ringField K r

/-- The stage field is `H_r` when `H_1 ⊆ H_r` (PROVED). -/
theorem stageField_eq_of_le (r : ℕ) [NeZero r] (h : RingClassOneLe K r) :
    stageField K r = ringField K r :=
  sup_eq_right.mpr h

variable (K) in
/-- `H_1 ⊆ F_r`. Kind: definition. -/
def incl1 (r : ℕ) [NeZero r] : ringField K 1 →ₐ[K] stageField K r :=
  inclusion le_sup_left

variable (K) in
/-- `H_r ⊆ F_r`. Kind: definition. -/
def inclr (r : ℕ) [NeZero r] : ringField K r →ₐ[K] stageField K r :=
  inclusion le_sup_right

/-- The embedding `L ⊆ Kˢ ⊆ K̄ ≃ ℚ̄` of a layer into `ℚ̄`. Kind: definition. -/
def embQ (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) (L : IntermediateField K (SeparableClosure K)) :
    L →ₐ[ℚ] Qbar :=
  κ.symm.toAlgHom.comp
    (((separableClosure K (AlgebraicClosure K)).val.comp L.val).restrictScalars ℚ)

theorem embQ_apply (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K)
    (L : IntermediateField K (SeparableClosure K)) (z : L) :
    embQ κ L z = κ.symm (sepIncl K (z : SeparableClosure K)) := rfl

theorem embQ_injective (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K)
    (L : IntermediateField K (SeparableClosure K)) : Function.Injective (embQ κ L) :=
  (embQ κ L).toRingHom.injective

theorem embQ_inclusion (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K)
    {L L' : IntermediateField K (SeparableClosure K)} (h : L ≤ L') (z : L) :
    embQ κ L' (inclusion h z) = embQ κ L z := rfl

/-! ### The datum's fields are the ring class fields -/

section Datum

variable {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

/-- The image of `H_n` lies in `D.H n` (PROVED from `FullAnchor.field`). -/
theorem embQ_mem (hA : FullAnchor E K p ι κ D) (n : ℕ) [NeZero n]
    (hcop : Nat.Coprime n (D.N * D.DK.natAbs)) (z : ringField K n) :
    embQ κ (ringField K n) z ∈ D.H n := by
  rw [hA.field n hcop, embQ_apply, AlgEquiv.apply_symm_apply]
  exact ⟨z, z.2, rfl⟩

/-- Every element of `D.H n` is in the image of `H_n` (PROVED from `FullAnchor.field`). -/
theorem exists_embQ_eq (hA : FullAnchor E K p ι κ D) (n : ℕ) [NeZero n]
    (hcop : Nat.Coprime n (D.N * D.DK.natAbs)) {x : Qbar} (hx : x ∈ D.H n) :
    ∃ z : ringField K n, embQ κ (ringField K n) z = x := by
  obtain ⟨w, hw, hwx⟩ := (hA.field n hcop x).1 hx
  refine ⟨⟨w, hw⟩, ?_⟩
  rw [embQ_apply]
  exact (congrArg κ.symm hwx).trans (κ.symm_apply_apply x)

/-- **The Heegner point `y_n` comes from `E(H_n)`** (PROVED from the anchor's coordinates and
`FullAnchor.field`). -/
theorem exists_anchorPt (hA : FullAnchor E K p ι κ D) (n : ℕ) [NeZero n]
    (hcop : Nat.Coprime n (D.N * D.DK.natAbs)) :
    ∃ Y : (E.baseChange (ringField K n)).toAffine.Point,
      Point.map (W' := E.toAffine) (embQ κ (ringField K n)) Y = D.y n := by
  obtain ⟨Y', hY'⟩ := anchor_coords hA.anchor (Nat.pos_of_ne_zero (NeZero.ne n)) hcop
  obtain ⟨Y, hY⟩ := exists_map_eq_map E (D.H n).val (embQ κ (ringField K n))
    (embQ_injective κ _) (fun x => exists_embQ_eq hA n hcop x.2) Y'
  exact ⟨Y, hY.trans hY'⟩

/-- **The point `y_n ∈ E(H_n)`** (definition: the point of `E(H_n)` whose image in `E(ℚ̄)` is
`D.y n`; unique, `embQ` being injective). -/
def anchorPt (hA : FullAnchor E K p ι κ D) (n : ℕ) [NeZero n]
    (hcop : Nat.Coprime n (D.N * D.DK.natAbs)) : (E.baseChange (ringField K n)).toAffine.Point :=
  Classical.choose (exists_anchorPt hA n hcop)

theorem anchorPt_spec (hA : FullAnchor E K p ι κ D) (n : ℕ) [NeZero n]
    (hcop : Nat.Coprime n (D.N * D.DK.natAbs)) :
    Point.map (W' := E.toAffine) (embQ κ (ringField K n)) (anchorPt hA n hcop) = D.y n :=
  Classical.choose_spec (exists_anchorPt hA n hcop)

/-- **The specified point `P = Tr_{H_1/K} y_1 ∈ E(K)`** (tex 4345–4346, the unaveraged
ring-class point `b₁`): the descended trace of `y_1` over `Gal(H_1/K)` (Galois descent,
`exists_baseChange_eq_trace`). Kind: definition. -/
def anchorBasePoint (hA : FullAnchor E K p ι κ D) : (E.baseChange K).toAffine.Point :=
  Classical.choose (ZInQ.Manuscript.RC.BaseZeroLeaf.exists_baseChange_eq_trace E (K := K)
    (H := ringField K 1) (anchorPt hA 1 (Nat.coprime_one_left _)))

/-- **The defining property of the specified point** (PROVED): its base change to `H_1` is
`Σ_{ρ ∈ Gal(H_1/K)} ρ y_1`. -/
theorem anchorBasePoint_spec (hA : FullAnchor E K p ι κ D) :
    Point.baseChange K (ringField K 1) (anchorBasePoint hA) =
      ∑ ρ : ringField K 1 ≃ₐ[K] ringField K 1,
        Point.map (W' := E.toAffine) (ρ.toAlgHom.restrictScalars ℚ)
          (anchorPt hA 1 (Nat.coprime_one_left _)) :=
  Classical.choose_spec (ZInQ.Manuscript.RC.BaseZeroLeaf.exists_baseChange_eq_trace E (K := K)
    (H := ringField K 1) (anchorPt hA 1 (Nat.coprime_one_left _)))

end Datum

/-! ### `G_ℚ` versus `Gal(L/K)` -/

section Transport

variable (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K)

/-- `g ∈ G_ℚ` fixes (the image of) `K`. Kind: definition. -/
def FixesK (g : GalQ) : Prop :=
  ∀ a : K, g (κ.symm (algebraMap K (AlgebraicClosure K) a)) =
    κ.symm (algebraMap K (AlgebraicClosure K) a)

/-- **`g ∈ G_ℚ` fixing `K` induces an element of `Gal(L/K)`** on every normal layer (PROVED). -/
theorem exists_intertwine (L : IntermediateField K (SeparableClosure K)) [Normal K L] (g : GalQ)
    (hg : FixesK κ g) : ∃ σ : L ≃ₐ[K] L, ∀ z, g (embQ κ L z) = embQ κ L (σ z) := by
  have hK : ∀ a : K, κ (g (κ.symm (algebraMap K _ a))) = algebraMap K _ a := fun a => by
    rw [hg a, AlgEquiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := exists_restrict L (transportK κ g hK)
  refine ⟨σ, fun z => ?_⟩
  rw [embQ_apply, embQ_apply, sepIncl, sepIncl, hσ, transportK_apply, AlgEquiv.symm_apply_apply]

/-- **Every element of `Gal(L/K)` comes from some `g ∈ G_ℚ` fixing `K`** (PROVED). -/
theorem exists_galQ (L : IntermediateField K (SeparableClosure K)) (σ : L ≃ₐ[K] L) :
    ∃ g : GalQ, FixesK κ g ∧ ∀ z, g (embQ κ L z) = embQ κ L (σ z) := by
  obtain ⟨χ, hχ⟩ := exists_extend L σ
  refine ⟨transportQ κ χ, fun a => κ.injective ?_, fun z => κ.injective ?_⟩
  · rw [transportQ_apply, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
  · rw [transportQ_apply, embQ_apply, embQ_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, sepIncl, sepIncl, hχ]

/-- The induced element of `Gal(L/K)`. Kind: definition. -/
def liftQ (L : IntermediateField K (SeparableClosure K)) [Normal K L] (g : GalQ)
    (hg : FixesK κ g) : L ≃ₐ[K] L :=
  Classical.choose (exists_intertwine κ L g hg)

theorem liftQ_spec (L : IntermediateField K (SeparableClosure K)) [Normal K L] (g : GalQ)
    (hg : FixesK κ g) (z : L) : g (embQ κ L z) = embQ κ L (liftQ κ L g hg z) :=
  Classical.choose_spec (exists_intertwine κ L g hg) z

/-- Intertwining passes to inverses (PROVED). -/
theorem intertwine_inv (L : IntermediateField K (SeparableClosure K)) (g : GalQ) (σ : L ≃ₐ[K] L)
    (h : ∀ z, g (embQ κ L z) = embQ κ L (σ z)) (z : L) :
    g⁻¹ (embQ κ L z) = embQ κ L (σ⁻¹ z) := by
  have h1 : g (embQ κ L (σ⁻¹ z)) = embQ κ L z := by
    rw [h]
    congr 1
    exact σ.apply_symm_apply z
  rw [← h1]
  exact g.symm_apply_apply _

/-- **The actions on points agree** (PROVED): `g (ι Y) = ι (σ Y)` for intertwined `g`, `σ`. -/
theorem map_embQ_galAct (E : WeierstrassCurve ℚ) (L : IntermediateField K (SeparableClosure K))
    (g : GalQ) (σ : L ≃ₐ[K] L) (h : ∀ z, g (embQ κ L z) = embQ κ L (σ z))
    (Y : (E.baseChange L).toAffine.Point) :
    Point.map (W' := E.toAffine) (g : Qbar →ₐ[ℚ] Qbar)
        (Point.map (W' := E.toAffine) (embQ κ L) Y) =
      Point.map (W' := E.toAffine) (embQ κ L) (galAct E σ Y) :=
  map_map_eq_of_comp E (embQ κ L) (g : Qbar →ₐ[ℚ] Qbar) (σ.toAlgHom.restrictScalars ℚ) (embQ κ L)
    h Y

end Transport

/-! ### Restriction to `H_1` and its lifts -/

section Restrict

variable (K) in
/-- **`N = Gal(F_r/H_1)`**: the elements of `Gal(F_r/K)` fixing `H_1`. Kind: definition. -/
def baseSubgroup (r : ℕ) [NeZero r] : Subgroup (stageField K r ≃ₐ[K] stageField K r) where
  carrier := {σ | ∀ z : ringField K 1, σ (incl1 K r z) = incl1 K r z}
  mul_mem' {σ τ} hσ hτ z := by
    change σ (τ (incl1 K r z)) = _
    rw [hτ z, hσ z]
  one_mem' _ := rfl
  inv_mem' {σ} hσ z := by
    change σ.symm (incl1 K r z) = _
    rw [AlgEquiv.symm_apply_eq, hσ z]

theorem mem_baseSubgroup {r : ℕ} [NeZero r] (σ : stageField K r ≃ₐ[K] stageField K r) :
    σ ∈ baseSubgroup K r ↔ ∀ z : ringField K 1, σ (incl1 K r z) = incl1 K r z := Iff.rfl

theorem incl1_injective (r : ℕ) [NeZero r] : Function.Injective (incl1 K r) :=
  (incl1 K r).toRingHom.injective

/-- Restriction `Gal(F_r/K) → Gal(H_1/K)` (PROVED existence). -/
theorem exists_res1 (r : ℕ) [NeZero r] (σ : stageField K r ≃ₐ[K] stageField K r) :
    ∃ ρ : ringField K 1 ≃ₐ[K] ringField K 1, ∀ z, σ (incl1 K r z) = incl1 K r (ρ z) := by
  obtain ⟨χ, hχ⟩ := exists_extend (stageField K r) σ
  obtain ⟨ρ, hρ⟩ := exists_restrict (ringField K 1) χ
  refine ⟨ρ, fun z => Subtype.ext (Subtype.ext ?_)⟩
  have h1 := hχ (incl1 K r z)
  change ((σ (incl1 K r z) : SeparableClosure K) : AlgebraicClosure K) =
    ((ρ z : SeparableClosure K) : AlgebraicClosure K)
  rw [← h1, hρ]
  rfl

/-- Lifting `Gal(H_1/K) → Gal(F_r/K)` (PROVED existence). -/
theorem exists_lift1 (r : ℕ) [NeZero r] (ρ : ringField K 1 ≃ₐ[K] ringField K 1) :
    ∃ σ : stageField K r ≃ₐ[K] stageField K r, ∀ z, σ (incl1 K r z) = incl1 K r (ρ z) := by
  obtain ⟨χ, hχ⟩ := exists_extend (ringField K 1) ρ
  obtain ⟨σ, hσ⟩ := exists_restrict (stageField K r) χ
  refine ⟨σ, fun z => Subtype.ext (Subtype.ext ?_)⟩
  change ((σ (incl1 K r z) : SeparableClosure K) : AlgebraicClosure K) =
    ((ρ z : SeparableClosure K) : AlgebraicClosure K)
  rw [hσ, ← hχ]
  rfl

variable (K) in
/-- The restriction. Kind: definition. -/
def res1 (r : ℕ) [NeZero r] (σ : stageField K r ≃ₐ[K] stageField K r) :
    ringField K 1 ≃ₐ[K] ringField K 1 :=
  Classical.choose (exists_res1 r σ)

theorem res1_spec (r : ℕ) [NeZero r] (σ : stageField K r ≃ₐ[K] stageField K r) (z) :
    σ (incl1 K r z) = incl1 K r (res1 K r σ z) :=
  Classical.choose_spec (exists_res1 r σ) z

variable (K) in
/-- The chosen lift (one lift of each element of `Gal(H_1/K)`). Kind: definition. -/
def lift1 (r : ℕ) [NeZero r] (ρ : ringField K 1 ≃ₐ[K] ringField K 1) :
    stageField K r ≃ₐ[K] stageField K r :=
  Classical.choose (exists_lift1 r ρ)

theorem lift1_spec (r : ℕ) [NeZero r] (ρ : ringField K 1 ≃ₐ[K] ringField K 1) (z) :
    lift1 K r ρ (incl1 K r z) = incl1 K r (ρ z) :=
  Classical.choose_spec (exists_lift1 r ρ) z

theorem lift1_injective (r : ℕ) [NeZero r] : Function.Injective (lift1 K r) := by
  intro ρ ρ' h
  refine AlgEquiv.ext fun z => ?_
  have h1 := lift1_spec r ρ z
  rw [h, lift1_spec] at h1
  exact incl1_injective r h1.symm

/-- **The lifts form a transversal of `N`** (PROVED). -/
theorem lift1_transversal (r : ℕ) [NeZero r] (δ : stageField K r ≃ₐ[K] stageField K r) :
    ∃! t, t ∈ Finset.univ.image (lift1 K r) ∧ t⁻¹ * δ ∈ baseSubgroup K r := by
  refine ⟨lift1 K r (res1 K r δ), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z => ?_⟩,
    ?_⟩
  · change (lift1 K r (res1 K r δ)).symm (δ (incl1 K r z)) = _
    rw [AlgEquiv.symm_apply_eq, res1_spec, lift1_spec]
  · rintro t ⟨ht, hN⟩
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp ht
    congr 1
    refine AlgEquiv.ext fun z => ?_
    have h1 := hN z
    change (lift1 K r ρ).symm (δ (incl1 K r z)) = _ at h1
    rw [AlgEquiv.symm_apply_eq, res1_spec, lift1_spec] at h1
    exact (incl1_injective r h1).symm

end Restrict

/-! ### The commutative group `Gal(F_r/K)` -/

variable (K) in
/-- `Gal(F_r/K)` is commutative (`F_r/K` abelian, `IsAbelianGalois.sup`). Kind: definition. -/
abbrev stageCommGroup (r : ℕ) [NeZero r] : CommGroup (stageField K r ≃ₐ[K] stageField K r) :=
  { (inferInstance : Group (stageField K r ≃ₐ[K] stageField K r)) with
    mul_comm := fun a b =>
      (IsMulCommutative.is_comm (M := stageField K r ≃ₐ[K] stageField K r)).comm a b }

end ZInQ.Contrib.OneProof.MsHeegnerStages
