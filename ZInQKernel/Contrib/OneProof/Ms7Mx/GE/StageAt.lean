import ZInQKernel.Contrib.OneProof.MsHeegnerStages.StageOfAnchor
import ZInQKernel.Contrib.CloudB3E2Norm.H20PresClassOf

/-!
# G-E, E4.2: the split-norm stage at `(h, r)`

Manuscript `diophantine_zq.tex`, (4.1) at `(d, q) = (h, r)` (tex 2914–2936) and its use at an
address with active primes (tex 3912–3916: `m_i = a_{r_i} − 2χ_h(r_i)`).

Main's `MsHeegnerStages.SplitStage` / `StageOfAnchor` build the stage at `(1, r)` over
`H_1 H_r`. This file builds the stage at `(h, r)` over `F = H_h H_{hr}` (`stageFieldAt`), with
`N = Gal(F/H_h)`, lifts `T` of `Gal(H_h/K)`, the anchored points `y_h`, `y_{hr}` and the Frobenius
of `D.frob h r`. Its norm relation is main's `hnorm_of_normRelations_on` (the split clause of the
norm relations, through a transport on the image of `E(F)` in `E(ℚ̄)`).

* `stageFieldAt`, `inclh`, `inclhr`, `baseSubgroupAt`, `resh`, `lifth` (definitions);
  `lifth_transversal` (PROVED); `stageCommGroupAt` (definition);
* `stageYh`, `stageYhr` (definitions), `embQ_stageYh`, `embQ_stageYhr`, `stageYh_fixed` (PROVED);
* `relGal_fixesK_at`, `frob_fixesK_at`, `relGal_liftQ_mem_at`, `relGal_liftQ_inj_at`,
  `relGal_liftQ_surj_at` (PROVED); `stageFrobAt` (definition);
* `imgF`, `jF`, `relGalEquivN`, `botT`, `botE` (definitions); `transportOn_at` (PROVED: main's
  `HeegnerTransportOn` at `(c, r)`), `sum_botT_pt` (PROVED);
* **`stage_hnorm_at`** (PROVED): `Σ_{n ∈ N} n y_{hr} = a_r y_h − σ y_h − σ⁻¹ y_h` in `E(F)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Manuscript.RC.BaseZeroAssembly
open ZInQ.Contrib.OneProof.MsHeegnerStages
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields NumberField
open WeierstrassCurve WeierstrassCurve.Affine IntermediateField

open Classical

variable {K : Type} [Field K] [NumberField K]

/-! ### The fields -/

variable (K) in
/-- The field of the stage at `(c, r)`: the compositum `H_c H_{cr}`. Kind: definition. -/
abbrev stageFieldAt (c r : ℕ) [NeZero c] [NeZero r] : IntermediateField K (SeparableClosure K) :=
  ringField K c ⊔ ringField K (c * r)

variable (K) in
/-- `H_c ⊆ F`. Kind: definition. -/
def inclh (c r : ℕ) [NeZero c] [NeZero r] : ringField K c →ₐ[K] stageFieldAt K c r :=
  inclusion le_sup_left

variable (K) in
/-- `H_{cr} ⊆ F`. Kind: definition. -/
def inclhr (c r : ℕ) [NeZero c] [NeZero r] : ringField K (c * r) →ₐ[K] stageFieldAt K c r :=
  inclusion le_sup_right

/-! ### Restriction to `H_c` and its lifts -/

section Restrict

variable (K) in
/-- **`N = Gal(F/H_c)`**. Kind: definition. -/
def baseSubgroupAt (c r : ℕ) [NeZero c] [NeZero r] :
    Subgroup (stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) where
  carrier := {σ | ∀ z : ringField K c, σ (inclh K c r z) = inclh K c r z}
  mul_mem' {σ τ} hσ hτ z := by
    change σ (τ (inclh K c r z)) = _
    rw [hτ z, hσ z]
  one_mem' _ := rfl
  inv_mem' {σ} hσ z := by
    change σ.symm (inclh K c r z) = _
    rw [AlgEquiv.symm_apply_eq, hσ z]

theorem inclh_injective (c r : ℕ) [NeZero c] [NeZero r] : Function.Injective (inclh K c r) :=
  (inclh K c r).toRingHom.injective

/-- Restriction `Gal(F/K) → Gal(H_c/K)` (PROVED existence). -/
theorem exists_resh (c r : ℕ) [NeZero c] [NeZero r]
    (σ : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) :
    ∃ ρ : ringField K c ≃ₐ[K] ringField K c, ∀ z, σ (inclh K c r z) = inclh K c r (ρ z) := by
  obtain ⟨χ, hχ⟩ := exists_extend (stageFieldAt K c r) σ
  obtain ⟨ρ, hρ⟩ := exists_restrict (ringField K c) χ
  refine ⟨ρ, fun z => Subtype.ext (Subtype.ext ?_)⟩
  have h1 := hχ (inclh K c r z)
  change ((σ (inclh K c r z) : SeparableClosure K) : AlgebraicClosure K) =
    ((ρ z : SeparableClosure K) : AlgebraicClosure K)
  rw [← h1, hρ]
  rfl

/-- Lifting `Gal(H_c/K) → Gal(F/K)` (PROVED existence). -/
theorem exists_lifth (c r : ℕ) [NeZero c] [NeZero r] (ρ : ringField K c ≃ₐ[K] ringField K c) :
    ∃ σ : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r,
      ∀ z, σ (inclh K c r z) = inclh K c r (ρ z) := by
  obtain ⟨χ, hχ⟩ := exists_extend (ringField K c) ρ
  obtain ⟨σ, hσ⟩ := exists_restrict (stageFieldAt K c r) χ
  refine ⟨σ, fun z => Subtype.ext (Subtype.ext ?_)⟩
  change ((σ (inclh K c r z) : SeparableClosure K) : AlgebraicClosure K) =
    ((ρ z : SeparableClosure K) : AlgebraicClosure K)
  rw [hσ, ← hχ]
  rfl

variable (K) in
/-- The restriction. Kind: definition. -/
def resh (c r : ℕ) [NeZero c] [NeZero r] (σ : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) :
    ringField K c ≃ₐ[K] ringField K c :=
  Classical.choose (exists_resh c r σ)

theorem resh_spec (c r : ℕ) [NeZero c] [NeZero r]
    (σ : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) (z) :
    σ (inclh K c r z) = inclh K c r (resh K c r σ z) :=
  Classical.choose_spec (exists_resh c r σ) z

variable (K) in
/-- The chosen lift. Kind: definition. -/
def lifth (c r : ℕ) [NeZero c] [NeZero r] (ρ : ringField K c ≃ₐ[K] ringField K c) :
    stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r :=
  Classical.choose (exists_lifth c r ρ)

theorem lifth_spec (c r : ℕ) [NeZero c] [NeZero r] (ρ : ringField K c ≃ₐ[K] ringField K c) (z) :
    lifth K c r ρ (inclh K c r z) = inclh K c r (ρ z) :=
  Classical.choose_spec (exists_lifth c r ρ) z

theorem lifth_injective (c r : ℕ) [NeZero c] [NeZero r] : Function.Injective (lifth K c r) := by
  intro ρ ρ' h
  refine AlgEquiv.ext fun z => ?_
  have h1 := lifth_spec c r ρ z
  rw [h, lifth_spec] at h1
  exact inclh_injective c r h1.symm

/-- **The lifts form a transversal of `N`** (PROVED). -/
theorem lifth_transversal (c r : ℕ) [NeZero c] [NeZero r]
    (δ : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) :
    ∃! t, t ∈ Finset.univ.image (lifth K c r) ∧ t⁻¹ * δ ∈ baseSubgroupAt K c r := by
  refine ⟨lifth K c r (resh K c r δ), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z => ?_⟩,
    ?_⟩
  · change (lifth K c r (resh K c r δ)).symm (δ (inclh K c r z)) = _
    rw [AlgEquiv.symm_apply_eq, resh_spec, lifth_spec]
  · rintro t ⟨ht, hN⟩
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp ht
    congr 1
    refine AlgEquiv.ext fun z => ?_
    have h1 := hN z
    change (lifth K c r ρ).symm (δ (inclh K c r z)) = _ at h1
    rw [AlgEquiv.symm_apply_eq, resh_spec, lifth_spec] at h1
    exact (inclh_injective c r h1).symm

end Restrict

variable (K) in
/-- `Gal(F/K)` is commutative. Kind: definition. -/
abbrev stageCommGroupAt (c r : ℕ) [NeZero c] [NeZero r] :
    CommGroup (stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) :=
  { (inferInstance : Group (stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r)) with
    mul_comm := fun a b =>
      (IsMulCommutative.is_comm (M := stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r)).comm a b }

/-! ### The points and the Galois elements -/

section Datum

variable {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

/-- `y_c ∈ E(H_c) ⊆ E(F)`. Kind: definition. -/
def stageYh (hA : FullAnchor E K p ι κ D) (c r : ℕ) [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) : (E.baseChange (stageFieldAt K c r)).toAffine.Point :=
  Point.map (W' := E.toAffine) ((inclh K c r).restrictScalars ℚ)
    (anchorPt hA c (admissible_coprime_d hadm))

/-- `y_{cr} ∈ E(H_{cr}) ⊆ E(F)`. Kind: definition. -/
def stageYhr (hA : FullAnchor E K p ι κ D) (c r : ℕ) [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) : (E.baseChange (stageFieldAt K c r)).toAffine.Point :=
  Point.map (W' := E.toAffine) ((inclhr K c r).restrictScalars ℚ)
    (anchorPt hA (c * r) (admissible_coprime_dq hadm))

/-- The image of `y_c` in `E(ℚ̄)` is `D.y c` (PROVED). -/
theorem embQ_stageYh (hA : FullAnchor E K p ι κ D) (c r : ℕ) [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) :
    Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r)) (stageYh hA c r hadm) = D.y c := by
  rw [stageYh, Point.map_map,
    show (embQ κ (stageFieldAt K c r)).comp ((inclh K c r).restrictScalars ℚ) =
      embQ κ (ringField K c) from AlgHom.ext fun _ => rfl]
  exact anchorPt_spec hA c _

/-- The image of `y_{cr}` in `E(ℚ̄)` is `D.y (c r)` (PROVED). -/
theorem embQ_stageYhr (hA : FullAnchor E K p ι κ D) (c r : ℕ) [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) :
    Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r)) (stageYhr hA c r hadm) =
      D.y (c * r) := by
  rw [stageYhr, Point.map_map,
    show (embQ κ (stageFieldAt K c r)).comp ((inclhr K c r).restrictScalars ℚ) =
      embQ κ (ringField K (c * r)) from AlgHom.ext fun _ => rfl]
  exact anchorPt_spec hA (c * r) _

/-- **`y_c` is fixed by `N = Gal(F/H_c)`** (PROVED). -/
theorem stageYh_fixed (hA : FullAnchor E K p ι κ D) (c r : ℕ) [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) :
    ∀ n ∈ baseSubgroupAt K c r, galAct E n (stageYh hA c r hadm) = stageYh hA c r hadm := by
  intro n hn
  rw [galAct_apply, stageYh, Point.map_map,
    show (n.toAlgHom.restrictScalars ℚ).comp ((inclh K c r).restrictScalars ℚ) =
      (inclh K c r).restrictScalars ℚ from AlgHom.ext fun z => hn z]

/-- The lifts `D.relGal c r` fix `K` (PROVED). -/
theorem relGal_fixesK_at (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c]
    (hadm : D.Admissible c r) {τ : GalQ} (hτ : τ ∈ D.relGal c r) : FixesK κ τ := fun a =>
  hA.relGal_fix c r hadm τ hτ _ (base_mem_field hA c (admissible_coprime_d hadm) a)

/-- The Frobenius `D.frob c r` fixes `K` (PROVED). -/
theorem frob_fixesK_at (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c]
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1) : FixesK κ (D.frob c r) := by
  intro a
  obtain ⟨𝔮, -, hh, hfr⟩ := hA.frob c r hadm hspl
  have h1 := hfr (algebraMap K (ringField K c) a)
  rw [AlgEquiv.commutes] at h1
  have e : sepIncl K ((algebraMap K (ringField K c) a : ringField K c) : SeparableClosure K) =
      algebraMap K (AlgebraicClosure K) a := rfl
  rw [e] at h1
  exact κ.injective (h1.trans (κ.apply_symm_apply _).symm)

/-- The induced elements lie in `N` (PROVED). -/
theorem relGal_liftQ_mem_at (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) {τ : GalQ} (hτ : τ ∈ D.relGal c r) :
    liftQ κ (stageFieldAt K c r) τ (relGal_fixesK_at hA hadm hτ) ∈ baseSubgroupAt K c r := by
  intro z
  apply embQ_injective κ (stageFieldAt K c r)
  rw [← liftQ_spec]
  exact hA.relGal_fix c r hadm τ hτ _ (embQ_mem hA c (admissible_coprime_d hadm) z)

/-- Distinct lifts induce distinct elements (PROVED). -/
theorem relGal_liftQ_inj_at (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) {τ τ' : GalQ} (hτ : τ ∈ D.relGal c r) (hτ' : τ' ∈ D.relGal c r)
    (h : liftQ κ (stageFieldAt K c r) τ (relGal_fixesK_at hA hadm hτ) =
      liftQ κ (stageFieldAt K c r) τ' (relGal_fixesK_at hA hadm hτ')) : τ = τ' := by
  apply hA.relGal_inj c r hadm τ hτ τ' hτ'
  intro x hx
  obtain ⟨z, rfl⟩ := exists_embQ_eq hA (c * r) (admissible_coprime_dq hadm) hx
  have e : embQ κ (ringField K (c * r)) z = embQ κ (stageFieldAt K c r) (inclhr K c r z) := rfl
  rw [e, liftQ_spec κ _ τ (relGal_fixesK_at hA hadm hτ),
    liftQ_spec κ _ τ' (relGal_fixesK_at hA hadm hτ'), h]

/-- Every element of `N` is induced by a lift (PROVED). -/
theorem relGal_liftQ_surj_at (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) (n : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r)
    (hn : n ∈ baseSubgroupAt K c r) :
    ∃ τ, ∃ hτ : τ ∈ D.relGal c r,
      liftQ κ (stageFieldAt K c r) τ (relGal_fixesK_at hA hadm hτ) = n := by
  obtain ⟨g, -, hg⟩ := exists_galQ κ (stageFieldAt K c r) n
  have hfix : ∀ x ∈ D.H c, g x = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := exists_embQ_eq hA c (admissible_coprime_d hadm) hx
    have e : embQ κ (ringField K c) z = embQ κ (stageFieldAt K c r) (inclh K c r z) := rfl
    rw [e, hg, hn z]
  obtain ⟨g', hg', hagree⟩ := hA.relGal_surj c r hadm g hfix
  refine ⟨g', hg', ?_⟩
  set σ := liftQ κ (stageFieldAt K c r) g' (relGal_fixesK_at hA hadm hg') with hσdef
  have hσN : σ ∈ baseSubgroupAt K c r := relGal_liftQ_mem_at hA hadm hg'
  have hr : ∀ w : ringField K (c * r), σ (inclhr K c r w) = n (inclhr K c r w) := by
    intro w
    apply embQ_injective κ (stageFieldAt K c r)
    rw [hσdef, ← liftQ_spec, ← hg]
    exact hagree _ (embQ_mem hA (c * r) (admissible_coprime_dq hadm) w)
  have h1 : n⁻¹ * σ = 1 := by
    refine eq_one_of_fix_sup (ringField K c) (ringField K (c * r)) (n⁻¹ * σ) (fun x hx => ?_)
      (fun x hx => ?_)
    · show n.symm (σ (inclh K c r ⟨x, hx⟩)) = inclh K c r ⟨x, hx⟩
      rw [hσN, AlgEquiv.symm_apply_eq, hn]
    · show n.symm (σ (inclhr K c r ⟨x, hx⟩)) = inclhr K c r ⟨x, hx⟩
      rw [hr, AlgEquiv.symm_apply_apply]
  exact (inv_mul_eq_one.mp h1).symm

/-- **`σ_r`** at `(c, r)`: the element of `Gal(F/K)` induced by `D.frob c r` (definition). -/
def stageFrobAt (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1) :
    stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r :=
  liftQ κ (stageFieldAt K c r) (D.frob c r) (frob_fixesK_at hA hadm hspl)

end Datum

/-! ### The norm relation at `(c, r)` -/

section Norm

variable {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

/-- The image of `E(F)` in `E(ℚ̄)` and the inverse of the inclusion on it (definitions). -/
abbrev imgF (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) (E : WeierstrassCurve ℚ) (c r : ℕ) [NeZero c]
    [NeZero r] := (Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r))).range

/-- The inverse of `E(F) → E(ℚ̄)` on its image (definition). -/
def jF (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) (E : WeierstrassCurve ℚ) (c r : ℕ) [NeZero c]
    [NeZero r] : imgF κ E c r →+ (E.baseChange (stageFieldAt K c r)).toAffine.Point :=
  (AddMonoidHom.ofInjective (Point.map_injective (W' := E.toAffine)
    (embQ κ (stageFieldAt K c r)))).symm.toAddMonoidHom

/-- `jF` undoes the inclusion (PROVED). -/
theorem jF_apply (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) (E : WeierstrassCurve ℚ) (c r : ℕ)
    [NeZero c] [NeZero r] (Y : (E.baseChange (stageFieldAt K c r)).toAffine.Point)
    {x} (hx : x = Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r)) Y)
    (hmem : x ∈ imgF κ E c r) : jF κ E c r ⟨x, hmem⟩ = Y := by
  subst hx
  change (AddMonoidHom.ofInjective _).symm _ = Y
  rw [AddEquiv.symm_apply_eq]
  exact Subtype.ext rfl

/-- **The bijection `D.relGal c r ≃ N`** through `liftQ` (definition). -/
def relGalEquivN (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) : D.relGal c r ≃ baseSubgroupAt K c r :=
  Equiv.ofBijective
    (fun τ => ⟨liftQ κ (stageFieldAt K c r) τ.1 (relGal_fixesK_at hA hadm τ.2),
      relGal_liftQ_mem_at hA hadm τ.2⟩)
    ⟨fun τ τ' h => Subtype.ext (relGal_liftQ_inj_at hA hadm τ.2 τ'.2 (congrArg Subtype.val h)),
      fun n => by
        obtain ⟨τ, hτ, h⟩ := relGal_liftQ_surj_at hA hadm n.1 n.2
        exact ⟨⟨τ, hτ⟩, Subtype.ext h⟩⟩

theorem relGalEquivN_apply (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) (τ : D.relGal c r) :
    ((relGalEquivN hA hadm τ : baseSubgroupAt K c r) :
        stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) =
      liftQ κ (stageFieldAt K c r) τ.1 (relGal_fixesK_at hA hadm τ.2) :=
  rfl

/-- The transversal of `N ⧸ ⊥` (definition). -/
abbrev botT (c r : ℕ) [NeZero c] [NeZero r] :
    baseSubgroupAt K c r ⧸ (⊥ : Subgroup (baseSubgroupAt K c r)) → baseSubgroupAt K c r :=
  (QuotientGroup.quotientBot (G := baseSubgroupAt K c r)).toEquiv

/-- The matching of `N ⧸ ⊥` with `D.relGal c r` (definition). -/
def botE (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) :
    baseSubgroupAt K c r ⧸ (⊥ : Subgroup (baseSubgroupAt K c r)) ≃ D.relGal c r :=
  (QuotientGroup.quotientBot (G := baseSubgroupAt K c r)).toEquiv.trans
    (relGalEquivN hA hadm).symm

theorem liftQ_botE (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) (τ) :
    liftQ κ (stageFieldAt K c r) (botE hA hadm τ).1 (relGal_fixesK_at hA hadm (botE hA hadm τ).2) =
      ((botT c r τ : baseSubgroupAt K c r) : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) := by
  rw [← relGalEquivN_apply hA hadm (botE hA hadm τ), botE, Equiv.trans_apply,
    Equiv.apply_symm_apply]

/-- The conjugates of `y_{cr}` by the lifts (PROVED). -/
theorem map_botE_y (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) (τ) :
    Point.map (W' := E.toAffine) (botE hA hadm τ).1.toAlgHom (D.y (c * r)) =
      Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r))
        (galAct E (botT c r τ : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r)
          (stageYhr hA c r hadm)) := by
  rw [← embQ_stageYhr hA c r hadm, ← liftQ_botE hA hadm τ]
  exact map_embQ_galAct κ E (stageFieldAt K c r) (botE hA hadm τ).1 _
    (liftQ_spec κ _ (botE hA hadm τ).1 (relGal_fixesK_at hA hadm (botE hA hadm τ).2)) _

/-- The Frobenius conjugates of `y_c` (PROVED). -/
theorem map_frob_y (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1) :
    Point.map (W' := E.toAffine) (D.frob c r).toAlgHom (D.y c) =
      Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r))
        (galAct E (stageFrobAt hA hadm hspl) (stageYh hA c r hadm)) := by
  rw [← embQ_stageYh hA c r hadm]
  exact map_embQ_galAct κ E _ (D.frob c r) _
    (liftQ_spec κ _ (D.frob c r) (frob_fixesK_at hA hadm hspl)) _

theorem map_frob_inv_y (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1) :
    Point.map (W' := E.toAffine) (D.frob c r)⁻¹.toAlgHom (D.y c) =
      Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r))
        (galAct E (stageFrobAt hA hadm hspl)⁻¹ (stageYh hA c r hadm)) := by
  rw [← embQ_stageYh hA c r hadm]
  exact map_embQ_galAct κ E _ (D.frob c r)⁻¹ _
    (intertwine_inv κ _ _ _ (liftQ_spec κ _ (D.frob c r) (frob_fixesK_at hA hadm hspl))) _

/-- **The transport of the Heegner data to the stage at `(c, r)`** (PROVED): main's
`HeegnerTransportOn` on the image of `E(F)` in `E(ℚ̄)`. -/
theorem transportOn_at (hA : FullAnchor E K p ι κ D) {c r : ℕ} [NeZero c] [NeZero r]
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1) :
    HeegnerTransportOn (galAct E) (baseSubgroupAt K c r) ⊥ (botT c r) D c r
      (stageFrobAt hA hadm hspl) (stageYhr hA c r hadm) (stageYh hA c r hadm) :=
  ⟨imgF κ E c r, jF κ E c r, botE hA hadm, ⟨_, embQ_stageYhr hA c r hadm⟩,
    ⟨_, embQ_stageYh hA c r hadm⟩, fun τ => ⟨_, (map_botE_y hA hadm τ).symm⟩,
    ⟨_, (map_frob_y hA hadm hspl).symm⟩, ⟨_, (map_frob_inv_y hA hadm hspl).symm⟩,
    jF_apply κ E c r _ (embQ_stageYhr hA c r hadm).symm _,
    jF_apply κ E c r _ (embQ_stageYh hA c r hadm).symm _,
    fun τ => (jF_apply κ E c r _ (map_botE_y hA hadm τ) _).symm,
    jF_apply κ E c r _ (map_frob_y hA hadm hspl) _,
    jF_apply κ E c r _ (map_frob_inv_y hA hadm hspl) _⟩

/-- Re-indexing the sum over `N ⧸ ⊥` as the sum over `N`, for the points (PROVED). -/
theorem sum_botT_pt (E : WeierstrassCurve ℚ) (c r : ℕ) [NeZero c] [NeZero r]
    (Y : (E.baseChange (stageFieldAt K c r)).toAffine.Point) :
    ∑ τ : baseSubgroupAt K c r ⧸ (⊥ : Subgroup (baseSubgroupAt K c r)),
        galAct E (botT c r τ : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) Y =
      ∑ n ∈ Finset.univ.filter (· ∈ baseSubgroupAt K c r), galAct E n Y := by
  rw [Finset.sum_subtype (Finset.univ.filter (· ∈ baseSubgroupAt K c r))
    (p := (· ∈ baseSubgroupAt K c r)) (fun x => by simp)]
  exact Fintype.sum_equiv (QuotientGroup.quotientBot (G := baseSubgroupAt K c r)).toEquiv _ _
    (fun _ => rfl)

/-- **(4.1) at `(c, r)` in `E(F)`** (PROVED from main's `hnorm_of_normRelations_on`):
`Σ_{n ∈ N} n y_{cr} = a_r y_c − σ_r y_c − σ_r⁻¹ y_c`. -/
theorem stage_hnorm_at (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D) {c r : ℕ}
    [NeZero c] [NeZero r] (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1) :
    ∑ n ∈ Finset.univ.filter (· ∈ baseSubgroupAt K c r), galAct E n (stageYhr hA c r hadm) =
      (E.LFunction r : ℤ) • stageYh hA c r hadm -
        galAct E (stageFrobAt hA hadm hspl) (stageYh hA c r hadm) -
        galAct E (stageFrobAt hA hadm hspl)⁻¹ (stageYh hA c r hadm) :=
  (sum_botT_pt E c r (stageYhr hA c r hadm)).symm.trans
    (hnorm_of_normRelations_on (galAct E) (baseSubgroupAt K c r) ⊥ (botT c r) D hN hadm hspl
      (transportOn_at hA hadm hspl))

end Norm

end ZInQ.Contrib.OneProof.Ms7Mx.GE
