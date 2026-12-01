import Mathlib
import ZInQKernel.Contrib.OneProof.RC.Even.CycProjection
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing
import ZInQKernel.Contrib.OneProof.KatoGaloisCoinduction

/-! # Δ-component coefficient maps (sign `ε = +1`)

Setting (`DeltaCSetup π δ`): `π : G →* Γ` is surjective with fibres `{x, δ * x}` and `δ ≠ 1`;
then `δ * δ = 1` and `δ` is central. The quotient `G ⧸ H` by a normal `H = {1, δ}` is an instance
(`deltaCSetup_quotient`).

* Group rings (`G` finite, `R` commutative): the projection `deltaCProj R π : R[G] →ₐ[R] R[Γ]`,
  `[g] ↦ [π g]`, and the transfer `deltaCNorm R π : R[Γ] →ₗ[R] R[G]`, `y ↦ (g ↦ y (π g))`,
  i.e. `[π g] ↦ [g] + [δ g]` (`deltaCNorm_single`). Then `p ∘ s = 2` (`deltaCProj_deltaCNorm`)
  and `s ∘ p = ([1] + [δ]) · −` (`deltaCNorm_deltaCProj`, `deltaCNorm_deltaCProj'`); `s` is
  left and right `R[G]`-linear (`deltaCNorm_mul_left`, `deltaCNorm_mul_right`, `deltaCNormG`),
  equivariant for the inverse-deck action `g • x = [g]⁻¹ x` (`deltaCNorm_inv_deck`), and both
  maps commute with transitions (`deltaCProj_transition`, `deltaCNorm_transition`) and with
  changes of coefficients (`deltaCProj_coeffChange`, `deltaCNorm_coeffChange`).
* Abstract component lemma: for `d` an involution, `s ≫ p = 2`, `p ≫ s = 𝟙 + d`
  (`DeltaCRel`) and halves of `𝟙` on `X` and `Y` (`DeltaCData`), `e₊ = (1 + d)/2` and
  `e₋ = (1 - d)/2` are complementary idempotents, `p` kills `e₋`, `p` restricted to any
  splitting of `e₊` is an isomorphism onto `Y` (`DeltaCData.plusIso`), and
  `X ≅ Y ⊞ e₋X` (`DeltaCData.decomp`, `DeltaCData.exists_decomp`). Both structures are
  preserved by additive functors (`DeltaCRel.map`, `DeltaCData.map`).
* Coinduced model: `deltaCModProj : galCoindTensor q ⟶ galCoindTensor (π ∘ q)` (sum over the
  fibres of `π`) and `deltaCModNorm` (pull back along `π`), natural transformations with
  `s ≫ p = 2 • 𝟙` and `p ≫ s = 𝟙 + galCoindTensorTranslate δ` (`deltaCRel_coind`).
* The cyclotomic tower: `deltaCProjLevel n : ℤ/2ⁿ[Gal(K_n/ℚ)] →+* cycLevel n` for
  `K_n = ℚ(ζ_{2^{n+2}})`, its transfer, the relations at each level, compatibility with the
  transitions (`deltaCProjLevel_transition`, `deltaCNormLevel_transition`), and the limit maps
  `deltaCProjLim`, `deltaCNormLim`.
-/

namespace ZInQ.Contrib.KatoDeltaComponent

universe u

open MonoidAlgebra

section GroupRing

variable {G Γ : Type*} [Group G] [Group Γ]

/-- The setting of the `Δ`-component: `π : G →* Γ` is surjective with fibres `{x, δ * x}`,
`δ ≠ 1`. For `Γ = G ⧸ H` with `H = {1, δ}` normal see `deltaCSetup_quotient`. -/
structure DeltaCSetup (π : G →* Γ) (δ : G) : Prop where
  surj : Function.Surjective π
  fib : ∀ x y : G, π x = π y ↔ (y = x ∨ y = δ * x)
  ne_one : δ ≠ 1

variable {π : G →* Γ} {δ : G}

theorem deltaC_pi_delta (h : DeltaCSetup π δ) : π δ = 1 := by
  have := (h.fib 1 δ).2 (Or.inr (mul_one δ).symm)
  rw [map_one] at this
  exact this.symm

theorem deltaC_ne_delta_mul (h : DeltaCSetup π δ) (x : G) : x ≠ δ * x := by
  intro hx
  apply h.ne_one
  have : 1 * x = δ * x := by rw [one_mul]; exact hx
  exact (mul_right_cancel this).symm

theorem deltaC_delta_mul_delta (h : DeltaCSetup π δ) : δ * δ = 1 := by
  have hp : π 1 = π (δ * δ) := by rw [map_mul, deltaC_pi_delta h, map_one, mul_one]
  rcases (h.fib 1 (δ * δ)).1 hp with h1 | h1
  · exact h1
  · exfalso
    exact h.ne_one (mul_left_cancel h1)

theorem deltaC_central (h : DeltaCSetup π δ) (x : G) : δ * x = x * δ := by
  have hp : π x = π (x * δ) := by rw [map_mul, deltaC_pi_delta h, mul_one]
  rcases (h.fib x (x * δ)).1 hp with h1 | h1
  · exfalso
    exact h.ne_one (mul_left_cancel (h1.trans (mul_one x).symm))
  · exact h1.symm

theorem deltaC_pi_delta_mul (h : DeltaCSetup π δ) (x : G) : π (δ * x) = π x := by
  rw [map_mul, deltaC_pi_delta h, one_mul]

/-- The quotient by a normal subgroup `H = {1, δ}`, `δ ≠ 1`, is an instance of the setting. -/
theorem deltaCSetup_quotient (H : Subgroup G) [H.Normal] (hH : ∀ g, g ∈ H ↔ (g = 1 ∨ g = δ))
    (hδ : δ ≠ 1) : DeltaCSetup (QuotientGroup.mk' H) δ := by
  have hδH : δ ∈ H := (hH δ).2 (Or.inr rfl)
  have hcen : ∀ x : G, x * δ = δ * x := by
    intro x
    have hc : x * δ * x⁻¹ ∈ H := ‹H.Normal›.conj_mem δ hδH x
    rcases (hH _).1 hc with h1 | h1
    · exfalso
      apply hδ
      have : x * δ = x * 1 := by
        rw [mul_one]
        exact (mul_inv_eq_one.1 h1)
      exact mul_left_cancel this
    · exact mul_inv_eq_iff_eq_mul.1 h1
  refine ⟨QuotientGroup.mk'_surjective H, ?_, hδ⟩
  intro x y
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, hH]
  constructor
  · rintro (h1 | h1)
    · left
      exact (inv_mul_eq_one.1 h1).symm
    · right
      rw [← hcen x]
      exact (inv_mul_eq_iff_eq_mul.1 h1)
  · rintro (h1 | h1)
    · left
      rw [h1, inv_mul_cancel]
    · right
      rw [h1, ← hcen x, ← mul_assoc, inv_mul_cancel, one_mul]

variable (R : Type*) [CommRing R]

/-- The projection `R[G] → R[Γ]`, `[g] ↦ [π g]`. -/
noncomputable def deltaCProj (π : G →* Γ) : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R Γ :=
  mapDomainAlgHom R R π

theorem deltaCProj_single (π : G →* Γ) (g : G) (r : R) :
    deltaCProj R π (single g r) = single (π g) r := by
  simp [deltaCProj]

/-- The transfer `R[Γ] → R[G]`, `y ↦ (g ↦ y (π g))`; on a basis element,
`[π g] ↦ [g] + [δ * g]` (`deltaCNorm_single`). -/
noncomputable def deltaCNorm [Finite G] (π : G →* Γ) : MonoidAlgebra R Γ →ₗ[R] MonoidAlgebra R G where
  toFun y := ofCoeff (Finsupp.equivFunOnFinite.symm fun g => y.coeff (π g))
  map_add' y y' := by
    ext g
    simp
  map_smul' c y := by
    ext g
    simp

variable [Finite G]

theorem deltaCNorm_coeff (π : G →* Γ) (y : MonoidAlgebra R Γ) (g : G) :
    (deltaCNorm R π y).coeff g = y.coeff (π g) := by
  simp [deltaCNorm]

variable {R}

theorem deltaCNorm_single (h : DeltaCSetup π δ) (g : G) (r : R) :
    deltaCNorm R π (single (π g) r) = single g r + single (δ * g) r := by
  classical
  ext x
  rw [deltaCNorm_coeff, coeff_add, Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
    Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hx : x = g
  · subst hx
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm (deltaC_ne_delta_mul h x)), add_zero]
  · by_cases hy : x = δ * g
    · subst hy
      rw [ite_eq_left (deltaC_pi_delta_mul h g).symm, ite_eq_right (Ne.symm hx), ite_eq_left rfl, zero_add]
    · have hp : π g ≠ π x := fun e => (((h.fib g x).1 e).elim hx hy)
      rw [ite_eq_right hp, ite_eq_right (Ne.symm hx), ite_eq_right (Ne.symm hy), add_zero]

/-- `p ∘ s = 2`. -/
theorem deltaCProj_deltaCNorm (h : DeltaCSetup π δ) (y : MonoidAlgebra R Γ) :
    deltaCProj R π (deltaCNorm R π y) = 2 • y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', smul_add]
  | single γ r =>
    obtain ⟨g, rfl⟩ := h.surj γ
    rw [deltaCNorm_single h, map_add, deltaCProj_single, deltaCProj_single,
      deltaC_pi_delta_mul h, two_smul]

/-- `s ∘ p` is left multiplication by `[1] + [δ]`. -/
theorem deltaCNorm_deltaCProj (h : DeltaCSetup π δ) (x : MonoidAlgebra R G) :
    deltaCNorm R π (deltaCProj R π x) = (1 + single δ 1) * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', mul_add]
  | single g r =>
    rw [deltaCProj_single, deltaCNorm_single h, add_mul, one_mul, single_mul_single, one_mul]

/-- `s ∘ p` is right multiplication by `[1] + [δ]`. -/
theorem deltaCNorm_deltaCProj' (h : DeltaCSetup π δ) (x : MonoidAlgebra R G) :
    deltaCNorm R π (deltaCProj R π x) = x * (1 + single δ 1) := by
  rw [deltaCNorm_deltaCProj h]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [mul_add (1 + single δ 1), hx, hx', add_mul]
  | single g r =>
    rw [add_mul, mul_add, one_mul, mul_one, single_mul_single, single_mul_single, one_mul,
      mul_one, deltaC_central h]

/-- `s` is left `R[G]`-linear: `s (p a * y) = a * s y`. -/
theorem deltaCNorm_mul_left (h : DeltaCSetup π δ) (a : MonoidAlgebra R G) (y : MonoidAlgebra R Γ) :
    deltaCNorm R π (deltaCProj R π a * y) = a * deltaCNorm R π y := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [map_add, add_mul, map_add, ha, ha', add_mul]
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | single γ r' =>
      obtain ⟨g', rfl⟩ := h.surj γ
      rw [deltaCProj_single, single_mul_single, ← map_mul, deltaCNorm_single h,
        deltaCNorm_single h, mul_add, single_mul_single, single_mul_single, ← mul_assoc,
        ← mul_assoc, deltaC_central h g]

/-- `s` is right `R[G]`-linear: `s (y * p a) = s y * a`. -/
theorem deltaCNorm_mul_right (h : DeltaCSetup π δ) (a : MonoidAlgebra R G) (y : MonoidAlgebra R Γ) :
    deltaCNorm R π (y * deltaCProj R π a) = deltaCNorm R π y * a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [map_add, mul_add, map_add, ha, ha', mul_add]
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [add_mul, map_add, hy, hy', map_add, add_mul]
    | single γ r' =>
      obtain ⟨g', rfl⟩ := h.surj γ
      rw [deltaCProj_single, single_mul_single, ← map_mul, deltaCNorm_single h,
        deltaCNorm_single h, add_mul, single_mul_single, single_mul_single, mul_assoc]

/-- Equivariance for the inverse-deck action `g • x = [g]⁻¹ x` on `R[G]` and
`g • y = [π g]⁻¹ y` on `R[Γ]`. -/
theorem deltaCNorm_inv_deck (h : DeltaCSetup π δ) (g : G) (y : MonoidAlgebra R Γ) :
    deltaCNorm R π (single (π g)⁻¹ 1 * y) = single g⁻¹ 1 * deltaCNorm R π y := by
  rw [← map_inv, ← deltaCProj_single, deltaCNorm_mul_left h]

omit [Finite G] in
theorem deltaCProj_inv_deck (g : G) (x : MonoidAlgebra R G) :
    deltaCProj R π (single g⁻¹ 1 * x) = single (π g)⁻¹ 1 * deltaCProj R π x := by
  rw [map_mul, deltaCProj_single, map_inv]

/-- `p ∘ s = 2` as linear maps. -/
theorem deltaCProj_comp_deltaCNorm (h : DeltaCSetup π δ) :
    (deltaCProj R π).toLinearMap ∘ₗ deltaCNorm R π = 2 • LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, deltaCProj_deltaCNorm h, LinearMap.smul_apply,
    LinearMap.id_apply]

/-- `s ∘ p = 1 + [δ]` as linear maps (left multiplication by `[1] + [δ]`). -/
theorem deltaCNorm_comp_deltaCProj (h : DeltaCSetup π δ) :
    deltaCNorm R π ∘ₗ (deltaCProj R π).toLinearMap = LinearMap.mulLeft R (1 + single δ 1) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, deltaCNorm_deltaCProj h,
    LinearMap.mulLeft_apply]

variable (R) in
/-- `R[Γ]` as an `R[G]`-module through `p`. -/
noncomputable abbrev deltaCModuleG (π : G →* Γ) : Module (MonoidAlgebra R G) (MonoidAlgebra R Γ) :=
  Module.compHom _ (deltaCProj R π).toRingHom

/-- The transfer as an `R[G]`-linear map, for the `R[G]`-module structure `deltaCModuleG`. -/
noncomputable def deltaCNormG (h : DeltaCSetup π δ) :
    letI := deltaCModuleG R π
    MonoidAlgebra R Γ →ₗ[MonoidAlgebra R G] MonoidAlgebra R G :=
  letI := deltaCModuleG R π
  { toFun := deltaCNorm R π
    map_add' := map_add _
    map_smul' := fun a y => deltaCNorm_mul_left h a y }

theorem deltaCNormG_apply (h : DeltaCSetup π δ) (y : MonoidAlgebra R Γ) :
    deltaCNormG h y = deltaCNorm R π y := rfl

section Transition

variable {G' Γ' : Type*} [Group G'] [Group Γ'] [Finite G'] {π' : G' →* Γ'} {δ' : G'}
  (f : G' →* G) (fbar : Γ' →* Γ)

omit [Finite G] [Finite G'] in
/-- Compatibility of `p` with transitions `G' → G`, `Γ' → Γ`. -/
theorem deltaCProj_transition (hc : ∀ x, fbar (π' x) = π (f x)) (x : MonoidAlgebra R G') :
    deltaCProj R π (mapDomain f x) = mapDomain fbar (deltaCProj R π' x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [mapDomain_add, map_add, hx, hx', map_add, mapDomain_add]
  | single g r => rw [mapDomain_single, deltaCProj_single, deltaCProj_single, mapDomain_single, hc]

/-- Compatibility of `s` with transitions `G' → G` sending `δ'` to `δ`. -/
theorem deltaCNorm_transition (h : DeltaCSetup π δ) (h' : DeltaCSetup π' δ')
    (hc : ∀ x, fbar (π' x) = π (f x)) (hfδ : f δ' = δ) (y : MonoidAlgebra R Γ') :
    deltaCNorm R π (mapDomain fbar y) = mapDomain f (deltaCNorm R π' y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y y' hy hy' => rw [mapDomain_add, map_add, hy, hy', map_add, mapDomain_add]
  | single γ r =>
    obtain ⟨g, rfl⟩ := h'.surj γ
    rw [mapDomain_single, hc, deltaCNorm_single h, deltaCNorm_single h', mapDomain_add,
      mapDomain_single, mapDomain_single, map_mul, hfδ]

end Transition

section Coefficients

variable {R' : Type*} [CommRing R'] (φ : R →+* R')

omit [Finite G] in
/-- Compatibility of `p` with a change of coefficients `R → R'`. -/
theorem deltaCProj_coeffChange (x : MonoidAlgebra R G) :
    deltaCProj R' π (mapRingHom G φ x) = mapRingHom Γ φ (deltaCProj R π x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]
  | single g r => rw [mapRingHom_single, deltaCProj_single, deltaCProj_single, mapRingHom_single]

/-- Compatibility of `s` with a change of coefficients `R → R'`. -/
theorem deltaCNorm_coeffChange (y : MonoidAlgebra R Γ) :
    deltaCNorm R' π (mapRingHom Γ φ y) = mapRingHom G φ (deltaCNorm R π y) := by
  ext g
  rw [deltaCNorm_coeff, coeff_mapRingHom, coeff_mapRingHom, deltaCNorm_coeff]

end Coefficients

end GroupRing


open CategoryTheory CategoryTheory.Limits


section Abstract

variable {C : Type*} [Category C] [Preadditive C] {X Y : C}

/-- The hypotheses of the abstract component lemma: `d` an involution of `X`, `p : X ⟶ Y`,
`s : Y ⟶ X` with `s ≫ p = 2` and `p ≫ s = 1 + d`, and halves `u` of `𝟙 X`, `v` of `𝟙 Y`
(i.e. `2` is invertible on `X` and on `Y`). -/
structure DeltaCData (d : X ⟶ X) (p : X ⟶ Y) (s : Y ⟶ X) (u : X ⟶ X) (v : Y ⟶ Y) : Prop where
  dd : d ≫ d = 𝟙 X
  sp : s ≫ p = 2 • 𝟙 Y
  ps : p ≫ s = 𝟙 X + d
  hu : u + u = 𝟙 X
  hv : v + v = 𝟙 Y

/-- The relations of the component lemma without the halves: `d ≫ d = 𝟙`, `s ≫ p = 2`,
`p ≫ s = 𝟙 + d`. They hold integrally; the halves are supplied after a functor inverting `2`. -/
structure DeltaCRel (d : X ⟶ X) (p : X ⟶ Y) (s : Y ⟶ X) : Prop where
  dd : d ≫ d = 𝟙 X
  sp : s ≫ p = 2 • 𝟙 Y
  ps : p ≫ s = 𝟙 X + d

theorem DeltaCRel.toData {d : X ⟶ X} {p : X ⟶ Y} {s : Y ⟶ X} (h : DeltaCRel d p s)
    {u : X ⟶ X} {v : Y ⟶ Y} (hu : u + u = 𝟙 X) (hv : v + v = 𝟙 Y) : DeltaCData d p s u v :=
  ⟨h.dd, h.sp, h.ps, hu, hv⟩

variable {d : X ⟶ X} {p : X ⟶ Y} {s : Y ⟶ X} {u : X ⟶ X} {v : Y ⟶ Y}

/-- Halves commute with every morphism: `f ≫ v = u ≫ f`. -/
theorem deltaC_half_comm {X Y : C} {u : X ⟶ X} {v : Y ⟶ Y} (hu : u + u = 𝟙 X)
    (hv : v + v = 𝟙 Y) (f : X ⟶ Y) : f ≫ v = u ≫ f := by
  calc f ≫ v = (u + u) ≫ f ≫ v := by rw [hu, Category.id_comp]
    _ = u ≫ f ≫ (v + v) := by
      rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    _ = u ≫ f := by rw [hv, Category.comp_id]

theorem deltaC_two_smul_comp {Z : C} (f : Y ⟶ Z) : (2 • 𝟙 Y) ≫ f = f + f := by
  rw [Preadditive.nsmul_comp, Category.id_comp, two_smul]

theorem deltaC_comp_two_smul {Z : C} (f : Z ⟶ Y) : f ≫ (2 • 𝟙 Y) = f + f := by
  rw [Preadditive.comp_nsmul, Category.comp_id, two_smul]

theorem DeltaCData.s_d (h : DeltaCData d p s u v) : s ≫ d = s := by
  have h1 : s ≫ (p ≫ s) = s + s ≫ d := by rw [h.ps, Preadditive.comp_add, Category.comp_id]
  have h2 : s ≫ (p ≫ s) = s + s := by rw [← Category.assoc, h.sp, deltaC_two_smul_comp]
  exact add_left_cancel (h1.symm.trans h2)

theorem DeltaCData.d_p (h : DeltaCData d p s u v) : d ≫ p = p := by
  have h1 : (p ≫ s) ≫ p = p + d ≫ p := by rw [h.ps, Preadditive.add_comp, Category.id_comp]
  have h2 : (p ≫ s) ≫ p = p + p := by rw [Category.assoc, h.sp, deltaC_comp_two_smul]
  exact add_left_cancel (h1.symm.trans h2)

/-- The idempotent `e₊ = (1 + d) / 2`. -/
def deltaCEPlus (d u : X ⟶ X) : X ⟶ X := u ≫ (𝟙 X + d)

/-- The idempotent `e₋ = (1 - d) / 2`. -/
def deltaCEMinus (d u : X ⟶ X) : X ⟶ X := u ≫ (𝟙 X - d)

/-- The section `Y ⟶ X`, `s / 2`. -/
def deltaCSec (s : Y ⟶ X) (v : Y ⟶ Y) : Y ⟶ X := v ≫ s

theorem DeltaCData.ePlus_add_eMinus (h : DeltaCData d p s u v) :
    deltaCEPlus d u + deltaCEMinus d u = 𝟙 X := by
  rw [deltaCEPlus, deltaCEMinus, ← Preadditive.comp_add, add_add_sub_cancel,
    Preadditive.comp_add, Category.comp_id, h.hu]

theorem DeltaCData.ePlus_eMinus (h : DeltaCData d p s u v) :
    deltaCEPlus d u ≫ deltaCEMinus d u = 0 := by
  have key : (𝟙 X + d) ≫ (𝟙 X - d) = 0 := by
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      h.dd]
    abel
  rw [deltaCEPlus, deltaCEMinus, Category.assoc, ← Category.assoc (𝟙 X + d) u,
    deltaC_half_comm h.hu h.hu (𝟙 X + d), Category.assoc, key, Limits.comp_zero,
    Limits.comp_zero]

theorem DeltaCData.eMinus_ePlus (h : DeltaCData d p s u v) :
    deltaCEMinus d u ≫ deltaCEPlus d u = 0 := by
  have key : (𝟙 X - d) ≫ (𝟙 X + d) = 0 := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      h.dd]
    abel
  rw [deltaCEPlus, deltaCEMinus, Category.assoc, ← Category.assoc (𝟙 X - d) u,
    deltaC_half_comm h.hu h.hu (𝟙 X - d), Category.assoc, key, Limits.comp_zero,
    Limits.comp_zero]

theorem DeltaCData.ePlus_idem (h : DeltaCData d p s u v) :
    deltaCEPlus d u ≫ deltaCEPlus d u = deltaCEPlus d u := by
  conv_rhs => rw [← Category.comp_id (deltaCEPlus d u), ← h.ePlus_add_eMinus]
  rw [Preadditive.comp_add, h.ePlus_eMinus, add_zero]

theorem DeltaCData.eMinus_idem (h : DeltaCData d p s u v) :
    deltaCEMinus d u ≫ deltaCEMinus d u = deltaCEMinus d u := by
  conv_rhs => rw [← Category.comp_id (deltaCEMinus d u), ← h.ePlus_add_eMinus]
  rw [Preadditive.comp_add, h.eMinus_ePlus, zero_add]

/-- `p` kills the image of `e₋`. -/
theorem DeltaCData.eMinus_p (h : DeltaCData d p s u v) : deltaCEMinus d u ≫ p = 0 := by
  rw [deltaCEMinus, Category.assoc, Preadditive.sub_comp, Category.id_comp, h.d_p, sub_self,
    Limits.comp_zero]

/-- `s / 2` is a section of `p`. -/
theorem DeltaCData.sec_p (h : DeltaCData d p s u v) : deltaCSec s v ≫ p = 𝟙 Y := by
  rw [deltaCSec, Category.assoc, h.sp, deltaC_comp_two_smul, h.hv]

/-- `p ≫ s / 2 = e₊`. -/
theorem DeltaCData.p_sec (h : DeltaCData d p s u v) : p ≫ deltaCSec s v = deltaCEPlus d u := by
  rw [deltaCSec, ← Category.assoc, deltaC_half_comm h.hu h.hv, Category.assoc, h.ps, deltaCEPlus]

theorem DeltaCData.ePlus_p (h : DeltaCData d p s u v) : deltaCEPlus d u ≫ p = p := by
  rw [← h.p_sec, Category.assoc, h.sec_p, Category.comp_id]

theorem DeltaCData.sec_ePlus (h : DeltaCData d p s u v) :
    deltaCSec s v ≫ deltaCEPlus d u = deltaCSec s v := by
  rw [← h.p_sec, ← Category.assoc, h.sec_p, Category.id_comp]

theorem DeltaCData.sec_eMinus (h : DeltaCData d p s u v) :
    deltaCSec s v ≫ deltaCEMinus d u = 0 := by
  have : deltaCEMinus d u = 𝟙 X - deltaCEPlus d u := eq_sub_of_add_eq' h.ePlus_add_eMinus
  rw [this, Preadditive.comp_sub, Category.comp_id, h.sec_ePlus, sub_self]

/-- **`p` restricted to the image of `e₊` is an isomorphism onto `Y`**: for any splitting
`i₊ ≫ r₊ = 𝟙`, `r₊ ≫ i₊ = e₊` of `e₊`, the composite `i₊ ≫ p` is an isomorphism, with inverse
`s / 2 ≫ r₊`. -/
def DeltaCData.plusIso (h : DeltaCData d p s u v) {Z : C} (i : Z ⟶ X) (r : X ⟶ Z)
    (hir : i ≫ r = 𝟙 Z) (hri : r ≫ i = deltaCEPlus d u) : Z ≅ Y where
  hom := i ≫ p
  inv := deltaCSec s v ≫ r
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc p, h.p_sec, ← hri, ← Category.assoc, ← Category.assoc,
      hir, Category.id_comp, hir]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc r, hri, ← Category.assoc, h.sec_ePlus, h.sec_p]

theorem DeltaCData.plusIso_hom (h : DeltaCData d p s u v) {Z : C} (i : Z ⟶ X) (r : X ⟶ Z)
    (hir : i ≫ r = 𝟙 Z) (hri : r ≫ i = deltaCEPlus d u) : (h.plusIso i r hir hri).hom = i ≫ p :=
  rfl

/-- `p` kills the image of `e₋`: for any splitting `i₋ ≫ r₋ = 𝟙`, `r₋ ≫ i₋ = e₋`,
`i₋ ≫ p = 0`. -/
theorem DeltaCData.minus_p (h : DeltaCData d p s u v) {Z : C} (i : Z ⟶ X) (r : X ⟶ Z)
    (hir : i ≫ r = 𝟙 Z) (hri : r ≫ i = deltaCEMinus d u) : i ≫ p = 0 := by
  calc i ≫ p = (i ≫ r) ≫ i ≫ p := by rw [hir, Category.id_comp]
    _ = i ≫ (r ≫ i) ≫ p := by simp only [Category.assoc]
    _ = 0 := by rw [hri, h.eMinus_p, Limits.comp_zero]

variable [HasBinaryBiproducts C]

/-- **`X ≅ e₊X ⊕ e₋X`**, with `e₊X` realised as `Y` (via `p` and `s / 2`) and `e₋X` as any
splitting `Z` of `e₋`. -/
noncomputable def DeltaCData.decomp (h : DeltaCData d p s u v) {Z : C} (i : Z ⟶ X) (r : X ⟶ Z)
    (hir : i ≫ r = 𝟙 Z) (hri : r ≫ i = deltaCEMinus d u) : X ≅ Y ⊞ Z where
  hom := biprod.lift p r
  inv := biprod.desc (deltaCSec s v) i
  hom_inv_id := by
    rw [biprod.lift_desc, h.p_sec, hri, h.ePlus_add_eMinus]
  inv_hom_id := by
    have hr : deltaCSec s v ≫ r = 0 := by
      rw [← Category.comp_id r, ← hir, ← Category.assoc, ← Category.assoc, Category.assoc _ r,
        hri, h.sec_eMinus, Limits.zero_comp]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.comp_id, biprod.lift_eq, Preadditive.comp_add,
        ← Category.assoc, ← Category.assoc, h.sec_p, hr, Category.id_comp, Limits.zero_comp,
        add_zero]
    · rw [biprod.inr_desc_assoc, Category.comp_id, biprod.lift_eq, Preadditive.comp_add,
        ← Category.assoc, ← Category.assoc, h.minus_p i r hir hri, hir, Limits.zero_comp,
        zero_add, Category.id_comp]

theorem DeltaCData.decomp_hom (h : DeltaCData d p s u v) {Z : C} (i : Z ⟶ X) (r : X ⟶ Z)
    (hir : i ≫ r = 𝟙 Z) (hri : r ≫ i = deltaCEMinus d u) :
    (h.decomp i r hir hri).hom = biprod.lift p r := rfl

/-- In an idempotent complete category (e.g. an abelian one) a splitting of `e₋` exists, so
`X ≅ Y ⊞ e₋X`. -/
theorem DeltaCData.exists_decomp [IsIdempotentComplete C] (h : DeltaCData d p s u v) :
    ∃ (Z : C) (i : Z ⟶ X) (r : X ⟶ Z), i ≫ r = 𝟙 Z ∧ r ≫ i = deltaCEMinus d u ∧
      i ≫ p = 0 ∧ Nonempty (X ≅ Y ⊞ Z) := by
  obtain ⟨Z, i, r, hir, hri⟩ :=
    IsIdempotentComplete.idempotents_split X (deltaCEMinus d u) h.eMinus_idem
  exact ⟨Z, i, r, hir, hri, h.minus_p i r hir hri, ⟨h.decomp i r hir hri⟩⟩

end Abstract

section Functor

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] {X Y : C}
  {d : X ⟶ X} {p : X ⟶ Y} {s : Y ⟶ X} {u : X ⟶ X} {v : Y ⟶ Y}

/-- The hypotheses are preserved by any additive functor. -/
theorem DeltaCData.map (h : DeltaCData d p s u v) (F : C ⥤ D) [F.Additive] :
    DeltaCData (F.map d) (F.map p) (F.map s) (F.map u) (F.map v) where
  dd := by rw [← F.map_comp, h.dd, F.map_id]
  sp := by rw [← F.map_comp, h.sp, F.map_nsmul, F.map_id]
  ps := by rw [← F.map_comp, h.ps, F.map_add, F.map_id]
  hu := by rw [← F.map_add, h.hu, F.map_id]
  hv := by rw [← F.map_add, h.hv, F.map_id]

/-- The integral relations are preserved by any additive functor. -/
theorem DeltaCRel.map (h : DeltaCRel d p s) (F : C ⥤ D) [F.Additive] :
    DeltaCRel (F.map d) (F.map p) (F.map s) where
  dd := by rw [← F.map_comp, h.dd, F.map_id]
  sp := by rw [← F.map_comp, h.sp, F.map_nsmul, F.map_id]
  ps := by rw [← F.map_comp, h.ps, F.map_add, F.map_id]

/-- In an `R`-linear category with `2` a unit of `R`, `2⁻¹ • 𝟙` is a half of `𝟙`. -/
theorem deltaC_half_of_isUnit {R : Type*} [Semiring R] [Linear R C] (h2 : IsUnit (2 : R)) (Z : C) :
    ((h2.unit⁻¹ : Rˣ) : R) • 𝟙 Z + ((h2.unit⁻¹ : Rˣ) : R) • 𝟙 Z = 𝟙 Z := by
  rw [← add_smul, ← two_mul, IsUnit.mul_val_inv, one_smul]

end Functor


section ModuleLevel

variable {G Γ R : Type u} [Group G] [Group Γ] [Finite G] {π : G →* Γ} {δ : G} [CommRing R]

/-- The integral relations for `d = [δ] · −`, `p`, `s` on `R`-modules. -/
theorem deltaCRel_moduleCat (h : DeltaCSetup π δ) :
    DeltaCRel (ModuleCat.ofHom (LinearMap.mulLeft R (single δ 1 : MonoidAlgebra R G)))
      (ModuleCat.ofHom (deltaCProj R π).toLinearMap) (ModuleCat.ofHom (deltaCNorm R π)) where
  dd := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, single_mul_single,
      deltaC_delta_mul_delta h, one_mul, ← one_def, one_mul, LinearMap.id_apply]
  sp := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun y => ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, deltaCProj_deltaCNorm h, ModuleCat.hom_nsmul, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.id_apply]
  ps := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, deltaCNorm_deltaCProj h, ModuleCat.hom_add, ModuleCat.hom_id,
      ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.id_apply, LinearMap.mulLeft_apply,
      add_mul, one_mul]

end ModuleLevel

section Cyclotomic

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even

/-- The field `K_n = ℚ(ζ_{2^{n+2}})`. -/
abbrev DeltaCField (n : ℕ) : Type := CyclotomicField (2 ^ (n + 2)) ℚ

/-- `G_n = Gal(K_n/ℚ)`. -/
abbrev DeltaCGal (n : ℕ) : Type := DeltaCField n ≃ₐ[ℚ] DeltaCField n

/-- `K_n` is the `2^{n+2}`-th cyclotomic extension of `ℚ` (for the algebra structure that
`≃ₐ[ℚ]` selects; the algebra structures on `K_n` over `ℚ` agree). -/
instance deltaCFieldIsCyclotomic (n : ℕ) : IsCyclotomicExtension {2 ^ (n + 2)} ℚ (DeltaCField n) := by
  convert CyclotomicField.isCyclotomicExtension (2 ^ (n + 2)) ℚ
  exact Subsingleton.elim _ _

theorem deltaC_irreducible (n : ℕ) : Irreducible (Polynomial.cyclotomic (2 ^ (n + 2)) ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (by positivity)

/-- The cyclotomic character `G_n ≃* (ℤ/2^{n+2})ˣ` for the fixed primitive root
`IsCyclotomicExtension.zeta (2^(n+2)) ℚ K_n`. -/
noncomputable def deltaCChi (n : ℕ) : DeltaCGal n ≃* (ZMod (2 ^ (n + 2)))ˣ :=
  IsCyclotomicExtension.autEquivPow (DeltaCField n) (deltaC_irreducible n)

theorem deltaCChi_apply (n : ℕ) (σ : DeltaCGal n) :
    deltaCChi n σ =
      (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (DeltaCField n)).autToPow ℚ σ := rfl

theorem deltaCChi_spec (n : ℕ) (σ : DeltaCGal n) :
    σ (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (DeltaCField n)) =
      IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (DeltaCField n) ^
        ((deltaCChi n σ : ZMod (2 ^ (n + 2))).val) := by
  rw [deltaCChi_apply, IsPrimitiveRoot.autToPow_spec]

/-- `G_n` is commutative. -/
noncomputable instance deltaCGalCommGroup (n : ℕ) : CommGroup (DeltaCGal n) :=
  { (inferInstance : Group (DeltaCGal n)) with
    mul_comm := fun a b => (deltaCChi n).injective (by rw [map_mul, map_mul, mul_comm]) }

/-- `G_n →* Γ_n`, the cyclotomic character followed by `cycProjHom n`. -/
noncomputable def deltaCPi (n : ℕ) : DeltaCGal n →* CycGroup n :=
  (cycProjHom n).comp (deltaCChi n).toMonoidHom

theorem deltaCPi_apply (n : ℕ) (σ : DeltaCGal n) : deltaCPi n σ = cycProjHom n (deltaCChi n σ) :=
  rfl

/-- Complex conjugation: the automorphism with `χ δ = -1`. -/
noncomputable def deltaCConj (n : ℕ) : DeltaCGal n := (deltaCChi n).symm (-1)

theorem deltaCChi_conj (n : ℕ) : deltaCChi n (deltaCConj n) = -1 :=
  MulEquiv.apply_symm_apply _ _

theorem deltaC_cycProj_neg_one (n : ℕ) : cycProjHom n (-1) = 1 := by
  rw [cycProjHom_apply]
  symm
  apply cycProj_unique (ε := -1) (Or.inr rfl)
  simp

theorem deltaC_cycProj_eq_one_iff (n : ℕ) (u : (ZMod (2 ^ (n + 2)))ˣ) :
    cycProjHom n u = 1 ↔ (u = 1 ∨ u = -1) := by
  constructor
  · intro hu
    obtain ⟨ε, hε, h⟩ := cycProj_spec n u
    rw [← cycProjHom_apply, hu, toAdd_one, ZMod.val_zero, pow_zero] at h
    rcases hε with rfl | rfl
    · left
      ext
      rw [Units.val_one]
      push_cast at h
      rw [one_mul] at h
      exact h.symm
    · right
      ext
      rw [Units.val_neg, Units.val_one]
      push_cast at h
      linear_combination h
  · rintro (rfl | rfl)
    · exact map_one _
    · exact deltaC_cycProj_neg_one n

theorem deltaC_cycProj_eq_iff (n : ℕ) (u w : (ZMod (2 ^ (n + 2)))ˣ) :
    cycProjHom n u = cycProjHom n w ↔ (w = u ∨ w = -u) := by
  have hw : cycProjHom n w = cycProjHom n u * cycProjHom n (u⁻¹ * w) := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [hw, eq_comm, mul_eq_left, deltaC_cycProj_eq_one_iff, inv_mul_eq_one,
    inv_mul_eq_iff_eq_mul, mul_neg_one, eq_comm (a := u)]

theorem deltaC_cycProj_surjective (n : ℕ) : Function.Surjective (cycProjHom n) := by
  intro e
  have hc : Nat.Coprime 5 (2 ^ (n + 2)) := Nat.Coprime.pow_right (n + 2) (by norm_num)
  refine ⟨(ZMod.unitOfCoprime 5 hc) ^ (Multiplicative.toAdd e).val, ?_⟩
  rw [cycProjHom_apply]
  symm
  apply cycProj_unique (ε := 1) (Or.inl rfl)
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  push_cast
  rw [one_mul]

theorem deltaC_neg_one_ne_one (n : ℕ) : (-1 : (ZMod (2 ^ (n + 2)))ˣ) ≠ 1 := by
  intro h
  have h2 := congrArg (fun u : (ZMod (2 ^ (n + 2)))ˣ => (u : ZMod (2 ^ (n + 2)))) h
  simp only [Units.val_neg, Units.val_one] at h2
  have hlt : 2 < 2 ^ (n + 2) :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ n + 2))
  have : Fact (2 < 2 ^ (n + 2)) := ⟨hlt⟩
  exact ZMod.neg_one_ne_one h2

/-- The level-`n` setting: `deltaCPi n` is surjective with fibres `{σ, δ σ}`. -/
theorem deltaCSetup_level (n : ℕ) : DeltaCSetup (deltaCPi n) (deltaCConj n) where
  surj := (deltaC_cycProj_surjective n).comp (deltaCChi n).surjective
  fib x y := by
    rw [deltaCPi_apply, deltaCPi_apply, deltaC_cycProj_eq_iff,
      show -(deltaCChi n x) = deltaCChi n (deltaCConj n * x) by
        rw [map_mul, deltaCChi_conj, neg_one_mul],
      (deltaCChi n).injective.eq_iff, (deltaCChi n).injective.eq_iff]
  ne_one h := by
    have h1 := congrArg (deltaCChi n) h
    rw [deltaCChi_conj, map_one] at h1
    exact deltaC_neg_one_ne_one n h1

/-- The level ring `ℤ/2ⁿ[G_n]`. -/
abbrev deltaCLevel (n : ℕ) : Type := MonoidAlgebra (ZMod (2 ^ n)) (DeltaCGal n)

/-- **The level-`n` coefficient projection** `ℤ/2ⁿ[G_n] →+* ℤ/2ⁿ[Γ_n]`. -/
noncomputable def deltaCProjLevel (n : ℕ) : deltaCLevel n →+* cycLevel n :=
  (deltaCProj (ZMod (2 ^ n)) (deltaCPi n)).toRingHom

theorem deltaCProjLevel_eq (n : ℕ) :
    deltaCProjLevel n = MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ n)) (deltaCPi n) := rfl

theorem deltaCProjLevel_single (n : ℕ) (σ : DeltaCGal n) (r : ZMod (2 ^ n)) :
    deltaCProjLevel n (single σ r) = single (deltaCPi n σ) r :=
  deltaCProj_single _ _ σ r

/-- The level-`n` transfer `ℤ/2ⁿ[Γ_n] → ℤ/2ⁿ[G_n]`. -/
noncomputable def deltaCNormLevel (n : ℕ) : cycLevel n →ₗ[ZMod (2 ^ n)] deltaCLevel n :=
  deltaCNorm (ZMod (2 ^ n)) (deltaCPi n)

theorem deltaCProjLevel_norm (n : ℕ) (y : cycLevel n) :
    deltaCProjLevel n (deltaCNormLevel n y) = 2 • y :=
  deltaCProj_deltaCNorm (deltaCSetup_level n) y

theorem deltaCNormLevel_proj (n : ℕ) (x : deltaCLevel n) :
    deltaCNormLevel n (deltaCProjLevel n x) = (1 + single (deltaCConj n) 1) * x :=
  deltaCNorm_deltaCProj (deltaCSetup_level n) x

theorem deltaCProjLevel_conj (n : ℕ) : deltaCProjLevel n (single (deltaCConj n) 1) = 1 := by
  rw [deltaCProjLevel_single, deltaC_pi_delta (deltaCSetup_level n), ← one_def]

/-- `ker deltaCProjLevel ⊇ (1 - [δ])`. -/
theorem deltaCProjLevel_ker (n : ℕ) :
    Ideal.span {1 - single (deltaCConj n) (1 : ZMod (2 ^ n))} ≤ RingHom.ker (deltaCProjLevel n) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one,
    deltaCProjLevel_conj, sub_self]

/-- The integral relations at level `n`, in `ℤ/2ⁿ`-modules; after any additive functor that
inverts `2` they give the `e₊`-decomposition (`DeltaCRel.map`, `DeltaCRel.toData`). -/
theorem deltaCRel_level (n : ℕ) :
    DeltaCRel (ModuleCat.ofHom (LinearMap.mulLeft (ZMod (2 ^ n))
        (single (deltaCConj n) 1 : deltaCLevel n)))
      (ModuleCat.ofHom (deltaCProj (ZMod (2 ^ n)) (deltaCPi n)).toLinearMap)
      (ModuleCat.ofHom (deltaCNormLevel n)) :=
  deltaCRel_moduleCat (deltaCSetup_level n)

theorem deltaC_two_pow_dvd (n : ℕ) : 2 ^ (n + 2) ∣ 2 ^ (n + 1 + 2) := pow_dvd_pow 2 (by omega)

/-- The reduction `(ℤ/2^{n+3})ˣ →* (ℤ/2^{n+2})ˣ`. -/
noncomputable def deltaCUnitsRed (n : ℕ) : (ZMod (2 ^ (n + 1 + 2)))ˣ →* (ZMod (2 ^ (n + 2)))ˣ :=
  Units.map (ZMod.castHom (deltaC_two_pow_dvd n) (ZMod (2 ^ (n + 2)))).toMonoidHom

/-- The transition `G_{n+1} →* G_n`, characterised by `χ_n (res σ) = χ_{n+1} σ mod 2^{n+2}`
(restriction, see `deltaCGalRes_restrict`). -/
noncomputable def deltaCGalRes (n : ℕ) : DeltaCGal (n + 1) →* DeltaCGal n :=
  (deltaCChi n).symm.toMonoidHom.comp ((deltaCUnitsRed n).comp (deltaCChi (n + 1)).toMonoidHom)

theorem deltaCChi_galRes (n : ℕ) (σ : DeltaCGal (n + 1)) :
    deltaCChi n (deltaCGalRes n σ) = deltaCUnitsRed n (deltaCChi (n + 1) σ) :=
  MulEquiv.apply_symm_apply _ _

theorem deltaCGalRes_conj (n : ℕ) : deltaCGalRes n (deltaCConj (n + 1)) = deltaCConj n := by
  apply (deltaCChi n).injective
  rw [deltaCChi_galRes, deltaCChi_conj, deltaCChi_conj]
  ext
  change ZMod.castHom (deltaC_two_pow_dvd n) (ZMod (2 ^ (n + 2)))
      ((-1 : (ZMod (2 ^ (n + 1 + 2)))ˣ) : ZMod (2 ^ (n + 1 + 2))) = _
  rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one, map_neg, map_one]

/-- `deltaCGalRes` is restriction: for any embedding `ι : K_n →ₐ[ℚ] K_{n+1}` with
`ι ζ_{n+2} = ζ_{n+3}²`, `ι ∘ deltaCGalRes n σ = σ ∘ ι`. -/
theorem deltaCGalRes_restrict (n : ℕ) (ι : DeltaCField n →ₐ[ℚ] DeltaCField (n + 1))
    (hι : ι (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (DeltaCField n)) =
      IsCyclotomicExtension.zeta (2 ^ (n + 1 + 2)) ℚ (DeltaCField (n + 1)) ^ 2)
    (σ : DeltaCGal (n + 1)) (x : DeltaCField n) : ι (deltaCGalRes n σ x) = σ (ι x) := by
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (DeltaCField n)
  have hζ' := IsCyclotomicExtension.zeta_spec (2 ^ (n + 1 + 2)) ℚ (DeltaCField (n + 1))
  have hμ : (IsCyclotomicExtension.zeta (2 ^ (n + 1 + 2)) ℚ (DeltaCField (n + 1)) ^ 2) ^
      (2 ^ (n + 2)) = 1 := by
    rw [← pow_mul, show 2 * 2 ^ (n + 2) = 2 ^ (n + 1 + 2) by ring, hζ'.pow_eq_one]
  have hmod : ∀ k : ℕ,
      (IsCyclotomicExtension.zeta (2 ^ (n + 1 + 2)) ℚ (DeltaCField (n + 1)) ^ 2) ^
        (k % 2 ^ (n + 2)) =
      (IsCyclotomicExtension.zeta (2 ^ (n + 1 + 2)) ℚ (DeltaCField (n + 1)) ^ 2) ^ k := by
    intro k
    conv_rhs => rw [← Nat.mod_add_div k (2 ^ (n + 2)), pow_add, pow_mul, hμ, one_pow, mul_one]
  have hv : ((deltaCUnitsRed n (deltaCChi (n + 1) σ) : ZMod (2 ^ (n + 2)))).val =
      ((deltaCChi (n + 1) σ : ZMod (2 ^ (n + 1 + 2)))).val % 2 ^ (n + 2) := by
    change (ZMod.castHom (deltaC_two_pow_dvd n) (ZMod (2 ^ (n + 2)))
      (deltaCChi (n + 1) σ : ZMod (2 ^ (n + 1 + 2)))).val = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have key : ι.comp (deltaCGalRes n σ).toAlgHom = σ.toAlgHom.comp ι := by
    apply (hζ.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, deltaCChi_spec, map_pow, hι, map_pow,
      deltaCChi_spec (n + 1), deltaCChi_galRes, hv, hmod, ← pow_mul, ← pow_mul, mul_comm]
  exact congrArg (fun φ : DeltaCField n →ₐ[ℚ] DeltaCField (n + 1) => φ x) key

theorem deltaC_cycProj_red (n : ℕ) (u : (ZMod (2 ^ (n + 1 + 2)))ˣ) :
    cycGroupReduction n (cycProjHom (n + 1) u) = cycProjHom n (deltaCUnitsRed n u) := by
  obtain ⟨ε, hε, h⟩ := cycProj_spec (n + 1) u
  rw [cycProjHom_apply n]
  apply cycProj_unique hε
  have h' := congrArg (ZMod.castHom (deltaC_two_pow_dvd n) (ZMod (2 ^ (n + 2)))) h
  rw [map_pow, map_mul, map_intCast, map_ofNat, ← cycProjHom_apply] at h'
  have hv : (Multiplicative.toAdd (cycGroupReduction n (cycProjHom (n + 1) u))).val =
      (Multiplicative.toAdd (cycProjHom (n + 1) u)).val % 2 ^ n := by
    change (ZMod.castHom (cyc_dvd n) (ZMod (2 ^ n))
      (Multiplicative.toAdd (cycProjHom (n + 1) u))).val = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hv, five_pow_mod, h']
  rfl

theorem deltaCPi_galRes (n : ℕ) (σ : DeltaCGal (n + 1)) :
    deltaCPi n (deltaCGalRes n σ) = cycGroupReduction n (deltaCPi (n + 1) σ) := by
  rw [deltaCPi_apply, deltaCChi_galRes, ← deltaC_cycProj_red, deltaCPi_apply]

/-- The transition `ℤ/2ⁿ⁺¹[G_{n+1}] →+* ℤ/2ⁿ[G_n]`: reduce the coefficients, then restrict. -/
noncomputable def deltaCGalTransition (n : ℕ) : deltaCLevel (n + 1) →+* deltaCLevel n :=
  (MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ n)) (deltaCGalRes n)).comp
    (MonoidAlgebra.mapRingHom (DeltaCGal (n + 1)) (cycCoeffReduction n))

theorem deltaCGalTransition_single (n : ℕ) (σ : DeltaCGal (n + 1)) (r : ZMod (2 ^ (n + 1))) :
    deltaCGalTransition n (single σ r) = single (deltaCGalRes n σ) (cycCoeffReduction n r) := by
  simp [deltaCGalTransition]

theorem deltaC_cycTransition_single (n : ℕ) (γ : CycGroup (n + 1)) (r : ZMod (2 ^ (n + 1))) :
    cycTransition n (single γ r) = single (cycGroupReduction n γ) (cycCoeffReduction n r) := by
  simp [cycTransition]

/-- **Compatibility with the tower**: `cycTransition n ∘ p_{n+1} = p_n ∘ deltaCGalTransition n`. -/
theorem deltaCProjLevel_transition (n : ℕ) :
    (cycTransition n).comp (deltaCProjLevel (n + 1)) =
      (deltaCProjLevel n).comp (deltaCGalTransition n) := by
  apply RingHom.ext
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, hx, hx']
  | single σ r =>
    rw [RingHom.comp_apply, RingHom.comp_apply, deltaCProjLevel_single,
      deltaC_cycTransition_single, deltaCGalTransition_single, deltaCProjLevel_single,
      deltaCPi_galRes]

/-- Compatibility of the transfers with the tower. -/
theorem deltaCNormLevel_transition (n : ℕ) (y : cycLevel (n + 1)) :
    deltaCNormLevel n (cycTransition n y) = deltaCGalTransition n (deltaCNormLevel (n + 1) y) := by
  have e1 : cycTransition n y = mapDomain (cycGroupReduction n)
      (MonoidAlgebra.mapRingHom (CycGroup (n + 1)) (cycCoeffReduction n) y) := rfl
  have e2 : ∀ z : deltaCLevel (n + 1), deltaCGalTransition n z = mapDomain (deltaCGalRes n)
      (MonoidAlgebra.mapRingHom (DeltaCGal (n + 1)) (cycCoeffReduction n) z) := fun _ => rfl
  rw [e1, e2, deltaCNormLevel, deltaCNormLevel,
    deltaCNorm_transition (deltaCGalRes n) (cycGroupReduction n) (deltaCSetup_level n)
      (deltaCSetup_level (n + 1)) (fun x => (deltaCPi_galRes n x).symm) (deltaCGalRes_conj n),
    deltaCNorm_coeffChange]

/-- The inverse system `lim_n ℤ/2ⁿ[G_n]`. -/
abbrev deltaCLevelLim : Type := seqRingLim deltaCGalTransition

/-- **The limit coefficient projection** `lim_n ℤ/2ⁿ[G_n] →+* lim_n ℤ/2ⁿ[Γ_n]`. -/
noncomputable def deltaCProjLim : deltaCLevelLim →+* cycIwasawaRing :=
  RingHom.codRestrict
    (RingHom.pi fun n => (deltaCProjLevel n).comp (seqRingLimProj deltaCGalTransition n))
    (seqRingLim cycTransition) (fun x n => by
      change cycTransition n (deltaCProjLevel (n + 1) (x.1 (n + 1))) = deltaCProjLevel n (x.1 n)
      rw [← RingHom.comp_apply, deltaCProjLevel_transition, RingHom.comp_apply]
      exact congrArg (deltaCProjLevel n) (x.2 n))

theorem deltaCProjLim_proj (x : deltaCLevelLim) (n : ℕ) :
    seqRingLimProj cycTransition n (deltaCProjLim x) =
      deltaCProjLevel n (seqRingLimProj deltaCGalTransition n x) := rfl

/-- The compatible family `([δ_n])_n` of complex conjugations. -/
noncomputable def deltaCConjLim : deltaCLevelLim :=
  ⟨fun n => single (deltaCConj n) 1, fun n => by
    change deltaCGalTransition n (single (deltaCConj (n + 1)) 1) = single (deltaCConj n) 1
    rw [deltaCGalTransition_single, deltaCGalRes_conj, map_one]⟩

theorem deltaCProjLim_conj : deltaCProjLim deltaCConjLim = 1 := by
  apply Subtype.ext
  funext n
  exact deltaCProjLevel_conj n

/-- `ker deltaCProjLim ⊇ (1 - [δ])`. -/
theorem deltaCProjLim_ker :
    Ideal.span {1 - deltaCConjLim} ≤ RingHom.ker deltaCProjLim := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one,
    deltaCProjLim_conj, sub_self]

/-- **The limit transfer** `lim_n ℤ/2ⁿ[Γ_n] → lim_n ℤ/2ⁿ[G_n]`. -/
noncomputable def deltaCNormLim : cycIwasawaRing →+ deltaCLevelLim where
  toFun y := ⟨fun n => deltaCNormLevel n (y.1 n), fun n => by
    change deltaCGalTransition n (deltaCNormLevel (n + 1) (y.1 (n + 1))) = deltaCNormLevel n (y.1 n)
    rw [← deltaCNormLevel_transition]
    exact congrArg (deltaCNormLevel n) (y.2 n)⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero (deltaCNormLevel n)
  map_add' y y' := by
    apply Subtype.ext
    funext n
    exact map_add (deltaCNormLevel n) (y.1 n) (y'.1 n)

theorem deltaCNormLim_proj_apply (y : cycIwasawaRing) (n : ℕ) :
    seqRingLimProj deltaCGalTransition n (deltaCNormLim y) =
      deltaCNormLevel n (seqRingLimProj cycTransition n y) := rfl

/-- `p ∘ s = 2` in the limit. -/
theorem deltaCProjLim_norm (y : cycIwasawaRing) : deltaCProjLim (deltaCNormLim y) = 2 • y := by
  apply Subtype.ext
  funext n
  exact deltaCProjLevel_norm n (y.1 n)

/-- `s ∘ p = 1 + [δ]` in the limit. -/
theorem deltaCNormLim_proj (x : deltaCLevelLim) :
    deltaCNormLim (deltaCProjLim x) = (1 + deltaCConjLim) * x := by
  apply Subtype.ext
  funext n
  exact deltaCNormLevel_proj n (x.1 n)

end Cyclotomic

section Coinduced

open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.KatoGaloisCoinduction

variable {G : Type u} [Group G] {Γ Γp : Type u} [Group Γ] [Group Γp] (q : G →* Γ)
  (π : Γ →* Γp)

/-- Pulling back along `π`: `(s g) x = g (π x)`. -/
def deltaCPullHom (M : Action AddCommGrpCat.{u} G) : (Γp → M.V) →+ (Γ → M.V) where
  toFun g x := g (π x)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma deltaCPullHom_apply (M : Action AddCommGrpCat.{u} G) (g : Γp → M.V) (x : Γ) :
    deltaCPullHom π M g x = g (π x) := rfl

lemma deltaCPullHom_shift (M : Action AddCommGrpCat.{u} G) (σ : G) (g : Γp → M.V) :
    deltaCPullHom π M (galCoindTensorShift (π.comp q) M σ g) =
      galCoindTensorShift q M σ (deltaCPullHom π M g) := by
  funext x
  change (M.ρ σ).asHom.hom (g (π x * π (q σ))) = (M.ρ σ).asHom.hom (g (π (x * q σ)))
  rw [map_mul]

variable [DecidableEq Γp]

/-- Summing over the fibres of `π`: `(p f) y = ∑_{π x = y} f x`. This is the coefficient
projection, the matrix `(x, y) ↦ [π x = y]`. -/
noncomputable def deltaCFibSumHom [Finite Γ] (M : Action AddCommGrpCat.{u} G) : (Γ → M.V) →+ (Γp → M.V) where
  toFun f y := ∑ᶠ x, if π x = y then f x else 0
  map_zero' := by
    funext y
    simp
  map_add' f f' := by
    funext y
    rw [Pi.add_apply, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    refine finsum_congr fun x => ?_
    split_ifs
    · rfl
    · rw [add_zero]

lemma deltaCFibSumHom_apply [Finite Γ] (M : Action AddCommGrpCat.{u} G) (f : Γ → M.V) (y : Γp) :
    deltaCFibSumHom π M f y = ∑ᶠ x, if π x = y then f x else 0 := rfl

lemma deltaCFibSumHom_shift [Finite Γ] (M : Action AddCommGrpCat.{u} G) (σ : G) (f : Γ → M.V) :
    deltaCFibSumHom π M (galCoindTensorShift q M σ f) =
      galCoindTensorShift (π.comp q) M σ (deltaCFibSumHom π M f) := by
  funext y
  change (∑ᶠ x, if π x = y then (M.ρ σ).asHom.hom (f (x * q σ)) else 0) =
    (M.ρ σ).asHom.hom (∑ᶠ x, if π x = y * π (q σ) then f x else 0)
  rw [(M.ρ σ).asHom.hom.map_finsum (Set.toFinite _)]
  conv_rhs => rw [← finsum_comp_equiv (Equiv.mulRight (q σ))]
  refine finsum_congr fun x => ?_
  rw [Equiv.coe_mulRight, map_mul]
  simp only [mul_left_inj]
  split_ifs
  · rfl
  · rw [map_zero]


/-- Summing over the fibres and then over `Γp` is summing over `Γ`. -/
lemma deltaCFibSumHom_sum [Finite Γ] [Finite Γp] (M : Action AddCommGrpCat.{u} G) (f : Γ → M.V) :
    galCoindSumHom M (deltaCFibSumHom π M f) = galCoindSumHom M f := by
  change (∑ᶠ y, ∑ᶠ x, if π x = y then f x else 0) = ∑ᶠ x, f x
  have : Fintype Γ := Fintype.ofFinite Γ
  have : Fintype Γp := Fintype.ofFinite Γp
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_univ _)

variable {π} {δ : Γ}

/-- The fibre sum over the fibre through `x` is `f x + f (δ * x)`. -/
lemma deltaCFibSumHom_fibre [Finite Γ] (h : DeltaCSetup π δ) (M : Action AddCommGrpCat.{u} G)
    (f : Γ → M.V) (x : Γ) : deltaCFibSumHom π M f (π x) = f x + f (δ * x) := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  rw [deltaCFibSumHom_apply, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  have hfil : Finset.univ.filter (fun z => π z = π x) = {x, δ * x} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, eq_comm, h.fib x z]
    exact ⟨fun hz => hz.2, fun hz => ⟨Finset.mem_univ z, hz⟩⟩
  rw [hfil, Finset.sum_pair (deltaC_ne_delta_mul h x)]

/-- `p ∘ s = 2` on functions. -/
lemma deltaCFibSumHom_pull [Finite Γ] (h : DeltaCSetup π δ) (M : Action AddCommGrpCat.{u} G)
    (g : Γp → M.V) : deltaCFibSumHom π M (deltaCPullHom π M g) = 2 • g := by
  funext y
  obtain ⟨x, rfl⟩ := h.surj y
  rw [deltaCFibSumHom_fibre h, deltaCPullHom_apply, deltaCPullHom_apply, deltaC_pi_delta_mul h,
    Pi.smul_apply, two_smul]

/-- `s ∘ p = 1 + (translation by δ)` on functions. -/
lemma deltaCPullHom_fibSum [Finite Γ] (h : DeltaCSetup π δ) (M : Action AddCommGrpCat.{u} G)
    (f : Γ → M.V) :
    deltaCPullHom π M (deltaCFibSumHom π M f) = f + galCoindTensorTranslateHom M δ f := by
  funext x
  rw [deltaCPullHom_apply, deltaCFibSumHom_fibre h]
  rfl

omit [DecidableEq Γp] in
theorem deltaC_continuous_comp [TopologicalSpace G] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace Γp] (π : Γ →* Γp) (hq : Continuous q) : Continuous (π.comp q) :=
  (continuous_of_discreteTopology (f := π)).comp hq

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [TopologicalSpace Γp] [DiscreteTopology Γp] (hq : Continuous q) [Finite Γ] [Finite Γp]


variable (π) in
/-- **The coefficient projection** `galCoindTensor q ⟶ galCoindTensor (π ∘ q)`, summing over
the fibres of `π`. -/
noncomputable def deltaCModProj :
    galCoindTensor q hq ⟶ galCoindTensor (π.comp q) (deltaC_continuous_comp q π hq) where
  app M := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (deltaCFibSumHom π M.obj)
      comm := fun σ => by
        ext f
        exact deltaCFibSumHom_shift q π M.obj σ f }
  naturality M M' α := by
    ext f
    funext y
    change (∑ᶠ x, if π x = y then α.hom.hom.hom (f x) else 0) =
      α.hom.hom.hom (∑ᶠ x, if π x = y then f x else 0)
    rw [α.hom.hom.hom.map_finsum (Set.toFinite _)]
    refine finsum_congr fun x => ?_
    split_ifs
    · rfl
    · rw [map_zero]

omit [DecidableEq Γp] in
variable (π) in
/-- **The transfer** `galCoindTensor (π ∘ q) ⟶ galCoindTensor q`, pulling back along `π`. -/
def deltaCModNorm :
    galCoindTensor (π.comp q) (deltaC_continuous_comp q π hq) ⟶ galCoindTensor q hq where
  app M := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (deltaCPullHom π M.obj)
      comm := fun σ => by
        ext g
        exact deltaCPullHom_shift q π M.obj σ g }
  naturality _ _ _ := by
    ext g
    rfl

lemma deltaCModProj_app_apply (M : DiscreteGMod G) (f : Γ → M.obj.V) :
    ((deltaCModProj q π hq).app M).hom.hom.hom f = deltaCFibSumHom π M.obj f := rfl

omit [DecidableEq Γp] in
lemma deltaCModNorm_app_apply (M : DiscreteGMod G) (g : Γp → M.obj.V) :
    ((deltaCModNorm q π hq).app M).hom.hom.hom g = fun x => g (π x) := rfl

/-- `p ∘ s = 2`. -/
theorem deltaCModNorm_comp_proj (h : DeltaCSetup π δ) :
    deltaCModNorm q π hq ≫ deltaCModProj q π hq = 2 • 𝟙 _ := by
  ext M g
  rw [NatTrans.app_nsmul, NatTrans.id_app]
  change deltaCFibSumHom π M.obj (deltaCPullHom π M.obj g) = 2 • g
  exact deltaCFibSumHom_pull h M.obj g

/-- `s ∘ p = 1 + (translation by δ)`. -/
theorem deltaCModProj_comp_norm (h : DeltaCSetup π δ) :
    deltaCModProj q π hq ≫ deltaCModNorm q π hq = 𝟙 _ + galCoindTensorTranslate q hq δ := by
  ext M f
  rw [NatTrans.app_add, NatTrans.id_app]
  change deltaCPullHom π M.obj (deltaCFibSumHom π M.obj f) =
    (show Γ → M.obj.V from f) + galCoindTensorTranslateHom M.obj δ f
  exact deltaCPullHom_fibSum h M.obj f

/-- The integral relations for `d = translation by δ`, `p = deltaCModProj`,
`s = deltaCModNorm`, in the (preadditive) functor category; after an additive functor that
inverts `2` they give the `e₊`-decomposition. -/
theorem deltaCRel_coind (h : DeltaCSetup π δ) :
    DeltaCRel (galCoindTensorTranslate q hq δ) (deltaCModProj q π hq) (deltaCModNorm q π hq) where
  dd := by rw [← galCoindTensorTranslate_mul, deltaC_delta_mul_delta h, galCoindTensorTranslate_one]
  sp := deltaCModNorm_comp_proj q hq h
  ps := deltaCModProj_comp_norm q hq h

/-- The integral relations objectwise, for every discrete `G`-module `M`. -/
theorem deltaCRel_coind_app (h : DeltaCSetup π δ) (M : DiscreteGMod G) :
    DeltaCRel ((galCoindTensorTranslate q hq δ).app M) ((deltaCModProj q π hq).app M)
      ((deltaCModNorm q π hq).app M) :=
  (deltaCRel_coind q hq h).map ((evaluation (DiscreteGMod G) (DiscreteGMod G)).obj M)

/-- The projection is compatible with the augmentations. -/
theorem deltaCModProj_comp_sum :
    deltaCModProj q π hq ≫ galCoindSum (π.comp q) (deltaC_continuous_comp q π hq) =
      galCoindSum q hq := by
  ext M f
  exact deltaCFibSumHom_sum π M.obj f

end Coinduced

end ZInQ.Contrib.KatoDeltaComponent
