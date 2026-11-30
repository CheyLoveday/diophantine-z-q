import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCycAlgebra

/-!
# K16 local cones at finite level: algebra for the `Λ`-linear identification

Notation: `Λ = cycIwasawaRing`, acting on `cycLevel n = ℤ/2ⁿ[Γ_n]` through the projection
(lane L3's `cycLevelModule`) and coordinatewise on `cycConeLevel ι n = ι → ℤ/2ⁿ[Γ_n]`.

* `kerLinEquivOfConjNeg`, `cokerLinEquivOfConjNeg`: the `R`-linear forms of the kernel and
  cokernel transport under a linear equivalence carrying `f` to `-g`.
* `levelMul_eq_sum`: `z * w = Σ_g (z_g).val • ([g] * w)` in `ℤ/2ⁿ[Γ_n]`.
* `cycConeLevel_smul_eq_sum`: hence `l • y = Σ_g (proj_n l)_g.val • ([g] · y)` on
  `cycConeLevel ι n`; the action of `Λ` is determined by the action of the group elements `[g]`
  and the additive structure.
* `cycTensEquiv_rightMul`: if `r : B → B` is right multiplication by `[g]` in the coordinates
  `eP`, then `id ⊗ r` corresponds to multiplication by `[g]` under `cycTensEquiv`.
* `tens_map_id_comm`: `(L ⊗ id) ∘ (id ⊗ R) = (id ⊗ R) ∘ (L ⊗ id)`.
-/

universe u w v₁ v₂

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

section LinAlgebra

variable {R : Type w} [Ring R] {X : Type v₁} {Y : Type v₂} [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

/-- Kernels correspond under a linear equivalence carrying `f` to `-g`. -/
theorem linKer_map_of_conjNeg (e : X ≃ₗ[R] Y) (f : X →ₗ[R] X) (g : Y →ₗ[R] Y)
    (h : ∀ x, e (f x) = -g (e x)) :
    (LinearMap.ker f).map (e : X →ₗ[R] Y) = LinearMap.ker g := by
  ext y
  rw [Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker] at hx
    rw [LinearEquiv.coe_coe, ← neg_eq_zero, ← h, hx, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, by rw [LinearEquiv.coe_coe, e.apply_symm_apply]⟩
    rw [LinearMap.mem_ker]
    apply e.injective
    rw [h, e.apply_symm_apply, hy, neg_zero, map_zero]

/-- Ranges correspond under a linear equivalence carrying `f` to `-g`. -/
theorem linRange_map_of_conjNeg (e : X ≃ₗ[R] Y) (f : X →ₗ[R] X) (g : Y →ₗ[R] Y)
    (h : ∀ x, e (f x) = -g (e x)) :
    (LinearMap.range f).map (e : X →ₗ[R] Y) = LinearMap.range g := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨-(e x), by rw [map_neg, LinearEquiv.coe_coe, h]⟩
  · rintro ⟨z, rfl⟩
    refine ⟨f (-(e.symm z)), ⟨_, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, h, map_neg, e.apply_symm_apply, map_neg, neg_neg]

/-- **Kernels, linearly**: `ker f ≃ₗ[R] ker g` when `e ∘ f = -g ∘ e`. -/
def kerLinEquivOfConjNeg (e : X ≃ₗ[R] Y) (f : X →ₗ[R] X) (g : Y →ₗ[R] Y)
    (h : ∀ x, e (f x) = -g (e x)) : LinearMap.ker f ≃ₗ[R] LinearMap.ker g :=
  e.ofSubmodules _ _ (linKer_map_of_conjNeg e f g h)

theorem kerLinEquivOfConjNeg_apply (e : X ≃ₗ[R] Y) (f : X →ₗ[R] X) (g : Y →ₗ[R] Y)
    (h : ∀ x, e (f x) = -g (e x)) (x : LinearMap.ker f) :
    ((kerLinEquivOfConjNeg e f g h x : LinearMap.ker g) : Y) = e x :=
  rfl

/-- **Cokernels, linearly**: `X ⧸ range f ≃ₗ[R] Y ⧸ range g` when `e ∘ f = -g ∘ e`. -/
def cokerLinEquivOfConjNeg (e : X ≃ₗ[R] Y) (f : X →ₗ[R] X) (g : Y →ₗ[R] Y)
    (h : ∀ x, e (f x) = -g (e x)) : (X ⧸ LinearMap.range f) ≃ₗ[R] (Y ⧸ LinearMap.range g) :=
  Submodule.Quotient.equiv _ _ e (linRange_map_of_conjNeg e f g h)

theorem cokerLinEquivOfConjNeg_mk (e : X ≃ₗ[R] Y) (f : X →ₗ[R] X) (g : Y →ₗ[R] Y)
    (h : ∀ x, e (f x) = -g (e x)) (x : X) :
    cokerLinEquivOfConjNeg e f g h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) :=
  rfl

end LinAlgebra

section Level

/-- The coordinatewise action of `Λ` on `cycConeLevel ι n`. -/
theorem cycConeLevel_smul_apply {ι : Type} (n : ℕ) (l : cycIwasawaRing) (y : cycConeLevel ι n)
    (i : ι) : (l • y) i = seqRingLimProj cycTransition n l * y i :=
  rfl

/-- **Expansion in the group elements**: `z * w = Σ_g (z_g).val • ([g] * w)` in `ℤ/2ⁿ[Γ_n]`. -/
theorem levelMul_eq_sum (n : ℕ) (z w : cycLevel n) :
    z * w = z.coeff.sum fun g c => c.val • (MonoidAlgebra.single g 1 * w) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single z]
  rw [Finsupp.sum_mul]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [← smul_mul_assoc, MonoidAlgebra.smul_single, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- **The action of `Λ` through the group elements**: on `cycConeLevel ι n`,
`l • y = Σ_g (proj_n l)_g.val • ([g] · y)`. -/
theorem cycConeLevel_smul_eq_sum {ι : Type} (n : ℕ) (l : cycIwasawaRing) (y : cycConeLevel ι n) :
    l • y = (seqRingLimProj cycTransition n l).coeff.sum fun g c =>
      c.val • (fun i => MonoidAlgebra.single g 1 * y i) := by
  funext i
  rw [cycConeLevel_smul_apply, levelMul_eq_sum, Finsupp.sum_apply']
  rfl

end Level

section Tens

variable {A A' B B' : Type u} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
  [AddCommGroup B']

/-- `(L ⊗ id) ∘ (id ⊗ R) = (id ⊗ R) ∘ (L ⊗ id)`. -/
theorem tens_map_id_comm (L : A →ₗ[ℤ] A') (R : B →ₗ[ℤ] B') (t : A ⊗[ℤ] B) :
    TensorProduct.map L LinearMap.id (TensorProduct.map LinearMap.id R t) =
      TensorProduct.map LinearMap.id R (TensorProduct.map L LinearMap.id t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {ι : Type}

/-- **Right multiplication by `[g]`**: if `r` is right multiplication by `[g]` in the coordinates
`eP`, then `id ⊗ r` is multiplication by `[g]` (coordinatewise) under `cycTensEquiv`. -/
theorem cycTensEquiv_rightMul (n : ℕ) (eN : A ≃+ (ι → ZMod (2 ^ n)))
    (eP : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (r : B →ₗ[ℤ] B) (g : CycGroup n)
    (hr : ∀ b, eP (r b) = eP b * MonoidAlgebra.single g 1) (t : A ⊗[ℤ] B) :
    cycTensEquiv n eN eP (TensorProduct.map LinearMap.id r t) =
      fun i => MonoidAlgebra.single g 1 * cycTensEquiv n eN eP t i := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    funext i
    rw [TensorProduct.map_tmul, LinearMap.id_apply, cycTensEquiv_tmul, cycTensEquiv_tmul, hr,
      map_mul, intToLevel_single, Int.cast_one]
    ring
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    funext i
    simp only [Pi.add_apply, mul_add]

end Tens

end ZInQ.Contrib.K16LocalCone
