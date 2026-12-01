import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterIntegral

/-!
# Theorem 5.3, Lane RC11-even: the group ring `𝒪₀[G]` is a local ring

The minimal-model step behind (E.3) (tex 7498–7507) runs over the group ring
`B = 𝒪[G]`, `G = 𝔽₂^{nb}`, and needs `B` to be local: "A minimal finite free `B`-model has zero
residual differential". The text works with the complete ring `𝒪`. This file proves the
statement for every commutative local ring `R` whose maximal ideal contains `2`, which covers
`𝒪₀ = Λ_{(2)}`. The group ring is used as `AddMonoidAlgebra R (Fin b → ZMod 2)`.

The proof is elementary (PROVED):
* `sq_sub_augmentation_mem` — for every `y ∈ R[G]`, `(y − ε(y))² ∈ 2 R[G]`. Indeed
  `(g − 1)² = 2(1 − g)`, because `g + g = 0` in `G`;
* `isUnit_two_mul_add_one` — `2` lies in the Jacobson radical of `R[G]`. The ring `R[G]` is finite
  over `R`, so every maximal ideal of `R[G]` lies over the maximal ideal of `R`;
* `isUnit_of_isUnit_augmentation` — `x` is a unit as soon as its augmentation is. Write
  `x = ε(x) + y`; then `x (ε(x) − y) = ε(x)² − y²`, and `ε(x)² − y² ∈ ε(x)² (1 + 2 R[G])`;
* `isLocalRing_addMonoidAlgebra`, `isLocalRing_lamTwoGroupRing` — the group ring is local.
-/

universe u

namespace ZInQ.Manuscript.RC.Even.Outer

open AddMonoidAlgebra

section GroupRingLocal

variable {R : Type u} [CommRing R] {b : ℕ}

/-- The augmentation `ε : R[G] → R`, `g ↦ 1`. -/
noncomputable def augmentation (R : Type u) [CommRing R] (b : ℕ) :
    AddMonoidAlgebra R (Fin b → ZMod 2) →ₐ[R] R :=
  AddMonoidAlgebra.lift R R (Fin b → ZMod 2) 1

theorem augmentation_single (g : Fin b → ZMod 2) (r : R) :
    augmentation R b (single g r) = r := by
  rw [augmentation, AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

theorem augmentation_algebraMap (r : R) :
    augmentation R b (algebraMap R (AddMonoidAlgebra R (Fin b → ZMod 2)) r) = r :=
  AlgHom.commutes _ r

/-- Every element of `G = 𝔽₂^b` has order dividing two. -/
theorem add_self_eq_zero_vec (g : Fin b → ZMod 2) : g + g = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (g i)

/-- **`(y − ε(y))² ∈ 2 R[G]`** (PROVED). -/
theorem sq_sub_augmentation_mem (y : AddMonoidAlgebra R (Fin b → ZMod 2)) :
    (y - algebraMap R _ (augmentation R b y)) ^ 2 ∈
      Ideal.span {(2 : AddMonoidAlgebra R (Fin b → ZMod 2))} := by
  set I := Ideal.span {(2 : AddMonoidAlgebra R (Fin b → ZMod 2))}
  have h2 : (2 : AddMonoidAlgebra R (Fin b → ZMod 2)) ∈ I := Ideal.subset_span rfl
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have he : x + y - algebraMap R _ (augmentation R b (x + y)) =
        (x - algebraMap R _ (augmentation R b x)) + (y - algebraMap R _ (augmentation R b y)) := by
      rw [map_add, map_add]
      ring
    rw [he]
    have hsq : ∀ X Y : AddMonoidAlgebra R (Fin b → ZMod 2),
        (X + Y) ^ 2 = X ^ 2 + Y ^ 2 + (X * Y) * 2 := fun X Y => by ring
    rw [hsq]
    exact I.add_mem (I.add_mem hx hy) (I.mul_mem_left _ h2)
  | single m r =>
    rw [augmentation_single, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hss : single m r * single m r = single 0 r * single 0 r := by
      rw [single_mul_single, single_mul_single, add_self_eq_zero_vec, add_zero]
    have hst : single m r * single 0 r = single m (r * r) := by
      rw [single_mul_single, add_zero]
    have he : (single m r - single 0 r) ^ 2 =
        (single 0 r * single 0 r - single m (r * r)) * (2 : AddMonoidAlgebra R (Fin b → ZMod 2)) := by
      rw [← hst]
      linear_combination hss
    rw [he]
    exact I.mul_mem_left _ h2

/-- **`y² ∈ 2 R[G]` on the augmentation ideal** (PROVED). -/
theorem sq_mem_of_augmentation_eq_zero {y : AddMonoidAlgebra R (Fin b → ZMod 2)}
    (hy : augmentation R b y = 0) :
    y ^ 2 ∈ Ideal.span {(2 : AddMonoidAlgebra R (Fin b → ZMod 2))} := by
  have h := sq_sub_augmentation_mem y
  rwa [hy, map_zero, sub_zero] at h

variable [IsLocalRing R]

/-- **`2` lies in the Jacobson radical of `R[G]`** (PROVED): every maximal ideal of the finite
`R`-algebra `R[G]` lies over the maximal ideal of `R`, which contains `2`. -/
theorem isUnit_two_mul_add_one (h2 : (2 : R) ∈ IsLocalRing.maximalIdeal R)
    (z : AddMonoidAlgebra R (Fin b → ZMod 2)) : IsUnit (2 * z + 1) := by
  by_contra hne
  obtain ⟨M, hM, hzM⟩ := exists_max_ideal_of_mem_nonunits hne
  have hU : (Ideal.under R M).IsMaximal := Ideal.IsMaximal.under R M
  have heq := IsLocalRing.eq_maximalIdeal hU
  have h2M : (2 : AddMonoidAlgebra R (Fin b → ZMod 2)) ∈ M := by
    have h2U : (2 : R) ∈ Ideal.under R M := heq ▸ h2
    rw [Ideal.under_def, Ideal.mem_comap, map_ofNat] at h2U
    exact h2U
  have h1 : (1 : AddMonoidAlgebra R (Fin b → ZMod 2)) ∈ M := by
    have h := M.sub_mem hzM (M.mul_mem_right z h2M)
    rwa [add_sub_cancel_left] at h
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)

/-- **A group-ring element whose augmentation is a unit is a unit** (PROVED). -/
theorem isUnit_of_isUnit_augmentation (h2 : (2 : R) ∈ IsLocalRing.maximalIdeal R)
    {x : AddMonoidAlgebra R (Fin b → ZMod 2)} (hx : IsUnit (augmentation R b x)) : IsUnit x := by
  set a := augmentation R b x with ha
  set A := algebraMap R (AddMonoidAlgebra R (Fin b → ZMod 2))
  set y := x - A a with hy
  have hy0 : augmentation R b y = 0 := by
    rw [hy, map_sub, augmentation_algebraMap, ← ha, sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (sq_mem_of_augmentation_eq_zero hy0)
  have hv : IsUnit (A (a ^ 2)) := (hx.pow 2).map A
  obtain ⟨v, hvA⟩ := hv
  have key : x * (A a - y) = A (a ^ 2) * (2 * (-(↑v⁻¹ * w)) + 1) := by
    have hx' : x = A a + y := by rw [hy]; ring
    calc x * (A a - y) = A a ^ 2 - y ^ 2 := by rw [hx']; ring
      _ = A (a ^ 2) - w * 2 := by rw [map_pow, hw]
      _ = A (a ^ 2) * (2 * (-(↑v⁻¹ * w)) + 1) := by
        rw [← hvA]
        have hinv : (v : AddMonoidAlgebra R (Fin b → ZMod 2)) * ↑v⁻¹ = 1 := Units.mul_inv v
        linear_combination ((2 : AddMonoidAlgebra R (Fin b → ZMod 2)) * w) * hinv
  have hu : IsUnit (x * (A a - y)) := by
    rw [key]
    exact (hvA ▸ v.isUnit).mul (isUnit_two_mul_add_one h2 _)
  exact isUnit_of_mul_isUnit_left hu

/-- **The group ring of `𝔽₂^b` over a local ring with `2` in its maximal ideal is local**
(PROVED). -/
theorem isLocalRing_addMonoidAlgebra (h2 : (2 : R) ∈ IsLocalRing.maximalIdeal R) :
    IsLocalRing (AddMonoidAlgebra R (Fin b → ZMod 2)) := by
  refine IsLocalRing.of_nonunits_add ?_
  intro p q hp hq hpq
  have hu : IsUnit (augmentation R b (p + q)) := hpq.map _
  rw [map_add] at hu
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
  · exact hp (isUnit_of_isUnit_augmentation h2 h)
  · exact hq (isUnit_of_isUnit_augmentation h2 h)

end GroupRingLocal

section LamTwoLocal

attribute [local instance] isPrime_span_two_lam

/-- `2` lies in the maximal ideal of `𝒪₀ = Λ_{(2)}` (PROVED). -/
theorem two_mem_maximalIdeal_lamTwo : (2 : LamTwo) ∈ IsLocalRing.maximalIdeal LamTwo := by
  have h := (IsLocalization.AtPrime.to_map_mem_maximal_iff LamTwo
    (Ideal.span {(2 : PowerSeries ℤ_[2])}) 2).mpr (Ideal.subset_span rfl)
  rwa [map_ofNat] at h

/-- **`𝒪₀[G]` is a local ring** (PROVED), so the minimal-model step of (E.3) applies over it. -/
theorem isLocalRing_lamTwoGroupRing (nb : ℕ) :
    IsLocalRing (AddMonoidAlgebra LamTwo (Fin nb → ZMod 2)) :=
  isLocalRing_addMonoidAlgebra two_mem_maximalIdeal_lamTwo

end LamTwoLocal

end ZInQ.Manuscript.RC.Even.Outer
