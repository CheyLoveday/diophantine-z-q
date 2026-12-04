import Mathlib

/-!
# S2-OP: algebra for the old-place contractions (Cayley–Hamilton, the adjugate, units)

Manuscript `diophantine_zq.tex`, tex 3729–3735 (the Frobenius contraction at an active place:
`β = det(c·ρ(φ) − 1) ≡ X² · unit (mod 2)` because `ρ_E(φ) ≡ 1 (mod 2)`), tex 3756–3779 (the
inertia contraction at a moving place: `c = (1 + t)^{odd}`, so `c − 1 = t · unit`).

Pure algebra, independent of the arithmetic frame:

* `exists_charpoly_two`, `charpoly_two_parity`: an additive endomorphism `R` of a group
  `T ≃+ (ℤ/N)²` satisfies `R² − a R + d = 0` for integers `a d`; if `R ≡ 1 (mod 2)` then `a` is
  even and `d` is odd;
* `adj_spec_left`, `adj_spec_right`: if `F² − t F + n = 0` then `B' = (t − 1) − F` is an
  adjugate of `F − 1` with constant `1 − t + n`;
* `beta_mod_two`, `one_add_mod_two_*`: the constant is `≡ X² · unit (mod 2)`;
* `isUnit_of_sub_one_mem`, `one_add_pow_sub_one`, `inv_sub_one_of`, `geom_unit`: the moving
  scalar `c = (1 + T)^{±n}` with `n` odd has `c − 1 = T · unit`, and `Σ_{i<q} c^i` is a unit.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

/-! ### Cayley–Hamilton for `(ℤ/N)²` -/

section CH

variable {N : ℕ} [NeZero N]

/-- An additive endomorphism of `(ℤ/N)²` in coordinates. -/
theorem apply_pair (f : ZMod N × ZMod N →+ ZMod N × ZMod N) (x y : ZMod N) :
    f (x, y) = (x * (f (1, 0)).1 + y * (f (0, 1)).1, x * (f (1, 0)).2 + y * (f (0, 1)).2) := by
  have hxy : ((x, y) : ZMod N × ZMod N) = x.val • ((1 : ZMod N), (0 : ZMod N)) +
      y.val • ((0 : ZMod N), (1 : ZMod N)) := by
    ext <;> simp [nsmul_eq_mul]
  rw [hxy, map_add, map_nsmul, map_nsmul]
  ext <;> simp [nsmul_eq_mul]

/-- **Integer Cayley–Hamilton** for an additive endomorphism of a group `T ≃+ (ℤ/N)²`. -/
theorem exists_charpoly_two {T : Type} [AddCommGroup T] (e : T ≃+ ZMod N × ZMod N)
    (R : T →+ T) :
    ∀ t, R (R t) - (((e (R (e.symm (1, 0)))).1.val + (e (R (e.symm (0, 1)))).2.val : ℕ) : ℤ) •
        R t +
      ((((e (R (e.symm (1, 0)))).1.val * (e (R (e.symm (0, 1)))).2.val : ℕ) : ℤ) -
        (((e (R (e.symm (0, 1)))).1.val * (e (R (e.symm (1, 0)))).2.val : ℕ) : ℤ)) • t = 0 := by
  intro t
  set f : ZMod N × ZMod N →+ ZMod N × ZMod N :=
    (e : T →+ ZMod N × ZMod N).comp (R.comp (e.symm : ZMod N × ZMod N →+ T)) with hf
  have hfe : ∀ z, e (R (e.symm z)) = f z := fun z => rfl
  apply e.injective
  rw [map_zero, map_add, map_sub, map_zsmul, map_zsmul]
  have h1 : e (R t) = f (e t) := by simp [hf]
  have h2 : e (R (R t)) = f (f (e t)) := by simp [hf]
  rw [h1, h2, hfe, hfe]
  obtain ⟨x, y⟩ := e t
  rw [apply_pair f x y, apply_pair f]
  ext <;> simp [zsmul_eq_mul] <;> ring

/-- `z ∈ 2 (ℤ/N)` has even value when `2 ∣ N`. -/
theorem val_parity_of_two_mul (hN : 2 ∣ N) {z u : ZMod N} (h : z = 2 * u) :
    ((z.val : ℕ) : ZMod 2) = 0 := by
  have hc := congrArg (ZMod.castHom hN (ZMod 2)) h
  rw [map_mul, map_ofNat, ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  rw [hc]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul]

/-- `z ∈ 1 + 2 (ℤ/N)` has odd value when `2 ∣ N`. -/
theorem val_parity_of_one_add_two_mul (hN : 2 ∣ N) {z u : ZMod N}
    (h : z - 1 = 2 * u) : ((z.val : ℕ) : ZMod 2) = 1 := by
  have hc := congrArg (ZMod.castHom hN (ZMod 2)) h
  rw [map_mul, map_ofNat, map_sub, map_one, ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, sub_eq_zero] at hc
  exact hc

/-- **Parity of the trace and determinant**: if `R ≡ 1 (mod 2)` on `T ≃+ (ℤ/N)²` with `2 ∣ N`,
the trace lift is even and the determinant lift is odd (in `ℤ/2`). -/
theorem charpoly_two_parity (hN : 2 ∣ N) {T : Type} [AddCommGroup T]
    (e : T ≃+ ZMod N × ZMod N) (R : T →+ T) (hR : ∀ t, ∃ t', R t - t = 2 • t') :
    ((((e (R (e.symm (1, 0)))).1.val + (e (R (e.symm (0, 1)))).2.val : ℕ) : ℤ) : ZMod 2) = 0 ∧
    (((((e (R (e.symm (1, 0)))).1.val * (e (R (e.symm (0, 1)))).2.val : ℕ) : ℤ) -
        (((e (R (e.symm (0, 1)))).1.val * (e (R (e.symm (1, 0)))).2.val : ℕ) : ℤ) : ℤ) :
          ZMod 2) = 1 := by
  obtain ⟨t₁, ht₁⟩ := hR (e.symm (1, 0))
  obtain ⟨t₂, ht₂⟩ := hR (e.symm (0, 1))
  have e₁ := congrArg e ht₁
  have e₂ := congrArg e ht₂
  rw [map_sub, map_nsmul, e.apply_symm_apply] at e₁ e₂
  have hα : (e (R (e.symm (1, 0)))).1 - 1 = 2 * (e t₁).1 := by
    have := congrArg Prod.fst e₁
    simpa [two_nsmul, two_mul] using this
  have hγ : (e (R (e.symm (1, 0)))).2 = 2 * (e t₁).2 := by
    have := congrArg Prod.snd e₁
    simpa [two_nsmul, two_mul] using this
  have hβ : (e (R (e.symm (0, 1)))).1 = 2 * (e t₂).1 := by
    have := congrArg Prod.fst e₂
    simpa [two_nsmul, two_mul] using this
  have hδ : (e (R (e.symm (0, 1)))).2 - 1 = 2 * (e t₂).2 := by
    have := congrArg Prod.snd e₂
    simpa [two_nsmul, two_mul] using this
  have pα := val_parity_of_one_add_two_mul hN hα
  have pγ := val_parity_of_two_mul hN hγ
  have pβ := val_parity_of_two_mul hN hβ
  have pδ := val_parity_of_one_add_two_mul hN hδ
  constructor
  · push_cast
    rw [pα, pδ]
    rfl
  · push_cast
    rw [pα, pδ, pβ, pγ]
    rfl

end CH

/-- **Cayley–Hamilton with parity, packaged**: an additive endomorphism `R` of `T ≃+ (ℤ/N)²`
satisfies `R² − a R + d = 0` for integers `a d`; if `2 ∣ N` and `R ≡ 1 (mod 2)`, then `a` is even and
`d` is odd. -/
theorem exists_charpoly_parity {N : ℕ} [NeZero N] (hN : 2 ∣ N) {T : Type} [AddCommGroup T]
    (e : T ≃+ ZMod N × ZMod N) (R : T →+ T) (hR : ∀ t, ∃ t', R t - t = 2 • t') :
    ∃ a d : ℤ, (∀ t, R (R t) - a • R t + d • t = 0) ∧ (a : ZMod 2) = 0 ∧ (d : ZMod 2) = 1 :=
  ⟨_, _, exists_charpoly_two e R, (charpoly_two_parity hN e R hR).1,
    (charpoly_two_parity hN e R hR).2⟩

/-! ### The adjugate of `F − 1` -/

section Adj

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

/-- `B' = (t − 1) − F`. -/
def adj (F : M →ₗ[A] M) (t : A) : M →ₗ[A] M := (t - 1) • LinearMap.id - F

theorem adj_spec_left (F : M →ₗ[A] M) (t n : A) (hF : ∀ m, F (F m) - t • F m + n • m = 0)
    (m : M) : adj F t (F m - m) = (1 - t + n) • m := by
  have h : F (F m) = t • F m - n • m := by
    rw [← sub_eq_zero, ← hF m]
    abel
  simp only [adj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, h]
  module

theorem adj_spec_right (F : M →ₗ[A] M) (t n : A) (hF : ∀ m, F (F m) - t • F m + n • m = 0)
    (m : M) : F (adj F t m) - adj F t m = (1 - t + n) • m := by
  have h : F (F m) = t • F m - n • m := by
    rw [← sub_eq_zero, ← hF m]
    abel
  simp only [adj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
    map_smul, h]
  module

end Adj

/-! ### Congruences modulo `2` -/

section Mod2

variable {A : Type} [CommRing A]

/-- **The Frobenius constant modulo `2`**: if `1 + c ≡ T u₀ (mod 2)`, `a` is even and `d` is odd,
then `1 − c a + c² d ≡ T² u₀² (mod 2)`. -/
theorem beta_mod_two (c T u₀ : A) (a d : ℤ) (ha : (a : ZMod 2) = 0) (hd : (d : ZMod 2) = 1)
    (hc : 1 + c - T * u₀ ∈ Ideal.span {(2 : A)}) :
    1 - c * (a : A) + c ^ 2 * (d : A) - T ^ 2 * u₀ ^ 2 ∈ Ideal.span {(2 : A)} := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
  have hd' : ((d - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [hd, sub_self]
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 1) 2).mp hd'
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hc
  have hd2 : d = 2 * j + 1 := by omega
  rw [Ideal.mem_span_singleton]
  refine ⟨m * (1 + c + T * u₀) + (-c - (k : A) * c + (j : A) * c ^ 2), ?_⟩
  rw [hk, hd2]
  push_cast
  linear_combination (1 + c + T * u₀) * hm

/-- `1 + c ≡ T` for `c = ±(1 + T)`. -/
theorem one_add_mod_two_pos (T : A) (ε : ℤˣ) :
    1 + (ε : A) * (1 + T) - T * 1 ∈ Ideal.span {(2 : A)} := by
  rw [Ideal.mem_span_singleton]
  rcases Int.units_eq_one_or ε with h | h
  · exact ⟨1, by rw [h]; push_cast; ring⟩
  · exact ⟨-T, by rw [h]; push_cast; ring⟩

/-- `1 + c ≡ T (1 + T)⁻¹` for `c = ±(1 + T)⁻¹`. -/
theorem one_add_mod_two_neg (T : A) (w : Aˣ) (hw : (w : A) = 1 + T) (ε : ℤˣ) :
    1 + (ε : A) * ↑w⁻¹ - T * ↑w⁻¹ ∈ Ideal.span {(2 : A)} := by
  rw [Ideal.mem_span_singleton]
  have h1 : (w : A) * ↑w⁻¹ = 1 := Units.mul_inv w
  rw [hw] at h1
  rcases Int.units_eq_one_or ε with h | h
  · exact ⟨(↑w⁻¹ : A), by rw [h]; push_cast; linear_combination -h1⟩
  · exact ⟨0, by rw [h]; push_cast; linear_combination -h1⟩

/-- `x ≡ y (mod 2)` gives `x² ≡ y² (mod 2)`. -/
theorem sq_mod_two {x y : A} (h : x - y ∈ Ideal.span {(2 : A)}) :
    x ^ 2 - y ^ 2 ∈ Ideal.span {(2 : A)} := by
  have : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [this]
  exact Ideal.mul_mem_right _ _ h

end Mod2

/-! ### Units at a moving place -/

section Units

variable {A : Type} [CommRing A]

/-- In a ring where `2` and `T` are nilpotent, `x ≡ 1 (mod (2, T))` is a unit. -/
theorem isUnit_of_sub_one_mem (T : A) (h2 : IsNilpotent (2 : A)) (hT : IsNilpotent T) {x : A}
    (hx : x - 1 ∈ Ideal.span {(2 : A), T}) : IsUnit x := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hx
  have hn : IsNilpotent (a * 2 + b * T) :=
    Commute.isNilpotent_add (Commute.all _ _) ((Commute.all a 2).isNilpotent_mul_left h2)
      ((Commute.all b T).isNilpotent_mul_left hT)
  rw [hab] at hn
  have := hn.isUnit_one_add
  rwa [add_sub_cancel] at this

/-- `y ≡ 1 (mod I)` gives `y^i ≡ 1 (mod I)`. -/
theorem pow_sub_one_mem (I : Ideal A) {y : A} (hy : y - 1 ∈ I) (i : ℕ) :
    y ^ i - 1 ∈ I := by
  rw [← mul_geom_sum]
  exact Ideal.mul_mem_right _ _ hy

/-- `Σ_{i<q} y^i ≡ q (mod I)` when `y ≡ 1 (mod I)`. -/
theorem geom_sum_sub_mem (I : Ideal A) {y : A} (hy : y - 1 ∈ I) (q : ℕ) :
    (∑ i ∈ Finset.range q, y ^ i) - (q : A) ∈ I := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ,
      show (∑ i ∈ Finset.range q, y ^ i) + y ^ q - ((q : A) + 1) =
        ((∑ i ∈ Finset.range q, y ^ i) - (q : A)) + (y ^ q - 1) by ring]
    exact Ideal.add_mem _ ih (pow_sub_one_mem I hy q)

/-- **`Σ_{i<q} y^i` is a unit** for `q` odd and `y ≡ 1 (mod (2, T))`, when `2` and `T` are
nilpotent. -/
theorem geom_unit (T : A) (h2 : IsNilpotent (2 : A)) (hT : IsNilpotent T) {y : A}
    (hy : y - 1 ∈ Ideal.span {(2 : A), T}) {q : ℕ} (hq : Odd q) :
    IsUnit (∑ i ∈ Finset.range q, y ^ i) := by
  apply isUnit_of_sub_one_mem T h2 hT
  obtain ⟨k, rfl⟩ := hq
  have hs := geom_sum_sub_mem _ hy (2 * k + 1)
  have h2k : ((2 * k + 1 : ℕ) : A) - 1 ∈ Ideal.span {(2 : A), T} := by
    rw [Ideal.mem_span_pair]
    exact ⟨(k : A), 0, by push_cast; ring⟩
  have := Ideal.add_mem _ hs h2k
  rwa [sub_add_sub_cancel] at this

/-- **`(1 + T)^n − 1 = T · unit`** for `n` odd, when `2` and `T` are nilpotent. -/
theorem one_add_pow_sub_one (T : A) (h2 : IsNilpotent (2 : A)) (hT : IsNilpotent T) {n : ℕ}
    (hn : Odd n) : ∃ g : A, IsUnit g ∧ (1 + T) ^ n - 1 = T * g := by
  refine ⟨∑ i ∈ Finset.range n, (1 + T) ^ i, geom_unit T h2 hT ?_ hn, ?_⟩
  · rw [add_sub_cancel_left, Ideal.mem_span_pair]
    exact ⟨0, 1, by ring⟩
  · rw [← mul_geom_sum, add_sub_cancel_left]

/-- **`c⁻¹ − 1 = T · unit`** when `c − 1 = T · unit`. -/
theorem inv_sub_one_of (T : A) (c : Aˣ) {g : A} (hg : IsUnit g) (hc : (c : A) - 1 = T * g) :
    ∃ g' : A, IsUnit g' ∧ ((c⁻¹ : Aˣ) : A) - 1 = T * g' := by
  refine ⟨-(((c⁻¹ : Aˣ) : A) * g), (c⁻¹.isUnit.mul hg).neg, ?_⟩
  have h1 : ((c⁻¹ : Aˣ) : A) * (c : A) = 1 := Units.inv_mul c
  linear_combination (-(((c⁻¹ : Aˣ) : A))) * hc + h1

end Units

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP
