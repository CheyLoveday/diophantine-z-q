import Mathlib

/-!
# The points of an elliptic curve form the class group of its affine coordinate ring

Mathlib provides the injective group homomorphism
`WeierstrassCurve.Affine.Point.toClass : W.Point →+ Additive (ClassGroup W.CoordinateRing)`.
This file proves that it is surjective when `W` is elliptic, and bundles the resulting
isomorphism `pointEquivClassGroup`.

## Proof outline

Write `R = F[W]`, `h = a₁X + a₃`, `f = X³ + a₂X² + a₄X + a₆` and `N(v) = v² + hv - f`, the norm
of `Y - v`.

* Hermite form: every nonzero ideal `I` of `R` equals `(c) · ⟨u, Y - v⟩` with `c, u ∈ F[X]`
  nonzero and `u ∣ N(v)` (`ideal_eq_span_mul_prim`).
* If `u * u' = N(v)` then `⟨u, Y - v⟩ · ⟨u', Y - v⟩ = (Y - v)` (`prim_mul`). The needed
  coprimality of `u`, `u'`, `2v + h` holds because a common zero would be a singular point of
  the curve over a residue field of `F[X]` (`coprime_triple`).
* Reducing `v` modulo `u` and replacing `u` by `u' = N(v)/u` lowers the degree of `u` while
  negating the class; degree `0` gives the trivial class and degree `1` gives the ideal
  `⟨X - x, Y - y⟩` of a point (`prim_class_mem`).

We also record the equivalence between finite generation of the points and of the class group,
an adapter for number fields, and a concrete instance over `ℚ`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate nonZeroDivisors

namespace ZInQ.Contrib.OneProof.Ms7E14

variable {F : Type*} [Field F]

/-- The polynomial `a₁X + a₃`. -/
noncomputable def hPoly (W : Affine F) : F[X] := C W.a₁ * X + C W.a₃

/-- The polynomial `X³ + a₂X² + a₄X + a₆`. -/
noncomputable def fPoly (W : Affine F) : F[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

/-- The norm `v² + (a₁X + a₃)v - (X³ + a₂X² + a₄X + a₆)` of `Y - v`. -/
noncomputable def normY (W : Affine F) (v : F[X]) : F[X] := v ^ 2 + hPoly W * v - fPoly W

lemma mk_mul_conj (W : Affine F) (v : F[X]) :
    CoordinateRing.mk W (Y - C v) * CoordinateRing.mk W (-(Y : F[X][Y]) - C (hPoly W + v)) =
      CoordinateRing.mk W (C (normY W v)) := by
  rw [← map_mul]
  refine AdjoinRoot.mk_eq_mk.mpr ⟨-1, ?_⟩
  simp only [Affine.polynomial, hPoly, fPoly, normY, map_add, map_sub, map_mul, map_pow]
  ring

lemma derivative_normY (W : Affine F) (v : F[X]) :
    derivative (normY W v) = (2 * v + hPoly W) * derivative v + C W.a₁ * v -
      (3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄) := by
  simp only [normY, hPoly, fPoly, derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_C, derivative_X]
  simp [map_ofNat]
  ring

theorem coprime_triple (W : Affine F) [W.IsElliptic] {u u' v : F[X]} (h : u * u' = normY W v) :
    ∃ α β γ : F[X], α * u + β * u' + γ * (2 * v + hPoly W) = 1 := by
  by_contra hne
  have hI : Ideal.span {u, u', 2 * v + hPoly W} ≠ ⊤ := by
    intro htop
    apply hne
    have h1 : (1 : F[X]) ∈ Ideal.span {u, u', 2 * v + hPoly W} := htop ▸ Submodule.mem_top
    obtain ⟨α, z, hz, hz1⟩ := Ideal.mem_span_insert.mp h1
    obtain ⟨β, γ, rfl⟩ := Ideal.mem_span_pair.mp hz
    exact ⟨α, β, γ, by rw [hz1]; ring⟩
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
  let _ : Field (F[X] ⧸ M) := Ideal.Quotient.field M
  set φ := Ideal.Quotient.mk M
  have hz : ∀ p ∈ ({u, u', 2 * v + hPoly W} : Set F[X]), φ p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span hp))
  have hu : φ u = 0 := hz u (by simp)
  have hu' : φ u' = 0 := hz u' (by simp)
  have hv : φ (2 * v + hPoly W) = 0 := hz _ (by simp)
  have hC : ∀ a : F, φ (C a) = algebraMap F (F[X] ⧸ M) a := fun a =>
    Ideal.Quotient.mk_algebraMap F M a
  have hN : φ (normY W v) = 0 := by rw [← h, map_mul, hu, zero_mul]
  have hD : φ (derivative (normY W v)) = 0 := by
    rw [← h, derivative_mul, map_add, map_mul, map_mul, hu, hu', mul_zero, zero_mul, add_zero]
  rw [derivative_normY, map_sub, map_add, map_mul, map_mul, hv, zero_mul, zero_add] at hD
  set K := F[X] ⧸ M
  have hsing : ¬ Affine.Nonsingular (W.map (algebraMap F K)) (φ X) (φ v) := by
    rw [nonsingular_iff']
    rintro ⟨-, h2⟩
    simp only [map_a₁, map_a₂, map_a₃, map_a₄] at h2
    rcases h2 with h2 | h2
    · apply h2
      rw [← hD]
      simp only [map_add, map_mul, map_pow, hC, map_ofNat]
      ring
    · apply h2
      rw [← hv]
      simp only [hPoly, map_add, map_mul, hC, map_ofNat]
      ring
  apply hsing
  rw [← equation_iff_nonsingular, equation_iff]
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  have := hN
  simp only [normY, hPoly, fPoly, map_add, map_sub, map_mul, map_pow, hC] at this
  linear_combination this

/-! ## Primitive ideals and the class map -/

/-- The ideal `⟨u(X), Y - v(X)⟩` of `F[W]`. -/
noncomputable def prim (W : Affine F) (u v : F[X]) : Ideal W.CoordinateRing :=
  Ideal.span {CoordinateRing.mk W (C u), CoordinateRing.mk W (Y - C v)}

theorem prim_mul (W : Affine F) [W.IsElliptic] {u u' v : F[X]} (h : u * u' = normY W v) :
    prim W u v * prim W u' v = Ideal.span {CoordinateRing.mk W (Y - C v)} := by
  obtain ⟨α, β, γ, h1⟩ := coprime_triple W h
  set a := CoordinateRing.mk W (C u)
  set a' := CoordinateRing.mk W (C u')
  set y := CoordinateRing.mk W (Y - C v)
  set y' := CoordinateRing.mk W (-(Y : F[X][Y]) - C (hPoly W + v))
  have hyy : y * y' = a * a' := by
    rw [mk_mul_conj, ← h, map_mul, map_mul]
  have hrel : CoordinateRing.mk W (C (2 * v + hPoly W)) = -y' - y := by
    rw [← map_neg, ← map_sub]
    congr 1
    simp only [map_add, map_mul, map_ofNat]
    ring
  have h1' := congrArg (fun p => CoordinateRing.mk W (C p)) h1
  simp only [map_add, map_mul, map_one] at h1'
  have h3 := hrel
  simp only [map_add, map_mul] at h3
  set A := CoordinateRing.mk W (C α)
  set B := CoordinateRing.mk W (C β)
  set G := CoordinateRing.mk W (C γ)
  rw [prim, prim, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_span_singleton]
    refine ⟨⟨y', by rw [← hyy]⟩, dvd_mul_left _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have key : y = A * (a * y) + B * (y * a') + (-G) * (a * a') + (-G) * (y * y) := by
      linear_combination (-y) * h1' + y * G * h3 + (-G) * hyy
    rw [key]
    have hm : ∀ z ∈ ({a * a', a * y, y * a', y * y} : Set W.CoordinateRing),
        z ∈ Ideal.span {a * a', a * y, y * a', y * y} := fun z hz => Ideal.subset_span hz
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Ideal.mul_mem_left _ _ (hm _ (by simp))

open scoped Classical in
/-- The ideal class of a fractional ideal, `0` when the fractional ideal is not invertible. -/
noncomputable def classOf (W : Affine F) (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) :
    Additive (ClassGroup W.CoordinateRing) :=
  if h : IsUnit I then Additive.ofMul (ClassGroup.mk W.FunctionField h.unit) else 0

variable {W : Affine F}

lemma classOf_units (U : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) :
    classOf W U = Additive.ofMul (ClassGroup.mk W.FunctionField U) := by
  rw [classOf, dite_eq_left U.isUnit, IsUnit.unit_of_val_units]

lemma classOf_mul {I J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField} (hI : IsUnit I)
    (hJ : IsUnit J) : classOf W (I * J) = classOf W I + classOf W J := by
  rw [classOf, dite_eq_left (hI.mul hJ), classOf, dite_eq_left hI, classOf, dite_eq_left hJ, ← ofMul_mul,
    ← map_mul]
  congr 2
  exact Units.ext (by simp)

lemma isUnit_spanSingleton {x : W.FunctionField} (hx : x ≠ 0) :
    IsUnit (FractionalIdeal.spanSingleton W.CoordinateRing⁰ x) :=
  isUnit_iff_exists_inv.mpr ⟨FractionalIdeal.spanSingleton _ x⁻¹, by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]⟩

lemma classOf_spanSingleton {x : W.FunctionField} (hx : x ≠ 0) :
    classOf W (FractionalIdeal.spanSingleton W.CoordinateRing⁰ x) = 0 := by
  rw [classOf, dite_eq_left (isUnit_spanSingleton hx), ofMul_eq_zero, ClassGroup.mk_eq_one_iff,
    IsUnit.unit_spec, FractionalIdeal.coe_spanSingleton]
  exact ⟨⟨x, rfl⟩⟩

lemma algebraMap_ne_zero {r : W.CoordinateRing} (hr : r ≠ 0) :
    algebraMap W.CoordinateRing W.FunctionField r ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr

lemma isUnit_coeIdeal_span {r : W.CoordinateRing} (hr : r ≠ 0) :
    IsUnit ((Ideal.span {r} : Ideal W.CoordinateRing) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]
  exact isUnit_spanSingleton (algebraMap_ne_zero hr)

lemma classOf_coeIdeal_span {r : W.CoordinateRing} (hr : r ≠ 0) :
    classOf W ((Ideal.span {r} : Ideal W.CoordinateRing) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = 0 := by
  rw [FractionalIdeal.coeIdeal_span_singleton]
  exact classOf_spanSingleton (algebraMap_ne_zero hr)

theorem prim_isUnit_and_class [W.IsElliptic] {u u' v : F[X]} (h : u * u' = normY W v) :
    IsUnit ((prim W u v : Ideal W.CoordinateRing) :
        FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ∧
      classOf W (prim W u v) = -classOf W (prim W u' v) := by
  have hy : CoordinateRing.mk W (Y - C v) ≠ 0 := YClass_ne_zero v
  have hP : ((prim W u v : Ideal W.CoordinateRing) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) * (prim W u' v : Ideal W.CoordinateRing) =
        (Ideal.span {CoordinateRing.mk W (Y - C v)} : Ideal W.CoordinateRing) := by
    rw [← FractionalIdeal.coeIdeal_mul, prim_mul W h]
  have hU := isUnit_coeIdeal_span (W := W) hy
  rw [← hP] at hU
  have h1 := isUnit_of_mul_isUnit_left hU
  have h2 := isUnit_of_mul_isUnit_right hU
  refine ⟨h1, ?_⟩
  have := classOf_mul h1 h2
  rw [hP, classOf_coeIdeal_span hy] at this
  exact eq_neg_of_add_eq_zero_left this.symm

lemma natDegree_normY_le (W : Affine F) (v : F[X]) :
    (normY W v).natDegree ≤ max (max (2 * v.natDegree) (1 + v.natDegree)) 3 := by
  have d1 : (v ^ 2).natDegree ≤ 2 * v.natDegree := natDegree_pow_le
  have d2 : (hPoly W * v).natDegree ≤ 1 + v.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right natDegree_linear_le _)
  have d3 : (fPoly W).natDegree ≤ 3 := by unfold fPoly; compute_degree
  have e1 := natDegree_sub_le (v ^ 2 + hPoly W * v) (fPoly W)
  have e2 := natDegree_add_le (v ^ 2) (hPoly W * v)
  unfold normY
  omega

theorem prim_class_mem [DecidableEq F] [W.IsElliptic] (n : ℕ) :
    ∀ u v : F[X], u ≠ 0 → u ∣ normY W v → u.natDegree ≤ n →
      classOf W (prim W u v) ∈ Set.range (Point.toClass (W := W)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u v hu hdvd hdeg
  set q := v / u
  set v₀ := v % u
  have hv₀ : v₀ = v - u * q := EuclideanDomain.mod_eq_sub_mul_div v u
  have hprim : prim W u v = prim W u v₀ := by
    rw [prim, prim, hv₀, ← Ideal.span_pair_add_left_mul _ _ (CoordinateRing.mk W (C q))]
    congr 3
    rw [← map_mul, ← map_add]
    congr 1
    simp only [map_sub, map_mul]
    ring
  have hdvd₀ : u ∣ normY W v₀ := by
    obtain ⟨w, hw⟩ := hdvd
    refine ⟨w - 2 * q * v + u * q ^ 2 - hPoly W * q, ?_⟩
    rw [hv₀]
    simp only [normY] at hw ⊢
    linear_combination hw
  have hdv : v₀.natDegree < u.natDegree ∨ v₀ = 0 := by
    by_cases h0 : v₀ = 0
    · exact Or.inr h0
    · exact Or.inl (natDegree_lt_natDegree h0 (degree_mod_lt v hu))
  rw [hprim]
  rcases Nat.lt_or_ge u.natDegree 2 with hlt | hge
  · rcases Nat.lt_or_ge u.natDegree 1 with h0 | h1
    · -- `u` is a nonzero constant, so the ideal is the unit ideal
      have hc : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : u.coeff 0 ≠ 0 := by
        intro h; apply hu; rw [hc, h, C_0]
      have hunit : IsUnit (CoordinateRing.mk W (C u)) := by
        rw [hc]
        exact ((isUnit_iff_ne_zero.mpr hc0).map C).map C |>.map (CoordinateRing.mk W)
      have htop : prim W u v₀ = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hunit
      refine ⟨0, ?_⟩
      rw [htop, FractionalIdeal.coeIdeal_top, map_zero]
      have := classOf_units (W := W) 1
      rw [Units.val_one, map_one, ofMul_one] at this
      exact this.symm
    · -- `u` is linear, so the ideal is that of a point
      have hd1 : u.natDegree = 1 := by omega
      have hv0 : v₀.natDegree = 0 := by
        rcases hdv with h | h
        · omega
        · rw [h, natDegree_zero]
      set y := v₀.coeff 0
      have hvC : v₀ = C y := eq_C_of_natDegree_eq_zero hv0
      set c₁ := u.coeff 1
      set c₀ := u.coeff 0
      have hc₁ : c₁ ≠ 0 := by
        have := leadingCoeff_ne_zero.mpr hu
        rwa [leadingCoeff, hd1] at this
      set x := -c₀ / c₁
      have hux : u = C c₁ * (X - C x) := by
        conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hd1.le]
        simp only [x, mul_sub]
        rw [mul_comm (C c₁) X]
        congr 1
        rw [← map_mul, ← map_neg]
        congr 1
        field_simp
        rfl
      have hev : (normY W v₀).eval x = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero hdvd₀ (by rw [hux]; simp)
      have heq : W.Equation x y := by
        rw [equation_iff]
        rw [hvC] at hev
        simp only [normY, hPoly, fPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C,
          eval_X] at hev
        linear_combination hev
      have hns : W.Nonsingular x y := equation_iff_nonsingular.mp heq
      have hid : prim W u v₀ = XYIdeal W x (C y) := by
        rw [prim, XYIdeal, Ideal.span_insert, Ideal.span_insert, hux, map_mul, map_mul,
          Ideal.span_singleton_mul_left_unit (((isUnit_iff_ne_zero.mpr hc₁).map C).map C |>.map
            (CoordinateRing.mk W)), hvC]
        rfl
      refine ⟨Point.some x y hns, ?_⟩
      rw [hid, ← XYIdeal'_eq hns, classOf_units]
      rfl
  · obtain ⟨u', hu'⟩ := hdvd₀
    have hrel := prim_isUnit_and_class (W := W) hu'.symm
    have hu'0 : u' ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hu'
      have h := mk_mul_conj W v₀
      rw [hu', C_0, map_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact YClass_ne_zero v₀ h
      · apply YClass_ne_zero (W' := W) (-(hPoly W + v₀))
        rw [YClass, ← neg_eq_zero, ← map_neg, ← h]
        congr 1
        simp only [map_neg]
        ring
    have hdeg' : u'.natDegree < u.natDegree := by
      have hb := natDegree_normY_le W v₀
      rw [hu', natDegree_mul hu hu'0] at hb
      rcases hdv with h | h
      · omega
      · rw [h, natDegree_zero] at hb; omega
    obtain ⟨P, hP⟩ := ih u'.natDegree (by omega) u' v₀ hu'0 ⟨u, by rw [hu']; ring⟩ le_rfl
    refine ⟨-P, ?_⟩
    rw [map_neg, hP, hrel.2]

/-! ## Every nonzero ideal is a multiple of a primitive ideal -/

lemma smul_basis_eq_mk (W : Affine F) (p q : F[X]) :
    p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y =
      CoordinateRing.mk W (C p + C q * Y) := by
  simp only [CoordinateRing.smul, map_add, map_mul, mul_one]

lemma exists_mk_eq (W : Affine F) (z : W.CoordinateRing) :
    ∃ p q : F[X], CoordinateRing.mk W (C p + C q * Y) = z := by
  obtain ⟨p, q, h⟩ := exists_smul_basis_eq z
  exact ⟨p, q, by rw [← smul_basis_eq_mk, h]⟩

lemma mk_eq_zero_iff (W : Affine F) {p q : F[X]} :
    CoordinateRing.mk W (C p + C q * Y) = 0 → p = 0 ∧ q = 0 := by
  intro h
  rw [← smul_basis_eq_mk] at h
  exact smul_basis_eq_zero h

/-- The ideal of `Y`-coordinates of an ideal of `F[W]`. -/
noncomputable def yCoeffIdeal (W : Affine F) (I : Ideal W.CoordinateRing) : Ideal F[X] where
  carrier := {q | ∃ p : F[X], CoordinateRing.mk W (C p + C q * Y) ∈ I}
  add_mem' := by
    rintro q₁ q₂ ⟨p₁, h₁⟩ ⟨p₂, h₂⟩
    refine ⟨p₁ + p₂, ?_⟩
    convert I.add_mem h₁ h₂ using 1
    rw [← map_add]
    congr 1
    simp only [map_add]
    ring
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r q ⟨p, h⟩
    refine ⟨r * p, ?_⟩
    convert I.mul_mem_left (CoordinateRing.mk W (C r)) h using 1
    rw [← map_mul]
    congr 1
    simp only [smul_eq_mul, map_mul]
    ring

theorem ideal_eq_span_mul_prim (W : Affine F) (I : Ideal W.CoordinateRing) (hI : I ≠ ⊥) :
    ∃ c u v : F[X], c ≠ 0 ∧ u ≠ 0 ∧ u ∣ normY W v ∧
      I = Ideal.span {CoordinateRing.mk W (C c)} * prim W u v := by
  have : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (CoordinateRing.basis W)
  set mkC : F[X] →+* W.CoordinateRing := (CoordinateRing.mk W).comp C
  set A : Ideal F[X] := I.comap mkC
  set B : Ideal F[X] := yCoeffIdeal W I
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal A).1
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal B).1
  have hA : ∀ p : F[X], CoordinateRing.mk W (C p) ∈ I ↔ a ∣ p := by
    intro p
    have : p ∈ A ↔ p ∈ Submodule.span F[X] {a} := by rw [ha]
    rw [Submodule.mem_span_singleton] at this
    simp only [smul_eq_mul] at this
    exact this.trans (by
      constructor <;> rintro ⟨k, hk⟩ <;>
        exact ⟨k, by first | (rw [← hk]; ring) | (rw [hk]; ring)⟩)
  have hB : ∀ q : F[X], (∃ p : F[X], CoordinateRing.mk W (C p + C q * Y) ∈ I) ↔ c ∣ q := by
    intro q
    have : q ∈ B ↔ q ∈ Submodule.span F[X] {c} := by rw [hc]
    rw [Submodule.mem_span_singleton] at this
    simp only [smul_eq_mul] at this
    exact this.trans (by
      constructor <;> rintro ⟨k, hk⟩ <;>
        exact ⟨k, by first | (rw [← hk]; ring) | (rw [hk]; ring)⟩)
  -- `a ≠ 0`, via the norm of a nonzero element
  have ha0 : a ≠ 0 := by
    obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨p, q, rfl⟩ := exists_mk_eq W z
    set N := p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)
    have hN : N ≠ 0 := by
      intro h
      apply hz0
      rw [← smul_basis_eq_mk, ← Algebra.norm_eq_zero_iff (R := F[X]), norm_smul_basis]
      exact h
    have hmem : CoordinateRing.mk W (C N) ∈ I := by
      have : CoordinateRing.mk W (C N) = CoordinateRing.mk W (C p + C q * Y) *
          CoordinateRing.mk W (C p + C q * (-(Y : F[X][Y]) - C (C W.a₁ * X + C W.a₃))) := by
        rw [← map_mul]
        refine AdjoinRoot.mk_eq_mk.mpr ⟨C q ^ 2, ?_⟩
        simp only [N, Affine.polynomial, map_add, map_sub, map_mul, map_pow]
        ring
      rw [this]
      exact I.mul_mem_right _ hzI
    rintro rfl
    obtain ⟨k, hk⟩ := (hA N).mp hmem
    exact hN (by rw [hk, zero_mul])
  -- `c ∣ a`
  have hca : c ∣ a := by
    refine (hB a).mp ⟨0, ?_⟩
    have := I.mul_mem_right (CoordinateRing.mk W Y) ((hA a).mpr dvd_rfl)
    convert this using 1
    rw [← map_mul]
    congr 1
    simp
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact ha0 (zero_dvd_iff.mp hca)
  obtain ⟨b, hb⟩ := (hB c).mpr dvd_rfl
  -- `c ∣ b`
  have hcb : c ∣ b := by
    have hY := I.mul_mem_left (CoordinateRing.mk W Y) hb
    have : CoordinateRing.mk W Y * CoordinateRing.mk W (C b + C c * Y) =
        CoordinateRing.mk W (C (c * fPoly W) + C (b - c * hPoly W) * Y) := by
      rw [← map_mul]
      refine AdjoinRoot.mk_eq_mk.mpr ⟨C c, ?_⟩
      simp only [fPoly, hPoly, Affine.polynomial, map_add, map_sub, map_mul, map_pow]
      ring
    rw [this] at hY
    have h1 := (hB _).mp ⟨_, hY⟩
    have h2 : c ∣ c * hPoly W := dvd_mul_right _ _
    simpa using dvd_add h1 h2
  obtain ⟨a', rfl⟩ := hca
  obtain ⟨b', rfl⟩ := hcb
  have ha'0 : a' ≠ 0 := by rintro rfl; exact ha0 (mul_zero c)
  -- `a' ∣ normY W (-b')`
  have hdvd : a' ∣ normY W (-b') := by
    have hY := I.sub_mem (I.mul_mem_left (CoordinateRing.mk W Y) hb)
      (I.mul_mem_left (CoordinateRing.mk W (C (b' - hPoly W))) hb)
    have : CoordinateRing.mk W Y * CoordinateRing.mk W (C (c * b') + C c * Y) -
        CoordinateRing.mk W (C (b' - hPoly W)) * CoordinateRing.mk W (C (c * b') + C c * Y) =
        CoordinateRing.mk W (C (c * -normY W (-b'))) := by
      rw [← map_mul, ← map_mul, ← map_sub]
      refine AdjoinRoot.mk_eq_mk.mpr ⟨C c, ?_⟩
      simp only [normY, fPoly, hPoly, Affine.polynomial, map_add, map_sub, map_mul, map_pow,
        map_neg]
      ring
    rw [this, hA] at hY
    have := (mul_dvd_mul_iff_left hc0).mp hY
    exact (dvd_neg).mp this
  refine ⟨c, a', -b', hc0, ha'0, hdvd, le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨p, q, rfl⟩ := exists_mk_eq W z
    obtain ⟨k, rfl⟩ := (hB q).mp ⟨p, hz⟩
    have hsub := I.sub_mem hz (I.mul_mem_left (CoordinateRing.mk W (C k)) hb)
    have : CoordinateRing.mk W (C p + C (c * k) * Y) -
        CoordinateRing.mk W (C k) * CoordinateRing.mk W (C (c * b') + C c * Y) =
        CoordinateRing.mk W (C (p - k * (c * b'))) := by
      rw [← map_mul, ← map_sub]
      congr 1
      simp only [map_sub, map_mul]
      ring
    rw [this, hA] at hsub
    obtain ⟨m, hm⟩ := hsub
    have hp : p = c * (m * a') + c * (k * b') := by linear_combination hm
    have hz' : CoordinateRing.mk W (C p + C (c * k) * Y) =
        CoordinateRing.mk W (C c) * (CoordinateRing.mk W (C m) * CoordinateRing.mk W (C a') +
          CoordinateRing.mk W (C k) * CoordinateRing.mk W (Y - C (-b'))) := by
      rw [hp]
      simp only [map_add, map_sub, map_mul, map_neg]
      ring
    rw [hz']
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.mul_le]
    intro r hr s hs
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.mp hs
    have e1 : CoordinateRing.mk W (C c) * CoordinateRing.mk W (C a') =
        CoordinateRing.mk W (C (c * a')) := by rw [← map_mul, ← map_mul]
    have e2 : CoordinateRing.mk W (C c) * CoordinateRing.mk W (Y - C (-b')) =
        CoordinateRing.mk W (C (c * b') + C c * Y) := by
      rw [← map_mul]
      congr 1
      simp only [map_mul, map_neg]
      ring
    have : t * CoordinateRing.mk W (C c) * (α * CoordinateRing.mk W (C a') +
        β * CoordinateRing.mk W (Y - C (-b'))) =
        (t * α) * CoordinateRing.mk W (C (c * a')) +
          (t * β) * CoordinateRing.mk W (C (c * b') + C c * Y) := by
      rw [← e1, ← e2]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ ((hA _).mpr dvd_rfl)) (I.mul_mem_left _ hb)

/-! ## Surjectivity of the point-to-class map -/

theorem classOf_ideal_mem [DecidableEq F] [W.IsElliptic] (I : Ideal W.CoordinateRing)
    (hI : I ≠ ⊥) : classOf W I ∈ Set.range (Point.toClass (W := W)) := by
  obtain ⟨c, u, v, hc, hu, hdvd, rfl⟩ := ideal_eq_span_mul_prim W I hI
  obtain ⟨u', hu'⟩ := hdvd
  have hcc : CoordinateRing.mk W (C c) ≠ 0 := by
    intro h
    exact hc (mk_eq_zero_iff W (p := c) (q := 0) (by simpa using h)).1
  rw [FractionalIdeal.coeIdeal_mul, classOf_mul (isUnit_coeIdeal_span hcc)
    (prim_isUnit_and_class hu'.symm).1, classOf_coeIdeal_span hcc, zero_add]
  exact prim_class_mem _ u v hu ⟨u', hu'⟩ le_rfl

/-- The point-to-class map of an elliptic curve is surjective. -/
theorem toClass_surjective [DecidableEq F] (W : Affine F) [W.IsElliptic] :
    Function.Surjective (Point.toClass (W := W)) := by
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, Additive.ofMul y = x := ⟨x.toMul, rfl⟩
  refine ClassGroup.induction W.FunctionField
    (P := fun y => ∃ P, Point.toClass P = Additive.ofMul y) ?_ y
  intro U
  obtain ⟨a, aI, ha, hU⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
    (U : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)
  have ha' := algebraMap_ne_zero (W := W) ha
  have hs := isUnit_spanSingleton ha'
  have haI : (aI : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      FractionalIdeal.spanSingleton _ (algebraMap _ _ a) *
        (U : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
    rw [hU, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha', map_one, one_mul]
  have hUu : IsUnit (aI : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) :=
    haI ▸ hs.mul U.isUnit
  have hne : aI ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot] at hUu
    exact not_isUnit_zero hUu
  obtain ⟨P, hP⟩ := classOf_ideal_mem aI hne
  refine ⟨P, ?_⟩
  rw [hP, haI, classOf_mul hs U.isUnit, classOf_spanSingleton ha', zero_add, classOf_units]

/-- The group of points of an elliptic curve is the ideal class group of its affine
coordinate ring. -/
noncomputable def pointEquivClassGroup [DecidableEq F] (W : Affine F) [W.IsElliptic] :
    W.Point ≃+ Additive (ClassGroup W.CoordinateRing) :=
  AddEquiv.ofBijective (Point.toClass (W := W)) ⟨Point.toClass_injective, toClass_surjective W⟩

theorem pointEquivClassGroup_apply [DecidableEq F] (W : Affine F) [W.IsElliptic]
    (P : W.Point) : pointEquivClassGroup W P = Point.toClass P :=
  rfl

theorem fg_point_iff_fg_classGroup [DecidableEq F] (W : Affine F) [W.IsElliptic] :
    AddGroup.FG W.Point ↔ AddGroup.FG (Additive (ClassGroup W.CoordinateRing)) :=
  ⟨fun _ => AddGroup.fg_of_surjective (f := (pointEquivClassGroup W).toAddMonoidHom)
      (pointEquivClassGroup W).surjective,
    fun _ => AddGroup.fg_of_surjective (f := (pointEquivClassGroup W).symm.toAddMonoidHom)
      (pointEquivClassGroup W).symm.surjective⟩

/-! ## The number-field adapter -/

/-- Weil 1929 base-finie, read for genus one as finite generation of the degree-zero divisor
classes, in the affine Dedekind form `Cl(F[E])`. -/
def WeilBaseFinieClassGroup : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K), W.IsElliptic →
    AddGroup.FG (Additive (ClassGroup W.toAffine.CoordinateRing))

theorem mordellWeil_of_weilBaseFinieClassGroup (h : WeilBaseFinieClassGroup) :
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K),
      W.IsElliptic → AddGroup.FG W.toAffine.Point := by
  intro K _ _ _ W hW
  have := h K W hW
  exact (fg_point_iff_fg_classGroup W.toAffine).mpr this

theorem weilBaseFinieClassGroup_of_mordellWeil
    (h : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K),
      W.IsElliptic → AddGroup.FG W.toAffine.Point) :
    WeilBaseFinieClassGroup := by
  intro K _ _ _ W hW
  have := h K W hW
  exact (fg_point_iff_fg_classGroup W.toAffine).mp this

theorem weilBaseFinieClassGroup_iff_mordellWeil :
    WeilBaseFinieClassGroup ↔
      ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K),
        W.IsElliptic → AddGroup.FG W.toAffine.Point :=
  ⟨mordellWeil_of_weilBaseFinieClassGroup, weilBaseFinieClassGroup_of_mordellWeil⟩

/-! ## A concrete instance -/

/-- The elliptic curve `y² = x³ - x` over `ℚ`. -/
def exampleCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

theorem exampleCurve_isElliptic : exampleCurve.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    norm_num [exampleCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩

instance : exampleCurve.IsElliptic := exampleCurve_isElliptic

theorem exampleCurve_toClass_surjective :
    Function.Surjective (Point.toClass (W := exampleCurve.toAffine)) :=
  toClass_surjective _

/-- The point group of `y² = x³ - x` over `ℚ` as an ideal class group. -/
noncomputable def exampleCurve_pointEquivClassGroup :
    exampleCurve.toAffine.Point ≃+ Additive (ClassGroup exampleCurve.toAffine.CoordinateRing) :=
  pointEquivClassGroup _

end ZInQ.Contrib.OneProof.Ms7E14
