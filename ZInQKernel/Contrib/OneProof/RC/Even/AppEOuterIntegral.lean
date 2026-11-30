import ZInQKernel.Contrib.OneProof.RC.Even.Membership

/-!
# Theorem 5.3, Lane RC11-even: the coefficientwise intersection (E.5) and the integral wedge

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, proof of Proposition `ex:app-even-scalar`
(tex 7596–7610):

> "The uniform bound comes separately from (E.3): in its free rank-two `𝒪[G]`-module the integral
> vectors `a, b` of (E.4) have integral wedge, so `2^{c_E} u^{ev} ∈ 𝒪[G]` with the fixed exponent
> already used for the original lattice. Coefficientwise intersection in the original group basis
> gives `A ∩ 𝒪 = Λ`, `2^{c_E} u^{ev} ∈ Λ[G]`."

This file proves the algebra of that step, generically:

* `exists_two_mul_of_redLam_eq_zero`, `inLam_of_mul_eq` — **`A ∩ 𝒪₀ = Λ`** in elementary form: a
  power series `w ∈ A = Λ[1/2]` with `w · ν = μ` for `μ, ν ∈ Λ = ℤ₂[[t]]`, `ν ≢ 0 mod 2`, has all
  coefficients in `ℤ₂`. Here `𝒪₀ = Λ_{(2)}` is the localization of `Λ` at the prime `(2)`, the
  intersection of `𝒪` with the fraction field of `Λ`; its elements are the fractions `μ/ν` with
  `ν ∉ (2)`.
* `outerField_of_inLam` — the receivers' `outer` shape from `Λ`-membership.
* `chiHom`, `charEvalB`, `charEvalB_apply` — character evaluation `𝒪[G] → 𝒪` on the group ring of
  `G = 𝔽₂^b`, an algebra map.
* `fourier_inversion_B` — Fourier inversion of the group-basis coordinates after a ring map to a
  field in which two is invertible.
* `alternating_two_comb`, `semilinear_wedge_eq` — the wedge of two vectors of a free rank-two module
  after a semilinear base change, in a basis.
* `outer_of_wedge` — **(E.5)**: from integral wedge coordinates `s_B ∈ 𝒪[G]` whose character values
  are `2^{c_E}` times the constituent scalars, the receivers' `outer` field for every group-basis
  coordinate of `u`.
* `prime_two_lam`, `LamTwo`, `lamTwoMap`, `lamTwo_frac` — the instance `𝒪₀ = Λ_{(2)}`.

Everything here is PROVED.
-/

universe u v w

namespace ZInQ.Manuscript.RC.Even.Outer

open PowerSeries

attribute [local instance] Nat.fact_prime_two

/-! ## `Λ = ℤ₂[[t]]` inside `ℚ₂[[t]]`, and reduction modulo two -/

/-- The inclusion `Λ = ℤ₂[[t]] → ℚ₂[[t]]`. -/
noncomputable abbrev coeLam : PowerSeries ℤ_[2] →+* PowerSeries ℚ_[2] :=
  PowerSeries.map PadicInt.Coe.ringHom

/-- Reduction modulo two, `Λ → 𝔽₂[[t]]`. -/
noncomputable abbrev redLam : PowerSeries ℤ_[2] →+* PowerSeries (ZMod 2) :=
  PowerSeries.map PadicInt.toZMod

theorem coeff_coeLam (n : ℕ) (l : PowerSeries ℤ_[2]) :
    coeff n (coeLam l) = ((coeff n l : ℤ_[2]) : ℚ_[2]) := by
  rw [coeff_map]
  rfl

theorem coeLam_injective : Function.Injective coeLam := by
  intro l m h
  refine PowerSeries.ext fun n => ?_
  have h' := congrArg (coeff n) h
  rw [coeff_coeLam, coeff_coeLam] at h'
  exact PadicInt.ext h'

theorem redLam_two : redLam (2 : PowerSeries ℤ_[2]) = 0 := by
  rw [map_ofNat]
  rw [show (2 : PowerSeries (ZMod 2)) = PowerSeries.C (2 : ZMod 2) from (map_ofNat _ 2).symm]
  rw [show (2 : ZMod 2) = 0 from rfl, map_zero]

/-- `c • p = C c * p` for the power of two. -/
theorem two_pow_smul_eq_mul (e : ℕ) (p : PowerSeries ℚ_[2]) :
    (2 : ℚ_[2]) ^ e • p = (2 : PowerSeries ℚ_[2]) ^ e * p := by
  rw [smul_eq_C_mul, map_pow, map_ofNat]

theorem two_ne_zero_psQ : (2 : PowerSeries ℚ_[2]) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  rw [show (2 : PowerSeries ℚ_[2]) = C (2 : ℚ_[2]) from (map_ofNat _ 2).symm, coeff_zero_C,
    map_zero] at this
  exact two_ne_zero this

theorem two_ne_zero_psZ : (2 : PowerSeries ℤ_[2]) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  rw [show (2 : PowerSeries ℤ_[2]) = C (2 : ℤ_[2]) from (map_ofNat _ 2).symm, coeff_zero_C,
    map_zero] at this
  exact two_ne_zero this

/-- A power series over `ℤ₂` that vanishes modulo two is twice a power series over `ℤ₂`. -/
theorem exists_two_mul_of_redLam_eq_zero {l : PowerSeries ℤ_[2]} (h : redLam l = 0) :
    ∃ l' : PowerSeries ℤ_[2], l = 2 * l' := by
  have hc : ∀ n, (2 : ℤ_[2]) ∣ coeff n l := by
    intro n
    have h0 := congrArg (coeff n) h
    rw [coeff_map, map_zero] at h0
    have hm : coeff n l ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      rw [← PadicInt.ker_toZMod]
      exact h0
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hm
    have := (PadicInt.norm_lt_one_iff_dvd (coeff n l)).mp hm
    exact_mod_cast this
  choose c hc using hc
  refine ⟨PowerSeries.mk c, ?_⟩
  ext n
  rw [show (2 : PowerSeries ℤ_[2]) = PowerSeries.C (2 : ℤ_[2]) from (map_ofNat _ 2).symm,
    coeff_C_mul, coeff_mk, ← hc n]

/-- **`A ∩ 𝒪₀ = Λ`, elementary form** (tex 7600–7610; PROVED). If `w ∈ ℚ₂[[t]]` has bounded
denominators (`w ∈ A = Λ[1/2]`) and `w · ν = μ` with `μ, ν ∈ ℤ₂[[t]]` and `ν ≢ 0 (mod 2)` (that
is, `w` is the image of an element of `Λ_{(2)}`), then every coefficient of `w` is a two-adic
integer. The bounded power of two is cancelled one factor at a time, using that `2` is prime in
`Λ` (`𝔽₂[[t]]` is a domain). -/
theorem inLam_of_mul_eq {w : PowerSeries ℚ_[2]} (hw : InLamHalf w) {μ ν : PowerSeries ℤ_[2]}
    (hν : redLam ν ≠ 0) (h : w * coeLam ν = coeLam μ) : InLam w := by
  obtain ⟨e, he⟩ := hw
  -- a power series `l` over `ℤ₂` with `l = 2^e w`
  have hl : ∃ l : PowerSeries ℤ_[2], coeLam l = (2 : ℚ_[2]) ^ e • w := by
    have hin : InLam ((2 : ℚ_[2]) ^ e • w) := fun n => by
      rw [coeff_smul, smul_eq_mul]
      exact he n
    exact (inLam_iff _).mp hin
  obtain ⟨l, hl⟩ := hl
  have hkey : l * ν = 2 ^ e * μ := by
    apply coeLam_injective
    rw [map_mul, hl, map_mul, map_pow, map_ofNat, ← h, two_pow_smul_eq_mul]
    ring
  clear h he
  induction e generalizing l with
  | zero =>
    rw [pow_zero, one_smul] at hl
    intro n
    rw [← hl, coeff_coeLam]
    exact PadicInt.norm_le_one _
  | succ e ih =>
    have h0 : redLam l * redLam ν = 0 := by
      rw [← map_mul, hkey, map_mul, map_pow, redLam_two, zero_pow (Nat.succ_ne_zero e), zero_mul]
    have hl0 : redLam l = 0 := (mul_eq_zero.mp h0).resolve_right hν
    obtain ⟨l', rfl⟩ := exists_two_mul_of_redLam_eq_zero hl0
    apply ih l'
    · -- `2 l' = 2^{e+1} w` gives `l' = 2^e w`
      have h2 : (2 : PowerSeries ℚ_[2]) * coeLam l' = 2 * ((2 : ℚ_[2]) ^ e • w) := by
        have hl' := hl
        rw [map_mul, map_ofNat] at hl'
        rw [hl', two_pow_smul_eq_mul, two_pow_smul_eq_mul, pow_succ']
        ring
      exact mul_left_cancel₀ two_ne_zero_psQ h2
    · have h2 : (2 : PowerSeries ℤ_[2]) * (l' * ν) = 2 * (2 ^ e * μ) := by
        rw [← mul_assoc, hkey, pow_succ', mul_assoc]
      exact mul_left_cancel₀ two_ne_zero_psZ h2

/-- The receivers' `outer` shape (`∃ f : ℤ → ℤ₂` agreeing with the coefficients in nonnegative
degrees) from membership in `Λ` (PROVED). -/
theorem outerField_of_inLam {v : PowerSeries ℚ_[2]} (hv : InLam v) :
    ∃ f : ℤ → ℤ_[2], ∀ n : ℕ, ((f n : ℤ_[2]) : ℚ_[2]) = coeff n v :=
  by
  obtain ⟨U, hU⟩ := (inLam_iff v).mp hv
  refine ⟨fun z => coeff z.toNat U, fun n => ?_⟩
  simp only [Int.toNat_natCast]
  rw [← hU, coeff_map]
  rfl

/-! ## The group ring `𝒪[G]` of `G = 𝔽₂^b` and character evaluation -/

/-- The sign character is additive in its second argument: `x(g + h) = x(g) x(h)`. -/
theorem chi_add {b : ℕ} (x g h : Fin b → ZMod 2) : chi x (g + h) = chi x g * chi x h := by
  unfold chi
  rw [dotProduct_add]
  generalize dotProduct x g = s
  generalize dotProduct x h = t
  revert s t
  decide

theorem chi_zero_right {b : ℕ} (x : Fin b → ZMod 2) : chi x 0 = 1 := by
  simp [chi]

/-- The character `g ↦ x(g) = ±1` of `G = 𝔽₂^b`, as a monoid hom into any commutative ring. -/
def chiHom {b : ℕ} (𝒪 : Type u) [CommRing 𝒪] (x : Fin b → ZMod 2) :
    Multiplicative (Fin b → ZMod 2) →* 𝒪 where
  toFun g := ((chi x (Multiplicative.toAdd g) : ℤ) : 𝒪)
  map_one' := by simp [chi_zero_right]
  map_mul' g h := by simp only [toAdd_mul, chi_add, Int.cast_mul]

/-- **Character evaluation** `𝒪[G] → 𝒪`, `s ↦ Σ_g x(g) s_g`, an `𝒪`-algebra map. -/
noncomputable def charEvalB {b : ℕ} (𝒪 : Type u) [CommRing 𝒪] (x : Fin b → ZMod 2) :
    AddMonoidAlgebra 𝒪 (Fin b → ZMod 2) →ₐ[𝒪] 𝒪 :=
  AddMonoidAlgebra.lift 𝒪 𝒪 (Fin b → ZMod 2) (chiHom 𝒪 x)

theorem charEvalB_apply {b : ℕ} {𝒪 : Type u} [CommRing 𝒪] (x : Fin b → ZMod 2)
    (s : AddMonoidAlgebra 𝒪 (Fin b → ZMod 2)) :
    charEvalB 𝒪 x s = ∑ g, s.coeff g * ((chi x g : ℤ) : 𝒪) := by
  rw [charEvalB, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · simp [chiHom, smul_eq_mul]
  · intro i
    simp

/-- Orthogonality of the characters of `𝔽₂^b`, cast to any ring. -/
theorem sum_chi_mul_chi_cast {b : ℕ} {L : Type v} [CommRing L] (g h : Fin b → ZMod 2) :
    ∑ x, ((chi x g : ℤ) : L) * ((chi x h : ℤ) : L) = if h = g then (2 : L) ^ b else 0 := by
  have H : ∑ x, chi x g * chi x h = if h = g then (2 : ℤ) ^ b else 0 := by
    rw [← Finset.sum_congr rfl fun x _ => chi_sub x g h, sum_chi]
    by_cases hgh : g = h
    · subst hgh
      simp
    · simp [sub_eq_zero, hgh, Ne.symm hgh]
  have H' := congrArg (fun z : ℤ => (z : L)) H
  simp only [Int.cast_sum, Int.cast_mul] at H'
  rw [H']
  split_ifs <;> simp

/-- **Fourier inversion of group-basis coordinates** (PROVED): after a ring map `κ` to a field in
which two is invertible, `κ(s_g) = 2^{−b} Σ_x x(g) κ(χ_x(s))`. -/
theorem fourier_inversion_B {b : ℕ} {𝒪 : Type u} [CommRing 𝒪] {L : Type v} [Field L]
    (h2 : (2 : L) ≠ 0) (κ : 𝒪 →+* L) (s : AddMonoidAlgebra 𝒪 (Fin b → ZMod 2))
    (g : Fin b → ZMod 2) :
    κ (s.coeff g) = ((2 : L)⁻¹) ^ b * ∑ x, ((chi x g : ℤ) : L) * κ (charEvalB 𝒪 x s) := by
  have key : ∑ x, ((chi x g : ℤ) : L) * κ (charEvalB 𝒪 x s) = (2 : L) ^ b * κ (s.coeff g) := by
    simp_rw [charEvalB_apply, map_sum, map_mul, map_intCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ h, ∑ x, ((chi x g : ℤ) : L) * (κ (s.coeff h) * ((chi x h : ℤ) : L))
        = ∑ h, (∑ x, ((chi x g : ℤ) : L) * ((chi x h : ℤ) : L)) * κ (s.coeff h) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = ∑ h, (if h = g then (2 : L) ^ b else 0) * κ (s.coeff h) := by
          simp_rw [sum_chi_mul_chi_cast]
      _ = (2 : L) ^ b * κ (s.coeff g) := by
          simp [ite_mul]
  rw [key, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h2, one_pow, one_mul]

/-! ## The wedge in a free rank-two module -/

theorem vec2_comp_swap {α : Type u} (p q : α) : ![p, q] ∘ Equiv.swap (0 : Fin 2) 1 = ![q, p] := by
  funext i
  fin_cases i <;> simp

/-- An alternating map in two variables on two linear combinations of `f₀, f₁` (PROVED). -/
theorem alternating_two_comb {R : Type u} [CommRing R] {N : Type v} [AddCommGroup N] [Module R N]
    {Q : Type w} [AddCommGroup Q] [Module R Q] (φ : N [⋀^Fin 2]→ₗ[R] Q) (f₀ f₁ : N)
    (c d : Fin 2 → R) :
    φ ![c 0 • f₀ + c 1 • f₁, d 0 • f₀ + d 1 • f₁] = (c 0 * d 1 - c 1 * d 0) • φ ![f₀, f₁] := by
  have hswap : ∀ p q : N, φ ![q, p] = - φ ![p, q] := by
    intro p q
    have := φ.map_swap ![p, q] (i := (0 : Fin 2)) (j := 1) (by decide)
    rwa [vec2_comp_swap] at this
  have hzero : ∀ p : N, φ ![p, p] = 0 := fun p =>
    φ.map_eq_zero_of_eq ![p, p] (i := (0 : Fin 2)) (j := 1) rfl (by decide)
  -- linearity in the first slot
  have hlin : ∀ (r s : R) (p q z : N), φ ![r • p + s • q, z] = r • φ ![p, z] + s • φ ![q, z] := by
    intro r s p q z
    rw [φ.map_vecCons_add, φ.map_vecCons_smul, φ.map_vecCons_smul]
  have h0 : φ ![f₀, d 0 • f₀ + d 1 • f₁] = d 1 • φ ![f₀, f₁] := by
    rw [hswap, hlin, hzero, hswap f₀ f₁]
    simp
  have h1 : φ ![f₁, d 0 • f₀ + d 1 • f₁] = - (d 0 • φ ![f₀, f₁]) := by
    rw [hswap, hlin, hzero]
    simp
  rw [hlin, h0, h1, smul_neg, smul_smul, smul_smul, sub_smul, ← sub_eq_add_neg]

/-- **The wedge after a semilinear base change** (PROVED): for a basis `e` of a free rank-two
`R`-module `H` and a `σ`-semilinear map `φ : H → V` into a `K`-vector space,
`φ a ∧ φ b = σ(a₀b₁ − a₁b₀) · (φ e₀ ∧ φ e₁)`, where `(a₀, a₁)`, `(b₀, b₁)` are the coordinates. -/
theorem semilinear_wedge_eq {R : Type u} [CommRing R] {H : Type v} [AddCommGroup H] [Module R H]
    {K : Type w} [CommRing K] {V : Type w} [AddCommGroup V] [Module K V] (σ : R →+* K)
    (e : Module.Basis (Fin 2) R H) (φ : H →ₛₗ[σ] V) (a b : H) :
    exteriorPower.ιMulti K 2 ![φ a, φ b] =
      σ (e.repr a 0 * e.repr b 1 - e.repr a 1 * e.repr b 0) •
        exteriorPower.ιMulti K 2 ![φ (e 0), φ (e 1)] := by
  have hcomb : ∀ y : H, φ y = σ (e.repr y 0) • φ (e 0) + σ (e.repr y 1) • φ (e 1) := by
    intro y
    conv_lhs => rw [← e.sum_repr y]
    rw [map_sum, Fin.sum_univ_two, map_smulₛₗ, map_smulₛₗ]
  rw [hcomb a, hcomb b]
  have := alternating_two_comb (exteriorPower.ιMulti K 2) (φ (e 0)) (φ (e 1))
    ![σ (e.repr a 0), σ (e.repr a 1)] ![σ (e.repr b 0), σ (e.repr b 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this, map_sub, map_mul, map_mul]


/-- **The base-changed wedge and the constituent scalar** (PROVED). Let `e` be a basis of the free
rank-two `R`-module `H` (the model (E.3), `θ_B = e₀ ∧ e₁`), `a_B, b_B ∈ H`, and `φ : H → V` a
`σ`-semilinear map to a `K`-vector space carrying `a_B ↦ a`, `b_B ↦ b`, `θ_B ↦ θ ≠ 0`. If
`2^{−c_E} (a ∧ b) = s θ` (the defining relation (E.4) of the scalar `s`), then the wedge coordinate
`s_B = a_{B,0} b_{B,1} − a_{B,1} b_{B,0} ∈ R` satisfies `σ(s_B) = 2^{c_E} s`. -/
theorem wedgeCoord_eq_two_pow_mul {R : Type u} [CommRing R] {H : Type v} [AddCommGroup H]
    [Module R H] {K : Type w} [Field K] {V : Type w} [AddCommGroup V] [Module K V] (cE : ℕ)
    (σ : R →+* K) (e : Module.Basis (Fin 2) R H) (φ : H →ₛₗ[σ] V) (aB bB : H) (a b : V)
    (θ : ↥(⋀[K]^2 V)) (s : K) (hθ0 : θ ≠ 0) (ha : φ aB = a) (hb : φ bB = b)
    (hθ : θ = exteriorPower.ιMulti K 2 ![φ (e 0), φ (e 1)])
    (hspec : ((2 : K) ^ cE)⁻¹ • exteriorPower.ιMulti K 2 ![a, b] = s • θ) (h2 : (2 : K) ≠ 0) :
    σ (e.repr aB 0 * e.repr bB 1 - e.repr aB 1 * e.repr bB 0) = 2 ^ cE * s := by
  have hw := semilinear_wedge_eq σ e φ aB bB
  rw [ha, hb, ← hθ] at hw
  rw [hw, smul_smul] at hspec
  have hinj := smul_left_injective K hθ0 hspec
  have h2c : (2 : K) ^ cE ≠ 0 := pow_ne_zero _ h2
  rw [← hinj, ← mul_assoc, mul_inv_cancel₀ h2c, one_mul]

/-- `2 ≠ 0` in the fraction field of a subring of `ℚ₂[[t]]`. -/
theorem two_ne_zero_frac (A : Subring (PowerSeries ℚ_[2])) : (2 : FractionRing A) ≠ 0 := by
  intro h
  have h' : algebraMap A (FractionRing A) 2 = algebraMap A (FractionRing A) 0 := by
    rw [map_ofNat, map_zero]
    exact h
  have h2 : ((2 : A) : PowerSeries ℚ_[2]) = ((0 : A) : PowerSeries ℚ_[2]) :=
    congrArg Subtype.val (IsFractionRing.injective A _ h')
  have h3 : ((2 : A) : PowerSeries ℚ_[2]) = 2 := map_ofNat A.subtype 2
  exact two_ne_zero_psQ (by rw [← h3]; exact h2)

/-- **(E.5)** (tex 7596–7610; PROVED). Let `A ⊆ ℚ₂[[t]]` be a subring containing `Λ`, `K` its
fraction field, and `u_x ∈ A` (bounded denominators) the constituents, with images `scalar x ∈ K`.
Let `𝒪` be an outer coefficient ring mapping to `K` by `κ`, all of whose images are fractions
`μ/ν` with `μ, ν ∈ Λ`, `ν ≢ 0 (mod 2)` (e.g. `𝒪₀ = Λ_{(2)}`, `lamTwo_frac`), and let
`s_B ∈ 𝒪[G]` (the integral wedge) have character values `κ(χ_x(s_B)) = 2^{c_E} scalar x`. Then for
every `g`, `2^{c_E} u_g` with `u_g = 2^{−b} Σ_x x(g) u_x` has all coefficients in `ℤ₂`, in the
receivers' `outer` shape. -/
theorem outer_of_wedge {nb cE : ℕ} (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A)
    (ux : (Fin nb → ZMod 2) → PowerSeries ℚ_[2]) (hhalf : ∀ x, InLamHalf (ux x))
    (scalar : (Fin nb → ZMod 2) → FractionRing A)
    (hmem : ∀ x, ∃ hx : ux x ∈ A, algebraMap A (FractionRing A) ⟨ux x, hx⟩ = scalar x)
    {𝒪 : Type u} [CommRing 𝒪] (κ : 𝒪 →+* FractionRing A)
    (h𝒪 : ∀ o : 𝒪, ∃ μ ν : PowerSeries ℤ_[2], redLam ν ≠ 0 ∧
      κ o * algebraMap A (FractionRing A) ⟨coeLam ν, hΛ ν⟩ =
        algebraMap A (FractionRing A) ⟨coeLam μ, hΛ μ⟩)
    (sB : AddMonoidAlgebra 𝒪 (Fin nb → ZMod 2))
    (hsB : ∀ x, κ (charEvalB 𝒪 x sB) = 2 ^ cE * scalar x) (g : Fin nb → ZMod 2) :
    ∃ f : ℤ → ℤ_[2], ∀ n : ℕ, ((f n : ℤ_[2]) : ℚ_[2]) =
      coeff n ((2 : ℚ_[2]) ^ cE •
        (((2 : ℚ_[2])⁻¹) ^ nb • ∑ x, ((chi x g : ℤ) : ℚ_[2]) • ux x)) := by
  classical
  choose hxA hxs using hmem
  -- bounded denominators of `2^{c_E} u_g`
  have hhalfw : InLamHalf ((2 : ℚ_[2]) ^ cE •
      (((2 : ℚ_[2])⁻¹) ^ nb • ∑ x, ((chi x g : ℤ) : ℚ_[2]) • ux x)) := by
    have hs : InLamHalf (∑ x, ((chi x g : ℤ) : ℚ_[2]) • ux x) :=
      InLamHalf.sum _ fun x _ => (hhalf x).int_smul (chi x g)
    have h2 : (2 : ℚ_[2]) ^ cE = ((2 ^ cE : ℤ) : ℚ_[2]) := by push_cast; rfl
    rw [h2]
    exact (hs.smul_inv_two_pow nb).int_smul _
  -- the element `S = Σ_x x(g) u_x` of `A`
  set S : A := ∑ x, ((chi x g : ℤ) : A) * ⟨ux x, hxA x⟩ with hSdef
  have hScoe : (S : PowerSeries ℚ_[2]) = ∑ x, ((chi x g : ℤ) : ℚ_[2]) • ux x := by
    rw [hSdef]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_C_mul, map_intCast]
  have hSι : algebraMap A (FractionRing A) S =
      ∑ x, ((chi x g : ℤ) : FractionRing A) * scalar x := by
    rw [hSdef, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_intCast, hxs x]
  -- Fourier inversion of the wedge coordinates
  have h2K := two_ne_zero_frac A
  have hF := fourier_inversion_B h2K κ sB g
  simp_rw [hsB] at hF
  obtain ⟨μ, ν, hν, hμν⟩ := h𝒪 (sB.coeff g)
  -- the identity `2^{c_E} S ν = 2^{b} μ` in `A`
  have hA : (2 : A) ^ cE * S * ⟨coeLam ν, hΛ ν⟩ = (2 : A) ^ nb * ⟨coeLam μ, hΛ μ⟩ := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_ofNat, hSι, ← hμν, hF]
    have hsum : ∑ x, ((chi x g : ℤ) : FractionRing A) * (2 ^ cE * scalar x) =
        2 ^ cE * ∑ x, ((chi x g : ℤ) : FractionRing A) * scalar x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hsum]
    have h2b : (2 : FractionRing A) ^ nb * ((2 : FractionRing A)⁻¹) ^ nb = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h2K, one_pow]
    calc (2 : FractionRing A) ^ cE * (∑ x, ((chi x g : ℤ) : FractionRing A) * scalar x) *
          algebraMap A (FractionRing A) ⟨coeLam ν, hΛ ν⟩
        = ((2 : FractionRing A) ^ nb * ((2 : FractionRing A)⁻¹) ^ nb) *
          ((2 : FractionRing A) ^ cE * (∑ x, ((chi x g : ℤ) : FractionRing A) * scalar x) *
            algebraMap A (FractionRing A) ⟨coeLam ν, hΛ ν⟩) := by
          rw [h2b, one_mul]
      _ = _ := by ring
  -- coerce to power series
  have hPS : (2 : PowerSeries ℚ_[2]) ^ cE * (∑ x, ((chi x g : ℤ) : ℚ_[2]) • ux x) * coeLam ν =
      (2 : PowerSeries ℚ_[2]) ^ nb * coeLam μ := by
    have h := congrArg (fun a : A => (a : PowerSeries ℚ_[2])) hA
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow] at h
    rw [← hScoe]
    exact_mod_cast h
  have hC : PowerSeries.C (((2 : ℚ_[2])⁻¹) ^ nb) * (2 : PowerSeries ℚ_[2]) ^ nb = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := ℚ_[2])) 2, ← map_pow, ← map_mul, ← mul_pow,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0), one_pow, map_one]
  have hw : ((2 : ℚ_[2]) ^ cE •
      (((2 : ℚ_[2])⁻¹) ^ nb • ∑ x, ((chi x g : ℤ) : ℚ_[2]) • ux x)) * coeLam ν = coeLam μ := by
    rw [two_pow_smul_eq_mul, smul_eq_C_mul _ (((2 : ℚ_[2])⁻¹) ^ nb)]
    calc (2 : PowerSeries ℚ_[2]) ^ cE *
          (PowerSeries.C (((2 : ℚ_[2])⁻¹) ^ nb) * ∑ x, ((chi x g : ℤ) : ℚ_[2]) • ux x) * coeLam ν
        = PowerSeries.C (((2 : ℚ_[2])⁻¹) ^ nb) *
          ((2 : PowerSeries ℚ_[2]) ^ cE * (∑ x, ((chi x g : ℤ) : ℚ_[2]) • ux x) * coeLam ν) := by
          ring
      _ = PowerSeries.C (((2 : ℚ_[2])⁻¹) ^ nb) * ((2 : PowerSeries ℚ_[2]) ^ nb * coeLam μ) := by
          rw [hPS]
      _ = coeLam μ := by rw [← mul_assoc, hC, one_mul]
  exact outerField_of_inLam (inLam_of_mul_eq hhalfw hν hw)

/-! ## The outer ring `𝒪₀ = Λ_{(2)}` -/

/-- `2` is prime in `Λ = ℤ₂[[t]]` (PROVED; `Λ/2 ⊆ 𝔽₂[[t]]` is a domain). -/
theorem prime_two_lam : Prime (2 : PowerSeries ℤ_[2]) := by
  refine ⟨two_ne_zero_psZ, fun hu => ?_, fun a b hab => ?_⟩
  · have := hu.map redLam
    rw [redLam_two] at this
    exact not_isUnit_zero this
  · obtain ⟨c, hc⟩ := hab
    have h0 : redLam a * redLam b = 0 := by
      rw [← map_mul, hc, map_mul, redLam_two, zero_mul]
    rcases mul_eq_zero.mp h0 with h | h
    · obtain ⟨l, hl⟩ := exists_two_mul_of_redLam_eq_zero h
      exact Or.inl ⟨l, hl⟩
    · obtain ⟨l, hl⟩ := exists_two_mul_of_redLam_eq_zero h
      exact Or.inr ⟨l, hl⟩

theorem isPrime_span_two_lam : (Ideal.span {(2 : PowerSeries ℤ_[2])}).IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero_psZ).mpr prime_two_lam

section LamTwo

attribute [local instance] isPrime_span_two_lam

/-- **`𝒪₀ = Λ_{(2)}`**, the localization of `Λ = ℤ₂[[t]]` at the prime `(2)`: the intersection of
the outer ring `𝒪 = (Λ_{(2)})^∧` of the text with the fraction field of `Λ`. -/
abbrev LamTwo : Type := Localization.AtPrime (Ideal.span {(2 : PowerSeries ℤ_[2])})

/-- `Λ → A → Frac(A)`. -/
noncomputable def lamToFrac (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) : PowerSeries ℤ_[2] →+* FractionRing A :=
  (algebraMap A (FractionRing A)).comp (coeLam.codRestrict A hΛ)

theorem lamToFrac_apply (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) (l : PowerSeries ℤ_[2]) :
    lamToFrac A hΛ l = algebraMap A (FractionRing A) ⟨coeLam l, hΛ l⟩ := rfl

theorem lamToFrac_isUnit (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A)
    (y : (Ideal.span {(2 : PowerSeries ℤ_[2])}).primeCompl) :
    IsUnit (lamToFrac A hΛ (y : PowerSeries ℤ_[2])) := by
  refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
  rw [lamToFrac_apply] at h
  have h0 : (⟨coeLam y, hΛ y⟩ : A) = 0 :=
    IsFractionRing.injective A (FractionRing A) (h.trans (map_zero _).symm)
  have h1 : coeLam (y : PowerSeries ℤ_[2]) = coeLam 0 := by
    rw [map_zero]
    exact congrArg Subtype.val h0
  rw [coeLam_injective h1]
  exact Ideal.zero_mem _

/-- The map `𝒪₀ = Λ_{(2)} → Frac(A)`. -/
noncomputable def lamTwoMap (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) : LamTwo →+* FractionRing A :=
  IsLocalization.lift (lamToFrac_isUnit A hΛ)

/-- **Elements of `𝒪₀` are fractions `μ/ν`, `ν ≢ 0 (mod 2)`** (PROVED): the hypothesis of
`outer_of_wedge` for `𝒪 = 𝒪₀`. -/
theorem lamTwo_frac (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) (o : LamTwo) :
    ∃ μ ν : PowerSeries ℤ_[2], redLam ν ≠ 0 ∧
      lamTwoMap A hΛ o * algebraMap A (FractionRing A) ⟨coeLam ν, hΛ ν⟩ =
        algebraMap A (FractionRing A) ⟨coeLam μ, hΛ μ⟩ := by
  obtain ⟨⟨μ, ν⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Ideal.span {(2 : PowerSeries ℤ_[2])}).primeCompl o
  refine ⟨μ, ν, fun h => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := exists_two_mul_of_redLam_eq_zero h
    exact ν.2 (Ideal.mem_span_singleton.mpr ⟨l, hl⟩)
  · have hspec := (IsLocalization.lift_mk'_spec (lamToFrac_isUnit A hΛ) μ
      (lamTwoMap A hΛ (IsLocalization.mk' LamTwo μ ν)) ν).mp rfl
    rw [lamToFrac_apply, lamToFrac_apply] at hspec
    rw [hspec, mul_comm]

end LamTwo

end ZInQ.Manuscript.RC.Even.Outer
