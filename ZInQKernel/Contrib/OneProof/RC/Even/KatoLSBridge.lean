import ZInQKernel.Contrib.OneProof.RC.Even.KatoSignLinkProof
import ZInQKernel.Contrib.OneProof.K16KatoModularLevel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPointCountBounds
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwistPointCount
import ZInQKernel.Contrib.CloudB3RC53.Basic
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSMinimalModel
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSCycFrob
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSEulerProduct
import ZInQKernel.Contrib.OneProof.K16KatoDSNode

/-! # Kato's `L_S(f, χ, 1)` at the twist, and the `L`-function identity at the minimal model

This file replaces the open input `KatoLFunIdentitySq` by one TRANSCRIPTION leaf, `KatoLSReading`
(Kato's definition of `L_S(f, χ, s)`, Astérisque 295, §6.2, p. 161), and PROVES the identity
`L_S(f, χ_h, 1) = L(E^h, 1) · ∏_{p ∈ S} N_p(twistModel c)/p` from it (`katoLFunIdentitySq_of_reading`).

Route: on `Re s > 3`, Mathlib's `L(E^h, s)` is the Euler product of the inverse local polynomials;
the local polynomial at every prime is computed on the model `twistModel c` (`c` the squarefree part
of `ℓh`), which is minimal at every prime; the factors at `p ∉ S` are Kato's (`a_good`, the twist
relation of the point counts, and `χ_h(p) = (h/p)`); the factors at `p ∈ S` take the value
`N_p/p` at `s = 1`; the identity theorem gives the value at `s = 1`.

Edition 2: Kato's `ε` enters the Euler factor as T9's own object, `katoEps W.N` (the `ε` of
`KatoNewformRep₀.frob₀`, Kato (14.10.3)), through `katoLSEps`. Since `ε(ℓ) = 1` for `ℓ ∤ N`, the
leaf is PROVED equivalent to its `ε = 1` form `KatoLSReadingOne` whenever `N ≠ 0` and
`prime(N) ⊆ S` (`katoLSFactor_eps_eq`, `katoLSReading_iff_one`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.KatoLS

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoTwist ZInQ.Manuscript.RC.Even
open WeierstrassCurve Polynomial

/-! ## 1. The leaf -/

section Leaf

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

open Classical in
/-- The coefficients of Kato's Dirichlet series `Σ_{(n,S)=1} a_n χ(n) n^{−s}`: `a_n χ(n)` when
`n` is prime to every prime of `S`, and `0` otherwise. -/
def katoLSCoeff (W : KatoNewformRep E') (S : Finset ℕ) {D : ℕ} (χ : DirichletCharacter ℂ D)
    (n : ℕ) : ℂ :=
  if ∀ p ∈ S, ¬ p ∣ n then (W.a n : ℂ) * χ (n : ZMod D) else 0

open Classical in
/-- **Kato's `ε(ℓ)` for `f`**: T9's `katoEps W.N ℓ` (the trivial character modulo `N` extended by
zero, the `ε` of `KatoNewformRep₀.frob₀`, Kato (14.10.3)), carried from `ℚ₂` to `ℂ` along its two
values `0` and `1`. -/
def katoLSEps (W : KatoNewformRep E') (ℓ : ℕ) : ℂ :=
  if ZInQ.Contrib.K16KatoDS.katoEps W.N ℓ = 0 then 0 else 1

/-- Kato's Euler factor at a prime `ℓ ∉ S` at weight `k = 2`:
`(1 − a_ℓ χ(ℓ) ℓ^{−s} + ε(ℓ) χ²(ℓ) ℓ^{1−2s})^{−1}`, with `ε = katoLSEps W`. -/
def katoLSFactor (W : KatoNewformRep E') {D : ℕ} (χ : DirichletCharacter ℂ D) (s : ℂ)
    (ℓ : Nat.Primes) : ℂ :=
  (1 - (W.a ℓ : ℂ) * χ ((ℓ : ℕ) : ZMod D) * ((ℓ : ℕ) : ℂ) ^ (-s) +
    katoLSEps W ℓ * χ ((ℓ : ℕ) : ZMod D) ^ 2 * ((ℓ : ℕ) : ℂ) ^ (1 - 2 * s))⁻¹

/-- The Euler factor with `ε(ℓ) = 1`: `(1 − a_ℓ χ(ℓ) ℓ^{−s} + χ²(ℓ) ℓ^{1−2s})^{−1}`. -/
def katoLSFactorOne (W : KatoNewformRep E') {D : ℕ} (χ : DirichletCharacter ℂ D) (s : ℂ)
    (ℓ : Nat.Primes) : ℂ :=
  (1 - (W.a ℓ : ℂ) * χ ((ℓ : ℕ) : ZMod D) * ((ℓ : ℕ) : ℂ) ^ (-s) +
    χ ((ℓ : ℕ) : ZMod D) ^ 2 * ((ℓ : ℕ) : ℂ) ^ (1 - 2 * s))⁻¹

/-- **Kato's `L_S(f, χ, 1)`** (TRANSCRIPTION of Kato, *p-adic Hodge theory and values of zeta
functions of modular forms*, Astérisque 295 (2004), §6.2, p. 161, verbatim: "For m ⩾ 1 and for a
finite set S of prime numbers such that prime(m) ⊂ S, and for a character χ : (ℤ/m)^× → ℂ^×, let
L_S(f, χ, s) = Σ_{(n,S)=1} a_nχ(n)n^{−s} = ∏_{ℓ∉S} (1 − a_ℓχ(ℓ)ℓ^{−s} + ε(ℓ)χ²(ℓ)ℓ^{k−1−2s})^{−1}.
These zeta functions converge absolutely when Re(s) > (k + 1)/2, and are extended as holomorphic
functions to the whole s-plane.").

Read at the objects used: `f = Σ a_n qⁿ` the weight-two newform of `W` (coefficients `W.a`,
`k = 2`, convergence for `Re s > 3/2`), `m = D`, `χ` a character modulo `D`, and `ε = katoLSEps W`,
T9's `katoEps W.N` (the character of `f` in Kato (14.10.3), `KatoNewformRep₀.frob₀`). The field
`Z.LS S D χ` is the value at `s = 1` of the holomorphic extension `G`, which equals
both the Dirichlet series and the Euler product on `Re s > 3/2`. Uniqueness of the extension is not
part of the leaf: it is the identity theorem, used in the proof below. -/
def KatoLSReading (Z : KatoZetaData W M) (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D) :
    Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    (∀ s : ℂ, 3 / 2 < s.re →
      LSeriesHasSum (katoLSCoeff W S χ) s (G s) ∧
      HasProd (fun ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ∉ S} => katoLSFactor W χ s ℓ) (G s)) ∧
    Z.LS S D χ = G 1

/-- `KatoLSReading` with the Euler factor at `ε(ℓ) = 1` (`katoLSFactorOne`). -/
def KatoLSReadingOne (Z : KatoZetaData W M) (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D) :
    Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    (∀ s : ℂ, 3 / 2 < s.re →
      LSeriesHasSum (katoLSCoeff W S χ) s (G s) ∧
      HasProd (fun ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ∉ S} => katoLSFactorOne W χ s ℓ) (G s)) ∧
    Z.LS S D χ = G 1

omit [E'.IsElliptic] in
/-- PROVED: `ε(ℓ) = 1` for `ℓ ∤ N`. -/
theorem katoLSEps_eq_one (W : KatoNewformRep E') {ℓ : ℕ} (hℓ : ¬ ℓ ∣ W.N) : katoLSEps W ℓ = 1 := by
  simp [katoLSEps, ZInQ.Contrib.K16KatoDS.katoEps, hℓ]

omit [E'.IsElliptic] in
/-- PROVED: **for `ℓ ∉ S ⊇ prime(N)`, Kato's factor is the `ε = 1` factor**. -/
theorem katoLSFactor_eps_eq (W : KatoNewformRep E') (hN : W.N ≠ 0) {S : Finset ℕ}
    (hS : W.N.primeFactors ⊆ S) {D : ℕ} (χ : DirichletCharacter ℂ D) (s : ℂ) {ℓ : Nat.Primes}
    (hℓ : (ℓ : ℕ) ∉ S) : katoLSFactor W χ s ℓ = katoLSFactorOne W χ s ℓ := by
  have hd : ¬ (ℓ : ℕ) ∣ W.N := fun hd => hℓ (hS (Nat.mem_primeFactors.2 ⟨ℓ.2, hd, hN⟩))
  rw [katoLSFactor, katoLSFactorOne, katoLSEps_eq_one W hd, one_mul]

/-- PROVED: **the leaf is equivalent to its `ε = 1` form** when `N ≠ 0` and `prime(N) ⊆ S`. -/
theorem katoLSReading_iff_one (hN : W.N ≠ 0) {S : Finset ℕ} (hS : W.N.primeFactors ⊆ S)
    (Z : KatoZetaData W M) (D : ℕ) (χ : DirichletCharacter ℂ D) :
    KatoLSReading Z S D χ ↔ KatoLSReadingOne Z S D χ := by
  have hf : ∀ s : ℂ, (fun ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ∉ S} => katoLSFactor W χ s ℓ) =
      (fun ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ∉ S} => katoLSFactorOne W χ s ℓ) := fun s =>
    funext fun ℓ => katoLSFactor_eps_eq W hN hS χ s ℓ.2
  unfold KatoLSReading KatoLSReadingOne
  constructor
  · rintro ⟨G, hG, hGs, hZ⟩
    refine ⟨G, hG, fun s hs => ⟨(hGs s hs).1, ?_⟩, hZ⟩
    rw [← hf s]
    exact (hGs s hs).2
  · rintro ⟨G, hG, hGs, hZ⟩
    refine ⟨G, hG, fun s hs => ⟨(hGs s hs).1, ?_⟩, hZ⟩
    rw [hf s]
    exact (hGs s hs).2

omit [E'.IsElliptic] in
/-- **`f* = f`** (PROVED): the coefficients `W.a n` are integers, so `ā_n = a_n`; Kato's
`L_S(f*, χ, s)` of Theorem 6.6 and `L_S(f, χ, s)` coincide for `W`. -/
theorem katoLS_dual_coeff (W : KatoNewformRep E') (n : ℕ) :
    (starRingEnd ℂ) (W.a n : ℂ) = (W.a n : ℂ) :=
  map_intCast (starRingEnd ℂ) (W.a n)

end Leaf

/-! ## 2. The model `twistModel c` at every prime -/

section Model

theorem twistModel_c₄ (c : ℤ) : (twistModel c).c₄ = 208 * c ^ 2 := by
  simp only [twistModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem twistModel_c₆ (c : ℤ) : (twistModel c).c₆ = -2240 * c ^ 3 := by
  simp only [twistModel, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

open Classical in
/-- The local polynomial read off `twistModel c` at `p`: good, split multiplicative, non-split
multiplicative, additive. -/
def twPoly (c : ℤ) (p : ℕ) : Polynomial ℤ :=
  if ¬ (p : ℤ) ∣ (twistModel c).Δ then
    1 - C ((p : ℤ) + 1 - (ellReductionCount (twistModel c) p : ℤ)) * X + C (p : ℤ) * X ^ 2
  else if ¬ (p : ℤ) ∣ (twistModel c).c₄ ∧
      IsSquare (((-((twistModel c).c₄ * (twistModel c).c₆) : ℤ)) : ZMod p) then 1 - X
  else if ¬ (p : ℤ) ∣ (twistModel c).c₄ then 1 + X
  else 1

/-- `v₂(Δ(twistModel c)) = 8` for odd `c`. -/
theorem padicValInt_two_twistModel_Δ {c : ℤ} (hodd : Odd c) :
    padicValInt 2 (twistModel c).Δ = 8 := by
  have _inst : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc0 : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h => by simp [h] at hodd)
  have hnat : ((twistModel c).Δ).natAbs = 2304 * c.natAbs ^ 6 := by
    rw [twistModel_Δ, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have h2c : ¬ 2 ∣ c.natAbs := fun hd =>
    (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Int.ofNat_dvd_left.mpr hd))
  have hv : padicValNat 2 (c.natAbs ^ 6) = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => h2c (Nat.prime_two.dvd_of_dvd_pow hd))
  have h2304 : padicValNat 2 2304 = 8 := by
    rw [show (2304 : ℕ) = 2 ^ 8 * 9 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 9)]
  rw [padicValInt, hnat, padicValNat.mul (by norm_num) (pow_ne_zero _ hc0), hv, h2304]

/-- `p¹² ∤ Δ(twistModel c)` for squarefree odd `c` (the model is minimal at every prime). -/
theorem not_pow12_dvd_twistModel_Δ {c : ℤ} (hc : Squarefree c) (hodd : Odd c) {p : ℕ}
    (hp : p.Prime) : ¬ ((p : ℤ) ^ 12 ∣ (twistModel c).Δ) := by
  have _inst : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hΔ0 : (twistModel c).Δ ≠ 0 := by
    rw [twistModel_Δ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc.ne_zero)
  have h12 : 12 ≤ padicValInt p (twistModel c).Δ := by
    rcases (padicValInt_dvd_iff 12 _).mp hdvd with h | h
    · exact absurd h hΔ0
    · exact h
  by_cases hp2 : p = 2
  · subst hp2
    rw [padicValInt_two_twistModel_Δ hodd] at h12
    omega
  · have := padicValInt_twistModel_Δ_lt c hc p hp hp2
    omega

/-- Evaluation of a quadratic local polynomial. -/
theorem eval₂_quad (T : ℂ) (a b : ℤ) :
    (1 - C a * X + C b * X ^ 2 : Polynomial ℤ).eval₂ (Int.castRingHom ℂ) T =
      1 - (a : ℂ) * T + (b : ℂ) * T ^ 2 := by
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, eval₂_pow,
    Int.coe_castRingHom]

theorem eval₂_one_sub_X (T : ℂ) :
    (1 - X : Polynomial ℤ).eval₂ (Int.castRingHom ℂ) T = 1 - T := by
  simp only [eval₂_sub, eval₂_one, eval₂_X]

theorem eval₂_one_add_X (T : ℂ) :
    (1 + X : Polynomial ℤ).eval₂ (Int.castRingHom ℂ) T = 1 + T := by
  simp only [eval₂_add, eval₂_one, eval₂_X]

end Model
/-! ## 3. Explicit point counts at `p = 2` and `p = 3` -/

section Counts

open PointCountBounds in
/-- Over a finite field, the points are the point at infinity and the nonsingular affine points. -/
theorem natCard_point_eq_add_one {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) :
    Nat.card W.toAffine.Point = Nat.card {q : F × F // W.toAffine.Nonsingular q.1 q.2} + 1 := by
  have _inst : Finite {q : F × F // W.toAffine.Nonsingular q.1 q.2} := Subtype.finite
  rw [Nat.card_congr (pcb_pointEquiv W), Finite.card_option]

theorem natCard_subtype_mem_finset {α : Type*} [DecidableEq α] (P : α → Prop) (s : Finset α)
    (hP : ∀ a, P a ↔ a ∈ s) : Nat.card {a : α // P a} = s.card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight hP), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- `y² = x³ + x` over `𝔽₂` has two points. -/
theorem natCard_point_zmod2 :
    Nat.card (WeierstrassCurve.mk (0 : ZMod 2) 0 0 1 0).toAffine.Point = 2 := by
  rw [natCard_point_eq_add_one,
    natCard_subtype_mem_finset _ ({(0, 0)} : Finset (ZMod 2 × ZMod 2))]
  · rfl
  · rintro ⟨x, y⟩
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
    fin_cases x <;> fin_cases y <;> decide

/-- `y² = x³ + 2x²` over `𝔽₃` has four points (non-split node). -/
theorem natCard_point_zmod3_one :
    Nat.card (WeierstrassCurve.mk (0 : ZMod 3) 2 0 0 0).toAffine.Point = 4 := by
  rw [natCard_point_eq_add_one,
    natCard_subtype_mem_finset _ ({(1, 0), (2, 1), (2, 2)} : Finset (ZMod 3 × ZMod 3))]
  · rfl
  · rintro ⟨x, y⟩
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
    fin_cases x <;> fin_cases y <;> decide

/-- `y² = x³ + x²` over `𝔽₃` has two points (split node). -/
theorem natCard_point_zmod3_two :
    Nat.card (WeierstrassCurve.mk (0 : ZMod 3) 1 0 0 0).toAffine.Point = 2 := by
  rw [natCard_point_eq_add_one,
    natCard_subtype_mem_finset _ ({(2, 0)} : Finset (ZMod 3 × ZMod 3))]
  · rfl
  · rintro ⟨x, y⟩
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
    fin_cases x <;> fin_cases y <;> decide

theorem intCast_zmod2_of_odd {c : ℤ} (hodd : Odd c) : ((c : ℤ) : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

/-- The reduction of `twistModel c` modulo `2` for odd `c` is `y² = x³ + x`. -/
theorem ellReductionCount_twistModel_two {c : ℤ} (hodd : Odd c) :
    ellReductionCount (twistModel c) 2 = 2 := by
  have hc := intCast_zmod2_of_odd hodd
  have e : (twistModel c).map (Int.castRingHom (ZMod 2)) = WeierstrassCurve.mk 0 0 0 1 0 := by
    ext <;> simp only [twistModel, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_mul,
      map_neg, map_pow, map_ofNat, map_zero, eq_intCast, hc] <;> decide
  rw [ellReductionCount, e, natCard_point_zmod2]

/-- At `p = 3 ∤ c`, the reduction count of `twistModel c` and the squareclass of `−c₄c₆`. -/
theorem ellReductionCount_twistModel_three {c : ℤ} (hc3 : ¬ (3 : ℤ) ∣ c) :
    (IsSquare (((-((twistModel c).c₄ * (twistModel c).c₆) : ℤ)) : ZMod 3) →
        ellReductionCount (twistModel c) 3 = 2) ∧
      (¬ IsSquare (((-((twistModel c).c₄ * (twistModel c).c₆) : ℤ)) : ZMod 3) →
        ellReductionCount (twistModel c) 3 = 4) := by
  have hr0 : ((c : ℤ) : ZMod 3) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmap : (twistModel c).map (Int.castRingHom (ZMod 3)) =
      WeierstrassCurve.mk 0 (2 * ((c : ℤ) : ZMod 3)) 0 0 0 := by
    ext <;> simp only [twistModel, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_mul,
      map_neg, map_pow, map_ofNat, map_zero, eq_intCast]
    rw [show (3 : ZMod 3) = 0 from rfl]
    ring
  have hsq : (((-((twistModel c).c₄ * (twistModel c).c₆) : ℤ)) : ZMod 3) =
      2 * ((c : ℤ) : ZMod 3) ^ 5 := by
    rw [twistModel_c₄, twistModel_c₆]
    push_cast
    have : (465920 : ZMod 3) = 2 := by decide
    rw [← this]
    ring
  rw [ellReductionCount, hmap, hsq]
  rcases (show ∀ r : ZMod 3, r ≠ 0 → r = 1 ∨ r = 2 by decide) _ hr0 with hr | hr <;> rw [hr]
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [show (2 : ZMod 3) * 1 = 2 by decide]
    exact natCard_point_zmod3_one
  · refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    rw [show (2 : ZMod 3) * 2 = 1 by decide]
    exact natCard_point_zmod3_two

end Counts

/-! ## 4. The value `N_p/p` at `s = 1` for every prime -/

section ValueAtOne

theorem two_dvd_twistModel_c₄ (c : ℤ) : (2 : ℤ) ∣ (twistModel c).c₄ := by
  rw [twistModel_c₄]
  exact Dvd.dvd.mul_right (by norm_num) _

/-- A prime dividing `Δ(twistModel c)` but not `c₄` is `3`, and `3 ∤ c`. -/
theorem eq_three_of_mult {c : ℤ} {p : ℕ} (hp : p.Prime) (hΔ : (p : ℤ) ∣ (twistModel c).Δ)
    (hc4 : ¬ (p : ℤ) ∣ (twistModel c).c₄) : p = 3 ∧ ¬ (3 : ℤ) ∣ c := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [twistModel_Δ] at hΔ
  rw [twistModel_c₄] at hc4
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hc4 (Dvd.dvd.mul_left (dvd_pow h two_ne_zero) _)
  have hp2304 : (p : ℤ) ∣ 2304 := by
    rcases hpZ.dvd_or_dvd hΔ with h | h
    · exact h
    · exact absurd (hpZ.dvd_of_dvd_pow h) hpc
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hc4 (Dvd.dvd.mul_right (by norm_num) _)
  have hp3 : p = 3 := by
    have h' : (p : ℤ) ∣ 2 ^ 8 * 3 ^ 2 := by norm_num; exact hp2304
    rcases hpZ.dvd_or_dvd h' with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (by exact_mod_cast hpZ.dvd_of_dvd_pow h)) hp2
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (by exact_mod_cast hpZ.dvd_of_dvd_pow h)
  subst hp3
  exact ⟨rfl, by exact_mod_cast hpc⟩

/-- At a prime dividing both `Δ` and `c₄` (additive reduction) the count is `p`. -/
theorem ellReductionCount_additive {c : ℤ} (hodd : Odd c) {p : ℕ} (hp : p.Prime)
    (hΔ : (p : ℤ) ∣ (twistModel c).Δ) (hc4 : (p : ℤ) ∣ (twistModel c).c₄) :
    ellReductionCount (twistModel c) p = p := by
  have _inst : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hp2 : p = 2
  · subst hp2
    exact ellReductionCount_twistModel_two hodd
  · have hpc : (p : ℤ) ∣ c := by
      rw [twistModel_c₄] at hc4
      rw [twistModel_Δ] at hΔ
      rcases hpZ.dvd_or_dvd hc4 with h | h
      · -- `p ∣ 208 = 2⁴·13`, so `p = 13`, and then `13 ∣ c` from `Δ`
        have h' : (p : ℤ) ∣ 2 ^ 4 * 13 := by norm_num; exact h
        rcases hpZ.dvd_or_dvd h' with h2 | h13
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (by exact_mod_cast hpZ.dvd_of_dvd_pow h2)) hp2
        · have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
            (by exact_mod_cast h13)
          subst hp13
          rcases hpZ.dvd_or_dvd hΔ with h3 | h3
          · exact absurd h3 (by norm_num)
          · exact hpZ.dvd_of_dvd_pow h3
      · exact hpZ.dvd_of_dvd_pow h
    rw [ellReductionCount, twistModel_eq]
    exact natCard_point_ecurveTwist_of_dvd 1 c p hpc

/-- **The local factor at `p`, at `s = 1`, is `N_p/p`** (PROVED, for squarefree odd `c`). -/
theorem twPoly_eval_inv {c : ℤ} (hodd : Odd c) {p : ℕ} (hp : p.Prime) :
    (twPoly c p).eval₂ (Int.castRingHom ℂ) ((p : ℂ)⁻¹) =
      (ellReductionCount (twistModel c) p : ℂ) / p := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold twPoly
  by_cases h1 : (p : ℤ) ∣ (twistModel c).Δ
  · rw [ite_eq_right (not_not.mpr h1)]
    by_cases h3 : (p : ℤ) ∣ (twistModel c).c₄
    · rw [ite_eq_right (fun h => h.1 h3), ite_eq_right (not_not.mpr h3),
        ellReductionCount_additive hodd hp h1 h3, eval₂_one]
      exact (div_self hp0).symm
    · obtain ⟨rfl, hc3⟩ := eq_three_of_mult hp h1 h3
      by_cases hsq : IsSquare (((-((twistModel c).c₄ * (twistModel c).c₆) : ℤ)) : ZMod 3)
      · rw [ite_eq_left ⟨h3, hsq⟩, (ellReductionCount_twistModel_three hc3).1 hsq,
          eval₂_one_sub_X]
        norm_num
      · rw [ite_eq_right (fun h => hsq h.2), ite_eq_left h3,
          (ellReductionCount_twistModel_three hc3).2 hsq, eval₂_one_add_X]
        norm_num
  · rw [ite_eq_left h1, eval₂_quad]
    push_cast
    field_simp
    ring

end ValueAtOne
/-! ## 5. Mathlib's local polynomial of `E^h` is read off `twistModel c` -/

section LocalPoly

/-- `qtwist (Ecurve ℓ) h` is the base change of `twistModel (ℓh)`. -/
theorem qtwist_ecurve_eq (ℓ : ℕ) (h : ℤ) :
    qtwist (Ecurve ℓ) (h : ℚ) = (twistModel ((ℓ : ℤ) * h)).baseChange ℚ := by
  rw [← katoEcurveZ_map]
  ext <;> simp only [qtwist, WeierstrassCurve.baseChange, twistModel, katoEcurveZ,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, eq_intCast, algebraMap_int_eq] <;> push_cast <;> ring

/-- The change of variables `(x, y) ↦ (m²x, m³y)` between `E^h` and `twistModel c`, over any
extension. -/
theorem exists_variableChange_qtwist {ℓ : ℕ} {h csq m : ℤ} (hm : m ≠ 0)
    (hℓh : (ℓ : ℤ) * h = csq * m ^ 2) (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    [Algebra ℚ K] :
    ∃ φ : VariableChange K, φ • (qtwist (Ecurve ℓ) (h : ℚ)).baseChange K =
      ((twistModel csq).map (algebraMap ℤ R)).baseChange K := by
  refine ⟨VariableChange.baseChange ⟨Units.mk0 (m : ℚ) (by exact_mod_cast hm), 0, 0, 0⟩ K, ?_⟩
  have hC₀ := twistModel_variableChange csq m hm
  rw [qtwist_ecurve_eq, hℓh]
  simp only [WeierstrassCurve.baseChange, VariableChange.baseChange] at hC₀ ⊢
  rw [WeierstrassCurve.map_variableChange, hC₀, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- **The local polynomial of `E^h` at every prime is `twPoly c`** (PROVED), for `ℓh = c·m²`
with `c` squarefree and odd. -/
theorem localPoly_qtwist_eq_twPoly {ℓ : ℕ} {h csq m : ℤ} (hcsq : Squarefree csq) (hodd : Odd csq)
    (hm : m ≠ 0) (hℓh : (ℓ : ℤ) * h = csq * m ^ 2) (p : Nat.Primes) :
    localPoly (qtwist (Ecurve ℓ) (h : ℚ)) p = twPoly csq p := by
  classical
  -- the `ℚ`-algebra structure of the completion used by Mathlib's `L`-function
  let _ : Algebra ℚ ((vAt p).adicCompletion ℚ) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ (vAt p)
  have hΔ : ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).Δ =
      (((twistModel csq).Δ : ℤ) : (vAt p).adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
  have hc4 : ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).c₄ =
      (((twistModel csq).c₄ : ℤ) : (vAt p).adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_c₄, eq_intCast]
  have hc6 : ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).c₆ =
      (((twistModel csq).c₆ : ℤ) : (vAt p).adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_c₆, eq_intCast]
  have hnot : ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).Δ ∉
      (IsLocalRing.maximalIdeal ((vAt p).adicCompletionIntegers ℚ)) ^ 12 := by
    rw [hΔ, intCast_mem_maximalIdeal_pow_iff]
    exact not_pow12_dvd_twistModel_Δ hcsq hodd p.2
  have hmin := isMinimal_baseChange_of_Δ_notMem (K := (vAt p).adicCompletion ℚ) _ hnot
  have hΔ0 : ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).Δ ≠ 0 :=
    fun h0 => hnot (h0 ▸ Ideal.zero_mem _)
  obtain ⟨φ, hφ⟩ := exists_variableChange_qtwist hm hℓh ((vAt p).adicCompletionIntegers ℚ)
    ((vAt p).adicCompletion ℚ)
  have h2 : ringChar (IsLocalRing.ResidueField ((vAt p).adicCompletionIntegers ℚ)) ≠ 2 ∨
      IsLocalRing.residue ((vAt p).adicCompletionIntegers ℚ)
        ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).c₄ = 0 := by
    rw [ringChar_residueField_vAt]
    by_cases hp2 : (p : ℕ) = 2
    · right
      rw [hc4, residue_intCast_eq_zero_iff, hp2]
      exact_mod_cast two_dvd_twistModel_c₄ csq
    · left
      exact hp2
  show ((qtwist (Ecurve ℓ) (h : ℚ)).baseChange ((vAt p).adicCompletion ℚ)).localPolynomial
    ((vAt p).adicCompletionIntegers ℚ) = _
  refine (localPolynomial_eq_of_variableChange _ _ hmin φ hφ h2 hΔ0).trans ?_
  have e1 : IsLocalRing.residue ((vAt p).adicCompletionIntegers ℚ)
      ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).Δ = 0 ↔
      ((p : ℕ) : ℤ) ∣ (twistModel csq).Δ := by
    rw [hΔ, residue_intCast_eq_zero_iff]
  have e2 : IsLocalRing.residue ((vAt p).adicCompletionIntegers ℚ)
      ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).c₄ = 0 ↔
      ((p : ℕ) : ℤ) ∣ (twistModel csq).c₄ := by
    rw [hc4, residue_intCast_eq_zero_iff]
  have e3 : IsSquare (-(IsLocalRing.residue ((vAt p).adicCompletionIntegers ℚ)
      ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).c₄ *
      IsLocalRing.residue ((vAt p).adicCompletionIntegers ℚ)
      ((twistModel csq).map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).c₆)) ↔
      IsSquare (((-((twistModel csq).c₄ * (twistModel csq).c₆) : ℤ)) : ZMod (p : ℕ)) := by
    rw [hc4, hc6, ← map_mul, ← map_neg, ← Int.cast_mul, ← Int.cast_neg,
      isSquare_residue_intCast_iff]
  rw [card_residueField_vAt, natCard_point_reduction_eq]
  unfold twPoly
  simp only [ne_eq, e1, e2, e3]
  split_ifs <;> rfl

end LocalPoly

/-! ## 6. The character at a prime outside `S` is the Legendre symbol -/

section Character

/-- **`χ_h(p) = (h/p)`** (PROVED) for an odd prime `p ∤ D·h`, `χ_h = cycQuadDirichlet D s`. -/
theorem cycQuadDirichlet_prime {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {h : ℤ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) ((h : ℤ) : ℚ)) {p : ℕ} [hpf : Fact p.Prime]
    (hp2 : p ≠ 2) (hpD : ¬ p ∣ D) (hph : ¬ (p : ℤ) ∣ h) :
    cycQuadDirichlet D s hs ((h : ℤ) : ℚ) hs2 (p : ZMod D) = (legendreSym p h : ℂ) := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have hζ : IsPrimitiveRoot (cycZeta D) D :=
    IsCyclotomicExtension.zeta_spec D ℚ (CyclotomicField D ℚ)
  have hcop : Nat.Coprime p D := (Nat.Prime.coprime_iff_not_dvd hpf.out).mpr hpD
  have hu : ((ZMod.unitOfCoprime p hcop : (ZMod D)ˣ) : ZMod D) = (p : ZMod D) :=
    ZMod.coe_unitOfCoprime p hcop
  have hσ : cycSigma D (ZMod.unitOfCoprime p hcop) (cycZeta D) = cycZeta D ^ p := by
    rw [cycSigma_zeta, hu, ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod p D, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hs2' : s ^ 2 = ((h : ℤ) : CyclotomicField D ℚ) := by
    rw [hs2]
    exact map_intCast _ _
  have hfrob := cyclotomic_frob_sqrt hζ (cycSigma D (ZMod.unitOfCoprime p hcop)) hp2 hpD hσ hs2' hph
  have hchar := cycSigma_eq_cycQuadChar_smul hs hs2 (ZMod.unitOfCoprime p hcop)
  have hsmul : (((cycQuadChar D s hs ((h : ℤ) : ℚ) hs2 (ZMod.unitOfCoprime p hcop) : ℚˣ) : ℚ)) • s =
      algebraMap ℚ (CyclotomicField D ℚ)
        (((cycQuadChar D s hs ((h : ℤ) : ℚ) hs2 (ZMod.unitOfCoprime p hcop) : ℚˣ) : ℚ)) * s :=
    Algebra.smul_def _ _
  rw [hfrob, hsmul] at hchar
  have hval : ((cycQuadChar D s hs ((h : ℤ) : ℚ) hs2 (ZMod.unitOfCoprime p hcop) : ℚˣ) : ℚ) =
      (legendreSym p h : ℚ) := by
    have h1 := mul_right_cancel₀ hs hchar
    rw [← map_intCast (algebraMap ℚ (CyclotomicField D ℚ))] at h1
    exact ((algebraMap ℚ (CyclotomicField D ℚ)).injective h1).symm
  rw [← hu, cycQuadDirichlet_apply, hval, Rat.cast_intCast]

end Character
/-! ## 7. The Euler factors outside `S` are Kato's -/

section Outside

variable {ℓ : ℕ} {W : KatoNewformRep (Ecurve ℓ)}

/-- Under the level support, the level is nonzero. -/
theorem level_ne_zero (hAdm : Adm ℓ) (hLev : KatoLevelBCDT W) : W.N ≠ 0 := by
  intro h0
  obtain ⟨p, hp6, hp⟩ := Nat.exists_infinite_primes (6 * ℓ + 1)
  have hdvd : p ∣ 6 * ℓ := (katoLevel_ecurve hAdm.1 hAdm.2.1 W hLev hp).mp (h0 ▸ dvd_zero p)
  have hpos : 0 < 6 * ℓ := by have := hAdm.1; omega
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

theorem odd_of_adm (hAdm : Adm ℓ) : Odd ℓ := by
  have h := hAdm.2.2
  rw [Nat.odd_iff]
  omega

/-- The count of `twistModel (c m²)` equals that of `twistModel c` at a prime `p ∤ m`. -/
theorem ellReductionCount_twistModel_sq {c m : ℤ} {p : ℕ} [Fact p.Prime] (hpm : ¬ (p : ℤ) ∣ m) :
    ellReductionCount (twistModel (c * m ^ 2)) p = ellReductionCount (twistModel c) p := by
  have hm0 : ((m : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set ψ : VariableChange (ZMod p) := ⟨Units.mk0 ((m : ℤ) : ZMod p) hm0, 0, 0, 0⟩
  have e : ψ • (twistModel (c * m ^ 2)).map (Int.castRingHom (ZMod p)) =
      (twistModel c).map (Int.castRingHom (ZMod p)) := by
    ext <;> simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆] <;>
      simp [ψ, twistModel, WeierstrassCurve.map] <;> field_simp
  rw [ellReductionCount, ellReductionCount, ← e, natCard_point_variableChange]

/-- **Kato's factor (`ε = 1` form) at `p ∉ S` is the inverse local polynomial of `E^h`**
(PROVED). -/
theorem katoLSFactor_eq_twPoly (hAdm : Adm ℓ) (hLev : KatoLevelBCDT W) {h : ℤ}
    (hhsq : Squarefree h) {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) ((h : ℤ) : ℚ))
    {csq m : ℤ} (hℓh : (ℓ : ℤ) * h = csq * m ^ 2)
    (p : Nat.Primes) (hpS : (p : ℕ) ∉ (2 * D * W.N).primeFactors) (z : ℂ) :
    katoLSFactorOne W (cycQuadDirichlet D s hs ((h : ℤ) : ℚ) hs2) z p =
      ((twPoly csq p).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-z)))⁻¹ := by
  have _inst : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hN0 := level_ne_zero hAdm hLev
  have hWD : 2 * D * W.N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne D)) hN0
  have hnd : ¬ (p : ℕ) ∣ 2 * D * W.N := fun hd => hpS (Nat.mem_primeFactors.mpr ⟨p.2, hd, hWD⟩)
  have hp2 : (p : ℕ) ≠ 2 := by
    intro h2
    apply hnd
    rw [h2]
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 D) _
  have hpD : ¬ (p : ℕ) ∣ D := fun hd => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) _)
  have hpN : ¬ (p : ℕ) ∣ W.N := fun hd => hnd (dvd_mul_of_dvd_right hd _)
  have hp6ℓ : ¬ (p : ℕ) ∣ 6 * ℓ := by
    rwa [← katoLevel_ecurve hAdm.1 hAdm.2.1 W hLev p.2]
  have hp6 : ¬ (p : ℕ) ∣ 6 := fun hd => hp6ℓ (dvd_mul_of_dvd_left hd ℓ)
  have hpℓ : ¬ (p : ℕ) ∣ ℓ := fun hd => hp6ℓ (dvd_mul_of_dvd_right hd 6)
  have hpZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp p.2
  have hph : ¬ ((p : ℕ) : ℤ) ∣ h := by
    intro hd
    have _inst1 : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
    have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
      CyclotomicField.isCyclotomicExtension D ℚ
    have hs2' : s ^ 2 = ((h : ℤ) : CyclotomicField D ℚ) := by rw [hs2]; exact map_intCast _ _
    exact hpD (dvd_of_sqrt_mem_cyclotomic hs2' hhsq p.2 hp2 hd)
  have hpℓZ : ¬ ((p : ℕ) : ℤ) ∣ (ℓ : ℤ) := fun hd => hpℓ (Int.natCast_dvd_natCast.mp hd)
  have hpℓh : ¬ ((p : ℕ) : ℤ) ∣ (ℓ : ℤ) * h := fun hd =>
    (hpZ.dvd_or_dvd hd).elim hpℓZ hph
  have hpc : ¬ ((p : ℕ) : ℤ) ∣ csq := fun hd =>
    hpℓh (hℓh ▸ Dvd.dvd.mul_right hd _)
  have hpm : ¬ ((p : ℕ) : ℤ) ∣ m := fun hd =>
    hpℓh (hℓh ▸ Dvd.dvd.mul_left (dvd_pow hd two_ne_zero) _)
  -- the model is good at `p`
  have hgood : ¬ ((p : ℕ) : ℤ) ∣ (twistModel csq).Δ := by
    rw [twistModel_Δ]
    intro hd
    rcases hpZ.dvd_or_dvd hd with h1 | h1
    · have h1' : ((p : ℕ) : ℤ) ∣ 6 ^ 2 * 2 ^ 6 := by norm_num; exact h1
      rcases hpZ.dvd_or_dvd h1' with h3 | h3
      · exact hp6 (by exact_mod_cast hpZ.dvd_of_dvd_pow h3)
      · exact hp6 (dvd_trans (by exact_mod_cast hpZ.dvd_of_dvd_pow h3) (by norm_num))
    · exact hpc (hpZ.dvd_of_dvd_pow h1)
  -- the trace of `E^h` at `p` is `(h/p) a_p(f)`
  have hcount : (ellReductionCount (twistModel csq) p : ℤ) =
      (p : ℕ) + 1 - legendreSym p h * W.a p := by
    rw [← ellReductionCount_twistModel_sq (c := csq) hpm, ← hℓh, ← ecurveTwist_eq_twistModel,
      ellReductionCount, natCard_point_ecurveTwist hp6 ℓ h hpℓ hph]
    have ha := W.a_good (katoEcurveZ ℓ) (katoEcurveZ_map ℓ) p p.2 (by
      rw [katoEcurveZ_Δ]
      intro hd
      rcases hpZ.dvd_or_dvd hd with h1 | h1
      · have h1' : ((p : ℕ) : ℤ) ∣ 6 ^ 2 * 2 ^ 6 := by norm_num; exact h1
        rcases hpZ.dvd_or_dvd h1' with h3 | h3
        · exact hp6 (by exact_mod_cast hpZ.dvd_of_dvd_pow h3)
        · exact hp6 (dvd_trans (by exact_mod_cast hpZ.dvd_of_dvd_pow h3) (by norm_num))
      · exact hpℓZ (hpZ.dvd_of_dvd_pow h1))
    rw [ha, ellTraceOfFrob, ellReductionCount]
    rfl
  have hχ := cycQuadDirichlet_prime hs hs2 hp2 hpD hph
  have hleg : (legendreSym (p : ℕ) h : ℂ) ^ 2 = 1 := by
    have := legendreSym.sq_one (p : ℕ) (a := h) (by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])
    exact_mod_cast this
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have hcpow : ((p : ℕ) : ℂ) ^ (1 - 2 * z) = ((p : ℕ) : ℂ) * (((p : ℕ) : ℂ) ^ (-z)) ^ 2 := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hp0, Complex.cpow_one, ← Complex.cpow_nat_mul]
    congr 2
    push_cast
    ring
  have hA : (((p : ℕ) : ℤ) + 1 - (ellReductionCount (twistModel csq) p : ℤ)) =
      legendreSym p h * W.a p := by
    rw [hcount]
    ring
  rw [katoLSFactorOne, twPoly, ite_eq_left hgood, eval₂_quad, hA, hχ, hcpow]
  push_cast
  congr 1
  linear_combination ((((p : ℕ) : ℂ) ^ (-z)) ^ 2 * ((p : ℕ) : ℂ)) * hleg

end Outside

/-! ## 8. Analytic bookkeeping -/

section Analytic

/-- A complex number within distance `< 1` of `1` is nonzero. -/
theorem ne_zero_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < 1) : w ≠ 0 := by
  rintro rfl
  rw [zero_sub, norm_neg, norm_one] at hw
  exact lt_irrefl _ hw

/-- A quadratic `1 − aT + bT²` with `|a|, |b| ≤ q` does not vanish for `‖T‖ ≤ q⁻³`, `q ≥ 2`. -/
theorem quad_ne_zero {q : ℝ} (hq : 2 ≤ q) {a b : ℤ} (ha : |(a : ℝ)| ≤ q) (hb : |(b : ℝ)| ≤ q)
    {T : ℂ} (hT : ‖T‖ ≤ q⁻¹ ^ 3) : 1 - (a : ℂ) * T + (b : ℂ) * T ^ 2 ≠ 0 := by
  refine ne_zero_of_norm_sub_one_lt ?_
  have hq0 : 0 < q := by linarith
  have hT0 : 0 ≤ ‖T‖ := norm_nonneg _
  have hqi : q⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hq
  have hT1 : ‖T‖ ≤ 1 := hT.trans (by
    calc q⁻¹ ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (by positivity) hqi 3
      _ ≤ 1 := by norm_num)
  have h1 : q * ‖T‖ ≤ q⁻¹ ^ 2 := by
    calc q * ‖T‖ ≤ q * q⁻¹ ^ 3 := by gcongr
      _ = q⁻¹ ^ 2 := by field_simp
  have h2 : q⁻¹ ^ 2 ≤ 1 / 4 := by
    calc q⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hqi 2
      _ = 1 / 4 := by norm_num
  have h3 : ‖T‖ ^ 2 ≤ ‖T‖ := by nlinarith
  have e : (1 : ℂ) - (a : ℂ) * T + (b : ℂ) * T ^ 2 - 1 = -((a : ℂ) * T) + (b : ℂ) * T ^ 2 := by
    ring
  rw [e]
  calc ‖-((a : ℂ) * T) + (b : ℂ) * T ^ 2‖ ≤ ‖-((a : ℂ) * T)‖ + ‖(b : ℂ) * T ^ 2‖ :=
        norm_add_le _ _
    _ = |(a : ℝ)| * ‖T‖ + |(b : ℝ)| * ‖T‖ ^ 2 := by
        rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_intCast]
    _ ≤ q * ‖T‖ + q * ‖T‖ ^ 2 := by gcongr
    _ ≤ q * ‖T‖ + q * ‖T‖ := by gcongr
    _ < 1 := by linarith

/-- The local polynomial values do not vanish for `Re z > 3`. -/
theorem twPoly_eval_ne_zero (c : ℤ) (p : Nat.Primes) {z : ℂ} (hz : 3 < z.re) :
    (twPoly c p).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-z)) ≠ 0 := by
  have _inst : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  have hnT : ‖((p : ℕ) : ℂ) ^ (-z)‖ ≤ ((p : ℕ) : ℝ)⁻¹ ^ 3 := by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
    calc ((p : ℕ) : ℝ) ^ (-z.re) ≤ ((p : ℕ) : ℝ) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ = ((p : ℕ) : ℝ)⁻¹ ^ 3 := by
          rw [Real.rpow_neg (by positivity), inv_pow]
          norm_num
  have hT1 : ‖((p : ℕ) : ℂ) ^ (-z)‖ < 1 := by
    have hpinv : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hp2
    calc ‖((p : ℕ) : ℂ) ^ (-z)‖ ≤ ((p : ℕ) : ℝ)⁻¹ ^ 3 := hnT
      _ ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (by positivity) hpinv 3
      _ < 1 := by norm_num
  unfold twPoly
  by_cases h1 : ((p : ℕ) : ℤ) ∣ (twistModel c).Δ
  · rw [ite_eq_right (not_not.mpr h1)]
    by_cases h3 : ((p : ℕ) : ℤ) ∣ (twistModel c).c₄
    · rw [ite_eq_right (fun h => h.1 h3), ite_eq_right (not_not.mpr h3), eval₂_one]
      exact one_ne_zero
    · by_cases hsq : IsSquare (((-((twistModel c).c₄ * (twistModel c).c₆) : ℤ)) : ZMod (p : ℕ))
      · rw [ite_eq_left ⟨h3, hsq⟩, eval₂_one_sub_X]
        refine ne_zero_of_norm_sub_one_lt ?_
        rw [show (1 : ℂ) - ((p : ℕ) : ℂ) ^ (-z) - 1 = -(((p : ℕ) : ℂ) ^ (-z)) by ring, norm_neg]
        exact hT1
      · rw [ite_eq_right (fun h => hsq h.2), ite_eq_left h3, eval₂_one_add_X]
        refine ne_zero_of_norm_sub_one_lt ?_
        rw [show (1 : ℂ) + ((p : ℕ) : ℂ) ^ (-z) - 1 = ((p : ℕ) : ℂ) ^ (-z) by ring]
        exact hT1
  · rw [ite_eq_left h1, eval₂_quad]
    have hN1 : 1 ≤ ellReductionCount (twistModel c) p := natCard_point_pos (twistModel c)
    have hN2 : ellReductionCount (twistModel c) p ≤ 2 * (p : ℕ) + 1 := by
      have := natCard_point_le ((twistModel c).map (Int.castRingHom (ZMod (p : ℕ))))
      rwa [Nat.card_zmod] at this
    have hN1' : (1 : ℝ) ≤ (ellReductionCount (twistModel c) p : ℝ) := by exact_mod_cast hN1
    have hN2' : (ellReductionCount (twistModel c) p : ℝ) ≤ 2 * ((p : ℕ) : ℝ) + 1 := by
      exact_mod_cast hN2
    refine quad_ne_zero hp2 ?_ ?_ hnT
    · rw [abs_le]
      push_cast
      constructor <;> linarith
    · rw [abs_le]
      push_cast
      constructor <;> linarith

/-- Removing finitely many nonzero factors from a convergent product over the primes. -/
theorem hasProd_primes_compl {f : Nat.Primes → ℂ} {a : ℂ} (hf : HasProd f a) (T : Finset ℕ)
    (hT : ∀ p : Nat.Primes, (p : ℕ) ∈ T → f p ≠ 0) :
    HasProd (fun q : {p : Nat.Primes // (p : ℕ) ∉ T} => f q)
      (a * ∏ p ∈ T.preimage (fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective.injOn,
        (f p)⁻¹) := by
  classical
  set T' := T.preimage (fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective.injOn
  set g : Nat.Primes → ℂ := fun p => if (p : ℕ) ∈ T then (f p)⁻¹ else 1 with hg
  have hgprod : HasProd g (∏ p ∈ T', (f p)⁻¹) := by
    have h1 : HasProd g (∏ p ∈ T', g p) := hasProd_prod_of_ne_finset_one (fun p hp => by
      have : (p : ℕ) ∉ T := fun h => hp (Finset.mem_preimage.mpr h)
      simp [hg, this])
    have h2 : ∏ p ∈ T', g p = ∏ p ∈ T', (f p)⁻¹ :=
      Finset.prod_congr rfl (fun p hp => by simp [hg, Finset.mem_preimage.mp hp])
    rwa [h2] at h1
  have hfg := hf.mul hgprod
  have heq : (fun p => f p * g p) = Set.mulIndicator {p : Nat.Primes | (p : ℕ) ∉ T} f := by
    funext p
    by_cases hp : (p : ℕ) ∈ T
    · simp [hg, hp, mul_inv_cancel₀ (hT p hp)]
    · simp [hg, hp]
  rw [heq] at hfg
  exact (hasProd_subtype_iff_mulIndicator).mpr hfg

end Analytic
/-! ## 9. The `L`-function identity from the leaf -/

section Main

/-- **`KatoLFunIdentitySq` from Kato's definition of `L_S`** (PROVED from the leaf
`KatoLSReading`).

Inputs: the manuscript's domain `Adm ℓ`; the level support `KatoLevelBCDT W` (BCDT's level, prime
support); `h` odd and squarefree with `√h = s ∈ ℚ(ζ_D)`; an entire continuation `F` of
`L(E^h, s)` (`IsLContinuation`); `ℓh = c·m²` with `c` squarefree; Kato's `L_S` read at `S = prime(2DN)`
and `χ = χ_h`. Conclusion: `L_S(f, χ_h, 1) = F(1) · ∏_{p ∈ S} N_p(twistModel c)/p`. -/
theorem katoLFunIdentitySq_of_reading {ℓ : ℕ} (hAdm : Adm ℓ) [(Ecurve ℓ).IsElliptic]
    {W : KatoNewformRep (Ecurve ℓ)} (hLev : KatoLevelBCDT W) {M : ℕ} [NeZero M]
    (Z : KatoZetaData W M) {h : ℤ} (hhodd : Odd h) (hhsq : Squarefree h)
    {D : ℕ} [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) ((h : ℤ) : ℚ))
    {F : ℂ → ℂ} (hF : IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F)
    {csq m : ℤ} (hcsq : Squarefree csq) (hm : m ≠ 0) (hℓh : (ℓ : ℤ) * h = csq * m ^ 2)
    (hread : KatoLSReading Z (2 * D * W.N).primeFactors D
      (cycQuadDirichlet D s hs ((h : ℤ) : ℚ) hs2)) :
    ZD.KatoLFunIdentitySq Z (2 * D * W.N).primeFactors D
      (cycQuadDirichlet D s hs ((h : ℤ) : ℚ) hs2) (F 1) csq := by
  classical
  have hN0 : W.N ≠ 0 := level_ne_zero hAdm hLev
  rw [katoLSReading_iff_one hN0 (Nat.primeFactors_mono (Dvd.intro_left (2 * D) rfl)
    (mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne D)) hN0))] at hread
  set S : Finset ℕ := (2 * D * W.N).primeFactors with hSdef
  set χ := cycQuadDirichlet D s hs ((h : ℤ) : ℚ) hs2 with hχ
  set S' : Finset Nat.Primes := S.preimage (fun p : Nat.Primes => (p : ℕ))
    Subtype.val_injective.injOn with hS'
  -- `c` is odd
  have hcodd : Odd csq := by
    have hℓodd : Odd (ℓ : ℤ) := by exact_mod_cast odd_of_adm hAdm
    have hodd : Odd (csq * m ^ 2) := hℓh ▸ hℓodd.mul hhodd
    exact (Int.odd_mul.mp hodd).1
  -- the local evaluations
  let e : ℂ → Nat.Primes → ℂ := fun z p =>
    (twPoly csq p).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-z))
  let H : ℂ → ℂ := fun z => F z * ∏ p ∈ S', e z p
  obtain ⟨G, hGd, hGeq, hLS⟩ := hread
  -- step 1: on `Re z > 3`, `G z = H z`
  have hGH : ∀ z : ℂ, 3 < z.re → G z = H z := by
    intro z hz
    have hz' : 3 / 2 < z.re := by linarith
    have hprod0 := (LSeries_hasProd_localPoly (qtwist (Ecurve ℓ) (h : ℚ)) hz).2
    rw [← hF.2 z hz'] at hprod0
    have hprod : HasProd (fun p : Nat.Primes => (e z p)⁻¹) (F z) := by
      convert hprod0 using 2 with p
      rw [localPoly_qtwist_eq_twPoly hcsq hcodd hm hℓh p]
    have hne : ∀ p : Nat.Primes, (p : ℕ) ∈ S → (e z p)⁻¹ ≠ 0 :=
      fun p _ => inv_ne_zero (twPoly_eval_ne_zero csq p hz)
    have hcompl := hasProd_primes_compl hprod S hne
    simp only [inv_inv] at hcompl
    have hkato := (hGeq z hz').2
    have hfun : (fun q : {p : Nat.Primes // (p : ℕ) ∉ S} => katoLSFactorOne W χ z q) =
        (fun q : {p : Nat.Primes // (p : ℕ) ∉ S} => (e z q)⁻¹) := by
      funext q
      exact katoLSFactor_eq_twPoly hAdm hLev hhsq hs hs2 hℓh q q.2 z
    rw [hfun] at hkato
    exact hkato.unique hcompl
  -- step 2: the identity theorem
  have hHd : Differentiable ℂ H := by
    have hprodfun : (fun z => ∏ p ∈ S', e z p) = ∏ p ∈ S', (fun z => e z p) := by
      funext z
      rw [Finset.prod_apply]
    have hD : Differentiable ℂ (fun z => ∏ p ∈ S', e z p) := by
      rw [hprodfun]
      refine Differentiable.finsetProd fun p _ => ?_
      have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
      have hc : Differentiable ℂ (fun z : ℂ => ((p : ℕ) : ℂ) ^ (-z)) :=
        fun z => (differentiableAt_id.neg).const_cpow (Or.inl hp0)
      have he : (fun z => e z p) =
          (fun w => Polynomial.eval w ((twPoly csq p).map (Int.castRingHom ℂ))) ∘
            (fun z : ℂ => ((p : ℕ) : ℂ) ^ (-z)) := by
        funext z
        simp only [e, Function.comp_apply, Polynomial.eval₂_eq_eval_map]
      rw [he]
      exact (Polynomial.differentiable _).comp hc
    exact hF.1.mul hD
  have hev : G =ᶠ[nhds (4 : ℂ)] H := by
    have hopen : IsOpen {z : ℂ | 3 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h4 : (4 : ℂ) ∈ {z : ℂ | 3 < z.re} := by
      show (3 : ℝ) < (4 : ℂ).re
      norm_num
    filter_upwards [hopen.mem_nhds h4] with z hz
    exact hGH z hz
  have hGa : AnalyticOnNhd ℂ G Set.univ := fun z _ => hGd.analyticAt z
  have hHa : AnalyticOnNhd ℂ H Set.univ := fun z _ => hHd.analyticAt z
  have hG1 : G 1 = H 1 :=
    hGa.eqOn_of_preconnected_of_eventuallyEq hHa isPreconnected_univ (Set.mem_univ 4) hev
      (Set.mem_univ 1)
  -- step 3: the value at `1`
  have he1 : ∀ p : Nat.Primes, e 1 p = (ellReductionCount (twistModel csq) p : ℂ) / (p : ℕ) := by
    intro p
    simp only [e, Complex.cpow_neg_one]
    exact twPoly_eval_inv hcodd p.2
  have hprodS : ∏ p ∈ S', e 1 p = ((eulerAtS (twistModel csq) S : ℚ) : ℂ) := by
    rw [eulerAtS, Rat.cast_prod]
    simp only [he1, Rat.cast_div, Rat.cast_natCast]
    refine Finset.prod_preimage (fun p : Nat.Primes => (p : ℕ)) S
      Subtype.val_injective.injOn (fun n => (ellReductionCount (twistModel csq) n : ℂ) / n) ?_
    intro n hn hnr
    exact absurd ⟨⟨n, Nat.prime_of_mem_primeFactors hn⟩, rfl⟩ hnr
  show Z.LS S D χ = F 1 * ((eulerAtS (twistModel csq) S : ℚ) : ℂ)
  rw [hLS, hG1, ← hprodS]

end Main

end ZInQ.Manuscript.RC.Even.KatoLS
