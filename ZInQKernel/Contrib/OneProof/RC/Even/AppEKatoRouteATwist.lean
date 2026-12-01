import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteA
import ZInQKernel.Contrib.OneProof.EcurveMultThree

/-!
# App E: the period comparison by Route A (the auxiliary twist and the uniform factors)

This file supplies the auxiliary twist `h₀` of Route A (`AppEKatoRouteA`) from two newform leaves
read for curves, and packages the result at the level of the uniform datum `K`.

Leaves (read for curves through BCDT, with the continuation in the conclusion, as the constituents'
own `hF : IsLContinuation (qtwist E h) F` is posited):
* `EllFunctionalEquation ℓ W`: the functional equation of `L(E_ℓ, s)` at the newform level `W.N`
  with a sign `w = ±1` (Hecke, Math. Ann. 112 (1936), 114 (1937), for the newform `f_E` of BCDT,
  read through `L(E_ℓ, s) = L(f_E, s)`).
* `BFHTwistNonvanishing`: Bump–Friedberg–Hoffstein, Invent. Math. 102 (1990), Theorem (ii),
  pp. 543–544, proof §9, for `f = f_E` (BCDT), read for curves via `L(E^D, s) = L(f_E, χ_D, s)`. The
  identification of the local factors at `p ∈ S` (`E^D ≅ E` over `ℚ_p` when `D` is a `p`-adic square,
  `χ_D(p) = 1`) is part of that reading.
* `AtkinLiTwistSign`: the sign of a twist (Atkin–Li, Invent. Math. 48 (1978), p. 228, report-only; the
  proved pieces are Atkin–Li Prop. 3.1 p. 227 and Li, Math. Ann. 212 (1975), Thms. 3, 8, 9), read for
  curves via BCDT for `E` and `E^{D₀}`.

`IsLContinuation` pins `G`: an entire function agreeing with the `L`-series on `Re s > 3/2` is unique
(`IsLContinuation.unique`, identity theorem), so `G 1 ≠ 0` is a statement about `L(E^D, 1)`.

PROVED here:
* `routeA_qtwist_qtwist`, `routeA_qtwist_Δ`: `(E^{a})^{b} = E^{ab}` and `Δ(E^d) = d⁶ Δ(E)`.
* `routeA_exists_D₀`: a prime `D₀ > B`, `D₀ ≡ 1 mod 8`, with `(−N / D₀) = −1`, for `3 ∥ N`
  (Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_eq_mod`).
* `routeA_exists_twist`: an auxiliary twist `h₀` of either sign, odd, squarefree, prime to a given
  `A`, with an entire continuation of `L(E_ℓ^{h₀}, s)` nonzero at `1`.
* `routeA_period_node`: Route A at a node of `K`, at the sign of `h`.
* `EllKatoUniform.routeRat`, `EllKatoUniform.routeA_periodSign`: the rational factors as functions of
  `K.Pd` and `L` (uniform, fixed before `h`), and the period comparison at the sign of every
  constituent in the form `periodSign` gives.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  ZInQ.Contrib.CloudB3RC53

/-! ## Root numbers and the leaves -/

/-- **`E` has root number `w` at level `N`**: an entire continuation `F` of `L(E, s)` with
`Λ_N(2 − s) = w Λ_N(s)` on `0 < Re s < 2`, `Λ_N = completedL N F` (`RootNumber` of
`CloudB3RC53.Basic` with the level exposed). -/
def RootNumberAt (E : WeierstrassCurve ℚ) (N : ℕ) (w : ℤ) : Prop :=
  0 < N ∧ ∃ F : ℂ → ℂ, IsLContinuation E F ∧
    ∀ s : ℂ, 0 < s.re → s.re < 2 → completedL N F (2 - s) = (w : ℂ) * completedL N F s

/-- `RootNumberAt` refines `RootNumber` (PROVED). -/
theorem rootNumber_of_rootNumberAt {E : WeierstrassCurve ℚ} {N : ℕ} {w : ℤ}
    (h : RootNumberAt E N w) : RootNumber E w :=
  ⟨N, h.1, h.2⟩

/-- **The functional equation of `L(E_ℓ, s)` at the newform level** (LEAF: Hecke, Math. Ann. 112
(1936) and 114 (1937), for the newform `f_E` of `E_ℓ` given by BCDT, read for the curve through
`L(E_ℓ, s) = L(f_E, s)`; `W.N` is the level of the newform): the completed `L`-function of `E_ℓ` at
level `W.N` satisfies `Λ(2 − s) = w Λ(s)` for a sign `w = ±1`. -/
def EllFunctionalEquation (ℓ : ℕ) (W : KatoNewformRep (Ecurve ℓ)) : Prop :=
  ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) W.N w

/-- **Bump–Friedberg–Hoffstein (ii) for curves** (LEAF: BFH, Invent. Math. 102 (1990), Theorem (ii),
pp. 543–544, proof §9, for `f = f_E` (BCDT), read for curves via `L(E^D, s) = L(f_E, χ_D, s)`; the
local identification `E^D ≅ E` over `ℚ_p` for `p ∈ S`, where `D` is a `p`-adic square, is part of the
reading). For `E` elliptic with root number `w` at level `N` and a finite set `S` of primes containing
`2` and the primes of `N`: there is a fundamental discriminant `D` with `χ_D(p) = 1` for all `p ∈ S`
(as `2 ∈ S`: `D` squarefree, `D ≡ 1 mod 8`, and `(D/p) = 1` for odd `p ∈ S`) and `w D > 0`, and an
entire continuation `G` of `L(E^D, s)` with `G(1) ≠ 0`. -/
def BFHTwistNonvanishing : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (w : ℤ), RootNumberAt E N w →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ∈ S → N.primeFactors ⊆ S →
      ∃ D : ℤ, Squarefree D ∧ D ≡ 1 [ZMOD 8] ∧ 0 < w * D ∧
        (∀ p ∈ S, p ≠ 2 → jacobiSym D p = 1) ∧
        ∃ G : ℂ → ℂ, IsLContinuation (qtwist E (D : ℚ)) G ∧ G 1 ≠ 0

/-- **The sign of a quadratic twist** (LEAF, report-only: Atkin–Li, Invent. Math. 48 (1978), p. 228;
proved pieces: Atkin–Li Prop. 3.1, p. 227; Li, Math. Ann. 212 (1975), Thms. 3, 8, 9; read for curves via
BCDT for `E` and `E^{D₀}`): for `E` with root number `w` at level `N` and a prime `D₀ ≡ 1 mod 4` not
dividing `N`, `E^{D₀}` has root number `w · χ_{D₀}(−N)` at level `N D₀²`, where
`χ_{D₀}(−N) = (−N / D₀)`. -/
def AtkinLiTwistSign : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (w : ℤ), RootNumberAt E N w →
    ∀ D₀ : ℕ, D₀.Prime → D₀ % 4 = 1 → ¬ D₀ ∣ N →
      RootNumberAt (qtwist E ((D₀ : ℤ) : ℚ)) (N * D₀ ^ 2) (w * jacobiSym (-(N : ℤ)) D₀)

/-! ## Twists -/

/-- `(E^{a})^{b} = E^{ab}` (PROVED). -/
theorem routeA_qtwist_qtwist (E : WeierstrassCurve ℚ) (a b : ℚ) :
    qtwist (qtwist E a) b = qtwist E (a * b) := by
  simp only [qtwist, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.mk.injEq]
  refine ⟨trivial, ?_, trivial, ?_, ?_⟩ <;> ring

/-- `Δ(E^d) = d⁶ Δ(E)` (PROVED). -/
theorem routeA_qtwist_Δ (E : WeierstrassCurve ℚ) (d : ℚ) : (qtwist E d).Δ = d ^ 6 * E.Δ := by
  simp only [qtwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- A twist of an elliptic curve by `d ≠ 0` is elliptic (PROVED). -/
theorem routeA_qtwist_isElliptic (E : WeierstrassCurve ℚ) [E.IsElliptic] {d : ℚ} (hd : d ≠ 0) :
    (qtwist E d).IsElliptic := by
  refine ⟨?_⟩
  rw [routeA_qtwist_Δ]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 hd)).mul (WeierstrassCurve.isUnit_Δ E)

/-! ## The auxiliary prime `D₀` -/

/-- **A prime `D₀ > B`, `D₀ ≡ 1 mod 8`, with `(−N / D₀) = −1`** for `3 ∥ N` (PROVED: Dirichlet's
theorem in the class of `1 + 64R²` modulo `24R`, `R` the part of `N` prime to `6`). -/
theorem routeA_exists_D₀ {N : ℕ} (hN0 : N ≠ 0) (h3 : 3 ∣ N ∧ ¬ 9 ∣ N) (B : ℕ) :
    ∃ D₀ : ℕ, D₀.Prime ∧ B < D₀ ∧ D₀ % 8 = 1 ∧ jacobiSym (-(N : ℤ)) D₀ = -1 := by
  obtain ⟨k, m, hm, hNm⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  have h3m : 3 ∣ m := by
    have h3' : Nat.Coprime 3 (2 ^ k) := Nat.Coprime.pow_right k (by norm_num)
    exact h3'.dvd_of_dvd_mul_left (hNm ▸ h3.1)
  obtain ⟨R, rfl⟩ := h3m
  have hR3 : ¬ 3 ∣ R := by
    rintro ⟨R', rfl⟩
    apply h3.2
    exact ⟨2 ^ k * R', by rw [hNm]; ring⟩
  have hRodd : Odd R := (Nat.odd_mul.mp hm).2
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp at hm
  have hq0 : 24 * R ≠ 0 := by positivity
  have : NeZero (24 * R) := ⟨hq0⟩
  have hR2 : R ^ 2 % 3 = 1 := by
    have : R % 3 = 1 ∨ R % 3 = 2 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have hcop : Nat.Coprime (1 + 64 * R ^ 2) (24 * R) := by
    have hc8 : Nat.Coprime (1 + 64 * R ^ 2) 8 := by
      have hodd : Odd (1 + 64 * R ^ 2) := ⟨32 * R ^ 2, by ring⟩
      have h2 : Nat.Coprime (1 + 64 * R ^ 2) 2 := Nat.coprime_two_right.mpr hodd
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this]
      exact Nat.Coprime.pow_right 3 h2
    have hc3 : Nat.Coprime (1 + 64 * R ^ 2) 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    have hcR : Nat.Coprime (1 + 64 * R ^ 2) R := by
      have : 1 + 64 * R ^ 2 = 1 + (64 * R) * R := by ring
      rw [this, Nat.Coprime, Nat.gcd_add_mul_right_left]
      exact Nat.gcd_one_left R
    have : 24 * R = 8 * 3 * R := by ring
    rw [this]
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hc8 hc3) hcR
  have hunit : IsUnit (((1 + 64 * R ^ 2 : ℕ)) : ZMod (24 * R)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  obtain ⟨p, hpB, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit B
  have hpmod : p % (24 * R) = (1 + 64 * R ^ 2) % (24 * R) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hpa
  have hp8 : p % 8 = 1 := by
    have h1 := Nat.mod_mod_of_dvd p (show 8 ∣ 24 * R from ⟨3 * R, by ring⟩)
    have h2 := Nat.mod_mod_of_dvd (1 + 64 * R ^ 2) (show 8 ∣ 24 * R from ⟨3 * R, by ring⟩)
    rw [← h1, hpmod, h2]
    omega
  have hp3 : p % 3 = 2 := by
    have h1 := Nat.mod_mod_of_dvd p (show 3 ∣ 24 * R from ⟨8 * R, by ring⟩)
    have h2 := Nat.mod_mod_of_dvd (1 + 64 * R ^ 2) (show 3 ∣ 24 * R from ⟨8 * R, by ring⟩)
    rw [← h1, hpmod, h2]
    omega
  have hpR : p % R = 1 % R := by
    have h1 := Nat.mod_mod_of_dvd p (show R ∣ 24 * R from ⟨24, by ring⟩)
    have h2 := Nat.mod_mod_of_dvd (1 + 64 * R ^ 2) (show R ∣ 24 * R from ⟨24, by ring⟩)
    rw [← h1, hpmod, h2]
    have : 1 + 64 * R ^ 2 = 1 + R * (64 * R) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  refine ⟨p, hp, hpB, hp8, ?_⟩
  have hp4 : p % 4 = 1 := by omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hN : (-(N : ℤ)) = (-1) * ((2 : ℤ) ^ k * ((3 : ℤ) * (R : ℤ))) := by
    rw [hNm]
    push_cast
    ring
  rw [hN, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.mul_left]
  have e1 : jacobiSym (-1) p = 1 := by
    rw [jacobiSym.at_neg_one hpodd]
    exact ZMod.χ₄_nat_one_mod_four hp4
  have e2 : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two hpodd, ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega),
      ite_eq_left (Or.inl hp8)]
  have e3 : jacobiSym 3 p = -1 := by
    have hrec := jacobiSym.quadratic_reciprocity_one_mod_four hp4 (by decide : Odd 3)
    simp only [Nat.cast_ofNat] at hrec
    rw [← hrec, jacobiSym.mod_left' (a₂ := 2) (by omega), jacobiSym.at_two (by decide),
      ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  have e4 : jacobiSym (R : ℤ) p = 1 := by
    have hrec := jacobiSym.quadratic_reciprocity_one_mod_four hp4 hRodd
    have hmod : (p : ℤ) % (R : ℤ) = (1 : ℤ) % (R : ℤ) := by
      have h' : ((p % R : ℕ) : ℤ) = ((1 % R : ℕ) : ℤ) := by rw [hpR]
      push_cast at h'
      exact h'
    rw [← hrec, jacobiSym.mod_left' hmod, jacobiSym.one_left]
  rw [e1, e2, e3, e4]
  norm_num

/-! ## The auxiliary twist -/

/-- `(D/p) = 1` for a prime `p` excludes `p ∣ D` (PROVED). -/
theorem routeA_not_dvd_of_jacobiSym {D : ℤ} {p : ℕ} (hp : p.Prime) (h : jacobiSym D p = 1) :
    ¬ p ∣ D.natAbs := by
  intro hpD
  have : NeZero p := ⟨hp.ne_zero⟩
  have h0 : jacobiSym D p = 0 := by
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro hg
    have hdvd : p ∣ Int.gcd D p := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact Nat.dvd_gcd hpD dvd_rfl
    rw [hg] at hdvd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
  rw [h0] at h
  exact absurd h (by norm_num)

/-- A BFH discriminant is odd and prime to every number whose primes lie in `S` (PROVED). -/
theorem routeA_coprime_of_bfh {S : Finset ℕ} {D : ℤ} (hD8 : D ≡ 1 [ZMOD 8])
    (hDS : ∀ p ∈ S, p ≠ 2 → jacobiSym D p = 1) {A : ℕ} (hA : A ≠ 0)
    (hAS : A.primeFactors ⊆ S) : Odd D ∧ Nat.Coprime A D.natAbs := by
  have hDodd : Odd D := by
    have h := hD8
    unfold Int.ModEq at h
    exact Int.odd_iff.mpr (by omega)
  refine ⟨hDodd, ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpA hpD
  have hpS : p ∈ S := hAS (Nat.mem_primeFactors.mpr ⟨hp, hpA, hA⟩)
  by_cases hp2 : p = 2
  · subst hp2
    have hev : Even D := Int.natAbs_even.mp (even_iff_two_dvd.mpr hpD)
    exact (Int.not_even_iff_odd.mpr hDodd) hev
  · exact routeA_not_dvd_of_jacobiSym hp (hDS p hpS hp2) hpD

/-- **The auxiliary twist** (PROVED from the leaves): for `3 ∥ N`, `E_ℓ` with root number `w` at level
`N`, `A ≠ 0` and `h ≠ 0`, there is an odd squarefree `h₀` of the sign of `h`, prime to `A`, and an
entire continuation `F` of `L(E_ℓ^{h₀}, s)` with `F(1) ≠ 0`. For `w h > 0` it is BFH's `D`; for `w h < 0`
it is `D₀ D`, BFH applied to `E_ℓ^{D₀}` (root number `−w` by Atkin–Li and `(−N/D₀) = −1`). -/
theorem routeA_exists_twist {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {N : ℕ}
    (h3 : 3 ∣ N ∧ ¬ 9 ∣ N) {w : ℤ} (hw : w = 1 ∨ w = -1)
    (hFE : RootNumberAt (Ecurve ℓ) N w) (hBFH : BFHTwistNonvanishing) (hAL : AtkinLiTwistSign)
    {A : ℕ} (hA : A ≠ 0) {h : ℤ} (hh : h ≠ 0) :
    ∃ h₀ : ℤ, (0 < h₀ ↔ 0 < h) ∧ Odd h₀ ∧ Squarefree h₀ ∧ Nat.Coprime A h₀.natAbs ∧
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h₀ : ℚ)) F ∧ F 1 ≠ 0 := by
  have hN0 : N ≠ 0 := hFE.1.ne'
  by_cases hsg : 0 < w * h
  · have hS0 : 2 * A * N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hA) hN0
    have hS2 : 2 ∈ (2 * A * N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨A * N, by ring⟩, hS0⟩
    have hSN : N.primeFactors ⊆ (2 * A * N).primeFactors :=
      Nat.primeFactors_mono ⟨2 * A, by ring⟩ hS0
    have hSA : A.primeFactors ⊆ (2 * A * N).primeFactors :=
      Nat.primeFactors_mono ⟨2 * N, by ring⟩ hS0
    obtain ⟨D, hDsq, hD8, hwD, hDS, G, hG, hG1⟩ := hBFH (Ecurve ℓ) N w hFE (2 * A * N).primeFactors
      (fun _ hp => Nat.prime_of_mem_primeFactors hp) hS2 hSN
    obtain ⟨hDodd, hDA⟩ := routeA_coprime_of_bfh hD8 hDS hA hSA
    refine ⟨D, ?_, hDodd, hDsq, hDA, G, hG, hG1⟩
    rcases hw with rfl | rfl
    · constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
  · obtain ⟨D₀, hD₀p, hD₀B, hD₀8, hχ⟩ := routeA_exists_D₀ hN0 h3 (2 * A * N)
    have hD₀4 : D₀ % 4 = 1 := by omega
    have hAN : 0 < A * N := Nat.pos_of_ne_zero (mul_ne_zero hA hN0)
    have hNle : N ≤ 2 * A * N := Nat.le_mul_of_pos_left N (by positivity)
    have hAle : A ≤ 2 * A * N := by
      have h1 : A ≤ A * (2 * N) := Nat.le_mul_of_pos_right A (by positivity)
      have h2 : A * (2 * N) = 2 * A * N := by ring
      omega
    have hD₀N : ¬ D₀ ∣ N := by
      intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd
      omega
    have hD₀A : ¬ D₀ ∣ A := by
      intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hd
      omega
    have hAL' := hAL (Ecurve ℓ) N w hFE D₀ hD₀p hD₀4 hD₀N
    rw [hχ] at hAL'
    have hD₀q : ((D₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD₀p.ne_zero
    have : (qtwist (Ecurve ℓ) ((D₀ : ℤ) : ℚ)).IsElliptic := routeA_qtwist_isElliptic _ hD₀q
    have hS0 : 2 * A * N * D₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hN0) hD₀p.ne_zero
    have hS2 : 2 ∈ (2 * A * N * D₀).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨A * N * D₀, by ring⟩, hS0⟩
    have hSN : (N * D₀ ^ 2).primeFactors ⊆ (2 * A * N * D₀).primeFactors := by
      intro p hp
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
      refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, hS0⟩
      rcases (Nat.Prime.dvd_mul hpp).mp hpd with h1 | h1
      · exact h1.trans ⟨2 * A * D₀, by ring⟩
      · exact (hpp.dvd_of_dvd_pow h1).trans ⟨2 * A * N, by ring⟩
    have hSA : A.primeFactors ⊆ (2 * A * N * D₀).primeFactors :=
      Nat.primeFactors_mono ⟨2 * N * D₀, by ring⟩ hS0
    have hSD₀ : D₀ ∈ (2 * A * N * D₀).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hD₀p, ⟨2 * A * N, by ring⟩, hS0⟩
    obtain ⟨D, hDsq, hD8, hwD, hDS, G, hG, hG1⟩ :=
      hBFH (qtwist (Ecurve ℓ) ((D₀ : ℤ) : ℚ)) (N * D₀ ^ 2) (w * -1) hAL'
        (2 * A * N * D₀).primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) hS2 hSN
    obtain ⟨hDodd, hDA⟩ := routeA_coprime_of_bfh hD8 hDS hA hSA
    have hD₀2 : D₀ ≠ 2 := by
      rintro rfl
      norm_num at hD₀8
    have hD₀D : ¬ D₀ ∣ D.natAbs := routeA_not_dvd_of_jacobiSym hD₀p (hDS D₀ hSD₀ hD₀2)
    have hcopD₀D : Nat.Coprime D₀ D.natAbs := (Nat.Prime.coprime_iff_not_dvd hD₀p).mpr hD₀D
    have hnat : ((D₀ : ℤ) * D).natAbs = D₀ * D.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine ⟨(D₀ : ℤ) * D, ?_, ?_, ?_, ?_, G, ?_, hG1⟩
    · have hD₀pos : (0 : ℤ) < D₀ := by exact_mod_cast hD₀p.pos
      have hh' : h < 0 ∨ 0 < h := lt_or_gt_of_ne hh
      rcases hw with rfl | rfl
      · have hD : D < 0 := by linarith
        have hh2 : h < 0 := by
          rcases hh' with h1 | h1
          · exact h1
          · exact absurd (by linarith) hsg
        constructor
        · intro h1
          nlinarith
        · intro h1
          linarith
      · have hD : 0 < D := by linarith
        have hh2 : 0 < h := by
          rcases hh' with h1 | h1
          · exact absurd (by linarith) hsg
          · exact h1
        constructor
        · intro _
          exact hh2
        · intro _
          exact mul_pos hD₀pos hD
    · have hD₀odd : Odd (D₀ : ℤ) := by
        have : Odd D₀ := Nat.odd_iff.mpr (by omega)
        exact_mod_cast this
      exact hD₀odd.mul hDodd
    · rw [← Int.squarefree_natAbs, hnat]
      exact (Nat.squarefree_mul hcopD₀D).mpr
        ⟨hD₀p.squarefree, Int.squarefree_natAbs.mpr hDsq⟩
    · rw [hnat]
      have hAD₀ : Nat.Coprime A D₀ :=
        Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hD₀p).mpr hD₀A)
      exact Nat.Coprime.mul_right hAD₀ hDA
    · have hcast : ((((D₀ : ℤ) * D : ℤ)) : ℚ) = ((D₀ : ℤ) : ℚ) * (D : ℚ) := by push_cast; ring
      rw [hcast, ← routeA_qtwist_qtwist]
      exact hG

/-! ## Route A at the nodes of `K` -/

section Uniform

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **Route A at a node of `K`** (PROVED from the leaves `EllFunctionalEquation`,
`BFHTwistNonvanishing`, `AtkinLiTwistSign`, lane (a)'s `KatoLevelMult` (through `3 ∥ N`), the
universal reading `K.KatoLSReadingAll` and the node's own data at the sign of `h`):
`Ω_per(sign h) = r · Ω^{sign h} · (1 or i)` for the uniform period datum, `r ∈ ℚ^×`. -/
theorem EllKatoUniform.routeA_period_node (K : EllKatoUniform ℓ N hℓ hNp L cE)
    (hFE : EllFunctionalEquation ℓ K.W) (hBFH : BFHTwistNonvanishing) (hAL : AtkinLiTwistSign)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hread : K.KatoLSReadingAll)
    {M : ℕ} [NeZero M] (Zl : KatoZetaDataLoc K.W M K.Pd) (zl : Zl.ZlocCoord)
    (hDR2 : ZD.KatoDeRhamFacts2 (Zl.toZetaDataWith zl))
    (h66 : ZD.KatoThm6_6 (Zl.toZetaDataWith zl))
    (hcd6 : Int.gcd (((Zl.toZetaDataWith zl).c : ℤ) * ((Zl.toZetaDataWith zl).ds : ℤ)) 6 = 1)
    (hdN : Int.gcd ((Zl.toZetaDataWith zl).ds : ℤ) K.W.N = 1)
    (hcN : ((Zl.toZetaDataWith zl).c : ℤ) ≡ 1 [ZMOD K.W.N])
    (hdN' : ((Zl.toZetaDataWith zl).ds : ℤ) ≡ 1 [ZMOD K.W.N])
    (hc2 : ((Zl.toZetaDataWith zl).c : ℤ) ^ 2 ≠ 1)
    (hd2 : ((Zl.toZetaDataWith zl).ds : ℤ) ^ 2 ≠ 1)
    (h : ℤ) (hh : h ≠ 0)
    (hper : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((Zl.toZetaDataWith zl).perf (Zl.toZetaDataWith zl).f₀) =
        (Zl.toZetaDataWith zl).Ωper (decide (0 < h)) •
          ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))))
    (hδ : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (Zl.toZetaDataWith zl)) =
        (K.bε (decide (0 < h)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))))
    (heB : (Zl.toZetaDataWith zl).eB (decide (0 < h)) ≠ 0) :
    ∃ r : ℚ, r ≠ 0 ∧ K.Pd.Ωper (decide (0 < h)) =
      (r : ℂ) * (((if 0 < h then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if 0 < h then 1 else Complex.I) := by
  obtain ⟨w, hw, hFEw⟩ := hFE
  have h3 := (ZInQ.Contrib.EcurveMultThree.three_exact_katoLevel_and_mult K.hAdm K.W hMult).1
  have hc0 : (Zl.toZetaDataWith zl).c ≠ 0 := by
    intro h0
    rw [h0] at hcd6
    norm_num at hcd6
  have hd0 : (Zl.toZetaDataWith zl).ds ≠ 0 := by
    intro h0
    rw [h0] at hcd6
    norm_num at hcd6
  have hA : (Zl.toZetaDataWith zl).c * (Zl.toZetaDataWith zl).ds * ℓ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc0 hd0) hℓ
  obtain ⟨h₀, hsgn, hodd, hsq, hcop, F, hF, hF1⟩ :=
    routeA_exists_twist h3 hw hFEw hBFH hAL hA hh
  exact ZD.routeA_period_of_twist K.hAdm K.hLev (Zl.toZetaDataWith zl) hDR2 h66
    (fun D _ χ => K.katoLSReading_of_all hread Zl zl D χ) L _ _ hcd6 hdN hcN hdN' hc2 hd2 h
    (K.bε (decide (0 < h))) (ne_zero_of_pmPart_deltaXi Zl zl K.hxi h _ hδ) hper hδ heB
    h₀ hsgn hodd hsq
    (Nat.Coprime.coprime_mul_right hcop) (Nat.Coprime.coprime_mul_left hcop) F hF hF1

open Classical in
/-- **The uniform rational factors** (a definition from `K.Pd` and `L` only, so fixed before `h`):
`r_σ` with `Ω_per(σ) = r_σ · Ω^σ · (1 or i)` when such an `r_σ ∈ ℚ^×` exists, `1` otherwise. -/
def EllKatoUniform.routeRat (K : EllKatoUniform ℓ N hℓ hNp L cE) (σ : Bool) : ℚ :=
  if hσ : ∃ r : ℚ, r ≠ 0 ∧ K.Pd.Ωper σ =
      (r : ℂ) * (((if σ then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if σ then 1 else Complex.I) then
    Classical.choose hσ
  else 1

/-- `routeRat` is a witness whenever one exists (PROVED). -/
theorem EllKatoUniform.routeRat_spec (K : EllKatoUniform ℓ N hℓ hNp L cE) (σ : Bool)
    (hσ : ∃ r : ℚ, r ≠ 0 ∧ K.Pd.Ωper σ =
      (r : ℂ) * (((if σ then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if σ then 1 else Complex.I)) :
    K.routeRat σ ≠ 0 ∧ K.Pd.Ωper σ =
      (K.routeRat σ : ℂ) * (((if σ then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if σ then 1 else Complex.I) := by
  classical
  unfold EllKatoUniform.routeRat
  rw [dite_eq_left hσ]
  exact Classical.choose_spec hσ

/-- **The period comparison at one sign** (the matching-sign form of `KatoPeriodCompatWith`, which is
what `periodSign` extracts from it). -/
def KatoPeriodCompatAt {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ}
    [NeZero M] (Z : KatoZetaData W M) (Ωp Ωm : ℝ) (rp rm : ℚ) (h : ℤ) : Prop :=
  (if 0 < h then rp else rm) ≠ 0 ∧ Z.Ωper (decide (0 < h)) =
    (((if 0 < h then rp else rm : ℚ)) : ℂ) * (((if 0 < h then Ωp else Ωm : ℝ)) : ℂ) *
      (if 0 < h then 1 else Complex.I)

/-- `KatoPeriodCompatWith` gives the comparison at every sign (PROVED). -/
theorem katoPeriodCompatAt_of_with {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M) {Ωp Ωm : ℝ} {rp rm : ℚ}
    (hc : ZD.KatoPeriodCompatWith Z Ωp Ωm rp rm) (h : ℤ) : KatoPeriodCompatAt Z Ωp Ωm rp rm h := by
  refine ⟨?_, ZD.periodSign Z hc h⟩
  split_ifs
  · exact hc.1
  · exact hc.2.1

/-- **Route A gives the comparison at the sign of every node, with the uniform factors**
(PROVED): `KatoPeriodCompatAt` for `rp = K.routeRat true`, `rm = K.routeRat false`. -/
theorem EllKatoUniform.routeA_compatAt (K : EllKatoUniform ℓ N hℓ hNp L cE)
    (hFE : EllFunctionalEquation ℓ K.W) (hBFH : BFHTwistNonvanishing) (hAL : AtkinLiTwistSign)
    (hMult : ZInQ.Contrib.EcurveMultThree.KatoLevelMult K.W) (hread : K.KatoLSReadingAll)
    {M : ℕ} [NeZero M] (Zl : KatoZetaDataLoc K.W M K.Pd) (zl : Zl.ZlocCoord)
    (hDR2 : ZD.KatoDeRhamFacts2 (Zl.toZetaDataWith zl))
    (h66 : ZD.KatoThm6_6 (Zl.toZetaDataWith zl))
    (hcd6 : Int.gcd (((Zl.toZetaDataWith zl).c : ℤ) * ((Zl.toZetaDataWith zl).ds : ℤ)) 6 = 1)
    (hdN : Int.gcd ((Zl.toZetaDataWith zl).ds : ℤ) K.W.N = 1)
    (hcN : ((Zl.toZetaDataWith zl).c : ℤ) ≡ 1 [ZMOD K.W.N])
    (hdN' : ((Zl.toZetaDataWith zl).ds : ℤ) ≡ 1 [ZMOD K.W.N])
    (hc2 : ((Zl.toZetaDataWith zl).c : ℤ) ^ 2 ≠ 1)
    (hd2 : ((Zl.toZetaDataWith zl).ds : ℤ) ^ 2 ≠ 1)
    (h : ℤ) (hh : h ≠ 0)
    (hper : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((Zl.toZetaDataWith zl).perf (Zl.toZetaDataWith zl).f₀) =
        (Zl.toZetaDataWith zl).Ωper (decide (0 < h)) •
          ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))))
    (hδ : ZD.pmPart (Zl.toZetaDataWith zl) (if 0 < h then 1 else -1)
      ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD (Zl.toZetaDataWith zl)) =
        (K.bε (decide (0 < h)) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] (Zl.toZetaDataWith zl).eB (decide (0 < h))))
    (heB : (Zl.toZetaDataWith zl).eB (decide (0 < h)) ≠ 0) :
    KatoPeriodCompatAt (Zl.toZetaDataWith zl) L.Ωp L.Ωm (K.routeRat true) (K.routeRat false) h := by
  have hex := K.routeA_period_node hFE hBFH hAL hMult hread Zl zl hDR2 h66 hcd6 hdN hcN hdN' hc2
    hd2 h hh hper hδ heB
  by_cases hpos : 0 < h
  · have hσ : decide (0 < h) = true := decide_eq_true hpos
    rw [hσ] at hex
    simp only [ite_eq_left hpos] at hex
    have hs := K.routeRat_spec true (by simpa using hex)
    simp only [ite_true] at hs
    refine ⟨?_, ?_⟩
    · rw [ite_eq_left hpos]
      exact hs.1
    · rw [hσ, ite_eq_left hpos, ite_eq_left hpos, ite_eq_left hpos]
      exact hs.2
  · have hσ : decide (0 < h) = false := decide_eq_false hpos
    rw [hσ] at hex
    simp only [ite_eq_right hpos] at hex
    have hs := K.routeRat_spec false (by simpa using hex)
    simp only [Bool.false_eq_true, ite_false] at hs
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right hpos]
      exact hs.1
    · rw [hσ, ite_eq_right hpos, ite_eq_right hpos, ite_eq_right hpos]
      exact hs.2

end Uniform

/-! ## The (K3) value identity at one sign -/

/-- **The (K3) value identity with the period comparison at the sign of `h` only** (PROVED: the proof of
`ZD.k3Value_eq_of_kato_final` uses `hcompat` only through `periodSign` and the nonvanishing of the factor
of sign `h`). -/
theorem k3Value_eq_of_kato_final_at {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
    (Z : KatoZetaData W M) (hDR2 : ZD.KatoDeRhamFacts2 Z)
    (h66 : ZD.KatoThm6_6 Z)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm) (rp rm : ℚ)
    (D : ℕ) [NeZero D] (c d : ℤ) (S : Finset ℕ)
    (zl₀ : Z.H1loc D) (h97₀ : Z.expStarF D zl₀ = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z D c d S)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χK : (ZMod D)ˣ →* ℚˣ)
    (hχ : ∀ b : (ZMod D)ˣ, χ b = (((χK b : ℚˣ) : ℚ) : ℂ))
    (h : ℤ) (hh : h ≠ 0) (hcompat : KatoPeriodCompatAt Z Ωp Ωm rp rm h)
    (hsign : ZD.KatoSignLink χ h)
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (s : CyclotomicField D ℚ) (hs : s ≠ 0) (hs2 : s ^ 2 = (h : CyclotomicField D ℚ))
    (bε : ℚ)
    (hper : ZD.pmPart Z (if 0 < h then 1 else -1) (Z.perf Z.f₀) =
      Z.Ωper (decide (0 < h)) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (hδ : ZD.pmPart Z (if 0 < h then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (heB : Z.eB (decide (0 < h)) ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst : ℚ) (F1 : ℂ)
    (hanchor : ((Lst : ℚ) : ℂ) =
      (Real.sqrt |(h : ℝ)| : ℂ) * F1 / (((if 0 < h then Ωp else Ωm : ℝ)) : ℂ))
    (csq : ℤ) (hLfun : ZD.KatoLFunIdentitySq Z S D χ F1 csq)
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (Nq : ℕ → ℕ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf Z D zl₀ (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((Nq q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    0 < eulerAtS (twistModel csq) S ∧ ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      x = k3Value cE FE0 unused Nq sF bε
        (eulerAtS (twistModel csq) S / ((if 0 < h then rp else rm) * ε)) Lst h := by
  have hDR := ZD.katoDeRhamFacts_of_printed Z hDR2
  have hperL := hcompat.2
  have hr : (if 0 < h then rp else rm) ≠ 0 := hcompat.1
  have hΩL : (if 0 < h then Ωp else Ωm : ℝ) ≠ 0 := by
    split_ifs
    · exact hΩp.ne'
    · exact hΩm.ne'
  have hΩ : Z.Ωper (decide (0 < h)) ≠ 0 := by
    rw [hperL]
    refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hr) (by exact_mod_cast hΩL)) ?_
    split_ifs
    · exact one_ne_zero
    · exact Complex.I_ne_zero
  have hper' : ZD.pmPart Z (χ (-1)) (Z.perf Z.f₀) =
      Z.Ωper (decide (0 < h)) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))) := by
    rw [ZD.pmPart_of_signLink Z χ h hsign]
    exact hper
  have hδ' : ZD.pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))) := by
    rw [ZD.pmPart_of_signLink Z χ h hsign]
    exact hδ
  exact ZD.k3Value_eq_of_kato_xi_lfun Z hDR h66 D c d S zl₀ h97₀ hS h2S hcdS hcd6 hdN hcN hdN' χ χK
    hχ ι hι h hh s hs hs2 (decide (0 < h)) bε hper' hδ' heB hΩ sF hsF Lst F1 _ hΩL
    (twistModel csq) _ hr hanchor hLfun hperL x cE FE0 unused Nq κ hT hE1

end ZInQ.Manuscript.RC.Even.ExpStar
