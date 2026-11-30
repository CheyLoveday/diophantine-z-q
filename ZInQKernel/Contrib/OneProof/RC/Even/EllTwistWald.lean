import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNFBase
import ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge

/-!
# Waldspurger and Li at the newform of `E_ℓ`, and route A's auxiliary twist

The two rows, in the conditional-instance form at the newform `g` of `E_ℓ` (`ℓ` admissible, all
coefficients those of `E_ℓ`), with an auxiliary quadratic character `ψ`, trivial or Li's character
`liChi q` (the Legendre symbol `(·/q)`, the primitive quadratic character of conductor `q`) for an
odd prime `q ∤ M`:
- `WaldspurgerTwistNonvanishingNF` (Waldspurger, Compositio Math. 54 (1985), Theorem 5, p. 236) at
  the cuspidal representation `π_g ⊗ ψ` (trivial central character): if the root number of
  `Σ a_n(g) ψ(n) n^{-s}` at level `M q²` is `1`, then for a finite set `S` of primes containing `2`
  and the primes of `M q` there is a squarefree `D > 0`, `D ≡ 1 mod 8`, with `(D/p) = 1` at the odd
  `p ∈ S`, and an entire continuation `G` of `Σ a_n(g) ψ(n) (D/n) n^{-s}` with `G(1) ≠ 0`;
- `LiQuadTwistRootNumberNF` (Li, Math. Ann. 212 (1975), Theorem 8, p. 306): the twist by `liChi q`,
  `q` an odd prime not dividing `M`, has root number `w · (g(χ)/g(χ̄)) · χ(−M)` at level `M q²`.

Derived here (PROVED from the rows of `strongNewform_of_rows_odd`, `NewformFE2`, the Hasse bound and
the two rows above):
- `liChi_isPrimitive`: `liChi q` is primitive of conductor `q` (`q` an odd prime);
- `liChi_mul_eq_jacobiSym_neg`: on the coefficients of `E_ℓ`, `(n/q) = (−q/n)` for `q ≡ 3 mod 4`;
- `routeA_exists_q`: a prime `q ≡ 3 mod 4` with `(−N/q) = w`;
- `routeA_exists_twist_wald`: route A's auxiliary twist. For `h > 0` and `w = 1`, `ψ = 1`; for
  `h > 0` and `w = −1`, `ψ = liChi D₀` with `D₀ ≡ 1 mod 8`, `(−N/D₀) = −1`; for `h < 0`,
  `ψ = liChi q` with `q ≡ 3 mod 4`, `(−N/q) = w`. In each case `h₀ = d D` with `d ∈ {1, D₀, −q}`,
  and `Σ a_n(g) ψ(n) (D/n) n^{-s}` is `L(E_ℓ^{dD}, s)` coefficientwise.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.TwistWald

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.StrongNewform
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.ExpStar
open ZInQ.Manuscript.RC.Even.NewformLevel ZInQ.Manuscript.RC.Even.TwistNF

/-! ### The rows -/

/-- The auxiliary character of route A: trivial (`q = 1`), or Li's quadratic character `liChi q`
(the Legendre symbol `(·/q)`) for an odd prime `q` not dividing `M`. -/
def WaldAux (M q : ℕ) (ψ : ℕ → ℂ) : Prop :=
  (q = 1 ∧ ψ = fun _ => 1) ∨
    ∃ hq : q.Prime, q ≠ 2 ∧ ¬ q ∣ M ∧ ψ = fun n : ℕ => @liChi q ⟨hq⟩ (n : ZMod q)

/-- **Waldspurger, Compositio Math. 54 (1985), Theorem 5, p. 236**, at `π_g ⊗ ψ` for the newform
`g` of `E_ℓ`, `ℓ` admissible: for a newform `g` of weight `2`, level `M` and trivial character whose
coefficients are those of `E_ℓ`, an auxiliary character `ψ` (`WaldAux M q ψ`) such that
`Σ a_n(g) ψ(n) n^{-s}` has root number `1` at level `M q²`, and a finite set `S` of primes
containing `2` and the primes of `M q`, there is a squarefree `D > 0`, `D ≡ 1 mod 8`, with
`(D/p) = 1` at the odd `p ∈ S`, and an entire continuation `G` of `Σ a_n(g) ψ(n) (D/n) n^{-s}`
(absolutely convergent on `Re s > 2`) with `G(1) ≠ 0`.

Reading conditions: `liChi q` is the primitive quadratic character of conductor `q`
(`liChi_isPrimitive`, `liChi_natCast`), so `π_g ⊗ ψ` has conductor `M q²` and trivial central
character, and the root-number hypothesis is its sign; `q ∈ S` forces `(D/q) = 1`, so `D` is prime
to `q` and `ψ · (D/·)` is primitive of conductor `q |D|`; for squarefree `D > 0`, `D ≡ 1 mod 8`,
`(D/·)` is the Kronecker character of discriminant `D`. -/
def WaldspurgerTwistNonvanishingNF : Prop :=
  ∀ ℓ : ℕ, Adm ℓ → ∀ (M : ℕ) [NeZero M] (g : HeckeRing.GL2.Newform M 2), g.χ = 1 →
    (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve ℓ).LFunction n : ℤ) : ℂ)) →
    ∀ (q : ℕ) (ψ : ℕ → ℂ), WaldAux M q ψ →
    CoeffRootNumberAt (fun n => coeffN g n * ψ n) (M * q ^ 2) 1 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ∈ S → (M * q).primeFactors ⊆ S →
      ∃ D : ℤ, Squarefree D ∧ D ≡ 1 [ZMOD 8] ∧ 0 < D ∧
        (∀ p ∈ S, p ≠ 2 → jacobiSym D p = 1) ∧
        ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
          (∀ s : ℂ, 2 < s.re →
            LSeriesHasSum (fun n => coeffN g n * ψ n * (jacobiSym D n : ℂ)) s (G s)) ∧
          G 1 ≠ 0

/-- **Li, Math. Ann. 212 (1975), Theorem 8, p. 306 (proof pp. 304–306)**, at the newform of `E_ℓ`,
`ℓ` admissible: for a newform `g` of weight `2`, level `M` and trivial character whose coefficients
are those of `E_ℓ`, with root number `w` at level `M`, and an odd prime `q` not dividing `M`, the
twist `Σ a_n(g) χ(n) n^{-s}` by the quadratic character `χ = liChi q` has root number
`w · (g(χ)/g(χ̄)) · χ(−M)` at level `M q²`. -/
def LiQuadTwistRootNumberNF : Prop :=
  ∀ ℓ : ℕ, Adm ℓ → ∀ (M : ℕ) [NeZero M] (g : HeckeRing.GL2.Newform M 2), g.χ = 1 →
    (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve ℓ).LFunction n : ℤ) : ℂ)) →
    ∀ w : ℤ, CoeffRootNumberAt (fun n => coeffN g n) M w →
    ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ¬ q ∣ M →
      CoeffRootNumberAt (fun n => coeffN g n * liChi q (n : ZMod q)) (M * q ^ 2)
        ((w : ℂ) * (gaussSum (liChi q) ZMod.stdAddChar / gaussSum (liChi q)⁻¹ ZMod.stdAddChar) *
          liChi q (-(M : ZMod q)))

/-! ### Li's character -/

/-- `liChi q n` is the Legendre symbol `(n/q)`. -/
theorem liChi_natCast (q : ℕ) [Fact q.Prime] (n : ℕ) :
    liChi q (n : ZMod q) = ((legendreSym q n : ℤ) : ℂ) := by
  simp only [liChi, MulChar.ringHomComp_apply, legendreSym, Int.cast_natCast, eq_intCast]

/-- `liChi q` is primitive (conductor `q`) for an odd prime `q`. -/
theorem liChi_isPrimitive (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    DirichletCharacter.IsPrimitive (liChi q) := by
  have hdvd : DirichletCharacter.conductor (liChi q) ∣ q :=
    DirichletCharacter.conductor_dvd_level _
  rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hdvd with h | h
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h) (liChi_ne_one q hq)
  · exact h

/-! ### The twisted coefficients -/

/-- On the coefficients of `E_ℓ`, `(n/q) = (−q/n)` for a prime `q ≡ 3 mod 4`. -/
theorem liChi_mul_eq_jacobiSym_neg (ℓ q : ℕ) [Fact q.Prime] (hq : q % 4 = 3)
    (hsq : Squarefree (ℓ : ℤ)) (hodd : Odd (ℓ : ℤ)) (n : ℕ) :
    liChi q (n : ZMod q) * (((Ecurve ℓ).LFunction n : ℤ) : ℂ) =
      ((jacobiSym (-(q : ℤ)) n : ℤ) : ℂ) * (((Ecurve ℓ).LFunction n : ℤ) : ℂ) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [TwistCoeff.LFunction_ecurve_even ℓ hsq hodd hn]
    simp
  · congr 1
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    have hneg : jacobiSym (-(q : ℤ)) n = jacobiSym (-1) n * jacobiSym q n := by
      rw [show (-(q : ℤ)) = (-1) * q by ring, jacobiSym.mul_left]
    have hrec : jacobiSym (n : ℤ) q = jacobiSym (-(q : ℤ)) n := by
      rw [hneg, jacobiSym.at_neg_one hn]
      have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by
        have := Nat.odd_iff.mp hn
        omega
      rcases hn4 with h4 | h4
      · rw [ZMod.χ₄_nat_one_mod_four h4, one_mul,
          jacobiSym.quadratic_reciprocity_one_mod_four h4 hqodd]
      · rw [ZMod.χ₄_nat_three_mod_four h4, jacobiSym.quadratic_reciprocity_three_mod_four h4 hq]
        ring
    rw [← hrec, ← jacobiSym.legendreSym.to_jacobiSym]
    exact liChi_natCast q n

/-! ### The auxiliary prime of the negative branch -/

/-- `(−N/q)` for `N = 2^k · 3 R` and a prime `q ≡ 7 mod 8`, `q ≡ 1 mod R`, `q ≢ 0 mod 3`. -/
theorem jacobiSym_neg_N_eq {k R q : ℕ} (hRodd : Odd R) (hq8 : q % 8 = 7)
    (hq3 : q % 3 = 1 ∨ q % 3 = 2) (hqR : q % R = 1 % R) :
    jacobiSym (-((2 ^ k * (3 * R) : ℕ) : ℤ)) q =
      (if q % 3 = 1 then 1 else -1) * (if R % 4 = 1 then 1 else -1) := by
  have hN : (-((2 ^ k * (3 * R) : ℕ) : ℤ)) = (-1) * ((2 : ℤ) ^ k * ((3 : ℤ) * (R : ℤ))) := by
    push_cast
    ring
  rw [hN, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.mul_left]
  have hq4 : q % 4 = 3 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have e1 : jacobiSym (-1) q = -1 := by
    rw [jacobiSym.at_neg_one hqodd]
    exact ZMod.χ₄_nat_three_mod_four hq4
  have e2 : jacobiSym 2 q = 1 := by
    rw [jacobiSym.at_two hqodd, ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega),
      ite_eq_left (Or.inr hq8)]
  have e3 : jacobiSym 3 q = if q % 3 = 1 then -1 else 1 := by
    have hrec := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := q) (by norm_num) hq4
    simp only [Nat.cast_ofNat] at hrec
    rw [hrec]
    rcases hq3 with h | h
    · rw [ite_eq_left h, jacobiSym.mod_left' (a₂ := 1) (by omega), jacobiSym.one_left]
    · rw [ite_eq_right (show ¬ q % 3 = 1 by omega), jacobiSym.mod_left' (a₂ := 2) (by omega),
        jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      decide
  have hmod : (q : ℤ) % (R : ℤ) = (1 : ℤ) % (R : ℤ) := by
    have h' : ((q % R : ℕ) : ℤ) = ((1 % R : ℕ) : ℤ) := by rw [hqR]
    push_cast at h'
    exact h'
  have e4 : jacobiSym (R : ℤ) q = if R % 4 = 1 then 1 else -1 := by
    have hR4 : R % 4 = 1 ∨ R % 4 = 3 := by
      have := Nat.odd_iff.mp hRodd
      omega
    rcases hR4 with h4 | h4
    · rw [ite_eq_left h4, jacobiSym.quadratic_reciprocity_one_mod_four h4 hqodd,
        jacobiSym.mod_left' hmod, jacobiSym.one_left]
    · rw [ite_eq_right (show ¬ R % 4 = 1 by omega),
        jacobiSym.quadratic_reciprocity_three_mod_four h4 hq4, jacobiSym.mod_left' hmod,
        jacobiSym.one_left]
  rw [e1, e2, e3, e4, one_pow]
  split_ifs <;> norm_num

/-- **A prime `q > B`, `q ≡ 3 mod 4`, with `(−N/q) = w`** for `3 ∥ N` and `w = ±1` (Dirichlet's
theorem in the class of `1 + t R²` modulo `24 R`, `R` the part of `N` prime to `6`,
`t ∈ {6, 22}`). -/
theorem routeA_exists_q {N : ℕ} (hN0 : N ≠ 0) (h3 : 3 ∣ N ∧ ¬ 9 ∣ N) (B : ℕ) {w : ℤ}
    (hw : w = 1 ∨ w = -1) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ q % 4 = 3 ∧ jacobiSym (-(N : ℤ)) q = w := by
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
  have hR2 : R ^ 2 % 3 = 1 := by
    have : R % 3 = 1 ∨ R % 3 = 2 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have hR8 : R ^ 2 % 8 = 1 := by
    have h := Nat.odd_iff.mp hRodd
    have : R % 8 = 1 ∨ R % 8 = 3 ∨ R % 8 = 5 ∨ R % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
  have key : ∀ t : ℕ, t % 8 = 6 → t % 3 ≠ 2 → ∃ q : ℕ, q.Prime ∧ B < q ∧ q % 8 = 7 ∧
      q % 3 = (1 + t) % 3 ∧ q % R = 1 % R := by
    intro t ht8 ht3
    have hc3 : (1 + t * R ^ 2) % 3 = (1 + t) % 3 := by
      have h := Nat.ModEq.add_left 1
        (Nat.ModEq.mul_left t (show R ^ 2 ≡ 1 [MOD 3] from by rw [Nat.ModEq, hR2]))
      rw [mul_one] at h
      exact h
    have hc8 : (1 + t * R ^ 2) % 8 = 7 := by
      have h := Nat.ModEq.add_left 1
        (Nat.ModEq.mul_left t (show R ^ 2 ≡ 1 [MOD 8] from by rw [Nat.ModEq, hR8]))
      rw [mul_one] at h
      rw [show (1 + t * R ^ 2) % 8 = (1 + t) % 8 from h]
      omega
    have hcR : (1 + t * R ^ 2) % R = 1 % R := by
      rw [show 1 + t * R ^ 2 = 1 + R * (t * R) by ring, Nat.add_mul_mod_self_left]
    have hq0 : 24 * R ≠ 0 := by positivity
    have : NeZero (24 * R) := ⟨hq0⟩
    have hcop : Nat.Coprime (1 + t * R ^ 2) (24 * R) := by
      have h8 : Nat.Coprime (1 + t * R ^ 2) 8 := by
        have h2 : Nat.Coprime (1 + t * R ^ 2) 2 :=
          Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
        exact Nat.Coprime.pow_right 3 h2
      have h3c : Nat.Coprime (1 + t * R ^ 2) 3 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
        intro hd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      have hRc : Nat.Coprime (1 + t * R ^ 2) R := by
        rw [show 1 + t * R ^ 2 = 1 + (t * R) * R by ring, Nat.Coprime,
          Nat.gcd_add_mul_right_left]
        exact Nat.gcd_one_left R
      rw [show 24 * R = 8 * 3 * R by ring]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right h8 h3c) hRc
    have hunit : IsUnit (((1 + t * R ^ 2 : ℕ)) : ZMod (24 * R)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop
    obtain ⟨p, hpB, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit B
    have hpmod : p % (24 * R) = (1 + t * R ^ 2) % (24 * R) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp hpa
    refine ⟨p, hp, hpB, ?_, ?_, ?_⟩
    · have h1 := Nat.mod_mod_of_dvd p (show 8 ∣ 24 * R from ⟨3 * R, by ring⟩)
      have h2 := Nat.mod_mod_of_dvd (1 + t * R ^ 2) (show 8 ∣ 24 * R from ⟨3 * R, by ring⟩)
      rw [← h1, hpmod, h2, hc8]
    · have h1 := Nat.mod_mod_of_dvd p (show 3 ∣ 24 * R from ⟨8 * R, by ring⟩)
      have h2 := Nat.mod_mod_of_dvd (1 + t * R ^ 2) (show 3 ∣ 24 * R from ⟨8 * R, by ring⟩)
      rw [← h1, hpmod, h2, hc3]
    · have h1 := Nat.mod_mod_of_dvd p (show R ∣ 24 * R from ⟨24, by ring⟩)
      have h2 := Nat.mod_mod_of_dvd (1 + t * R ^ 2) (show R ∣ 24 * R from ⟨24, by ring⟩)
      rw [← h1, hpmod, h2, hcR]
  have hR4 : R % 4 = 1 ∨ R % 4 = 3 := by
    have := Nat.odd_iff.mp hRodd
    omega
  have finish : ∀ t : ℕ, t % 8 = 6 → t % 3 ≠ 2 →
      (if (1 + t) % 3 = 1 then (1 : ℤ) else -1) * (if R % 4 = 1 then 1 else -1) = w →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q % 4 = 3 ∧ jacobiSym (-(N : ℤ)) q = w := by
    intro t ht8 ht3 hsign
    obtain ⟨q, hq, hqB, hq8, hq3, hqR⟩ := key t ht8 ht3
    refine ⟨q, hq, hqB, by omega, ?_⟩
    rw [hNm, jacobiSym_neg_N_eq hRodd hq8 (by omega) hqR, hq3]
    exact hsign
  rcases hR4 with h4 | h4 <;> rcases hw with rfl | rfl
  · exact finish 6 (by norm_num) (by norm_num) (by simp [h4])
  · exact finish 22 (by norm_num) (by norm_num) (by simp [h4])
  · exact finish 22 (by norm_num) (by norm_num) (by simp [h4])
  · exact finish 6 (by norm_num) (by norm_num) (by simp [h4])

/-! ### Route A's auxiliary twist -/

/-- The conditions of `strongNewform_of_rows_odd` at an admissible `ℓ`. -/
theorem adm_facts {ℓ : ℕ} (hAdm : Adm ℓ) : 0 < ℓ ∧ Squarefree ℓ ∧ ¬ 2 ∣ ℓ ∧ ¬ 3 ∣ ℓ := by
  obtain ⟨hℓ0, hℓsf, hℓ12⟩ := hAdm
  exact ⟨hℓ0, hℓsf, by omega, by omega⟩

/-- The root number of the twist by `liChi q` is `1` when `w (−N/q) = 1` (Li). -/
theorem li_sign (hLi : LiQuadTwistRootNumberNF) {ℓ : ℕ} (hAdm : Adm ℓ) {N : ℕ} {w : ℤ}
    (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hqN : ¬ q ∣ N)
    (hwJ : w * jacobiSym (-(N : ℤ)) q = 1) [NeZero N] (g : HeckeRing.GL2.Newform N 2)
    (hχ : g.χ = 1) (hco : ∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve ℓ).LFunction n : ℤ) : ℂ))
    (hC : CoeffRootNumberAt (fun n => coeffN g n) N w) :
    CoeffRootNumberAt (fun n => coeffN g n * liChi q (n : ZMod q)) (N * q ^ 2) 1 := by
  have hL := hLi ℓ hAdm N g hχ hco w hC q hq2 hqN
  rw [liChi_gaussSum_div q hq2, mul_one, liChi_neg_eq_jacobiSym] at hL
  have e : (w : ℂ) * ((jacobiSym (-(N : ℤ)) q : ℤ) : ℂ) = 1 := by exact_mod_cast hwJ
  rwa [e] at hL

/-- **One branch of route A**: from Waldspurger at `π_g ⊗ ψ`, `g` the newform of `E_ℓ`, for an
auxiliary character `ψ` of discriminant `d` (`ψ(n) a_n = (d/n) a_n`) with root number `1`. -/
theorem routeA_wald_case
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (hNFE : NewformFE2)
    (hW : WaldspurgerTwistNonvanishingNF) {ℓ : ℕ} (hAdm : Adm ℓ)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p) {N : ℕ} {w : ℤ}
    (hw : w = 1 ∨ w = -1) (hFE : RootNumberAt (Ecurve ℓ) N w) {A : ℕ} (hA : A ≠ 0) {h : ℤ}
    (q : ℕ) (hq0 : q ≠ 0) (ψ : ℕ → ℂ) (hψ : WaldAux N q ψ)
    (hsign : ∀ [NeZero N] (g : HeckeRing.GL2.Newform N 2), g.χ = 1 →
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve ℓ).LFunction n : ℤ) : ℂ)) →
      CoeffRootNumberAt (fun n => coeffN g n) N w →
      CoeffRootNumberAt (fun n => coeffN g n * ψ n) (N * q ^ 2) 1)
    (d : ℤ) (hψd : ∀ n : ℕ, ψ n * (((Ecurve ℓ).LFunction n : ℤ) : ℂ) =
      ((jacobiSym d n : ℤ) : ℂ) * (((Ecurve ℓ).LFunction n : ℤ) : ℂ))
    (hdsq : Squarefree ((ℓ : ℤ) * d)) (hdodd : Odd ((ℓ : ℤ) * d)) (hdq : d.natAbs ∣ q)
    (hdA : Nat.Coprime A d.natAbs) (hdsign : 0 < d ↔ 0 < h) :
    ∃ h₀ : ℤ, (0 < h₀ ↔ 0 < h) ∧ Odd h₀ ∧ Squarefree h₀ ∧ Nat.Coprime A h₀.natAbs ∧
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h₀ : ℚ)) F ∧ F 1 ≠ 0 := by
  obtain ⟨hl0, hlsf, hl2, hl3⟩ := adm_facts hAdm
  have hH := hasse_sq_of_milne94 hM94
  obtain ⟨M, hM, g, hχ, hiff, hco, hMeq⟩ := newform_level_eq_ellNW_badSet bcdtThmAPrinted
    ddtProp212a serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
    carayolThmAFrob ℓ hl0 hlsf hl2 hl3 hNFE hM94
  have hw0 : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  have hNM : N = M := (ellNW_unique _ hFE hw0).trans hMeq.symm
  subst hNM
  have hgs : ∀ s : ℂ, 2 < s.re → LSeriesSummable (fun n => coeffN g n) s := fun s hs =>
    (LSeriesSummable_congr s (fun {n} hn => hco n (Nat.pos_of_ne_zero hn))).mpr
      (LSeriesSummable_curve hl0 hlsf hl2 hl3 hH (by linarith))
  have hgL : ∀ s : ℂ, 2 < s.re → LSeries (fun n => coeffN g n) s = (Ecurve ℓ).LSeries s :=
    fun s _ => by
      rw [WeierstrassCurve.LSeries]
      exact LSeries_congr (fun {n} hn => by rw [hco n (Nat.pos_of_ne_zero hn)]; rfl) s
  have hCRN := coeffRootNumberAt_of_rootNumberAt hFE hgs hgL
  have hroot := hsign g hχ hco hCRN
  have hN0 : N ≠ 0 := NeZero.ne N
  have hS0 : 2 * A * N * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hN0) hq0
  have hSp : ∀ p ∈ (2 * A * N * q).primeFactors, p.Prime :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hS2 : 2 ∈ (2 * A * N * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨A * N * q, by ring⟩, hS0⟩
  have hNqS : (N * q).primeFactors ⊆ (2 * A * N * q).primeFactors :=
    Nat.primeFactors_mono ⟨2 * A, by ring⟩ hS0
  obtain ⟨D, hDsq, hD8, hD0, hDS, G, hGd, hG2, hG1⟩ :=
    hW ℓ hAdm N g hχ hco q ψ hψ hroot (2 * A * N * q).primeFactors hSp hS2 hNqS
  have hlS : ℓ.primeFactors ⊆ (2 * A * N * q).primeFactors := by
    intro p hp
    obtain ⟨hpp, hpl, -⟩ := Nat.mem_primeFactors.mp hp
    have hbad : p ∈ ellBadSet ℓ := by
      simp only [ellBadSet, Finset.mem_union, Nat.mem_primeFactors]
      exact Or.inr ⟨hpp, hpl, hl0.ne'⟩
    have hpN : p ∣ N := (hiff p hpp).mpr hbad
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpN.trans ⟨2 * A * q, by ring⟩, hS0⟩
  have hdS : d.natAbs.primeFactors ⊆ (2 * A * N * q).primeFactors := by
    intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, (hpd.trans hdq).trans ⟨2 * A * N, by ring⟩, hS0⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hdodd
    exact absurd hdodd (by decide)
  have hdn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
  have hA' : A * (ℓ * d.natAbs) ≠ 0 := mul_ne_zero hA (mul_ne_zero hl0.ne' hdn)
  have hAS : (A * (ℓ * d.natAbs)).primeFactors ⊆ (2 * A * N * q).primeFactors := by
    rw [Nat.primeFactors_mul hA (mul_ne_zero hl0.ne' hdn), Nat.primeFactors_mul hl0.ne' hdn]
    exact Finset.union_subset (Nat.primeFactors_mono ⟨2 * N * q, by ring⟩ hS0)
      (Finset.union_subset hlS hdS)
  obtain ⟨hDodd, hcop⟩ := routeA_coprime_of_bfh hD8 hDS hA' hAS
  have hcopA : Nat.Coprime A D.natAbs := Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) hcop
  have hcopld : Nat.Coprime (ℓ * d.natAbs) D.natAbs :=
    Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hcop
  have hsq : Squarefree ((ℓ : ℤ) * (d * D)) := by
    rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      ← mul_assoc]
    refine (Nat.squarefree_mul hcopld).mpr ⟨?_, Int.squarefree_natAbs.mpr hDsq⟩
    have h1 := Int.squarefree_natAbs.mpr hdsq
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hodd : Odd ((ℓ : ℤ) * (d * D)) := by
    rw [← mul_assoc]
    exact hdodd.mul hDodd
  refine ⟨d * D, ?_, (Int.odd_mul.mp hodd).2, Squarefree.of_mul_right hsq, ?_, G, ?_, hG1⟩
  · rw [mul_pos_iff_of_pos_right hD0]
    exact hdsign
  · rw [Int.natAbs_mul]
    exact Nat.Coprime.mul_right hdA hcopA
  · refine isLContinuation_of_eq_two hGd
      (fun s hs => LSeriesSummable_qtwist_curve hl0 hlsf hl2 hl3 hH hsq hodd hs) (fun s hs => ?_)
    rw [TwistCoeff.LSeries_qtwist_ecurve ℓ (d * D) hsq hodd s, ← (hG2 s hs).LSeries_eq]
    refine LSeries_congr (fun {n} hn => ?_) s
    rw [hco n (Nat.pos_of_ne_zero hn), jacobiSym.mul_left, Int.cast_mul]
    linear_combination ((jacobiSym D n : ℤ) : ℂ) * hψd n

/-- **Route A's auxiliary twist** from `WaldspurgerTwistNonvanishingNF` and
`LiQuadTwistRootNumberNF` at the newform of `E_ℓ`: for `ℓ` admissible, `3 ∥ N`, `E_ℓ` with root
number `w = ±1` at level `N`, `A ≠ 0` and `h ≠ 0`, there is an odd squarefree `h₀` of the sign of
`h`, prime to `A`, and an entire continuation `F` of `L(E_ℓ^{h₀}, s)` with `F(1) ≠ 0`. -/
theorem routeA_exists_twist_wald
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (hNFE : NewformFE2)
    (hW : WaldspurgerTwistNonvanishingNF) (hLi : LiQuadTwistRootNumberNF) {ℓ : ℕ} (hAdm : Adm ℓ)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p) {N : ℕ}
    (h3 : 3 ∣ N ∧ ¬ 9 ∣ N) {w : ℤ} (hw : w = 1 ∨ w = -1) (hFE : RootNumberAt (Ecurve ℓ) N w)
    {A : ℕ} (hA : A ≠ 0) {h : ℤ} (hh : h ≠ 0) :
    ∃ h₀ : ℤ, (0 < h₀ ↔ 0 < h) ∧ Odd h₀ ∧ Squarefree h₀ ∧ Nat.Coprime A h₀.natAbs ∧
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h₀ : ℚ)) F ∧ F 1 ≠ 0 := by
  have hN0 : N ≠ 0 := hFE.1.ne'
  obtain ⟨hl0, hlsf, hl2, hl3⟩ := adm_facts hAdm
  have hℓsqZ : Squarefree (ℓ : ℤ) :=
    Int.squarefree_natAbs.mp (by rw [Int.natAbs_natCast]; exact hlsf)
  have hℓoddZ : Odd (ℓ : ℤ) := by
    have : Odd ℓ := Nat.odd_iff.mpr (by omega)
    exact_mod_cast this
  -- the primes of `ℓ` divide the level `N`
  have hℓN : ∀ p : ℕ, p.Prime → p ∣ ℓ → p ∣ N := by
    obtain ⟨M, -, -, -, hiff, -, hMeq⟩ := newform_level_eq_ellNW_badSet bcdtThmAPrinted
      ddtProp212a serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
      carayolThmAFrob ℓ hl0 hlsf hl2 hl3 hNFE hM94
    have hw0 : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
    have hNM : N = M := (ellNW_unique _ hFE hw0).trans hMeq.symm
    intro p hp hpl
    have hbad : p ∈ ellBadSet ℓ := by
      simp only [ellBadSet, Finset.mem_union, Nat.mem_primeFactors]
      exact Or.inr ⟨hp, hpl, hl0.ne'⟩
    exact hNM ▸ (hiff p hp).mpr hbad
  have hNle : N ≤ 2 * A * N := Nat.le_mul_of_pos_left N (by positivity)
  have hAle : A ≤ 2 * A * N := by
    have h1 : A ≤ A * (2 * N) := Nat.le_mul_of_pos_right A (by positivity)
    have h2 : A * (2 * N) = 2 * A * N := by ring
    omega
  -- an auxiliary prime `p > 2 A N` divides neither `N`, `A` nor `ℓ`
  have hbig : ∀ p : ℕ, p.Prime → 2 * A * N < p → ¬ p ∣ N ∧ ¬ p ∣ A ∧ ¬ p ∣ ℓ ∧
      Nat.Coprime ℓ p := by
    intro p hp hpB
    have hpN : ¬ p ∣ N := fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd
      omega
    have hpA : ¬ p ∣ A := fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hd
      omega
    have hpl : ¬ p ∣ ℓ := fun hd => hpN (hℓN p hp hd)
    exact ⟨hpN, hpA, hpl, ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpl).symm⟩
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · -- `h < 0`: `ψ = liChi q`, `q ≡ 3 mod 4`, `(−N/q) = w`, `d = −q`
    obtain ⟨q, hqp, hqB, hq4, hqJ⟩ := routeA_exists_q hN0 h3 (2 * A * N) hw
    have : Fact q.Prime := ⟨hqp⟩
    obtain ⟨hqN, hqA, -, hcop⟩ := hbig q hqp hqB
    have hq2 : q ≠ 2 := by
      rintro rfl
      norm_num at hq4
    have hwJ : w * jacobiSym (-(N : ℤ)) q = 1 := by
      rw [hqJ]
      rcases hw with rfl | rfl <;> norm_num
    have hqodd : Odd (q : ℤ) := by
      have : Odd q := Nat.odd_iff.mpr (by omega)
      exact_mod_cast this
    refine routeA_wald_case bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hNFE hW hAdm hM94 hw hFE hA q
      hqp.ne_zero (fun n => liChi q (n : ZMod q)) (Or.inr ⟨hqp, hq2, hqN, rfl⟩)
      (fun g hχ hco hC => li_sign hLi hAdm q hq2 hqN hwJ g hχ hco hC) (-(q : ℤ))
      (fun n => liChi_mul_eq_jacobiSym_neg ℓ q hq4 hℓsqZ hℓoddZ n) ?_ (hℓoddZ.mul hqodd.neg)
      ?_ ?_ ?_
    · rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast,
        Int.natAbs_natCast]
      exact (Nat.squarefree_mul hcop).mpr ⟨hlsf, hqp.squarefree⟩
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).mpr hqA)
    · have hq0 : (0 : ℤ) < q := by exact_mod_cast hqp.pos
      constructor
      · intro h1
        linarith
      · intro h1
        linarith
  · rcases hw with rfl | rfl
    · -- `h > 0`, `w = 1`: `ψ = 1`, `d = 1`
      refine routeA_wald_case bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hNFE hW hAdm hM94 (Or.inl rfl) hFE
        hA 1 one_ne_zero (fun _ => 1) (Or.inl ⟨rfl, rfl⟩) ?_ 1 ?_ ?_ ?_ ?_ ?_ ?_
      · intro _ g _ _ hC
        simpa using hC
      · intro n
        simp [jacobiSym.one_left]
      · simpa using hℓsqZ
      · simpa using hℓoddZ
      · simp
      · simp
      · constructor
        · intro _
          exact hpos
        · intro _
          norm_num
    · -- `h > 0`, `w = −1`: `ψ = liChi D₀`, `D₀ ≡ 1 mod 8`, `(−N/D₀) = −1`, `d = D₀`
      obtain ⟨D₀, hD₀p, hD₀B, hD₀8, hχ⟩ := routeA_exists_D₀ hN0 h3 (2 * A * N)
      have : Fact D₀.Prime := ⟨hD₀p⟩
      obtain ⟨hD₀N, hD₀A, -, hcop⟩ := hbig D₀ hD₀p hD₀B
      have hD₀4 : D₀ % 4 = 1 := by omega
      have hD₀2 : D₀ ≠ 2 := by
        rintro rfl
        norm_num at hD₀8
      have hwJ : (-1 : ℤ) * jacobiSym (-(N : ℤ)) D₀ = 1 := by
        rw [hχ]
        norm_num
      have hD₀odd : Odd (D₀ : ℤ) := by
        have : Odd D₀ := Nat.odd_iff.mpr (by omega)
        exact_mod_cast this
      refine routeA_wald_case bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hNFE hW hAdm hM94 (Or.inr rfl) hFE
        hA D₀ hD₀p.ne_zero (fun n => liChi D₀ (n : ZMod D₀)) (Or.inr ⟨hD₀p, hD₀2, hD₀N, rfl⟩)
        (fun g hχ' hco hC => li_sign hLi hAdm D₀ hD₀2 hD₀N hwJ g hχ' hco hC) (D₀ : ℤ)
        (fun n => TwistCoeff.liChi_mul_eq_jacobiSym ℓ D₀ hD₀4 hℓsqZ hℓoddZ n) ?_
        (hℓoddZ.mul hD₀odd) ?_ ?_ ?_
      · rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        exact (Nat.squarefree_mul hcop).mpr ⟨hlsf, hD₀p.squarefree⟩
      · rw [Int.natAbs_natCast]
      · rw [Int.natAbs_natCast]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hD₀p).mpr hD₀A)
      · have hq0 : (0 : ℤ) < D₀ := by exact_mod_cast hD₀p.pos
        constructor
        · intro _
          exact hpos
        · intro _
          exact hq0

end ZInQ.Manuscript.RC.Even.TwistWald
