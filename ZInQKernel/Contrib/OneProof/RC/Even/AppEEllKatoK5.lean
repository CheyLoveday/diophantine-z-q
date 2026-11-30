import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituent

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): Kato's smoothing choice and the uniform bounds

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, Proposition `ex:app-kato-system`, paragraph 2
(tex 6931–6946):

> "Fix `e ≥ max{3, v₂(N)}`, enlarged only for fixed initial data, and take `c = d_s = 1 + 2^e 3N_odd F`.
> These integers exceed one, are prime to `6NF`, are one modulo `N` and `F`, … The retained-smoothed
> version of Theorem 6.6, p. 163, therefore has central scalar `s_F = (c² − c)(d_s² − d_s)`,
> `v₂(s_F) = 2e`."

The per-constituent structure `EllKatoConstituent` (lane (d) checkpoint 7) carries the smoothing
facts of Kato's data node `Z` of the family as fields: `hcd6`, `hdN`, `hcN`, `hdN'`, `hc2`, `hd2`,
the uniform bound `hBs : smoothBound Z.c Z.ds ≤ K.Bs`, and the disjointness `hcdS` from Kato's place
set `prime(2DN)`. This file proves that all of them follow from the single (K5) choice `K5Shape`
(the node's smoothing integers are those of (K5); a satisfiable CHOICE constraint on the auxiliary
data, `k5Shape_exists`) and the elementary facts `D ∣ 4|h|` and `|h| ∣ F`
(the conductor of `χ_h` divides `4h`, and `F` is the least common multiple of the odd parts of the
primitive conductors). The bound is uniform: `smoothBound c c = 2e + 2` for every `F`, so the uniform
constant `Bs := 2e + 2` (with `e` fixed once from the level) serves every family. In
`EllKatoConstituent` these fields are therefore CHOICE conjuncts of the cited existential,
dischargeable from a (K5) choice (`k5_fields`).

* `K5Shape N F e c d` (definition): `e ≥ 2`, `c = d = 1 + 2^e · 3 · N_odd · F` with `N ∣ 2^e N_odd` and
  `N_odd F` odd.
* `smoothBound_of_K5` (PROVED): `smoothBound c d = 2 (e + 1)`.
* `k5_hcd6`, `k5_hdN`, `k5_hcN`, `k5_hdN'`, `k5_hc2`, `k5_hd2` (PROVED): the smoothing fields.
* `k5_hcdS` (PROVED): `prime(c d) ∩ prime(2DN) = ∅` when `D ∣ 4|h|` and `|h| ∣ F`.

## Why every uniform bound is satisfiable at every constituent

* `hBs`: by `smoothBound_of_K5`, with `Bs := 2e + 2` (`e` is fixed once from the level, before the
  family).
* `hBF`: `F_E ∈ Λ` is fixed before `F` and `G` (tex 6868–6869), so `F_E(0)` is one number for all
  constituents, and `BF := |v₂ F_E(0)|` works (`hBF_of_eq`).
* `bε`: the coordinates of `δ(f, 1, ξ)` are uniform fields (the combination `ξ` is fixed once, tex
  6923–6929, and the de Rham and Betti data of the node depend only on `f`), so no per-constituent
  bound is involved. Likewise `rp`, `rm`.

## Consistency of `exp*`

`EllKatoConstituent.dexp` (whose valuation (K3) computes) is the dual exponential of `E^h` over `ℚ₂`,
transported to the six-term local module (`dexpΩ ∘ compareLocal`). Kato's Theorem 9.7 (`h97`) is about
`exp*_f` on `H¹(ℚ(ζ_D) ⊗ ℚ₂, V(f)(1))` (the node's `expStarF`). They are different maps; the
fields linking them are:
* `hT` (shared with lane (c)): the `χ_h`-twisted corestriction of `exp*_f(zloc)` is the coordinate `κ`
  against `f₀ ⊗ √h` (TRANSCRIPTION; Galois side PROVED natively, Berger's isomorphism PRINTED);
* `hE1`: `2^{−c_E} · dexp(loc₂ z) = F_E(0) · ∏ (N_q/q) · κ`. Its parts are listed in the module
  docstring of `EllKatoConstituent` (edition 3): (a) PRINTED, lane (b)'s (E.1); (c) TRANSCRIPTION, the
  `zloc` link; (d) DERIVABLE, NOT YET PROVED, the specialization to the six-term `z` together with the
  cross-lane identification of the free `z`, `b`; (e) TRANSCRIPTION, `dexp` is the `χ_h`-component of
  `exp*_f` in the basis `f₀ ⊗ √h` (tex 7199–7200); (f) the computations of the Euler factors at the
  constituent and of `F_E(0)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-- **Kato's smoothing choice (K5)** (tex 6931–6939; a satisfiable CHOICE constraint on the auxiliary
data, `k5Shape_exists`): `e ≥ 2` and
`c = d = 1 + 2^e · 3 · N_odd · F` with `N ∣ 2^e N_odd` (this is `e ≥ v₂ N` with `N_odd` the odd part of
`N`) and `N_odd · F` odd (`F` is a squarefree product of odd primes). -/
def K5Shape (N F e c d : ℕ) : Prop :=
  2 ≤ e ∧ ∃ Nodd : ℕ, N ∣ 2 ^ e * Nodd ∧ Odd (Nodd * F) ∧ c = 1 + 2 ^ e * (3 * Nodd * F) ∧ d = c

section K5

variable {N F e c d : ℕ}

theorem K5Shape.d_eq (h : K5Shape N F e c d) : d = c := by
  obtain ⟨-, _, -, -, -, hd⟩ := h
  exact hd

/-- `c − 1 = 2^e · k` with `k = 3 N_odd F` odd, and `N ∣ 2^e k`, `F ∣ k`. -/
theorem K5Shape.exists_k (h : K5Shape N F e c d) :
    ∃ k : ℕ, Odd k ∧ c = 1 + 2 ^ e * k ∧ N ∣ 2 ^ e * k ∧ F ∣ k := by
  obtain ⟨-, Nodd, hN, hodd, hc, -⟩ := h
  refine ⟨3 * Nodd * F, ?_, hc, ?_, ⟨3 * Nodd, by ring⟩⟩
  · rw [mul_assoc]
    exact Odd.mul (by decide) hodd
  · exact hN.trans ⟨3 * F, by ring⟩

theorem K5Shape.two_le (h : K5Shape N F e c d) : 2 ≤ e := h.1

theorem padicValNat_two_odd {n : ℕ} (hn : Odd n) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (fun h2 => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h2))

/-- `v₂(c² − c) = e` (PROVED). -/
theorem padicValRat_sub_of_K5 (h : K5Shape N F e c d) :
    padicValRat 2 ((((c : ℤ) : ℚ)) ^ 2 - ((c : ℤ) : ℚ)) = e := by
  obtain ⟨k, hk, hc, -, -⟩ := h.exists_k
  have he := h.two_le
  have hcodd : Odd c := by
    rw [hc]
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact ⟨2 ^ e' * k, by ring⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hk
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hcodd
    omega
  have hq : (((c : ℤ) : ℚ)) ^ 2 - ((c : ℤ) : ℚ) = ((c * (2 ^ e * k) : ℕ) : ℚ) := by
    rw [Int.cast_natCast]
    push_cast
    rw [hc]
    push_cast
    ring
  rw [hq, padicValRat.of_nat, padicValNat.mul hc0 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hk0),
    padicValNat.mul (pow_ne_zero _ two_ne_zero) hk0, padicValNat.prime_pow,
    padicValNat_two_odd hcodd, padicValNat_two_odd hk]
  simp

/-- `v₂(c² + c) = 1` (PROVED). -/
theorem padicValRat_add_of_K5 (h : K5Shape N F e c d) :
    padicValRat 2 ((((c : ℤ) : ℚ)) ^ 2 + ((c : ℤ) : ℚ)) = 1 := by
  obtain ⟨k, hk, hc, -, -⟩ := h.exists_k
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by have := h.two_le; omega⟩
  have hcodd : Odd c := by
    rw [hc]
    exact ⟨2 * 2 ^ e' * k, by ring⟩
  have hodd2 : Odd (1 + 2 * 2 ^ e' * k) := ⟨2 ^ e' * k, by ring⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hcodd
    omega
  have ho0 : 1 + 2 * 2 ^ e' * k ≠ 0 := by omega
  have hq : (((c : ℤ) : ℚ)) ^ 2 + ((c : ℤ) : ℚ) = ((c * (2 * (1 + 2 * 2 ^ e' * k)) : ℕ) : ℚ) := by
    rw [Int.cast_natCast]
    push_cast
    rw [hc]
    push_cast
    ring
  rw [hq, padicValRat.of_nat, padicValNat.mul hc0 (mul_ne_zero two_ne_zero ho0),
    padicValNat.mul two_ne_zero ho0, padicValNat_two_odd hcodd, padicValNat_two_odd hodd2,
    padicValNat.self (by norm_num)]
  simp

/-- **The smoothing valuations under (K5)** (PROVED): `smoothBound c d = 2 (e + 1)`, independent of
`F`. -/
theorem smoothBound_of_K5 (h : K5Shape N F e c d) : smoothBound c d = 2 * ((e : ℤ) + 1) := by
  unfold smoothBound
  rw [h.d_eq, padicValRat_sub_of_K5 h, padicValRat_add_of_K5 h]
  have he : (0 : ℤ) ≤ e := Nat.cast_nonneg e
  rw [abs_of_nonneg he, abs_one]
  ring

/-- `N ∣ c − 1` (PROVED). -/
theorem K5Shape.dvd_sub_one (h : K5Shape N F e c d) : (N : ℤ) ∣ (c : ℤ) - 1 := by
  obtain ⟨k, -, hc, hN, -⟩ := h.exists_k
  rw [hc]
  push_cast
  rw [add_sub_cancel_left]
  exact_mod_cast hN

/-- `c ≡ 1 (mod N)` (PROVED). -/
theorem k5_hcN (h : K5Shape N F e c d) : (c : ℤ) ≡ 1 [ZMOD N] :=
  (Int.modEq_iff_dvd.mpr h.dvd_sub_one).symm

/-- `d ≡ 1 (mod N)` (PROVED). -/
theorem k5_hdN' (h : K5Shape N F e c d) : (d : ℤ) ≡ 1 [ZMOD N] := by
  rw [h.d_eq]
  exact k5_hcN h

/-- `gcd(d, N) = 1` (PROVED). -/
theorem k5_hdN (h : K5Shape N F e c d) : Int.gcd (d : ℤ) N = 1 := by
  rw [h.d_eq, ← Int.isCoprime_iff_gcd_eq_one]
  obtain ⟨t, ht⟩ := h.dvd_sub_one
  exact ⟨1, -t, by linear_combination ht⟩

/-- `gcd(c d, 6) = 1` (PROVED). -/
theorem k5_hcd6 (h : K5Shape N F e c d) : Int.gcd ((c : ℤ) * (d : ℤ)) 6 = 1 := by
  rw [h.d_eq, ← Int.isCoprime_iff_gcd_eq_one]
  obtain ⟨k, -, hc, -, -⟩ := h.exists_k
  obtain ⟨Nodd, -, -, hc', -⟩ := h.2
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by have := h.two_le; omega⟩
  have h6 : (c : ℤ) = 1 + 6 * (2 ^ e' * Nodd * F) := by
    rw [hc']
    push_cast
    ring
  have hcop : IsCoprime (c : ℤ) 6 := ⟨1, -(2 ^ e' * Nodd * F : ℤ), by rw [h6]; ring⟩
  exact hcop.mul_left hcop

/-- `c² ≠ 1` (PROVED: `c > 1`). -/
theorem k5_hc2 (h : K5Shape N F e c d) : (c : ℤ) ^ 2 ≠ 1 := by
  obtain ⟨k, hk, hc, -, -⟩ := h.exists_k
  have hk1 : 1 ≤ k := by
    obtain ⟨r, hr⟩ := hk
    omega
  have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hc2 : 2 ≤ c := by rw [hc]; nlinarith
  have : (2 : ℤ) ≤ c := by exact_mod_cast hc2
  nlinarith

/-- `d² ≠ 1` (PROVED). -/
theorem k5_hd2 (h : K5Shape N F e c d) : (d : ℤ) ^ 2 ≠ 1 := by
  rw [h.d_eq]
  exact k5_hc2 h

/-- **`prime(c d) ∩ prime(2DN) = ∅`** (PROVED) when `D ∣ 4|h|` and `|h| ∣ F`. -/
theorem k5_hcdS (h : K5Shape N F e c d) {D : ℕ} {hpar : ℤ} (hD : D ∣ 4 * hpar.natAbs)
    (hF : hpar.natAbs ∣ F) :
    Disjoint ((c : ℤ) * (d : ℤ)).natAbs.primeFactors (2 * D * N).primeFactors := by
  obtain ⟨k, -, hc, hN, hFk⟩ := h.exists_k
  have he := h.two_le
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hpp := Nat.prime_of_mem_primeFactors hp1
  have hpc : p ∣ c := by
    have hd1 := Nat.dvd_of_mem_primeFactors hp1
    rw [h.d_eq, Int.natAbs_mul, Int.natAbs_natCast] at hd1
    rcases (Nat.Prime.dvd_mul hpp).mp hd1 with h1 | h1 <;> exact h1
  -- `p` divides `c − 1 = 2^e k`
  have hpk : p ∣ 2 ^ e * k := by
    have hd2 := Nat.dvd_of_mem_primeFactors hp2
    have h2 : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    rcases (Nat.Prime.dvd_mul hpp).mp hd2 with h12 | hpN
    · rcases (Nat.Prime.dvd_mul hpp).mp h12 with hp2' | hpD
      · exact (hp2'.trans h2).trans (dvd_mul_right _ _)
      · rcases (Nat.Prime.dvd_mul hpp).mp (hpD.trans hD) with h4 | hph
        · have h4' : p ∣ 2 ^ 2 := by norm_num; exact h4
          exact ((hpp.dvd_of_dvd_pow h4').trans h2).trans (dvd_mul_right _ _)
        · exact (hph.trans (hF.trans hFk)).trans (dvd_mul_left _ _)
    · exact hpN.trans hN
  have h1 : p ∣ 1 := by
    have : c = 1 + 2 ^ e * k := hc
    have hsum : p ∣ 1 + 2 ^ e * k := this ▸ hpc
    exact (Nat.dvd_add_right hpk).mp (by rw [add_comm] at hsum; exact hsum)
  exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)

end K5

/-- **`hBF` is satisfiable uniformly** (PROVED): `F_E` is fixed before the family, so with
`BF := |v₂ F_E(0)|` every constituent's `F_E(0)` satisfies the bound. -/
theorem hBF_of_eq {FE FE0 : ℚ_[2]} {BF : ℤ} (hB : BF = |FE.valuation|) (h : FE0 = FE) :
    |FE0.valuation| ≤ BF := by
  rw [h, hB]

end ZInQ.Manuscript.RC.Even.ExpStar
