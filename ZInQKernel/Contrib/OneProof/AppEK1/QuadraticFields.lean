import ZInQKernel.Contrib.OneProof.AppEK1.CyclotomicFields

/-!
# Quadratic fields inside `ℚ_S`: `√h ∈ ℚ(ζ_{4|h|})` and the conductor of `χ_h`

For a nonzero integer `h`, a square root of `h` is an integral polynomial in a primitive
`4|h|`-th root of unity: `√2 = ζ_8 + ζ_8⁻¹`, `√(-1) = ζ_4`, and for an odd prime `p`,
`√(±p) = g` is the quadratic Gauss sum `g = Σ_a (a/p) ζ_p^a`, with `g² = (-1/p) p` (Mathlib's
`gaussSum_sq`). Consequently (`ker_cycS_le_ker_quadChar`):

> for `4|h| ∣ m`, every `σ ∈ G_{ℚ,S}` acting trivially on the `m`-th roots of unity fixes `√h`,
> i.e. the quadratic character `χ_h` of `G_{ℚ,S}` (`quadChar`) is trivial on `ker(cycS_m)`.

This is the Galois form of "the conductor of `χ_h` divides `4|h|`". With the results of
`CyclotomicFields` it gives the square roots inside `ℚ_S` as soon as `S` contains `2` and the
primes of `h` (`sqrtS`, `quadCharS`).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex (GKS)
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.RankCounts

/-! ### Square roots of integers as polynomials in roots of unity -/

section Sqrt

variable {F : Type} [Field F]

/-- `(ζ_8 + ζ_8⁷)² = 2`. -/
theorem exists_sq_eq_two_of_isPrimitiveRoot_eight {ζ : F} (hζ : IsPrimitiveRoot ζ 8) :
    ∃ x ∈ Subring.closure ({ζ} : Set F), x ^ 2 = 2 := by
  have h8 : ζ ^ 8 = 1 := hζ.pow_eq_one
  have h4 : ζ ^ 4 = -1 := by
    have hne : ζ ^ 4 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have : ζ ^ 4 * ζ ^ 4 = 1 := by rw [← pow_add]; exact h8
    rcases mul_self_eq_one_iff.mp this with h' | h'
    · exact absurd h' hne
    · exact h'
  refine ⟨ζ + ζ ^ 7, Subring.add_mem _ (Subring.subset_closure (Set.mem_singleton ζ))
    (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton ζ)) _), ?_⟩
  linear_combination (2 + ζ ^ 6) * h8 + ζ ^ 2 * h4

variable [CharZero F]

/-- **The quadratic Gauss sum**: for an odd prime `p` and a primitive `4p`-th root of unity `ζ`,
some element of `ℤ[ζ]` squares to `p` (`g` or `ζ^p g`, with `g² = (-1/p) p`). -/
theorem exists_sq_eq_oddPrime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (4 * p)) :
    ∃ x ∈ Subring.closure ({ζ} : Set F), x ^ 2 = p := by
  classical
  have hp0 : 0 < 4 * p := by have := (Fact.out : p.Prime).pos; omega
  have hζp : IsPrimitiveRoot (ζ ^ 4) p := hζ.pow hp0 rfl
  have hi : IsPrimitiveRoot (ζ ^ p) 4 := hζ.pow hp0 (mul_comm _ _)
  have hi2 : (ζ ^ p) ^ 2 = -1 := by
    have h := hi.pow_eq_one
    have hne : (ζ ^ p) ^ 2 ≠ 1 := hi.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have : (ζ ^ p) ^ 2 * (ζ ^ p) ^ 2 = 1 := by rw [← pow_add]; exact h
    rcases mul_self_eq_one_iff.mp this with h' | h'
    · exact absurd h' hne
    · exact h'
  let χ : MulChar (ZMod p) F := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F)
  let ψ : AddChar (ZMod p) F := AddChar.zmodChar p hζp.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζp
  have hχ1 : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp
      (quadraticChar_ne_one (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2))
    intro h
    apply ha
    have := congrArg (fun φ : MulChar (ZMod p) F => φ a) h
    simp only [χ, MulChar.ringHomComp_apply, MulChar.one_apply_coe] at this
    rw [eq_intCast] at this
    exact_mod_cast this
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hg := gaussSum_sq hχ1 hχ2 hψ
  have hgmem : gaussSum χ ψ ∈ Subring.closure ({ζ} : Set F) := by
    refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ ?_ ?_
    · simp only [χ, MulChar.ringHomComp_apply]
      exact intCast_mem _ _
    · simp only [ψ, AddChar.zmodChar_apply]
      exact Subring.pow_mem _
        (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton ζ)) _) _
  rcases quadraticChar_dichotomy (F := ZMod p)
      (neg_ne_zero.mpr one_ne_zero : ((-1 : ZMod p)) ≠ 0) with h | h
  · refine ⟨gaussSum χ ψ, hgmem, ?_⟩
    rw [hg]; simp [χ, h]
  · refine ⟨ζ ^ p * gaussSum χ ψ, Subring.mul_mem _
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton ζ)) _) hgmem, ?_⟩
    rw [mul_pow, hg, hi2]; simp [χ, h]

/-- For a prime `p` and a primitive `4p`-th root `ζ`, some element of `ℤ[ζ]` squares to `p`. -/
theorem exists_sq_eq_prime {p : ℕ} (hp : p.Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ (4 * p)) :
    ∃ x ∈ Subring.closure ({ζ} : Set F), x ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨x, hx, hx2⟩ := exists_sq_eq_two_of_isPrimitiveRoot_eight (ζ := ζ) hζ
    exact ⟨x, hx, by rw [hx2]; norm_num⟩
  · exact exists_sq_eq_oddPrime hp2 hζ

omit [CharZero F] in
theorem closure_pow_le_closure (ζ : F) (k : ℕ) :
    Subring.closure ({ζ ^ k} : Set F) ≤ Subring.closure ({ζ} : Set F) := by
  rw [Subring.closure_le, Set.singleton_subset_iff]
  exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton ζ)) _

/-- A natural number whose primes divide `M` has a square root in `ℤ[ζ_{4M}]`. -/
theorem exists_sq_eq_nat {M : ℕ} (hM : M ≠ 0) {ζ : F} (hζ : IsPrimitiveRoot ζ (4 * M)) (n : ℕ)
    (hn : ∀ p, p.Prime → p ∣ n → p ∣ M) :
    ∃ x ∈ Subring.closure ({ζ} : Set F), x ^ 2 = n := by
  induction n using Nat.recOnMul with
  | zero => exact ⟨0, Subring.zero_mem _, by simp⟩
  | one => exact ⟨1, Subring.one_mem _, by simp⟩
  | prime p hp =>
    obtain ⟨k, hk⟩ := hn p hp dvd_rfl
    have h4 : 0 < 4 * M := by omega
    have hζ' : IsPrimitiveRoot (ζ ^ k) (4 * p) := hζ.pow h4 (by rw [hk]; ring)
    obtain ⟨x, hx, hx2⟩ := exists_sq_eq_prime hp hζ'
    exact ⟨x, closure_pow_le_closure ζ k hx, hx2⟩
  | mul a b ha hb =>
    obtain ⟨x, hx, hx2⟩ := ha fun p hp hpa => hn p hp (dvd_mul_of_dvd_left hpa b)
    obtain ⟨y, hy, hy2⟩ := hb fun p hp hpb => hn p hp (dvd_mul_of_dvd_right hpb a)
    exact ⟨x * y, Subring.mul_mem _ hx hy, by rw [mul_pow, hx2, hy2]; push_cast; ring⟩

/-- **A square root of a nonzero integer `h` lies in `ℤ[ζ_{4|h|}]`.** -/
theorem exists_sq_eq_int {h : ℤ} (hh : h ≠ 0) {ζ : F} (hζ : IsPrimitiveRoot ζ (4 * h.natAbs)) :
    ∃ x ∈ Subring.closure ({ζ} : Set F), x ^ 2 = h := by
  have hM : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
  obtain ⟨y, hy, hy2⟩ := exists_sq_eq_nat hM hζ h.natAbs fun p _ hp => hp
  have h4 : 0 < 4 * h.natAbs := by omega
  have hi : IsPrimitiveRoot (ζ ^ (2 * h.natAbs)) 2 := hζ.pow h4 (by ring)
  have hi2 : ζ ^ (2 * h.natAbs) = -1 := hi.eq_neg_one_of_two_right
  generalize hn : h.natAbs = n at hy2 hi2
  rcases Int.natAbs_eq h with he | he
  · rw [hn] at he
    exact ⟨y, hy, by rw [hy2, he]; push_cast; rfl⟩
  · rw [hn] at he
    refine ⟨ζ ^ n * y, Subring.mul_mem _
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton ζ)) _) hy, ?_⟩
    rw [mul_pow, hy2, ← pow_mul, mul_comm n 2, hi2, he]
    push_cast; ring

omit [CharZero F] in
/-- A ring map fixing `ζ` fixes `ℤ[ζ]`. -/
theorem apply_eq_self_of_mem_closure (σ : F →+* F) {ζ : F} (hσ : σ ζ = ζ)
    {x : F} (hx : x ∈ Subring.closure ({ζ} : Set F)) : σ x = x := by
  have : Subring.closure ({ζ} : Set F) ≤ σ.eqLocus (RingHom.id F) := by
    rw [Subring.closure_le, Set.singleton_subset_iff]
    exact hσ
  exact this hx

end Sqrt

/-! ### The conductor of `χ_h` on `G_{ℚ,S}` -/

section Conductor

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))}

/-- An element of `ker(cycS_m)` fixes every `m`-th root of unity of `ℚ_S`. -/
theorem galS_eq_self_of_mem_ker_cycS {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m)
    {σ : GKS ℚ S} (hσ : σ ∈ (cycS μ).ker) {ζ : KS ℚ S} (hζ : ζ ^ m = 1) :
    galS ℚ S σ ζ = ζ := by
  rw [cycS_spec μ σ hζ, MonoidHom.mem_ker.mp hσ, Units.val_one]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hm1 : m = 1 := by have := NeZero.ne m; omega
    subst hm1
    rw [pow_one] at hζ
    rw [hζ, one_pow]
  · have : Fact (1 < m) := ⟨hm⟩
    rw [ZMod.val_one, pow_one]

/-- A primitive `d`-th root of unity in `ℚ_S` from one of order `m`, `d ∣ m`. -/
theorem hasRootsOfUnity_of_dvd {m d : ℕ} [NeZero m] (h : d ∣ m) (μ : HasRootsOfUnity ℚ S m) :
    HasRootsOfUnity ℚ S d := by
  obtain ⟨ζ, hζ⟩ := μ
  obtain ⟨k, hk⟩ := h
  exact ⟨ζ ^ k, hζ.pow (Nat.pos_of_ne_zero (NeZero.ne m)) (by rw [hk, mul_comm])⟩

/-- **The conductor of `χ_h` divides `4|h|`, Galois form**: if `s ∈ ℚ_S` is a square root of the
nonzero integer `h` and `4|h| ∣ m`, then every `σ ∈ ker(cycS_m)` fixes `s`. -/
theorem galS_sqrt_eq_self {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m) {h : ℤ} (hh : h ≠ 0)
    (hm : 4 * h.natAbs ∣ m) {s : KS ℚ S} (hs : s ^ 2 = algebraMap ℚ (KS ℚ S) h)
    {σ : GKS ℚ S} (hσ : σ ∈ (cycS μ).ker) : galS ℚ S σ s = s := by
  obtain ⟨ζ, hζ⟩ := hasRootsOfUnity_of_dvd hm μ
  have hζm : ζ ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, pow_mul, hζ.pow_eq_one, one_pow]
  have hfix : galS ℚ S σ ζ = ζ := galS_eq_self_of_mem_ker_cycS μ hσ hζm
  obtain ⟨x, hx, hx2⟩ := exists_sq_eq_int hh hζ
  have hxfix : galS ℚ S σ x = x :=
    apply_eq_self_of_mem_closure ((galS ℚ S σ).toRingEquiv.toRingHom) hfix hx
  have hsx : s ^ 2 = x ^ 2 := by rw [hs, hx2]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsx with e | e
  · rw [e, hxfix]
  · rw [e, map_neg, hxfix]

/-- **`χ_h` is trivial on `ker(cycS_m)` for `4|h| ∣ m`**: the quadratic character of the square
root `s` of `h` factors through `(ℤ/m)ˣ`. -/
theorem ker_cycS_le_ker_quadChar {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m) {h : ℤ}
    (hh : h ≠ 0) (hm : 4 * h.natAbs ∣ m) (s : KS ℚ S) (hs : s ^ 2 = algebraMap ℚ (KS ℚ S) h)
    (hs0 : s ≠ 0) : (cycS μ).ker ≤ (quadChar s hs hs0).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  have := galS_sqrt_eq_self μ hh hm hs hσ
  simp [quadChar, this]

/-! ### Square roots inside `ℚ_S` -/

/-- **`√h ∈ ℚ_S`**, as an explicit element of `ℤ[ζ_{4|h|}]`, when `2` and the primes of `h` lie
in `S` (in the form `(4|h| : 𝓞 ℚ) ∈ v → v ∈ S`). -/
theorem exists_sqrtS {h : ℤ} (hh : h ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((4 * h.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) :
    ∃ s : KS ℚ S, s ^ 2 = algebraMap ℚ (KS ℚ S) h ∧ s ≠ 0 := by
  have : NeZero (4 * h.natAbs) := ⟨by have := Int.natAbs_ne_zero.mpr hh; omega⟩
  obtain ⟨x, -, hx2⟩ := exists_sq_eq_int hh (zetaS_spec hS)
  refine ⟨x, by rw [hx2]; simp, fun h0 => hh ?_⟩
  rw [h0, zero_pow two_ne_zero] at hx2
  exact_mod_cast hx2.symm

/-- A chosen square root of `h` in `ℚ_S`. -/
def sqrtS {h : ℤ} (hh : h ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((4 * h.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) :
    KS ℚ S :=
  (exists_sqrtS hh hS).choose

theorem sqrtS_sq {h : ℤ} (hh : h ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((4 * h.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) :
    sqrtS hh hS ^ 2 = algebraMap ℚ (KS ℚ S) h :=
  (exists_sqrtS hh hS).choose_spec.1

theorem sqrtS_ne_zero {h : ℤ} (hh : h ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((4 * h.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) :
    sqrtS hh hS ≠ 0 :=
  (exists_sqrtS hh hS).choose_spec.2

/-- **The quadratic character `χ_h` of `G_{ℚ,S}`**, from the square root `sqrtS`. -/
def quadCharS {h : ℤ} (hh : h ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 ℚ), ((4 * h.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) :
    GKS ℚ S →* ℤˣ :=
  quadChar (sqrtS hh hS) (sqrtS_sq hh hS) (sqrtS_ne_zero hh hS)

/-- `χ_h` does not depend on the choice of square root. -/
theorem quadChar_eq_of_sq_eq {h : ℤ} (s t : KS ℚ S) (hs : s ^ 2 = algebraMap ℚ (KS ℚ S) h)
    (hs0 : s ≠ 0) (ht : t ^ 2 = algebraMap ℚ (KS ℚ S) h) (ht0 : t ≠ 0) :
    quadChar s hs hs0 = quadChar t ht ht0 := by
  have hst : s ^ 2 = t ^ 2 := by rw [hs, ht]
  refine MonoidHom.ext fun σ => ?_
  have key : galS ℚ S σ s = s ↔ galS ℚ S σ t = t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hst with e | e
    · rw [e]
    · rw [e, map_neg, neg_inj]
  by_cases hσ : galS ℚ S σ s = s
  · simp [quadChar, hσ, key.mp hσ]
  · simp [quadChar, hσ, mt key.mpr hσ]

end Conductor

end ZInQ.Manuscript.AppEK1
