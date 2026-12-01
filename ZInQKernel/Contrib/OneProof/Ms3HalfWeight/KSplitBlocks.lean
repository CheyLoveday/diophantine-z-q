import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.EvenForms
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Unary

/-!
# The half-integral blocks of the singleton form (discharge of `HalfIntegralBlocks`)

Manuscript tex 10336–10366, with tex 9500–9548, 9618–9625, 9757–9760. At a fresh good prime `p`:
`B = B_{p} = (U_p − η(p) V_p) g / 2`, `Θ₁ = ∑_{(m,M)=1} η(m) m q^{m²}`, `Θ_{p} = V_p Θ₁`.
"For this positive-twist source `ψ/η = χ₋₁` and `i = 0`. The half-integral-weight characters of
`B` and `Θ_{p}` are therefore both `ψ(p/·) = η(−p/·)`."

* `Θ₁` is the unary series of the odd character `ψ₁ = η · 1_{(·, M) = 1}` (`exists_unary`, from
  the printed leaf `ShimuraUnaryTheta`), of character `ψ₁ χ₋₄`, which equals the character `ψ` of
  the source on the units (`hψη`: `η = ψ · (−1/·)`, and `(−1/·) = χ₋₄` on odd integers).
* `B` is `½ (U_p − η(p) V_p) g` (`Wt32.top`), `Θ_{p} = V_p Θ₁` (`Wt32.V`), both of character
  `ψ (p/·)` at level `4 N₁ p`, `p ∤ 4 N₁`.

PROVED here from `ThetaMultiplierLaw` and `ShimuraUnaryTheta` (printed leaves).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource)
open ZInQ.Manuscript.RC.KSplitSeed (evenCoeff)
open ZInQ.Manuscript.RC.Ms2Constituents (HasQExp ThreeHalvesForm)
open ZInQ.Manuscript.RC.Ms2Constituents.KSplit (HalfIntegralBlocks)

section KSplit

variable {ℓ : ℕ}
  {C : ZInQ.Manuscript.RC.Even.CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {k : ℤ} {hk : k < 0} {S : Finset ℕ}

/-- `kronecker (−1) x = (−1/x)` at odd `x`. -/
theorem ksb_kron_neg_one_odd {x : ℕ} (hx : Odd x) :
    ZInQ.Manuscript.RC.PrintsAnalytic.kronecker (-1) x = jacobiSym (-1) x := by
  unfold ZInQ.Manuscript.RC.PrintsAnalytic.kronecker
  have h0 : x.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by rw [Nat.odd_iff] at hx; omega)
  rw [h0, pow_zero, one_mul, pow_zero, Nat.div_one]

theorem ksb_chi4_sq_odd {x : ℕ} (hx : Odd x) : ((ZMod.χ₄ (x : ZMod 4) : ℤ) : ℂ) ^ 2 = 1 := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hx) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h]; simp
  · rw [ZMod.χ₄_nat_three_mod_four h]; simp

theorem ksb_coprime_of_primes_dvd {r A M : ℕ} (hAM : ∀ q, q.Prime → q ∣ A → q ∣ M)
    (hr : r.Coprime M) : r.Coprime A :=
  Nat.coprime_of_dvd fun k hk hkr hkA => by
    have h := Nat.dvd_gcd hkr (hAM k hk hkA)
    rw [Nat.Coprime.gcd_eq_one hr] at h
    exact hk.not_dvd_one h

/-- The unary series `∑_{(m,M)=1} η(m) m q^{m²}` is the unary series of `η` raised to level `AM`,
when every prime of the level `A` of `η` divides `M`. -/
theorem ksb_unaryTheta_one {A M : ℕ} [NeZero (A * M)] (η : DirichletCharacter ℂ A)
    (hAM : ∀ q, q.Prime → q ∣ A → q ∣ M) :
    ZInQ.Manuscript.RC.KSplit.unaryTheta (fun n : ℕ => η n) M 1 =
      unaryCoeffs (DirichletCharacter.changeLevel (dvd_mul_right A M) η) := by
  funext n
  simp only [ZInQ.Manuscript.RC.KSplit.unaryTheta, one_mul]
  by_cases h : IsSquare n ∧ n ≠ 0
  · obtain ⟨⟨r, hr⟩, hn0⟩ := h
    have hsq : Nat.sqrt n = r := by rw [hr]; exact Nat.sqrt_eq r
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp at hr; exact absurd hr hn0
      · exact h
    have hsqr : IsSquare n := ⟨r, hr⟩
    simp only [unaryCoeffs, hsqr, hn0, ne_eq, not_false_eq_true, and_self, ite_true]
    rw [hsq]
    by_cases hc : r.Coprime M
    · have hrA : r.Coprime (A * M) := Nat.Coprime.mul_right (ksb_coprime_of_primes_dvd hAM hc) hc
      rw [changeLevel_apply_natCast_of_coprime η _ r hrA]
      rw [Finset.sum_eq_single r]
      · intro m hm hmr
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        exfalso; apply hmr
        exact Nat.pow_left_injective (by norm_num) (show m ^ 2 = r ^ 2 by rw [hm.2.2.2, hr]; ring)
      · intro hnot; exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hr0, hc, by rw [hr]; ring⟩
        rw [hr]; nlinarith
    · have hnu : ¬ IsUnit ((r : ℕ) : ZMod (A * M)) := by
        rw [ZMod.isUnit_iff_coprime]; intro h; exact hc (Nat.Coprime.coprime_mul_left_right h)
      rw [MulChar.map_nonunit _ hnu, zero_mul]
      apply Finset.sum_eq_zero
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exfalso
      have : m = r :=
        Nat.pow_left_injective (by norm_num) (show m ^ 2 = r ^ 2 by rw [hm.2.2.2, hr]; ring)
      exact hc (this ▸ hm.2.2.1)
  · simp only [unaryCoeffs, h, ite_false]
    apply Finset.sum_eq_zero
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    exfalso; apply h
    exact ⟨⟨m, by rw [← hm.2.2.2]; ring⟩, by rw [← hm.2.2.2]; exact pow_ne_zero 2 hm.2.1.ne'⟩

/-- The unary series at `J = p` is `V_p` of the one at `J = 1`. -/
theorem ksb_unaryTheta_p (η : ℕ → ℂ) (M p : ℕ) (hp : 0 < p) :
    ZInQ.Manuscript.RC.KSplit.unaryTheta η M p =
      degenC (ZInQ.Manuscript.RC.KSplit.unaryTheta η M 1) p := by
  funext n
  simp only [ZInQ.Manuscript.RC.KSplit.unaryTheta, degenC, one_mul]
  split_ifs with h
  · obtain ⟨n', rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hp]
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h4' : m ^ 2 = n' := Nat.eq_of_mul_eq_mul_left hp h4
      exact ⟨by nlinarith, h2, h3, h4'⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨?_, h2, h3, by rw [h4]⟩
      nlinarith
  · apply Finset.sum_eq_zero
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    exact absurd ⟨m ^ 2, hm.2.2.2.symm⟩ h

/-- **`HalfIntegralBlocks` is PROVED** at every prime `p ∉ S` prime to `M`, when every prime of
`S` divides `M ≠ 0` (for the consumer, `M = m₂` with `m₂.primeFactors = S`). -/
theorem halfIntegralBlocks_of_leaves (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (G : GenuineEvenSource C hk S) {M p : ℕ} (hM : M ≠ 0) (hSM : ∀ q ∈ S, q ∣ M)
    (hp : p.Prime) (hpS : p ∉ S) (hpM : p.Coprime M) :
    Nonempty (HalfIntegralBlocks G M p) := by
  obtain ⟨src⟩ := nonempty_evenSourceWt32 hθ G
  have : NeZero src.N := src.ne
  have hp2 : p ≠ 2 := fun h => hpS (h ▸ two_mem_S G)
  have hp0 : p ≠ 0 := hp.ne_zero
  have : NeZero p := ⟨hp0⟩
  have hNP0 : G.P.N ≠ 0 := by
    intro h
    have h' := src.hPN
    rw [h, zero_dvd_iff] at h'
    exact (Nat.mul_ne_zero (by norm_num) (NeZero.ne src.N)) h'
  have hAM : ∀ q, q.Prime → q ∣ G.P.N → q ∣ M := fun q hq hqd => hSM q (G.P.hNS q hq hqd)
  have hR0 : G.P.N * M ≠ 0 := Nat.mul_ne_zero hNP0 hM
  have : NeZero (G.P.N * M) := ⟨hR0⟩
  -- the source character is even
  have hψm1 : G.P.ψ (-1) = 1 := by
    have h1 := src.char (-1)
    rw [Units.val_neg, Units.val_one, src.f.even] at h1
    rw [h1]
    congr 1
    have := map_neg (ZMod.castHom src.hPN (ZMod G.P.N)) 1
    rw [map_one, ZMod.castHom_apply] at this
    exact this.symm
  -- hence `η` is odd
  have hηm1 : G.P.η (-1) = -1 := by
    have hN4 := G.P.hN
    have hN1 : 1 ≤ G.P.N := Nat.one_le_iff_ne_zero.mpr hNP0
    have hcop : (G.P.N - 1).Coprime G.P.N := by
      have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (G.P.N - 1))
      rwa [Nat.sub_add_cancel hN1] at h
    have h := G.P.hψη (G.P.N - 1) hcop
    have hc : ((G.P.N - 1 : ℕ) : ZMod G.P.N) = -1 := by
      rw [Nat.cast_sub hN1, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hc, hψm1, one_mul] at h
    rw [h]
    have hodd : Odd (G.P.N - 1) := by obtain ⟨k, hk⟩ := hN4; rw [Nat.odd_iff]; omega
    have h3 : (G.P.N - 1) % 4 = 3 := by obtain ⟨k, hk⟩ := hN4; omega
    rw [ksb_kron_neg_one_odd hodd, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four h3]
    simp
  -- the unary character `ψ₁ = η` at level `N M`, odd
  set ψ₁ : DirichletCharacter ℂ (G.P.N * M) :=
    DirichletCharacter.changeLevel (dvd_mul_right G.P.N M) G.P.η with hψ₁
  have hψ₁odd : ψ₁.Odd := by
    show ψ₁ (-1) = -1
    rw [hψ₁, changeLevel_apply_neg_one, hηm1]
  obtain ⟨Θ₁, hΘ₁⟩ := exists_unary hU (G.P.N * M) ψ₁ hψ₁odd
  -- the common level `N₁`
  set N₁ := src.N * (G.P.N * M) ^ 2 with hN₁def
  have hN₁0 : N₁ ≠ 0 := Nat.mul_ne_zero (NeZero.ne _) (pow_ne_zero _ hR0)
  have : NeZero N₁ := ⟨hN₁0⟩
  have hRN : (G.P.N * M) ^ 2 ∣ N₁ := dvd_mul_left _ _
  have hsN : src.N ∣ N₁ := dvd_mul_right _ _
  set ψ₀ : DirichletCharacter ℂ (4 * N₁) := DirichletCharacter.changeLevel
    (Nat.mul_dvd_mul_left 4 hRN)
    (DirichletCharacter.changeLevel (dvd_four_mul_sq (G.P.N * M)) ψ₁ *
      DirichletCharacter.changeLevel (four_dvd_four_mul ((G.P.N * M) ^ 2)) chiM4) with hψ₀
  have hchar : DirichletCharacter.changeLevel (Nat.mul_dvd_mul_left 4 hsN) src.ψ = ψ₀ := by
    apply MulChar.ext
    intro u
    set x := (u : ZMod (4 * N₁)).val with hx
    have hxcop : x.Coprime (4 * N₁) := ZMod.val_coe_unit_coprime u
    have hxo : Odd x := unit_val_odd u
    have hux : (u : ZMod (4 * N₁)) = (x : ZMod (4 * N₁)) := (ZMod.natCast_zmod_val _).symm
    rw [hux, hψ₀, changeLevel_apply_natCast_of_coprime _ _ x hxcop,
      changeLevel_apply_natCast_of_coprime _ _ x hxcop]
    have hx1 : x.Coprime (4 * src.N) := hxcop.coprime_dvd_right (Nat.mul_dvd_mul_left 4 hsN)
    have hx2 : x.Coprime (4 * (G.P.N * M) ^ 2) :=
      hxcop.coprime_dvd_right (Nat.mul_dvd_mul_left 4 hRN)
    have hxR : x.Coprime (G.P.N * M) := hx2.coprime_dvd_right (dvd_four_mul_sq _)
    have hxP : x.Coprime G.P.N := hxR.coprime_dvd_right (dvd_mul_right _ _)
    have e1 := src.char (ZMod.unitOfCoprime x hx1)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast src.hPN] at e1
    rw [e1, MulChar.mul_apply, changeLevel_apply_natCast_of_coprime _ _ x hx2,
      changeLevel_apply_natCast_of_coprime _ _ x hx2, hψ₁,
      changeLevel_apply_natCast_of_coprime _ _ x hxR, G.P.hψη x hxP, ksb_kron_neg_one_odd hxo,
      jacobiSym.at_neg_one hxo]
    simp only [chiM4, MulChar.ringHomComp_apply, eq_intCast]
    rw [mul_assoc, ← sq, ksb_chi4_sq_odd hxo, mul_one]
  let g₁ : Wt32 N₁ ψ₀ := (src.f.levelRaise hsN).ofEq hchar
  let Θr : Wt32 N₁ ψ₀ := Θ₁.levelRaise hRN
  have hN0 : N₁ * p ≠ 0 := Nat.mul_ne_zero hN₁0 hp0
  have : NeZero (N₁ * p) := ⟨hN0⟩
  have hpN₁ : ¬ p ∣ 4 * N₁ := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h4 | h'
    · have h4' : p ∣ 2 ^ 2 := by norm_num; exact h4
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h4'))
    · rcases (Nat.Prime.dvd_mul hp).1 h' with hs | hR
      · exact hpS (src.levelS p hp (dvd_mul_of_dvd_right hs 4))
      · have hR' := hp.dvd_of_dvd_pow hR
        rcases (Nat.Prime.dvd_mul hp).1 hR' with hP | hMM
        · exact hpS (G.P.hNS p hp hP)
        · exact (Nat.Prime.coprime_iff_not_dvd hp).1 hpM hMM
  have hdiv : 4 * (N₁ * p) / p = 4 * N₁ := by
    rw [show 4 * (N₁ * p) = p * (4 * N₁) by ring]
    exact Nat.mul_div_cancel_left _ hp.pos
  refine ⟨{
    N := N₁ * p
    N₁ := N₁
    hN₁ := lvl_left N₁ p
    p_dvd := Dvd.intro_left (4 * N₁) (by ring)
    p_sq := ?_
    p_N₁ := hpN₁
    ψ₀ := ψ₀
    κ := DirichletCharacter.changeLevel (lvl_right N₁ p) (jacChar p)
    κ_frob := ?_
    κ_quad := ?_
    formB := ((g₁.top p (G.P.η p)).smul (1 / 2)).toThreeHalves hθ
    formOne := Θr.toThreeHalves hθ
    formP := (Θr.V p).toThreeHalves hθ
    expB := ?_
    expOne := ?_
    expP := ?_ }⟩
  · intro h
    apply hpN₁
    apply Nat.dvd_of_mul_dvd_mul_right hp.pos
    rw [← pow_two]
    rw [show 4 * N₁ * p = 4 * (N₁ * p) by ring]
    exact h
  · intro q hq hq2 hqd
    have hqcop : q.Coprime (4 * (N₁ * p)) :=
      (Nat.Prime.coprime_iff_not_dvd hq).2 (fun h => hqd (dvd_mul_of_dvd_left h p))
    rw [changeLevel_apply_natCast_of_coprime _ _ q hqcop]
    have hq4p : q.Coprime (4 * p) := hqcop.coprime_dvd_right (lvl_right N₁ p)
    have hic : IsCoprime (q : ℤ) (4 * (p : ℤ)) := by
      have := Nat.isCoprime_iff_coprime.mpr hq4p
      push_cast at this; exact this
    have hj := jacChar_apply p (q : ℤ) (by exact_mod_cast hq.pos) hic
    rw [Int.cast_natCast, Int.toNat_natCast] at hj
    rw [hj, @jacobiSym.legendreSym.to_jacobiSym q ⟨hq⟩]
  · intro u hu
    have hne : NeZero (4 * (N₁ * p) / p) := ⟨by rw [hdiv]; exact Nat.mul_ne_zero (by norm_num) hN₁0⟩
    have hval : (u : ZMod (4 * (N₁ * p))).val % (4 * N₁) = 1 := by
      have := congrArg ZMod.val hu
      rw [val_cast_mod] at this
      rw [← hdiv, this, ZMod.val_one'']
      rw [hdiv]; intro h1
      have : 4 ∣ 1 := h1 ▸ dvd_mul_right 4 N₁
      omega
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    have hu' : IsUnit ((u : ZMod (4 * (N₁ * p))).cast : ZMod (4 * p)) :=
      (Units.map (ZMod.castHom (lvl_right N₁ p) (ZMod (4 * p))).toMonoidHom u).isUnit
    have hxo : Odd (u : ZMod (4 * (N₁ * p))).val := unit_val_odd u
    rw [jacChar_of_isUnit p _ hu', val_cast_mod]
    rw [jac_val_congr p ((u : ZMod (4 * (N₁ * p))).val % (4 * p)) (u : ZMod (4 * (N₁ * p))).val ?_
      hxo (Nat.mod_mod _ _)]
    · have h4 : (u : ZMod (4 * (N₁ * p))).val % 4 = 1 := by
        rw [← Nat.mod_mod_of_dvd _ (dvd_mul_right 4 N₁), hval]
      rw [jacobiSym.quadratic_reciprocity_one_mod_four h4 (hp.odd_of_ne_two hp2)]
    · have hd : 2 ∣ 4 * p := ⟨2 * p, by ring⟩
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ hd, ← Nat.odd_iff]; exact hxo
  · rw [hasQExp_iff]
    have hB := (Wt32.top_hasQSeries p (G.P.η p) g₁ src.hq).smul (1 / 2 : ℂ)
    have e : ZInQ.Manuscript.RC.KSplit.Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p =
        (1 / 2 : ℂ) • topC p (G.P.η p) (evenCoeff G) := by
      funext n
      simp only [ZInQ.Manuscript.RC.KSplit.Bp, topC, degenC, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]; exact hB
  · rw [hasQExp_iff, ksb_unaryTheta_one G.P.η hAM]
    exact hΘ₁
  · rw [hasQExp_iff, ksb_unaryTheta_p _ M p hp.pos, ksb_unaryTheta_one G.P.η hAM]
    exact hΘ₁.vOp p

end KSplit

end ZInQ.Contrib.OneProof.Ms3HalfWeight
