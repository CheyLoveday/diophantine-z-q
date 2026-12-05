import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.KSplitBlocks
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3HalfWeight_EvenForms

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3HalfWeight.KSplitBlocks` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC)
open ZInQ.Manuscript.RC.KSplitSeed (evenCoeffNC)
open ZInQ.Manuscript.RC.Ms2Constituents (HasQExp ThreeHalvesForm)
open ZInQ.Manuscript.RC.Ms2Constituents.KSplit (HalfIntegralBlocksNC)
section KSplit

variable {ℓ : ℕ}
  {C : ZInQ.Manuscript.RC.Even.CentralNormalizationNC (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {k : ℤ} {hk : k < 0} {S : Finset ℕ}
/-- **`HalfIntegralBlocksNC` is PROVED** at every prime `p ∉ S` prime to `M`, when every prime of
`S` divides `M ≠ 0` (for the consumer, `M = m₂` with `m₂.primeFactors = S`). -/
theorem halfIntegralBlocks_of_leavesNC (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (G : GenuineEvenSourceNC C hk S) {M p : ℕ} (hM : M ≠ 0) (hSM : ∀ q ∈ S, q ∣ M)
    (hp : p.Prime) (hpS : p ∉ S) (hpM : p.Coprime M) :
    Nonempty (HalfIntegralBlocksNC G M p) := by
  obtain ⟨src⟩ := nonempty_evenSourceWt32NC hθ G
  have : NeZero src.N := src.ne
  have hp2 : p ≠ 2 := fun h => hpS (h ▸ two_mem_SNC G)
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
    have e : ZInQ.Manuscript.RC.KSplit.Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p =
        (1 / 2 : ℂ) • topC p (G.P.η p) (evenCoeffNC G) := by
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
