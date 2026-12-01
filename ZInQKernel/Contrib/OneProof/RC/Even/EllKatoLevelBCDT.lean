import ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge

/-!
# The level of the newform of `E_ℓ` is its conductor's prime support (`KatoLevelBCDT`)

For `ℓ` admissible, the newform of `E_ℓ` has level `ellNW hFE`
(`newform_level_eq_ellNW_badSet_adm`), whose primes are those of
`ellBadSet ℓ = {2, 3} ∪ primes(ℓ)`. Those are exactly the primes at which no integral model of `E_ℓ`
has a unit discriminant (`ellGoodAt_iff_not_mem_ellBadSet`): at `q ∉ ellBadSet ℓ` the model
`ecurveZ ℓ` has `q ∤ Δ = 2304 ℓ⁶`; at `q ∈ ellBadSet ℓ`, `v_q(2304 ℓ⁶) ∈ {8, 2, 6}` is not a
multiple of `12`, while an integral model `W` with `C • W = E_ℓ` has
`v_q(Δ(E_ℓ)) = v_q(Δ(W)) − 12 v_q(u)`.

`katoLevelBCDT_of_level` gives `KatoLevelBCDT W` for every newform representation `W` of `E_ℓ` whose
level is `ellNW hFE`.
-/

namespace ZInQ.Manuscript.RC.Even.LevelBCDT

open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.NewformLevel
open ZInQ.Manuscript.RC.Even.KatoLS

/-- `v_q(2304 ℓ⁶)` is not a multiple of `12` for `q ∈ {2, 3} ∪ primes(ℓ)`, `ℓ` squarefree and prime
to `6`. -/
theorem padicValRat_ecurve_Δ_not_dvd {ℓ : ℕ} (hAdm : Adm ℓ) {q : ℕ} (hq : q.Prime)
    (hbad : q ∈ ellBadSet ℓ) : ¬ (12 : ℤ) ∣ padicValRat q (((2304 : ℕ) : ℚ) * (ℓ : ℚ) ^ 6) := by
  obtain ⟨hℓ0, hℓsf, hℓ12⟩ := hAdm
  have : Fact q.Prime := ⟨hq⟩
  have hℓ0' : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ0.ne'
  rw [padicValRat.mul (by norm_num) (pow_ne_zero 6 hℓ0'), padicValRat.pow,
    padicValRat.of_nat, padicValRat.of_nat]
  have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
  have hval : padicValNat q 2304 = padicValNat q (2 ^ 8) + padicValNat q (3 ^ 2) := by
    rw [h2304, padicValNat.mul (by norm_num) (by norm_num)]
  simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Nat.mem_primeFactors] at hbad
  rcases hbad with (rfl | rfl) | ⟨-, hqℓ, -⟩
  · have h2ℓ : padicValNat 2 ℓ = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have h23 : padicValNat 2 (3 ^ 2) = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
    rw [hval, padicValNat.prime_pow, h23, h2ℓ]
    norm_num
  · have h3ℓ : padicValNat 3 ℓ = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have h32 : padicValNat 3 (2 ^ 8) = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
    rw [hval, padicValNat.prime_pow, h32, h3ℓ]
    norm_num
  · have hq2 : q ≠ 2 := by
      rintro rfl
      omega
    have hq3 : q ≠ 3 := by
      rintro rfl
      omega
    have hv : padicValNat q ℓ = 1 := by
      have h1 : 1 ≤ padicValNat q ℓ := one_le_padicValNat_of_dvd hℓ0.ne' hqℓ
      have h2 : padicValNat q ℓ < 2 := by
        by_contra hc
        have hdvd : q ^ 2 ∣ ℓ := (padicValNat_dvd_iff_le hℓ0.ne').mpr (by omega)
        have := hℓsf q (by rw [← pow_two]; exact hdvd)
        exact hq.one_lt.ne' (Nat.isUnit_iff.mp this)
      omega
    have h2' : padicValNat q (2 ^ 8) = 0 := padicValNat.eq_zero_of_not_dvd fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
    have h3' : padicValNat q (3 ^ 2) = 0 := padicValNat.eq_zero_of_not_dvd fun hd =>
      hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd))
    rw [hval, h2', h3', hv]
    norm_num

/-- **The good primes of `E_ℓ`**: `EllGoodAt (Ecurve ℓ) q` exactly when `q ∉ ellBadSet ℓ`. -/
theorem ellGoodAt_iff_not_mem_ellBadSet {ℓ : ℕ} (hAdm : Adm ℓ) {q : ℕ} (hq : q.Prime) :
    ZInQ.Contrib.K16KatoTwist.EllGoodAt (Ecurve ℓ) q ↔ q ∉ ellBadSet ℓ := by
  constructor
  · rintro ⟨Wz, C, hC, hqΔ⟩ hbad
    have hE : ((C • Wz.map (Int.castRingHom ℚ)).Δ : ℚ) = ((2304 : ℕ) : ℚ) * (ℓ : ℚ) ^ 6 := by
      rw [hC, ← ecurveZ_map ℓ, WeierstrassCurve.map_Δ, ecurveZ_Δ_eq]
      push_cast
      ring_nf
      simp
    rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ] at hE
    have : Fact q.Prime := ⟨hq⟩
    have hΔ0 : ((Wz.Δ : ℤ) : ℚ) ≠ 0 := by
      intro h0
      rw [eq_intCast, h0, mul_zero] at hE
      have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hAdm.1.ne'
      exact (mul_ne_zero (by norm_num) (pow_ne_zero 6 hℓ0)) hE.symm
    have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
    have hv := congrArg (padicValRat q) hE
    rw [padicValRat.mul (pow_ne_zero 12 hu) (by rwa [eq_intCast]), padicValRat.pow,
      eq_intCast, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hqΔ] at hv
    apply padicValRat_ecurve_Δ_not_dvd hAdm hq hbad
    rw [← hv]
    exact ⟨padicValRat q ((C.u⁻¹ : ℚˣ) : ℚ), by push_cast; ring⟩
  · intro hgood
    refine ⟨ecurveZ ℓ, 1, by rw [one_smul, ecurveZ_map], ?_⟩
    rw [ecurveZ_Δ_eq]
    intro hd
    have hq' : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have h2304 : (2304 : ℤ) = 2 ^ 8 * 3 ^ 2 := by norm_num
    rw [h2304] at hd
    apply hgood
    simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Nat.mem_primeFactors]
    rcases hq'.dvd_or_dvd hd with h | h
    · rcases hq'.dvd_or_dvd h with h | h
      · left; left
        have := Int.natCast_dvd_natCast.mp (hq'.dvd_of_dvd_pow h)
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
      · left; right
        have := Int.natCast_dvd_natCast.mp (hq'.dvd_of_dvd_pow h)
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this
    · right
      exact ⟨hq, Int.natCast_dvd_natCast.mp (hq'.dvd_of_dvd_pow h), hAdm.1.ne'⟩

/-- **`KatoLevelBCDT` for the newform of `E_ℓ`**: for `ℓ` admissible, every newform representation
`W` of `E_ℓ` of level `ellNW hFE` has `p ∣ W.N ↔ ¬ EllGoodAt (Ecurve ℓ) p` at every prime `p`. -/
theorem katoLevelBCDT_of_level
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)
    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)
    (serre1972Sec41Rem2Trace : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2)
    (tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (ℓ : ℕ) (hAdm : Adm ℓ) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve ℓ) N w)
    (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep (Ecurve ℓ)) (hW : W.N = ellNW hFE) :
    ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W := by
  obtain ⟨M, -, -, -, hiff, -, hMeq⟩ := newform_level_eq_ellNW_badSet_adm bcdtThmAPrinted
    ddtProp212a serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
    carayolThmAFrob ℓ hAdm hNFE hM94
  have hWM : W.N = M := hW.trans hMeq.symm
  intro p hp
  rw [hWM, hiff p hp, ellGoodAt_iff_not_mem_ellBadSet hAdm hp, not_not]

end ZInQ.Manuscript.RC.Even.LevelBCDT
