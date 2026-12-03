import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteA
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEKatoPeriodUniform

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteA` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
open scoped TensorProduct
namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoTwist TensorProduct

/-- **Route A** (PROVED from the named inputs): Kato 6.6 at an auxiliary twist `h₀` of the sign of `h`
(odd, squarefree, prime to `cd` and `ℓ`), whose `L`-series has an entire continuation `F` with
`F(1) ≠ 0`, read through the `L_S` reading and the anchor of `L`, gives
`Ω_per(sign h) = r · Ω^{sign h} · (1 or i)` with `r ∈ ℚ^×`. The period data `hper`, `hδ`, `heB` are
those of the node at the sign of `h`. -/
theorem routeA_period_of_twistNC {ℓ : ℕ} (hAdm : Adm ℓ) [(Ecurve ℓ).IsElliptic]
    {W : KatoNewformRep (Ecurve ℓ)} (hLev : KatoLevelBCDT W) {M : ℕ} [NeZero M]
    (Z : KatoZetaData W M) (hDR2 : KatoDeRhamFacts2 Z) (h66 : KatoThm6_6 Z)
    (hread : ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D),
      KatoLS.KatoLSReading Z (2 * D * W.N).primeFactors D χ)
    (L : CentralNormalizationNC (Ecurve ℓ))
    (c d : ℕ) (hcd6 : Int.gcd ((c : ℤ) * (d : ℤ)) 6 = 1) (hdN : Int.gcd (d : ℤ) W.N = 1)
    (hcN : (c : ℤ) ≡ 1 [ZMOD W.N]) (hdN' : (d : ℤ) ≡ 1 [ZMOD W.N])
    (hc2 : (c : ℤ) ^ 2 ≠ 1) (hd2 : (d : ℤ) ^ 2 ≠ 1)
    (h : ℤ) (bε : ℚ) (hbε : bε ≠ 0)
    (hper : pmPart Z (if 0 < h then 1 else -1) (Z.perf Z.f₀) =
      Z.Ωper (decide (0 < h)) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (hδ : pmPart Z (if 0 < h then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (heB : Z.eB (decide (0 < h)) ≠ 0)
    (h₀ : ℤ) (hsgn : 0 < h₀ ↔ 0 < h) (hodd : Odd h₀) (hsq : Squarefree h₀)
    (hcop : Nat.Coprime (c * d) h₀.natAbs) (hℓcop : Nat.Coprime ℓ h₀.natAbs)
    (F : ℂ → ℂ) (hF : IsLContinuation (qtwist (Ecurve ℓ) (h₀ : ℚ)) F) (hF1 : F 1 ≠ 0) :
    ∃ r : ℚ, r ≠ 0 ∧ Z.Ωper (decide (0 < h)) =
      (r : ℂ) * (((if 0 < h then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if 0 < h then 1 else Complex.I) := by
  classical
  have hh₀ : h₀ ≠ 0 := hsq.ne_zero
  have hD0 : 4 * h₀.natAbs ≠ 0 := mul_ne_zero four_ne_zero (Int.natAbs_ne_zero.mpr hh₀)
  have : NeZero (4 * h₀.natAbs) := ⟨hD0⟩
  obtain ⟨s, hs, hs2⟩ := gaussSqrt_exists_cyclotomicField hodd hsq
  obtain ⟨ι, hι⟩ := routeA_exists_iota (4 * h₀.natAbs)
  have hN0 : W.N ≠ 0 := KatoLS.level_ne_zero hAdm hLev
  have hWD : 2 * (4 * h₀.natAbs) * W.N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hD0) hN0
  have hSide : SideS W (4 * h₀.natAbs) (2 * (4 * h₀.natAbs) * W.N).primeFactors :=
    ⟨⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨4 * h₀.natAbs * W.N, by ring⟩, hWD⟩⟩,
      fun _ hq => Nat.prime_of_mem_primeFactors hq, Nat.primeFactors_mono ⟨2, by ring⟩ hWD⟩
  have hcdS := routeA_disjoint hcd6 hdN hcN hcop
  have hsign : cycQuadDirichlet (4 * h₀.natAbs) s hs ((h₀ : ℤ) : ℚ) hs2 (-1) =
      if 0 < h₀ then 1 else -1 := ZD.katoSignLink_cycQuad ι hs hh₀ hs2
  have hif : (if 0 < h₀ then (1 : ℂ) else -1) = if 0 < h then 1 else -1 := by
    by_cases h1 : 0 < h₀
    · rw [ite_eq_left h1, ite_eq_left (hsgn.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hsgn.mpr h2))]
  have hper' := hper
  rw [← hif, ← hsign] at hper'
  have hδ' := hδ
  rw [← hif, ← hsign] at hδ'
  -- `c`, `d` are prime to `D = 4|h₀|`
  have hcdD : Nat.Coprime (c * d) (4 * h₀.natAbs) := by
    have h6 : Nat.Coprime (c * d) 6 := by
      have h' := hcd6
      rw [Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h'
      exact h'
    have h2 : Nat.Coprime (c * d) 2 := Nat.Coprime.coprime_dvd_right (by norm_num) h6
    have h4 : Nat.Coprime (c * d) 4 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this]
      exact Nat.Coprime.pow_right 2 h2
    exact Nat.Coprime.mul_right h4 hcop
  have hcD : Nat.Coprime c (4 * h₀.natAbs) := Nat.Coprime.coprime_mul_right hcdD
  have hdD : Nat.Coprime d (4 * h₀.natAbs) := Nat.Coprime.coprime_mul_left hcdD
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hcd6
  have hd0 : d ≠ 0 := by
    rintro rfl
    norm_num at hcd6
  obtain ⟨sF, hsF0, hsF⟩ := routeA_smoothing hs hs2 hcD hdD hc0 hd0 hc2 hd2
  obtain ⟨t, ht⟩ := routeA_core Z (katoDeRhamFacts_of_printed Z hDR2) h66 (4 * h₀.natAbs)
    (c : ℤ) (d : ℤ) _ hSide hcdS hdN hcN hdN' hs hs2 ι hι _ bε hper' hδ' heB sF hsF
  have hcsq : Squarefree ((ℓ : ℤ) * h₀) := routeA_squarefree_mul hAdm.2.1 hsq hℓcop
  have hLfun := KatoLS.katoLFunIdentitySq_of_reading hAdm hLev Z hodd hsq s hs hs2 hF hcsq
    one_ne_zero (by ring) (hread (4 * h₀.natAbs) _)
  unfold KatoLFunIdentitySq KatoLFunIdentity at hLfun
  rw [hLfun] at ht
  set e := eulerAtS (twistModel ((ℓ : ℤ) * h₀)) (2 * (4 * h₀.natAbs) * W.N).primeFactors with he
  have he0 : 0 < e :=
    eulerAtS_twistModel_pos _ _ fun _ hq => Nat.prime_of_mem_primeFactors hq
  set Ls : ℚ := L.Lstar h₀ with hLs
  set Ω : ℝ := if 0 < h then L.Ωp else L.Ωm with hΩdef
  have hΩpos : 0 < Ω := by
    rw [hΩdef]
    split_ifs
    · exact L.Ωp_pos
    · exact L.Ωm_pos
  have hΩ0 : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩpos.ne'
  have hanc : ((Ls : ℚ) : ℂ) = (Real.sqrt |(h₀ : ℝ)| : ℂ) * F 1 / (Ω : ℂ) := by
    rw [← Complex.ofReal_ratCast,
      L.anchor h₀ hh₀ ⟨(ℓ : ℤ) * h₀,
        (Odd.natCast (R := ℤ) (ZInQ.Manuscript.RC.Even.KatoLS.odd_of_adm hAdm)).mul hodd, by
          rw [ZInQ.Manuscript.RC.Even.KatoLS.qtwist_ecurve_eq,
            ZInQ.Manuscript.RC.Even.KatoLS.qtwist_ecurve_eq, Nat.cast_one, one_mul]⟩ F hF, hΩdef]
    by_cases h1 : 0 < h₀
    · rw [ite_eq_left h1, ite_eq_left (hsgn.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hsgn.mpr h2))]
  set sq : ℂ := (Real.sqrt |(h₀ : ℝ)| : ℂ) with hsqdef
  have hsq0 : sq ≠ 0 := by
    have : 0 < Real.sqrt |(h₀ : ℝ)| :=
      Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hh₀))
    rw [hsqdef]
    exact_mod_cast this.ne'
  have hsq2 : sq ^ 2 = ((|(h₀ : ℝ)| : ℝ) : ℂ) := by
    rw [hsqdef, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
  have hι2 : (ι s) ^ 2 = (h₀ : ℂ) := by
    rw [← map_pow, hs2, AlgHom.commutes]
    simp
  have hLsF : (Ls : ℂ) * (Ω : ℂ) = sq * F 1 := by
    rw [hanc]
    field_simp
  have hK0 : ((e * sF * bε : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε
  have hmain : (sq * ι s) * (t : ℂ) * Z.Ωper (decide (0 < h)) =
      (Ls : ℂ) * (Ω : ℂ) * ((e * sF * bε : ℚ) : ℂ) := by
    rw [hLsF]
    push_cast
    linear_combination sq * ht
  have hLs0 : (Ls : ℂ) ≠ 0 := by
    rw [hanc]
    exact div_ne_zero (mul_ne_zero hsq0 hF1) hΩ0
  have hRHS0 : (Ls : ℂ) * (Ω : ℂ) * ((e * sF * bε : ℚ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hLs0 hΩ0) hK0
  have ht0 : (t : ℂ) ≠ 0 := by
    intro h0
    apply hRHS0
    rw [← hmain, h0, mul_zero, zero_mul]
  have ht0' : t ≠ 0 := by exact_mod_cast ht0
  have hLs0' : Ls ≠ 0 := by exact_mod_cast hLs0
  have hh0c : (h₀ : ℂ) ≠ 0 := by exact_mod_cast hh₀
  by_cases hpos : 0 < h
  · have hpos0 : 0 < h₀ := hsgn.mpr hpos
    have habs : |(h₀ : ℝ)| = (h₀ : ℝ) := abs_of_pos (by exact_mod_cast hpos0)
    have hw2 : (sq * ι s) ^ 2 = (h₀ : ℂ) ^ 2 := by
      rw [mul_pow, hsq2, hι2, habs]
      push_cast
      ring
    have hw : sq * ι s = (h₀ : ℂ) ∨ sq * ι s = -(h₀ : ℂ) := by
      have h0 : (sq * ι s - h₀) * (sq * ι s + h₀) = 0 := by linear_combination hw2
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left
        linear_combination h1
      · right
        linear_combination h1
    rw [ite_eq_left hpos]
    rcases hw with hw | hw
    · refine ⟨Ls * (e * sF * bε) / (t * h₀), ?_, ?_⟩
      · exact div_ne_zero (mul_ne_zero hLs0' (mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε))
          (mul_ne_zero ht0' (by exact_mod_cast hh₀))
      · rw [hw] at hmain
        apply mul_left_cancel₀ (mul_ne_zero hh0c ht0)
        rw [hmain]
        push_cast
        field_simp
    · refine ⟨-(Ls * (e * sF * bε) / (t * h₀)), ?_, ?_⟩
      · exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hLs0'
          (mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε)) (mul_ne_zero ht0' (by exact_mod_cast hh₀)))
      · rw [hw] at hmain
        apply mul_left_cancel₀ (mul_ne_zero hh0c ht0)
        have hm' : (h₀ : ℂ) * t * Z.Ωper (decide (0 < h)) =
            -((Ls : ℂ) * (Ω : ℂ) * ((e * sF * bε : ℚ) : ℂ)) := by linear_combination -hmain
        rw [hm']
        push_cast
        field_simp
  · have hneg0 : h₀ < 0 := lt_of_le_of_ne (not_lt.mp (fun h1 => hpos (hsgn.mp h1))) hh₀
    have habs : |(h₀ : ℝ)| = -(h₀ : ℝ) := abs_of_neg (by exact_mod_cast hneg0)
    have hw2 : (sq * ι s) ^ 2 = (Complex.I * h₀) ^ 2 := by
      rw [mul_pow, hsq2, hι2, habs, mul_pow, Complex.I_sq]
      push_cast
      ring
    have hw : sq * ι s = Complex.I * h₀ ∨ sq * ι s = -(Complex.I * h₀) := by
      have h0 : (sq * ι s - Complex.I * h₀) * (sq * ι s + Complex.I * h₀) = 0 := by
        linear_combination hw2
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left
        linear_combination h1
      · right
        linear_combination h1
    rw [ite_eq_right hpos]
    have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
    rcases hw with hw | hw
    · refine ⟨-(Ls * (e * sF * bε) / (t * h₀)), ?_, ?_⟩
      · exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hLs0'
          (mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε)) (mul_ne_zero ht0' (by exact_mod_cast hh₀)))
      · rw [hw] at hmain
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hI0 hh0c) ht0)
        rw [hmain]
        push_cast
        field_simp
        linear_combination Complex.I_sq
    · refine ⟨Ls * (e * sF * bε) / (t * h₀), ?_, ?_⟩
      · exact div_ne_zero (mul_ne_zero hLs0' (mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε))
          (mul_ne_zero ht0' (by exact_mod_cast hh₀))
      · rw [hw] at hmain
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hI0 hh0c) ht0)
        have hm' : Complex.I * (h₀ : ℂ) * t * Z.Ωper (decide (0 < h)) =
            -((Ls : ℂ) * (Ω : ℂ) * ((e * sF * bε : ℚ) : ℂ)) := by linear_combination -hmain
        rw [hm']
        push_cast
        field_simp
        linear_combination -Complex.I_sq

end ZInQ.Manuscript.RC.Even.ExpStar.ZD
