import ZInQKernel.Contrib.OneProof.RC.ElkikMD.Birch
import ZInQKernel.Contrib.OneProof.BirchManin.Fourier

/-!
# Birch's formula for a primitive quadratic twist, and its rationality

The analytic step generalizes `ElkikMD.quadraticCuspSum_eq_twisted_value` from the Jacobi weights
of an odd discriminant to an arbitrary twisting function whose Fourier transform divided by the
modulus is the function itself divided by a constant `τ`. The rational step generalizes
`ElkikMD.hElkikMD_of_cuspidalSubgroup` to both signs and to a possibly vanishing central value: a
finite cuspidal subgroup and the at-scale cusp comparison put `τ · L(1)` into a rational multiple
of the lattice, and the real or imaginary line of the lattice is cyclic. Provenance (c).

The four short translation lemmas below repeat private lemmas of `ElkikMD.Birch` verbatim.
-/

noncomputable section

open Complex Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup
  CongruenceSubgroup MeasureTheory Set OnePoint
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm ZMod
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Manuscript.RC.ElkikMD

namespace ZInQ.Manuscript.RC.BirchManin

private theorem translation_det (r : ℚ) :
    0 < (↑(upperRightHom r : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
  simp [upperRightHom_apply, Matrix.det_fin_two]

private theorem translation_slash (f : ℍ → ℂ) (r : ℚ) :
    (f ∣[(2 : ℤ)] (upperRightHom r : GL (Fin 2) ℚ)) = fun z => f ((r : ℝ) +ᵥ z) := by
  have hmap : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperRightHom r) =
      upperRightHom (r : ℝ) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperRightHom_apply]
  rw [ModularForm.rat_slash, hmap]
  exact funext (TauCeti.ModularForm.slash_upperRightHom_apply 2 _ f)

private theorem cuspSymbol_eq_integral (f : ℍ → ℂ) (r : ℚ) :
    cuspSymbol f r = (2 * (Real.pi : ℂ)) *
      ∫ t in Set.Ioi (0 : ℝ), f ((r : ℝ) +ᵥ ofComplex (I * t)) := by
  have h0 : (upperRightHom r : GL (Fin 2) ℚ) • ((0 : ℚ) : OnePoint ℚ) = r := by
    simp [upperRightHom_apply, smul_some_eq_ite]
  have hinf : (upperRightHom r : GL (Fin 2) ℚ) • (∞ : OnePoint ℚ) = ∞ := by
    simp [upperRightHom_apply, smul_infty_eq_ite]
  rw [cuspSymbol, ← h0, ← hinf, TauCeti.cuspIntegral_smul_zero_smul_infty _ (translation_det r),
    geodesicIntegral_def, translation_slash]
  have hI : (-(2 * (Real.pi : ℂ) * I)) * I = 2 * (Real.pi : ℂ) := by
    rw [neg_mul, mul_assoc, I_mul_I]
    ring
  rw [← mul_assoc, hI]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [UpperHalfPlane.resToImagAxis_of_pos _ ht,
    ofComplex_apply_of_im_pos (by simpa using ht : 0 < (I * t : ℂ).im)]

private theorem integrable_translate {N : ℕ} [NeZero N] (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (r : ℚ) : IntegrableOn (fun t : ℝ => f ((r : ℝ) +ᵥ ofComplex (I * t))) (Ioi 0) := by
  let p : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0 :=
    ⟨1, MvPolynomial.isHomogeneous_one _ _⟩
  have hp : TauCeti.ModularSymbols.periodIntegrand f p = ⇑f := by
    funext z
    simp [p, TauCeti.ModularSymbols.periodIntegrand]
  have hi := TauCeti.ModularSymbols.integrableOn_resToImagAxis_periodIntegrand_slash
    f (w := 0) (by norm_num) p (translation_det r)
  rw [hp, translation_slash] at hi
  refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
  rw [UpperHalfPlane.resToImagAxis_of_pos _ ht,
    ofComplex_apply_of_im_pos (by simpa using ht : 0 < (I * t : ℂ).im)]

private theorem l_one_eq_symbol {L : ℕ} [NeZero L] (g : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2) :
    ModularForm.L (by decide : (0 : ℤ) < 2) g 1 = cuspSymbol g 0 := by
  rw [ModularForm.L, CuspForm.Λ_eq_mellin, Complex.Gammaℂ_one, mellin, sub_self,
    cuspSymbol_eq_integral]
  simp [mul_comm]

/-! ## The analytic identity -/

/-- **Birch's identity for a twisting function with self-similar Fourier weights.** If
`m⁻¹ 𝓕Φ = Φ / τ` and the `Φ`-twisted coefficients of `f` are those of `E`, then for every
continuation `F` of `L(E, s)`, `Σ_a Φ(a) · {∞, a/m}_f = τ · F(1)`. -/
theorem twistCuspSum_eq {E : WeierstrassCurve ℚ} {m N L : ℕ} [NeZero m] [NeZero N] [NeZero L]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) (Φ : ZMod m → ℂ)
    (hNL : N * m ∣ L) (hML : m * m ∣ L) {τ : ℂ} (hτ : τ ≠ 0)
    (hDFT : ∀ a : ZMod m, (m : ℂ)⁻¹ * ZMod.dft Φ a = Φ a / τ)
    (hcoeff : ∀ n : ℕ, 0 < n → Φ n * (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {F : ℂ → ℂ} (hF : IsLContinuation E F) :
    ∑ a : ZMod m, Φ a * cuspSymbol f ((a.val : ℚ) / m) = τ * F 1 := by
  let g := CuspForm.twist Φ hNL hML f
  have hFg : F = ModularForm.L (by decide : (0 : ℤ) < 2) g := by
    have h := CuspForm.eq_strictWidthInfty_cpow_mul_L g (by decide) hF.1 (fun {s} hs => by
      have hs' : (3 : ℝ) / 2 < s.re := by norm_num at hs ⊢; linarith
      rw [hF.2 s hs', WeierstrassCurve.LSeries]
      apply LSeries_congr
      intro n hn
      rw [strictWidthInfty_Gamma1]
      exact (CuspForm.qExpansion_twist_coeff Φ hNL hML f n).trans
        (hcoeff n (Nat.pos_of_ne_zero hn)) |>.symm)
    simpa [strictWidthInfty_Gamma1] using h
  have hshift : ∀ z : ℍ, τ * g z =
      ∑ a : ZMod m, Φ a * f (((a.val : ℝ) / m) +ᵥ z) := by
    intro z
    rw [show g z = CuspForm.twist Φ hNL hML f z from rfl, CuspForm.twist_apply,
      mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hc : τ * ((m : ℂ)⁻¹ * ZMod.dft Φ a) = Φ a := by
      rw [hDFT a]
      field_simp
    calc
      _ = (τ * ((m : ℂ)⁻¹ * ZMod.dft Φ a)) * f (((a.val : ℝ) / m) +ᵥ z) := by ring
      _ = _ := by rw [hc]
  have hsum : τ * cuspSymbol g 0 =
      ∑ a : ZMod m, Φ a * cuspSymbol f ((a.val : ℚ) / m) := by
    let c : ℂ := 2 * (Real.pi : ℂ)
    let T (a : ZMod m) (t : ℝ) :=
      Φ a * f ((((a.val : ℚ) / m : ℚ) : ℝ) +ᵥ ofComplex (I * t))
    have hT : ∀ a : ZMod m, IntegrableOn (T a) (Ioi 0) :=
      fun a => (integrable_translate f ((a.val : ℚ) / m)).const_mul _
    calc
      _ = c * ∫ t in Ioi (0 : ℝ), τ * g (ofComplex (I * t)) := by
        simp only [cuspSymbol_eq_integral, Rat.cast_zero, zero_vadd, integral_const_mul]
        dsimp [c]
        ring
      _ = c * ∫ t in Ioi (0 : ℝ), ∑ a, T a t := by
        apply congrArg (c * ·)
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simpa only [T, Rat.cast_div, Rat.cast_natCast] using hshift (ofComplex (I * t))
      _ = _ := by
        rw [integral_finsetSum _ (fun a _ => hT a), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [cuspSymbol_eq_integral, T, integral_const_mul]
        dsimp [c]
        ring
  rw [← hsum, ← l_one_eq_symbol, ← hFg]

/-! ## Real and imaginary lines of a lattice -/

/-- The least positive real period of a lattice (zero if the real line meets it trivially). -/
def omegaPlus (Lat : PeriodPair) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ (t : ℂ) ∈ Lat.lattice}

private def realLine : ℝ →+ ℂ where
  toFun t := (t : ℂ)
  map_zero' := by simp
  map_add' a b := by push_cast; ring

/-- If a real period is nonzero, the real line of the lattice is generated by `omegaPlus`. -/
theorem realLattice_generator (Lat : PeriodPair) {x : ℝ} (hx : x ≠ 0)
    (hLat : (x : ℂ) ∈ Lat.lattice) :
    0 < omegaPlus Lat ∧ ∃ n : ℤ, x = (n : ℝ) * omegaPlus Lat := by
  let H := Lat.lattice.toAddSubgroup.comap realLine
  have hxH : x ∈ H := hLat
  let j : H → Lat.lattice := fun t => ⟨realLine t, t.property⟩
  have hjc : Continuous j := (by
    change Continuous (fun t : H => ((t.val : ℝ) : ℂ))
    fun_prop : Continuous fun t : H => realLine t).subtype_mk _
  have hji : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    have he := congrArg (fun t : Lat.lattice => t.val.re) hab
    simpa [j, realLine] using he
  let : DiscreteTopology H := DiscreteTopology.of_continuous_injective hjc hji
  have hcyc : IsAddCyclic H := AddSubgroup.isAddCyclic_iff_discreteTopology.mpr inferInstance
  obtain ⟨u, hgen⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp hcyc
  have hu0 : u ≠ 0 := by
    intro h0
    rw [← hgen, h0] at hxH
    exact hx (by simpa using hxH)
  obtain ⟨v, hv, hgen⟩ : ∃ v : ℝ, 0 < v ∧ AddSubgroup.zmultiples v = H := by
    rcases lt_or_gt_of_ne hu0 with hn | hp
    · exact ⟨-u, neg_pos.mpr hn, AddSubgroup.zmultiples_neg.trans hgen⟩
    · exact ⟨u, hp, hgen⟩
  have hleast : IsLeast {t : ℝ | 0 < t ∧ (t : ℂ) ∈ Lat.lattice} v := by
    refine ⟨⟨hv, show v ∈ H from hgen ▸ AddSubgroup.mem_zmultiples v⟩, ?_⟩
    rintro t ⟨ht, htH⟩
    change t ∈ H at htH
    rw [← hgen, AddSubgroup.mem_zmultiples_iff] at htH
    obtain ⟨a, rfl⟩ := htH
    rw [zsmul_eq_mul] at ht ⊢
    have ha : (0 : ℝ) < a := (mul_pos_iff_of_pos_right hv).mp ht
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by exact_mod_cast ha)
    nlinarith
  have hΩ : omegaPlus Lat = v := hleast.csInf_eq
  rw [hΩ]
  rw [← hgen, AddSubgroup.mem_zmultiples_iff] at hxH
  obtain ⟨a, ha⟩ := hxH
  exact ⟨hv, a, by simpa only [zsmul_eq_mul] using ha.symm⟩

private theorem real_mem_zmultiples (Lat : PeriodPair) {x : ℝ} (hLat : (x : ℂ) ∈ Lat.lattice) :
    ∃ n : ℤ, x = (n : ℝ) * omegaPlus Lat := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · exact (realLattice_generator Lat hx hLat).2

private theorem imag_mem_zmultiples (Lat : PeriodPair) {x : ℝ}
    (hLat : (x : ℂ) * I ∈ Lat.lattice) : ∃ n : ℤ, x = (n : ℝ) * omegaMinus Lat := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · exact (imaginaryLattice_generator Lat hx hLat).2

/-! ## Rationality -/

/-- **Rationality of the twisted central value.** Let `f` be a cusp form of level `N` whose cusp
symbols, scaled by a nonzero rational `κ`, are the images of a family of cusp classes with finite
cuspidal subgroup under a homomorphism to `ℂ/Lat`. If the coefficients of `f` twisted by the twist
character of the odd squarefree `c` are those of `E`, then for every continuation `F` of `L(E, s)`,
`√m · F(1)` is a rational multiple of `omegaPlus Lat` (`c > 0`) or `omegaMinus Lat` (`c < 0`). -/
theorem sqrt_mul_value_rational {N : ℕ} [NeZero N] {J : Type*} [AddCommGroup J]
    {cuspClass : OnePoint ℚ → J} (hMD : ManinDrinfeld N cuspClass) (Lat : PeriodPair)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) {κ : ℚ} (hκ : κ ≠ 0)
    (φ : J →+ ℂ ⧸ Lat.lattice.toAddSubgroup)
    (hAJ : ∀ r : ℚ, φ (cuspClass r) =
      QuotientAddGroup.mk' Lat.lattice.toAddSubgroup ((κ : ℂ) * cuspSymbol f r))
    {E : WeierstrassCurve ℚ} {c : ℤ} (T : TwistCharacter c)
    (hcoeff : ∀ n : ℕ, 0 < n → T.χ n * (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {F : ℂ → ℂ} (hF : IsLContinuation E F) :
    ∃ q : ℚ, (Real.sqrt (T.m : ℝ) : ℂ) * F 1 =
      (q : ℂ) * ((if 0 < c then omegaPlus Lat else omegaMinus Lat : ℝ) : ℂ) := by
  have := T.neZero
  have hm0 : (T.m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T.m
  have hsqrt : Real.sqrt (T.m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  obtain ⟨τ, hτ, hDFT⟩ := T.fourier
  have hτ0 : τ ≠ 0 := by
    intro h0
    rw [h0] at hτ
    have : ((if 0 < c then 1 else -1 : ℂ)) * (T.m : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · split_ifs <;> norm_num
      · exact_mod_cast NeZero.ne T.m
    exact this (by simpa using hτ.symm)
  -- Birch's identity at level `N m²`
  have : NeZero (N * T.m * T.m) := ⟨by
    have := NeZero.ne N; have := NeZero.ne T.m; positivity⟩
  have hB := twistCuspSum_eq (L := N * T.m * T.m) f T.χ (dvd_mul_right _ _)
    (Dvd.intro_left N (by ring)) hτ0 hDFT hcoeff hF
  -- the common denominator of the cusp symbols
  obtain ⟨k, hk, hper⟩ := cuspSymbols_clear_denominator hMD Lat f κ φ (S := Set.univ)
    (fun r _ => hAJ r)
  have hsum : (k : ℂ) * ((κ : ℂ) * (τ * F 1)) ∈ Lat.lattice := by
    rw [← hB, Finset.mul_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro a _
    obtain ⟨z, hz⟩ := T.int_val a
    convert Lat.lattice.smul_mem z (hper ((a.val : ℚ) / T.m) (Set.mem_univ _)) using 1
    rw [zsmul_eq_mul, hz]
    ring
  -- `F(1)` is real
  have hreal : ((F 1).re : ℂ) = F 1 := by
    rw [← Lval_eq hF]
    exact lval_eq_ofReal_re E
  have hkκ : (k : ℝ) * (κ : ℝ) ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') (by exact_mod_cast hκ)
  by_cases hc : 0 < c
  · -- `τ = ε √m` is real
    have hτ' : τ ^ 2 = ((Real.sqrt (T.m : ℝ) : ℂ)) ^ 2 := by
      rw [hτ, ite_eq_left hc, ← ofReal_pow, Real.sq_sqrt (by positivity)]
      simp
    have hε : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ τ = (ε : ℂ) * (Real.sqrt (T.m : ℝ) : ℂ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτ' with h | h
      · exact ⟨1, Or.inl rfl, by simp [h]⟩
      · exact ⟨-1, Or.inr rfl, by simp [h]⟩
    obtain ⟨ε, hε1, hτε⟩ := hε
    set x : ℝ := (k : ℝ) * (κ : ℝ) * (ε : ℝ) * Real.sqrt (T.m : ℝ) * (F 1).re with hx
    have hxLat : (x : ℂ) ∈ Lat.lattice := by
      convert hsum using 1
      rw [hx, hτε]
      push_cast
      rw [hreal]
      ring
    obtain ⟨n, hn⟩ := real_mem_zmultiples Lat hxLat
    have hε0 : (ε : ℝ) ≠ 0 := by rcases hε1 with rfl | rfl <;> norm_num
    refine ⟨(n : ℚ) / ((k : ℚ) * κ * ε), ?_⟩
    rw [ite_eq_left hc, ← hreal]
    have hnC := congrArg (fun t : ℝ => (t : ℂ)) hn
    simp only [hx] at hnC
    push_cast at hnC ⊢
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0
    field_simp
    linear_combination hnC
  · -- `τ = ε √m i` is imaginary
    have hτ' : τ ^ 2 = ((Real.sqrt (T.m : ℝ) : ℂ) * I) ^ 2 := by
      rw [hτ, ite_eq_right hc, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by positivity)]
      simp
    have hε : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ τ = (ε : ℂ) * (Real.sqrt (T.m : ℝ) : ℂ) * I := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτ' with h | h
      · exact ⟨1, Or.inl rfl, by simp [h]⟩
      · exact ⟨-1, Or.inr rfl, by simp [h]⟩
    obtain ⟨ε, hε1, hτε⟩ := hε
    set x : ℝ := (k : ℝ) * (κ : ℝ) * (ε : ℝ) * Real.sqrt (T.m : ℝ) * (F 1).re with hx
    have hxLat : (x : ℂ) * I ∈ Lat.lattice := by
      convert hsum using 1
      rw [hx, hτε]
      push_cast
      rw [hreal]
      ring
    obtain ⟨n, hn⟩ := imag_mem_zmultiples Lat hxLat
    have hε0 : (ε : ℝ) ≠ 0 := by rcases hε1 with rfl | rfl <;> norm_num
    refine ⟨(n : ℚ) / ((k : ℚ) * κ * ε), ?_⟩
    rw [ite_eq_right hc, ← hreal]
    have hnC := congrArg (fun t : ℝ => (t : ℂ)) hn
    simp only [hx] at hnC
    push_cast at hnC ⊢
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0
    field_simp
    linear_combination hnC

end ZInQ.Manuscript.RC.BirchManin
