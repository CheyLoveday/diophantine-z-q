import ZInQKernel.Contrib.OneProof.BirchManin.Birch
import ZInQKernel.Contrib.OneProof.GenusData.Leaves
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwistCoeff
import ZInQKernel.Contrib.OneProof.RC.J0Cusps.FixedScaleElkik
import ZInQKernel.Contrib.OneProof.RC.ElkikMD.Reduction
import ZInQKernel.Contrib.OneProof.RC.Gz34Instance.Curve
import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.CurveOdd

/-!
# The twisted central values of `E_ℓ` for odd `ℓ` and odd `h`

For odd `ℓ` and odd `h ≠ 0`, write `ℓh = s² c` with `c` squarefree. Then `E_ℓ^{(h)} = E₁^{(ℓh)}`
has the `L`-function of `E₁^{(c)}`, and the coefficients of `E₁^{(c)}` are those of the newform of
`E₁` twisted by the twist character of `c` (`TwistCoeff`; `a_n(E₁) = 0` for even `n`). The
modular data of `E₁` is a `GenusData.CurveData 1` with its matching newform (`NewformMatch`);
the Manin–Drinfeld input is the torsion statement at the level of `E₁`. Hence
`√|h| L(E_ℓ^{(h)}, 1)` is a rational multiple of `Ω^{±}(E₁) / √ℓ`.

`CloudB3RC53.Prints` enters only by name, in `newformMatch_of_modularNewform`: the record `P` is
passed unchanged to `Gz34Instance.curve_form` (positivity of the level of `E₁`). No field of
`Prints` is projected.
Provenance (c).
-/

noncomputable section

open scoped Classical
open Complex CategoryTheory MonObj PkgI3
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
  ZInQ.Manuscript.RC.ElkikMD

namespace ZInQ.Manuscript.RC.BirchManin

/-! ## Positive periods -/

theorem omegaPlus_nonneg (Lat : PeriodPair) : 0 ≤ omegaPlus Lat :=
  Real.sInf_nonneg fun _ hx => hx.1.le

theorem omegaMinus_nonneg (Lat : PeriodPair) : 0 ≤ omegaMinus Lat :=
  Real.sInf_nonneg fun _ hx => hx.1.le

/-- `omegaPlus`, replaced by `1` when the real line meets the lattice trivially. -/
def omegaPlusPos (Lat : PeriodPair) : ℝ := if 0 < omegaPlus Lat then omegaPlus Lat else 1

/-- `omegaMinus`, replaced by `1` when the imaginary line meets the lattice trivially. -/
def omegaMinusPos (Lat : PeriodPair) : ℝ := if 0 < omegaMinus Lat then omegaMinus Lat else 1

theorem omegaPlusPos_pos (Lat : PeriodPair) : 0 < omegaPlusPos Lat := by
  unfold omegaPlusPos; split_ifs with h <;> [exact h; exact one_pos]

theorem omegaMinusPos_pos (Lat : PeriodPair) : 0 < omegaMinusPos Lat := by
  unfold omegaMinusPos; split_ifs with h <;> [exact h; exact one_pos]

/-! ## The base curve `E₁` -/

/-- **The newform of `E₁` matching the curve data**: the level of `E₁` is positive and the form
of the curve data is (the cusp form of) a newform of `E₁`. -/
def NewformMatch (C : GenusData.CurveData 1) : Prop :=
  ∃ _ : NeZero (newformLevel (Ecurve 1)), ∃ g : HeckeRing.GL2.Newform (newformLevel (Ecurve 1)) 2,
    PrintsAnalytic.IsNewformOf (Ecurve 1) g ∧ (⇑C.f : UpperHalfPlane → ℂ) = ⇑g.toCuspForm

/-- `NewformMatch` from a `Prints` record (passed unchanged to `Gz34Instance.curve_form`) and the
modular-newform statement. -/
theorem newformMatch_of_modularNewform (P : Prints) (hMN : PrintsAnalytic.ModularNewform)
    (C : GenusData.CurveData 1) : NewformMatch C := by
  have : (Ecurve 1).IsElliptic := Gz34Instance.curve_elliptic one_pos
  have : NeZero (newformLevel (Ecurve 1)) := ⟨(Gz34Instance.curve_form P one_pos).1.ne'⟩
  exact ⟨this, curveNewform_eq_assemblyForm hMN C.f C.hf⟩

/-- **The twisted central values of `E₁`.** For odd squarefree `c` and every continuation `F` of
`L(E₁^{(c)}, s)`, `√|c| · F(1)` is a rational multiple of `omegaPlus` (`c > 0`) or `omegaMinus`
(`c < 0`) of the lattice of the curve data of `E₁`. -/
theorem sqrt_abs_mul_value_ecurve_one
    (hEl : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N))
    (C : GenusData.CurveData 1) (hNM : NewformMatch C) {c : ℤ} (hodd : Odd c) (hsq : Squarefree c)
    {F : ℂ → ℂ} (hF : IsLContinuation (qtwist (Ecurve 1) (c : ℚ)) F) :
    ∃ q : ℚ, (Real.sqrt |(c : ℝ)| : ℂ) * F 1 =
      (q : ℂ) * ((if 0 < c then omegaPlus C.Lat else omegaMinus C.Lat : ℝ) : ℂ) := by
  have : (Ecurve 1).IsElliptic := Gz34Instance.curve_elliptic one_pos
  obtain ⟨_, g, hgN, hgf⟩ := hNM
  have hκ : IsParamScale (newformLevel (Ecurve 1)) g.toCuspForm C.Lat (C.κ : ℂ) := hgf ▸ C.hκ
  obtain ⟨grp, hAdd⟩ := J0Cusps.projectiveGroup_exists (Ecurve 1)
  let _ := grp
  obtain ⟨c0, hc0, -, φ, hφ⟩ := J0Cusps.algebraicCuspClass_comparison_atScale hgN C.hLat hκ
    ⟨C.κ, rfl⟩ (A := J0Cusps.projectiveAbVar (Ecurve 1)) (CategoryTheory.Iso.refl _)
    (fun p q => by simp only [CategoryTheory.Iso.refl_hom]; exact hAdd p q)
  have hMD := J0Cusps.geometricCuspidalSubgroup_finite _ (hEl (newformLevel (Ecurve 1)))
  obtain ⟨T⟩ := nonempty_twistCharacter hodd hsq
  have hcoeff : ∀ n : ℕ, 0 < n → T.χ n * (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n =
      ((qtwist (Ecurve 1) (c : ℚ)).LFunction n : ℂ) := by
    intro n hn
    have hf : (UpperHalfPlane.qExpansion 1 ⇑g.toCuspForm).coeff n =
        ((Ecurve 1).LFunction n : ℂ) := by
      rw [← hgf]
      exact C.hf n hn
    rw [hf, Even.TwistCoeff.LFunction_qtwist_ecurve 1 c (by simpa using hsq)
      (by simpa using hodd) n]
    rcases Nat.even_or_odd n with he | ho
    · rw [Even.TwistCoeff.LFunction_ecurve_even 1 (by simp) (by simp) he]
      simp
    · rw [T.odd_val n ho]
      push_cast
      ring
  obtain ⟨q, hq⟩ := sqrt_mul_value_rational hMD C.Lat g.toCuspForm hc0 φ hφ T hcoeff hF
  have habs : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rcases T.m_eq with hm | hm
  · refine ⟨q, ?_⟩
    rw [← hq, hm, habs]
  · refine ⟨q / 2, ?_⟩
    have h4 : Real.sqrt ((T.m : ℕ) : ℝ) = 2 * Real.sqrt |(c : ℝ)| := by
      rw [hm, Nat.cast_mul, habs, Real.sqrt_mul (by norm_num)]
      congr 1
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at hq
    push_cast at hq ⊢
    linear_combination hq / 2

/-! ## From `E_ℓ^{(h)}` to `E₁^{(c)}` -/

/-- Continuations depend only on the Dirichlet coefficients. -/
theorem isLContinuation_congr {E E' : WeierstrassCurve ℚ} (h : E.LFunction = E'.LFunction)
    {F : ℂ → ℂ} : IsLContinuation E F ↔ IsLContinuation E' F := by
  unfold IsLContinuation WeierstrassCurve.LSeries
  rw [h]

private theorem ecurve_one_qtwist (d : ℚ) : qtwist (Ecurve 1) d = ZInQ.Manuscript.curve d := by
  rw [PoleS12.HRankV1.RouteC.curve_eq_qtwist d]
  simp [Ecurve]

/-- **The squarefree reduction.** For odd `ℓ` and odd `h`, `ℓh = s² c` with `s ≠ 0` and `c` odd and
squarefree, and `E_ℓ^{(h)}` has the Dirichlet coefficients of `E₁^{(c)}`. -/
theorem exists_squarefree_reduction {ℓ : ℕ} (hℓ : Odd ℓ) {h : ℤ} (hodd : Odd h) :
    ∃ c s : ℤ, s ≠ 0 ∧ Odd c ∧ Squarefree c ∧ (ℓ : ℤ) * h = s ^ 2 * c ∧
      (qtwist (Ecurve ℓ) (h : ℚ)).LFunction = (qtwist (Ecurve 1) (c : ℚ)).LFunction := by
  have hn : Odd ((ℓ : ℤ) * h) := Int.odd_mul.mpr ⟨by exact_mod_cast hℓ, hodd⟩
  obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree ((ℓ : ℤ) * h).natAbs
  set c : ℤ := if 0 < (ℓ : ℤ) * h then (a : ℤ) else -(a : ℤ) with hcdef
  have hn0 : (ℓ : ℤ) * h ≠ 0 := fun h0 => by rw [h0] at hn; simp at hn
  have hrel : (ℓ : ℤ) * h = (b : ℤ) ^ 2 * c := by
    have habs : (((ℓ : ℤ) * h).natAbs : ℤ) = (b : ℤ) ^ 2 * a := by exact_mod_cast hab.symm
    rw [hcdef]
    split_ifs with hpos
    · rw [← habs, Int.natAbs_of_nonneg hpos.le]
    · have hneg : (ℓ : ℤ) * h < 0 := lt_of_le_of_ne (not_lt.mp hpos) hn0
      rw [Int.ofNat_natAbs_of_nonpos hneg.le] at habs
      linarith
  have hb0 : (b : ℤ) ≠ 0 := by
    intro hb
    rw [hb] at hrel
    exact hn0 (by rw [hrel]; ring)
  have hcodd : Odd c := by
    rw [hrel] at hn
    exact (Int.odd_mul.mp hn).2
  have hcsq : Squarefree c := by
    have hna : c.natAbs = a := by rw [hcdef]; split_ifs <;> simp
    exact Int.squarefree_natAbs.mp (hna ▸ ha)
  refine ⟨c, b, hb0, hcodd, hcsq, hrel, ?_⟩
  rw [PoleS12.HRankV1.RouteC.qtwist_ecurve_eq ℓ h, ecurve_one_qtwist, ecurve_one_qtwist]
  have hq : (((ℓ : ℤ) * h : ℤ) : ℚ) = (c : ℚ) * ((b : ℤ) : ℚ) ^ 2 := by
    rw [hrel]
    push_cast
    ring
  have hc0' : c ≠ 0 := by
    intro h0
    rw [h0] at hcodd
    simp at hcodd
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc0'
  rw [hq, PoleS12.HRankV1.RouteC.LFunction_curve_mul_sq _ _ hc0 (by exact_mod_cast hb0)]

private theorem sqrt_relation {ℓ : ℕ} {h c s : ℤ} (hls : (ℓ : ℤ) * h = s ^ 2 * c) :
    Real.sqrt |(h : ℝ)| * Real.sqrt (ℓ : ℝ) = |(s : ℝ)| * Real.sqrt |(c : ℝ)| := by
  have habs : |(h : ℝ)| * ℓ = (s : ℝ) ^ 2 * |(c : ℝ)| := by
    have := congrArg (fun z : ℤ => |(z : ℝ)|) hls
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, sq_abs] at this
    linarith
  rw [← Real.sqrt_mul (abs_nonneg _), habs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Birch–Manin rationality at `E_ℓ`, odd `ℓ`, odd `h`.** With `Ω^{±}(E_ℓ) := Ω^{±}_{pos}(E₁)/√ℓ`,
there is one rational number equal to `√|h| F(1) / Ω^{sign h}(E_ℓ)` for every continuation `F` of
`L(E_ℓ^{(h)}, s)`. -/
theorem anchor_value_ecurve
    (hEl : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N))
    (C : GenusData.CurveData 1) (hNM : NewformMatch C) {ℓ : ℕ} (hℓ : Odd ℓ) {h : ℤ} (hodd : Odd h) :
    ∃ r : ℚ, ∀ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F →
      ((r : ℝ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F 1 /
        (((if 0 < h then omegaPlusPos C.Lat else omegaMinusPos C.Lat) / Real.sqrt (ℓ : ℝ) : ℝ) :
          ℂ) := by
  by_cases hex : ∃ F, IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F
  swap
  · exact ⟨0, fun F hF => absurd ⟨F, hF⟩ hex⟩
  obtain ⟨F₀, hF₀⟩ := hex
  obtain ⟨c, s, hs, hco, hcs, hls, hL⟩ := exists_squarefree_reduction hℓ hodd
  have hF₀' : IsLContinuation (qtwist (Ecurve 1) (c : ℚ)) F₀ := (isLContinuation_congr hL).mp hF₀
  obtain ⟨q, hq⟩ := sqrt_abs_mul_value_ecurve_one hEl C hNM hco hcs hF₀'
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hsqℓ : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓpos).ne'
  have hsign : (0 < c ↔ 0 < h) := by
    have hs2 : 0 < s ^ 2 := by positivity
    constructor
    · intro hc
      have : 0 < (ℓ : ℤ) * h := by rw [hls]; exact mul_pos hs2 hc
      exact pos_of_mul_pos_right this (by positivity)
    · intro hh
      have : 0 < s ^ 2 * c := by rw [← hls]; exact mul_pos (by exact_mod_cast hℓ.pos) hh
      exact pos_of_mul_pos_right this hs2.le
  have hrel := sqrt_relation hls
  have hsabs : |(s : ℝ)| = (s.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hsabs] at hrel
  have hrelC : (Real.sqrt |(h : ℝ)| : ℂ) * (Real.sqrt (ℓ : ℝ) : ℂ) =
      (s.natAbs : ℂ) * (Real.sqrt |(c : ℝ)| : ℂ) := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hrel
    push_cast at this
    exact this
  -- the period in force and its positive version
  set ω : ℝ := if 0 < c then omegaPlus C.Lat else omegaMinus C.Lat with hω
  set ωp : ℝ := if 0 < h then omegaPlusPos C.Lat else omegaMinusPos C.Lat with hωp
  have hω0 : 0 ≤ ω := by
    rw [hω]; split_ifs
    · exact omegaPlus_nonneg _
    · exact omegaMinus_nonneg _
  have hωpos : 0 < ωp := by
    rw [hωp]; split_ifs
    · exact omegaPlusPos_pos _
    · exact omegaMinusPos_pos _
  have hωω : 0 < ω → ωp = ω := by
    intro hpos
    rw [hωp, hω] at *
    by_cases hh : 0 < h
    · rw [ite_eq_left (hsign.mpr hh)] at hpos ⊢
      rw [ite_eq_left hh, omegaPlusPos, ite_eq_left hpos]
    · rw [ite_eq_right (fun hc => hh (hsign.mp hc))] at hpos ⊢
      rw [ite_eq_right hh, omegaMinusPos, ite_eq_left hpos]
  have hval : ∀ F, IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F → F 1 = F₀ 1 := fun F hF => by
    rw [← Lval_eq hF, ← Lval_eq hF₀]
  have hωpC : ((ωp / Real.sqrt (ℓ : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero hωpos.ne' hsqℓ
  rcases hω0.lt_or_eq with hpos | hzero
  · refine ⟨(s.natAbs : ℚ) * q, fun F hF => ?_⟩
    rw [hval F hF, eq_div_iff hωpC, hωω hpos]
    have hωC : (ω : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hsqC : (Real.sqrt (ℓ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqℓ
    push_cast
    field_simp
    linear_combination (s.natAbs : ℂ) * hq.symm + (F₀ 1) * hrelC.symm
  · refine ⟨0, fun F hF => ?_⟩
    have hF1 : F₀ 1 = 0 := by
      rw [← hzero] at hq
      have hsc : (Real.sqrt |(c : ℝ)| : ℂ) ≠ 0 := by
        have hc0' : c ≠ 0 := by
          rintro rfl
          simp at hco
        have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc0'
        exact_mod_cast (Real.sqrt_pos.mpr (abs_pos.mpr hc0)).ne'
      simpa [hsc] using hq
    rw [hval F hF, hF1]
    simp

end ZInQ.Manuscript.RC.BirchManin
