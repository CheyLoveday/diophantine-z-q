import ZInQKernel.Contrib.RC53Assist.NewformGlueG0.VerifiedInputs
import ZInQKernel.Contrib.RC53Assist.NewformGlueG0.GaloisCompletion
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.ModularNewformPrinted
import ZInQKernel.Contrib.RC53Assist.NewformPeriods.Reduction
import ZInQKernel.Contrib.RC53Assist.NewformGlues.G1G2
import ZInQKernel.Contrib.RC53Assist.NewformPeriodsG1.ParametrizationPeriods
import ZInQKernel.Contrib.OneProof.RC.Gz34Instance.Curve

/-!
# Shimura's two genus-leaf rows at their consumed instances

Manuscript `diophantine_zq.tex`, the genus leaves (modularity in newform form; the rational
scale of the period lattice of `E_ℓ`), with Shimura 1973, Theorem 1 (p. 526).

The genus leaves carry two printed rows of Shimura 1973, Theorem 1, both read in a narrower form
than printed:

* **row 6**, `Descent.Shimura1973EmbeddedEigenforms` (the conjugates of a weight-2 newform with
  trivial character are eigenforms), is consumed only through
  `Descent.coefficients_rational_of_almost_all_primes` (with Li 1975, PROVED on main): a weight-2
  newform with trivial character whose prime coefficients agree with those of a curve `E` outside
  a finite set has rational coefficients. That statement, universal in `E`, is
  `ShimuraMatchingRational`; the uses at generic `E` (the root numbers, BCDT Theorem A, Hoffstein–
  Luo, the Waldspurger dictionary) keep it universal;
* **row 9**, `NewformPeriods.Shimura1973Thm1RationalGamma0` (Shimura's quotient of a rational
  normalized eigenform of `Γ₀(M)`), is applied once, in `someLevelPeriodsRational_of_prints`, at
  the coefficient sequence `b` of the curve `E` of `NewformPeriodsRational`, and that statement is
  read only at `E = E_ℓ`. The row at exactly those instances is `ShimuraThm1AtCurve`.

Here (all PROVED unless a definition):

* `ShimuraMatchingRational`, `ShimuraThm1AtCurve`, `curveCoeffQ` (definitions);
* **`shimuraMatchingRational_of_embedded`**, **`shimuraThm1AtCurve_of_thm1`**: the printed rows
  give the narrowed ones (strict weakenings);
* `liCarayolNewformOfModular_of_matching`, `newformOfModularCurveGlue_of_matching`,
  **`modularNewform_of_matching`**: modularity in newform form from the narrowed row 6, by the
  proofs of `Descent.liCarayolNewformOfModular_of_printed_corollaries` and
  `PrintsAnalytic.modularNewform_of_printed`;
* `SomeLevelAt`, `NewformPeriodsAt` (definitions): `SomeLevelPeriodsRational` and
  `NewformPeriodsRational` at one curve; `newformPeriodsAt_of_someLevelAt`,
  `someLevelAt_curve`, **`curve_scaleAt`**: the scale of `E_ℓ` from the narrowed row 9, by the
  proofs of `newformPeriodsRational_of_someLevel`, `someLevelPeriodsRational_of_prints` and
  `Gz34Instance.curve_scale` at `E = E_ℓ`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3a

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup HeckeRing.GL2
open ZInQ.Contrib.RC53Assist.NewformGlueG0
open ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent
open ZInQ.Contrib.RC53Assist.NewformPeriods
open ZInQ.Contrib.RC53Assist.NewformPeriodsDictionary
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.ModularWeil
open ZInQ.Manuscript.PoleS12

/-! ## Row 6 -/

/-- **Row 6 at its consumed content** (definition, Prop): a weight-2 newform with trivial
character whose prime coefficients agree with those of a curve `E` outside a finite set has
rational coefficients (the conclusion of `Descent.coefficients_rational_of_almost_all_primes`). -/
def ShimuraMatchingRational : Prop :=
  ∀ (E : WeierstrassCurve ℚ) {M : ℕ} [NeZero M] (F : Newform M 2), F.χ = 1 → ∀ S : Finset ℕ,
    (∀ p : ℕ, p.Prime → p ∉ S → (qExpansion 1 F.toCuspForm).coeff p = (E.LFunction p : ℂ)) →
      ∀ n : ℕ, ∃ b : ℚ, (qExpansion 1 F.toCuspForm).coeff n = (b : ℂ)

/-- **The printed row 6 gives the narrowed one** (PROVED: Shimura's conjugates, Li 1975 PROVED,
the coefficient-field descent `coefficients_rational_of_almost_all_primes`). -/
theorem shimuraMatchingRational_of_embedded (h : Shimura1973EmbeddedEigenforms) :
    ShimuraMatchingRational :=
  fun E _ _ F hχ S hF => coefficients_rational_of_almost_all_primes
    (Shimura1973ConjugateEigenforms.of_embedded h) li1975StrongMultiplicityOneWeightTwo_proved E F
    hχ S hF

/-- **The exact G0 consequence from the narrowed row 6** (PROVED; the proof of
`Descent.liCarayolNewformOfModular_of_printed_corollaries`, the rationality of the coefficients
read from `ShimuraMatchingRational`). -/
theorem liCarayolNewformOfModular_of_matching (hR : ShimuraMatchingRational)
    (hC : Carayol1986RationalNewformEulerFactors) (hF : Faltings1983EulerFactorRigidityQ) :
    LiCarayolNewformOfModular := by
  intro E hE N hN f hf
  obtain ⟨M, hM0, F, hMN, hχ, S, hFp⟩ :=
    exists_newform_almost_all_prime_coeff E hE N hN f hf
  have hrat := hR E F hχ S hFp
  obtain ⟨A, hA, hAP⟩ := hC M F hχ hrat
  have hEA : PrimeCoefficientsAgreeAlmostEverywhere E A := by
    refine ⟨S, fun p hp hpS => ?_⟩
    have hpow := newform_prime_pow_coeff_of_local_polynomial A F hχ p hp (hAP p hp) 1
    simp only [pow_one] at hpow
    have hprime : (E.LFunction p : ℂ) = (A.LFunction p : ℂ) :=
      (hFp p hp hpS).symm.trans hpow
    exact_mod_cast hprime
  have hPol := hF E A hE hA
    ((localPolynomials_cofinite_iff_primeCoefficients E A hE hA).mpr hEA)
  have hFpow : ∀ (p : ℕ), p.Prime → ∀ r : ℕ,
      (qExpansion 1 F.toCuspForm).coeff (p ^ r) = (E.LFunction (p ^ r) : ℂ) := by
    intro p hp r
    apply newform_prime_pow_coeff_of_local_polynomial E F hχ p hp
    rw [hPol (primeIdealQ p hp)]
    exact hAP p hp
  refine ⟨M, hM0, F, hMN, hχ, fun n hn => ?_⟩
  have hall : ∀ n : ℕ, (qExpansion 1 F.toCuspForm).coeff n = (E.LFunction n : ℂ) := by
    intro n
    induction n using Nat.recOnPrimeCoprime with
    | zero =>
      rw [CuspFormClass.qExpansion_coeff_zero F.toCuspForm one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map M)]
      simp
    | prime_pow p r hp => exact hFpow p hp r
    | coprime m n _ _ hmn hm hn =>
      change newformCoefficients F (m * n) = _
      rw [(newformCoefficients_isMultiplicative F).2 hmn,
        newformCoefficients_apply, newformCoefficients_apply, hm, hn,
        (lFunction_isMultiplicative E).2 hmn, Int.cast_mul]
  exact hall n

/-- **The newform-periods G0 interface from the narrowed row 6** (PROVED; as
`Descent.newformOfModularCurveGlue_of_printed_corollaries`). -/
theorem newformOfModularCurveGlue_of_matching (hR : ShimuraMatchingRational)
    (hC : Carayol1986RationalNewformEulerFactors) (hF : Faltings1983EulerFactorRigidityQ) :
    NewformOfModularCurveGlue :=
  newformOfModularCurveGlue_of_print (liCarayolNewformOfModular_of_matching hR hC hF)

/-- **Modularity in newform form from Theorem A and the narrowed row 6** (PROVED; as
`PrintsAnalytic.modularNewform_of_printed`). -/
theorem modularNewform_of_matching (hB : BCDTThmA) (hR : ShimuraMatchingRational)
    (hC : Carayol1986RationalNewformEulerFactors) (hF : Faltings1983EulerFactorRigidityQ) :
    ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform :=
  ZInQ.Manuscript.RC.PrintsAnalytic.modularNewform_of_bcdt_liCarayol hB
    (liCarayolNewformOfModular_of_matching hR hC hF)

/-! ## Row 9 -/

/-- The coefficient sequence of `E_ℓ` (`0` at `0`), as in `someLevelPeriodsRational_of_prints`. -/
def curveCoeffQ (ℓ : ℕ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else (((Ecurve ℓ).LFunction n : ℤ) : ℚ)

/-- **Row 9 at its consumed instances** (definition, Prop): Shimura 1973, Theorem 1, at the
rational normalized eigenforms of `Γ₀(M)` whose coefficient sequence is that of `E_ℓ`, `ℓ > 0`
(the instances at which `someLevelPeriodsRational_of_prints` applies the row, for `E = E_ℓ`). -/
def ShimuraThm1AtCurve : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → ∀ (M : ℕ) [NeZero M]
    (g : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) 2),
    IsNormalizedFullEigenformGamma0 M g →
      (∀ n : ℕ, (qExpansion 1 g).coeff n = (curveCoeffQ ℓ n : ℂ)) →
        ∃ A : WeierstrassCurve ℚ, A.IsElliptic ∧ ∃ x y, IsModularPointQ M A x y ∧
          (∃ c, PullbackIsMultiple A x y (qExpansion 1 g) c) ∧
            ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → (A.LFunction p : ℚ) = curveCoeffQ ℓ p

/-- **The printed row 9 gives the narrowed one** (PROVED: the instance `b := curveCoeffQ ℓ`). -/
theorem shimuraThm1AtCurve_of_thm1 (h : Shimura1973Thm1RationalGamma0) : ShimuraThm1AtCurve :=
  fun ℓ _ M _ g hg hb => h M g hg (curveCoeffQ ℓ) hb

/-- `SomeLevelPeriodsRational` at one curve (definition, Prop). -/
def SomeLevelAt (E : WeierstrassCurve ℚ) : Prop :=
  E.IsElliptic → IsModular E →
    ∃ (M : ℕ) (_ : 0 < M)
      (g : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) 2),
      (∀ n : ℕ, 0 < n → (qExpansion 1 g).coeff n = (E.LFunction n : ℂ)) ∧
        ∀ Lat : PeriodPair, IsLatticeOf E Lat → ∃ c : ℚ, IsParamScale M g Lat c

/-- `NewformPeriodsRational` at one curve (definition, Prop). -/
def NewformPeriodsAt (E : WeierstrassCurve ℚ) : Prop :=
  E.IsElliptic → ∀ (f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 (newformLevel E))) 2),
    (∀ n : ℕ, 0 < n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      ∀ Lat : PeriodPair, IsLatticeOf E Lat → ∃ c : ℚ, IsParamScale (newformLevel E) f Lat c

/-- **At one curve, the some-level statement gives the newform one** (PROVED; the proof of
`newformPeriodsRational_of_someLevel` at a fixed curve). -/
theorem newformPeriodsAt_of_someLevelAt {E : WeierstrassCurve ℚ} (h : SomeLevelAt E) :
    NewformPeriodsAt E := by
  intro hE f hf Lat hLat
  rcases Nat.eq_zero_or_pos (newformLevel E) with h0 | hpos
  · exact ⟨1, isParamScale_of_level_zero h0 f Lat⟩
  · obtain ⟨M, hM, g, hg, hscale⟩ := h hE (isModular_of_newformLevel_pos hpos)
    obtain ⟨c₀, hc₀⟩ := hscale Lat hLat
    have hfg : (⇑f : ℍ → ℂ) = ⇑g :=
      coe_eq_of_qExpansion_coeff_eq f g fun n hn => by rw [hf n hn, hg n hn]
    exact ⟨_, isParamScale_transport hM f g hfg Lat c₀ hc₀⟩

/-- **The some-level statement at `E_ℓ` from the narrowed row 9** (PROVED; the proof of
`someLevelPeriodsRational_of_prints` at `E = E_ℓ`, Shimura's quotient from `ShimuraThm1AtCurve`). -/
theorem someLevelAt_curve (hS : ShimuraThm1AtCurve) (hF : Faltings1983Kor2EllipticQ)
    (h0 : NewformOfModularCurveGlue) (h1 : ParametrizationPeriodsGlue)
    (h2 : IsogenyLatticeGlue) {ℓ : ℕ} (hℓ : 0 < ℓ) : SomeLevelAt (Ecurve ℓ) := by
  intro hE hmod
  obtain ⟨M, hM, g, heig, hcoef⟩ := h0 (Ecurve ℓ) hE hmod
  -- the rational coefficients of `g`
  set b : ℕ → ℚ := curveCoeffQ ℓ with hbdef
  have hb : ∀ n : ℕ, (qExpansion 1 g).coeff n = (b n : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [CuspFormClass.qExpansion_coeff_zero g one_pos (one_mem_strictPeriods_Gamma0 M)]
      simp [hbdef, curveCoeffQ]
    · rw [hcoef n hn]
      simp [hbdef, curveCoeffQ, hn.ne']
  have hb1 : b 1 = 1 := by
    have h := heig.1
    rw [hb 1] at h
    exact_mod_cast h
  have hgb : qExpansion 1 g = (PowerSeries.mk b).map (algebraMap ℚ ℂ) := by
    ext n
    simp [hb n]
  -- Shimura's quotient, in coordinates
  obtain ⟨A, hA, x, y, hpt, ⟨c, hpull⟩, S, hSp⟩ := hS ℓ hℓ M g heig hb
  have hc0 : c ≠ 0 := ne_zero_of_pullbackIsMultiple hpt.2.2.2 hpull
  -- the pull-back scalar is rational
  have hpull' : PullbackIsMultiple A x y ((PowerSeries.mk b).map (algebraMap ℚ ℂ)) c := by
    rw [← hgb]
    exact hpull
  obtain ⟨r, hr⟩ := exists_rat_eq_of_pullbackIsMultiple hpt.2.2.2 hb1 hpull'
  -- periods of `g` in a lattice of `A`
  have : A.IsElliptic := hA
  obtain ⟨LatA, hLatA⟩ := exists_isLatticeOf A
  have hscaleA : IsParamScale M g LatA c := h1 M g A hA x y hpt c hc0 hpull LatA hLatA
  -- Faltings: `A` is isogenous to `E_ℓ`
  have hiso : Nonempty (TauCeti.Isogeny A.toAffine (Ecurve ℓ).toAffine) := by
    refine hF A (Ecurve ℓ) hA hE ⟨S, fun p hp hpS => ?_⟩
    have h := hSp p hp hpS
    simp only [curveCoeffQ, hp.ne_zero, ite_false] at h
    exact_mod_cast h
  refine ⟨M, Nat.pos_of_ne_zero (NeZero.ne M), g, hcoef, fun Lat hLat => ?_⟩
  obtain ⟨s, hs0, hs⟩ := h2 A (Ecurve ℓ) hA hE hiso LatA Lat hLatA hLat
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hc0
    rw [← hr]
    simp
  refine ⟨s * r, ?_, fun γ hγ τ => ?_⟩
  · exact_mod_cast mul_ne_zero hs0 hr0
  · have hmem := hscaleA.2 γ hγ τ
    rw [← hr] at hmem
    have h3 := hs _ hmem
    push_cast
    rw [mul_assoc]
    exact h3

/-- **The form, the lattice and a rational scale of `E_ℓ`** (PROVED; the proof of
`Gz34Instance.curve_scale` with `NewformPeriodsRational` at `E_ℓ` only). -/
theorem curve_scaleAt (P : Prints) {ℓ : ℕ} (hℓ : 0 < ℓ) (hper : NewformPeriodsAt (Ecurve ℓ)) :
    ∃ (f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
          Subgroup (GL (Fin 2) ℝ)) 2) (Lat : PeriodPair) (κ : ℚ),
      (∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)) ∧
      IsLatticeOf (Ecurve ℓ) Lat ∧ IsParamScale (newformLevel (Ecurve ℓ)) f Lat (κ : ℂ) := by
  obtain ⟨-, f, hf⟩ := ZInQ.Manuscript.RC.Gz34Instance.curve_form P hℓ
  obtain ⟨Lat, hLat⟩ := ZInQ.Manuscript.RC.Gz34Instance.curve_lattice hℓ
  obtain ⟨κ, hκ⟩ := hper (ZInQ.Manuscript.RC.Gz34Instance.curve_elliptic hℓ) f hf Lat hLat
  exact ⟨f, Lat, κ, hf, hLat, hκ⟩

/-- **The scale of `E_ℓ` from the narrowed rows** (PROVED): the some-level statement at `E_ℓ`
(narrowed row 9, Faltings' isogeny row, the G0 glue from the narrowed row 6, G1 and G2 PROVED),
then `curve_scaleAt`. -/
theorem curve_scale_of_rows (P : Prints) (hR6 : ShimuraMatchingRational)
    (hR9 : ShimuraThm1AtCurve) (hF1 : Faltings1983Kor2EllipticQ)
    (hC : Carayol1986RationalNewformEulerFactors) (hF : Faltings1983EulerFactorRigidityQ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ (f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
          Subgroup (GL (Fin 2) ℝ)) 2) (Lat : PeriodPair) (κ : ℚ),
      (∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)) ∧
      IsLatticeOf (Ecurve ℓ) Lat ∧ IsParamScale (newformLevel (Ecurve ℓ)) f Lat (κ : ℂ) :=
  curve_scaleAt P hℓ (newformPeriodsAt_of_someLevelAt (someLevelAt_curve hR9 hF1
    (newformOfModularCurveGlue_of_matching hR6 hC hF)
    ZInQ.Contrib.RC53Assist.NewformPeriodsG1.parametrizationPeriodsGlue_holds
    ZInQ.Contrib.RC53Assist.NewformGlues.isogenyLatticeGlue_proved hℓ))

end ZInQ.Contrib.OneProof.Ms7Mx.G3a
