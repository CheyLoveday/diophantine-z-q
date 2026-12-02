import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.AtkinLiRow
import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Twists
import ZInQKernel.Contrib.OneProof.CasselsIV.RowsFold

/-!
# Route C+: the rank part from Gross–Zagier and an all-`n` newform of each curve

When the newform of `E_l` has the coefficients of `E_l` at every `n > 0`, Gross–Zagier's Theorem
(7.3) (`HRankTwist.GZThm73NonTorsionAtLevel`) applies to it directly: the skeleton's prime-by-prime
identification (the local rows R2–R5, R6S′, R6a, the trace dictionary and `CarayolAbstract`) is not
needed.

* `hRankV1Target_of_allN` (PROVED): `HRankV1Target` from R1, all-`n` newforms of the curves
  (`RouteC.AllNNewformOfCurves`) and `CurveLFacts`.
* `hRankV1Target_of_rows_allN` (PROVED): with `CurveLFacts` discharged by `curve_facts`.
* `poleCompleteness_of_allN_casselsIV` (PROVED): pole completeness from R1, all-`n` newforms of the
  curves, Theorem 5.3 and Cassels's Theorem 1.1, as `poleCompleteness_of_rows_casselsIV`.
* `allNNewformOfCurves_of_atkinLi` (PROVED): all-`n` newforms of the curves from the newform of
  level `24` (`ES24`) and Atkin–Li's twist row (`RouteC.AtkinLiTwistNewform`) at `D = l`, through
  route C's `RouteC.LFunction_qtwist_ecurve_eq` and `RouteC.curve_one_LFunction_even`.
* `hRankV1Target_of_rows_cplus`, `poleCompleteness_of_rows_casselsIV_cplus` (PROVED): the rank
  target and pole completeness from R1, `ES24`, the Atkin–Li row, Theorem 5.3 and Cassels's
  Theorem 1.1.

Kind: PROVED.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

/-- **`HRankV1Target` from Gross–Zagier and all-`n` newforms of the curves.** At `l`, the newform of
`E_l` with the coefficients of `E_l` at every `n > 0` is the input of Gross–Zagier's Theorem (7.3).
PROVED. -/
theorem hRankV1Target_of_allN (hR1 : HRankTwist.GZThm73NonTorsionAtLevel)
    (hAll : RouteC.AllNNewformOfCurves) (hE : CurveLFacts) : HRankV1Target := by
  intro l hl hsf h12 hA
  obtain ⟨F, hF, hL, h1, hd⟩ := value_deriv_of_analyticRankOne hA
  obtain ⟨-, -, hunit, -⟩ := hE l hl hsf h12
  have hEll : (curve (l : ℚ)).IsElliptic := ⟨hunit⟩
  obtain ⟨M, hM, g, hχ, hall⟩ := hAll l hl hsf h12
  exact hR1 _ hEll M g hχ hall F hF hL h1 hd

/-- **`HRankV1Target` from the rows of route C+**, with `CurveLFacts` discharged by
`curve_facts`. PROVED. -/
theorem hRankV1Target_of_rows_allN (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (hAll : RouteC.AllNNewformOfCurves) : HRankV1Target :=
  hRankV1Target_of_allN gzThm73NonTorsionAtLevel hAll curve_facts

-- adapted from ZInQKernel/Contrib/OneProof/CasselsIV/RowsFold.lean:57
-- (the rank input is `hRankV1Target_of_rows_allN`)
/-- **The pole construction from Gross–Zagier, all-`n` newforms of the curves and Cassels's
Theorem 1.1.** PROVED. -/
theorem poleCompleteness_of_allN_casselsIV
    (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (hAll : RouteC.AllNNewformOfCurves)
    (hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine)
    (hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic) :
    ZInQ.Manuscript.PoleCompleteness :=
  ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_casselsIV hRC hCT
    (ZInQ.Manuscript.PoleRC.poleRCPointHyp_of_hRankV1Target
      (hRankV1Target_of_rows_allN gzThm73NonTorsionAtLevel hAll))

/-! ### The bridge from the Atkin–Li row -/

/-- **All-`n` newforms of the curves from the newform of level `24` and Atkin–Li's twist row.**
At `l` (`0 < l` squarefree, `l ≡ 11 (mod 12)`, so `l` is odd and prime to `3`), the twist of the
newform `f` of level `24` (`ES24`) by the quadratic character of `ℚ(√l)` is a newform `h` of trivial
character with `aₙ(h) = χ_l(n) aₙ(E₁)` (`AtkinLiTwistNewform` at `D = l`). This is `aₙ(E_l)`: at odd
`n`, `χ_l(n) = (l/n)` and `aₙ(E_l) = (l/n) aₙ(E₁)` (`RouteC.LFunction_qtwist_ecurve_eq`, with
`E_l = E₁^{(l)}`); at even `n`, `aₙ(E₁) = 0` (`RouteC.curve_one_LFunction_even`), so both sides are
`0`. PROVED. -/
theorem allNNewformOfCurves_of_atkinLi (hES : ES24) (hAL : RouteC.AtkinLiTwistNewform) :
    RouteC.AllNNewformOfCurves := by
  intro l hl hsf h12
  obtain ⟨f, hfχ, hf⟩ := hES
  have hsqZ : Squarefree (l : ℤ) := Int.squarefree_natCast.mpr hsf
  have hoddN : Odd l := Nat.odd_iff.mpr (by omega)
  have hoddZ : Odd (l : ℤ) := (Int.odd_coe_nat l).mpr hoddN
  have h3 : ¬ (3 : ℤ) ∣ (l : ℤ) := by
    intro h
    have h' : (3 : ℕ) ∣ l := Int.natCast_dvd_natCast.mp h
    omega
  obtain ⟨M, hM, h, hχ, hh⟩ := hAL f hfχ (l : ℤ) hsqZ hoddZ h3
  refine ⟨M, hM, h, hχ, fun n hn => ?_⟩
  have hE : ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve 1) ((l : ℤ) : ℚ) =
      curve (l : ℚ) := by
    rw [RouteC.curve_eq_qtwist (l : ℚ)]
    simp only [ZInQ.Contrib.CloudB3RC53.Ecurve, Nat.cast_one, Int.cast_natCast]
  have hcurve : (curve (l : ℚ)).LFunction n =
      jacobiSym (l : ℤ) n * (curve (1 : ℚ)).LFunction n := by
    have h1 := RouteC.LFunction_qtwist_ecurve_eq 1 (l : ℤ)
      (by rw [Nat.cast_one, one_mul]; exact hsqZ) (by rw [Nat.cast_one, one_mul]; exact hoddZ) n
    rw [hE, Nat.cast_one, one_mul] at h1
    exact h1
  rw [hh n hn, hf n hn, hcurve]
  rcases Nat.even_or_odd n with he | ho
  · rw [RouteC.curve_one_LFunction_even he]
    simp
  · have hv : padicValNat 2 n = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ho))
    have hk : RouteC.kronChar (l : ℤ) n = jacobiSym (l : ℤ) n := by
      simp only [RouteC.kronChar, hv, pow_zero, one_mul, Nat.div_one]
    rw [hk]
    push_cast
    ring

/-- **`HRankV1Target` from the rows of route C+**: R1, the newform of level `24` and Atkin–Li's
twist row. PROVED. -/
theorem hRankV1Target_of_rows_cplus (es24 : ES24)
    (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (atkinLiTwistNewform : RouteC.AtkinLiTwistNewform) : HRankV1Target :=
  hRankV1Target_of_rows_allN gzThm73NonTorsionAtLevel
    (allNNewformOfCurves_of_atkinLi es24 atkinLiTwistNewform)

/-- **The pole construction from the rows of route C+ and Cassels's Theorem 1.1**: R1, the newform
of level `24`, Atkin–Li's twist row, Theorem 5.3 and Cassels (1962), Theorem 1.1. PROVED. -/
theorem poleCompleteness_of_rows_casselsIV_cplus (es24 : ES24)
    (gzThm73NonTorsionAtLevel : HRankTwist.GZThm73NonTorsionAtLevel)
    (atkinLiTwistNewform : RouteC.AtkinLiTwistNewform)
    (hRC : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine)
    (hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic) :
    ZInQ.Manuscript.PoleCompleteness :=
  poleCompleteness_of_allN_casselsIV gzThm73NonTorsionAtLevel
    (allNNewformOfCurves_of_atkinLi es24 atkinLiTwistNewform) hRC hCT

end ZInQ.Manuscript.PoleS12.HRankV1
