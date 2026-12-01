import ZInQKernel.Contrib.OneProof.Ms2Final.Cal

/-!
# The genuine Kummer data at an address

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141): the
ordinary compact Kummer complex `C_K` of `E^{(h)}` over `K = ℚ(√k)` is formed over a finite set of
places containing those above `2`, above `3ℓ` (the bad primes of `E`) and above `h`; over it
`E[2^∞]` is rational and `√h` is defined (tex 2747–2781 for the support).

Here the support is the set of places above a nonzero integer multiple of `6 h ℓ`. Over it:

* `placesOf_finite` (PROVED): the places above a nonzero integer form a finite set;
* `sqClass_mem_selmerGroup` (PROVED): the square class of `h` is unramified outside the places
  above `h`;
* `curve_baseChange_eq_curveEll` (PROVED): `E_ℓ = y² = x(x − ℓ)(x + 3ℓ)` over any field;
* `fullTorsion_support` (PROVED, from the tree's `fullTorsion_two_pow_of_goodReduction` and
  `hasGoodReductionAt_curveEll`): every `2`-power torsion point of `E_ℓ` is defined over `K_S`;
* **`kummerSupportData`** (definition): the support, its finiteness, `√h ∈ K_S` and the full
  torsion, as one record; **`genuineKummerDataAt`** (definition): the genuine Kummer data
  `GenuineKummerData K E_ℓ h` over the places above `6 h ℓ m`;
* `genuineKummerDataAt_support` (PROVED): its support contains the places above `3 h ℓ` (the field
  `hS` of the calibration model).

No choice is free: the support is the places above `6 h ℓ m`, the square root is the one the
tree's `exists_sqrt_mem_KS` provides, and the curve is `E_ℓ` itself.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.CoefModules (KS FullTorsion curveEll cubicCurve)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)

variable {K : Type} [Field K] [NumberField K]

/-- **The places above a nonzero integer form a finite set.** PROVED. -/
theorem placesOf_finite {N : ℤ} (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | ((N : ℤ) : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have hI : Ideal.span {((N : ℤ) : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  refine (Ideal.finite_factors hI).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  exact Ideal.dvd_span_singleton.mpr hv

/-- **The square class of `h` is unramified outside the places above `h`**: at a place not above
`h`, `h` is a unit, so its valuation is `0`. PROVED. -/
theorem sqClass_mem_selmerGroup {S : Set (HeightOneSpectrum (𝓞 K))} {h : ℤ} (h0 : h ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), ((h : ℤ) : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    ZInQ.Contrib.CloudB3RC53.RankCounts.KummerS.sqClass
        (Units.mk0 ((h : ℤ) : K) (by exact_mod_cast h0)) ∈
      (IsDedekindDomain.selmerGroup (S := S) (n := 2) (K := K) (R := 𝓞 K)) := by
  intro v hv
  have hnot : ((h : ℤ) : 𝓞 K) ∉ v.asIdeal := fun hm => hv (hS v hm)
  have hval : (HeightOneSpectrum.valuation K v) (((h : ℤ) : 𝓞 K) : K) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem v).mpr hnot
  have h1 : v.valuationOfNeZero (Units.mk0 ((h : ℤ) : K) (by exact_mod_cast h0)) = 1 := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq_one_iff]
    simpa using hval
  refine (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff v 2 _).mpr ?_
  rw [h1]
  simp

/-- **`E_ℓ = y² = x(x − ℓ)(x + 3ℓ)`** over any field of characteristic zero. PROVED. -/
theorem curve_baseChange_eq_curveEll (ℓ : ℕ) :
    (Ecurve ℓ).baseChange K = curveEll ((ℓ : ℕ) : K) := by
  ext <;> simp [Ecurve, curve, curveEll, cubicCurve] <;> ring

/-- **The support of the Kummer data**: the places above `6 h ℓ m`. Definition. -/
def kummerSupport (K : Type) [Field K] (h : ℤ) (ℓ : ℕ) (m : ℤ) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ((6 * h * ℓ * m : ℤ) : 𝓞 K) ∈ v.asIdeal}

omit [NumberField K] in
theorem mem_kummerSupport_of_dvd {h : ℤ} {ℓ : ℕ} {m : ℤ} {v : HeightOneSpectrum (𝓞 K)} {a : ℤ}
    (ha : a ∣ 6 * h * ℓ * m) (hv : ((a : ℤ) : 𝓞 K) ∈ v.asIdeal) : v ∈ kummerSupport K h ℓ m := by
  obtain ⟨c, hc⟩ := ha
  show ((6 * h * ℓ * m : ℤ) : 𝓞 K) ∈ v.asIdeal
  rw [hc, Int.cast_mul]
  exact v.asIdeal.mul_mem_right _ hv

theorem kummerSupport_finite {h : ℤ} {ℓ : ℕ} {m : ℤ} (h0 : h ≠ 0) (hℓ : 0 < ℓ) (hm : m ≠ 0) :
    (kummerSupport K h ℓ m).Finite :=
  placesOf_finite (by positivity)

omit [NumberField K] in
theorem two_mem_kummerSupport {h : ℤ} {ℓ : ℕ} {m : ℤ} (v : HeightOneSpectrum (𝓞 K))
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) : v ∈ kummerSupport K h ℓ m :=
  mem_kummerSupport_of_dvd (a := 2) ⟨3 * h * ℓ * m, by ring⟩ (by exact_mod_cast hv)

/-- **`E_ℓ` has good reduction outside the places above `6ℓ`.** PROVED (the tree's
`hasGoodReductionAt_curveEll`). -/
theorem goodReduction_outside_kummerSupport {h : ℤ} {ℓ : ℕ} {m : ℤ} :
    ∀ v ∉ kummerSupport K h ℓ m,
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange K) v := by
  intro v hv
  rw [curve_baseChange_eq_curveEll]
  have hℓv : (((ℓ : ℤ)) : 𝓞 K) ∉ v.asIdeal := fun hm =>
    hv (mem_kummerSupport_of_dvd (a := ℓ) ⟨6 * h * m, by ring⟩ hm)
  have h2 : (2 : 𝓞 K) ∉ v.asIdeal := fun hm => hv (two_mem_kummerSupport v hm)
  have h3 : (3 : 𝓞 K) ∉ v.asIdeal := fun hm =>
    hv (mem_kummerSupport_of_dvd (a := 3) ⟨2 * h * ℓ * m, by ring⟩ (by exact_mod_cast hm))
  have hval : v.valuation K (algebraMap (𝓞 K) K (((ℓ : ℤ)) : 𝓞 K)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem v).mpr hℓv
  have e2 : algebraMap (𝓞 K) K (((ℓ : ℤ)) : 𝓞 K) = ((ℓ : ℕ) : K) := by simp
  rw [e2] at hval
  exact ZInQ.Manuscript.RC.DivisionPoints.hasGoodReductionAt_curveEll v hval h2 h3

/-- **Every `2`-power torsion point of `E_ℓ` is defined over `K_S`** for `S` the places above
`6 h ℓ m`. PROVED (the tree's `fullTorsion_two_pow_of_goodReduction`). -/
theorem fullTorsion_kummerSupport (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] {h m : ℤ} (i : ℕ) :
    FullTorsion K (kummerSupport K h ℓ m) ((Ecurve ℓ).baseChange K) (2 ^ i) := by
  classical
  exact ZInQ.Manuscript.RC.DivisionPoints.fullTorsion_two_pow_of_goodReduction _
    (fun v hv => two_mem_kummerSupport v hv) goodReduction_outside_kummerSupport i

/-- **`√h` is defined over `K_S`** for `S` the places above `6 h ℓ m` (the tree's
`exists_sqrt_mem_KS`). PROVED. -/
theorem exists_sqrt_kummerSupport {h : ℤ} {ℓ : ℕ} {m : ℤ} (h0 : h ≠ 0) :
    ∃ s : KS K (kummerSupport K h ℓ m),
      s ^ 2 = algebraMap K (KS K (kummerSupport K h ℓ m)) ((h : ℤ) : K) ∧ s ≠ 0 := by
  obtain ⟨s, hs, hs0⟩ := ZInQ.Manuscript.RC.CoefModules.exists_sqrt_mem_KS K
    (kummerSupport K h ℓ m) (fun v hv => two_mem_kummerSupport v hv)
    (Units.mk0 ((h : ℤ) : K) (by exact_mod_cast h0))
    (sqClass_mem_selmerGroup h0 fun v hv =>
      mem_kummerSupport_of_dvd (a := h) ⟨6 * ℓ * m, by ring⟩ hv)
  exact ⟨s, by simpa using hs, hs0⟩

/-- **The genuine Kummer data at an address**: `E_ℓ` over `K` with the support of the places above
`6 h ℓ m`, the tree's square root of `h` in `K_S` and the full `2`-power torsion. Definition. -/
def genuineKummerDataAt (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] (h : ℤ) (m : ℤ) (hℓ : 0 < ℓ)
    (h0 : h ≠ 0) (hm : m ≠ 0) : GenuineKummerData K (Ecurve ℓ) h where
  S := kummerSupport K h ℓ m
  hSfin := kummerSupport_finite h0 hℓ hm
  W := (Ecurve ℓ).baseChange K
  hW := rfl
  s := (exists_sqrt_kummerSupport (K := K) (ℓ := ℓ) (m := m) h0).choose
  hs := (exists_sqrt_kummerSupport (K := K) (ℓ := ℓ) (m := m) h0).choose_spec.1
  hs0 := (exists_sqrt_kummerSupport (K := K) (ℓ := ℓ) (m := m) h0).choose_spec.2
  hFull := fullTorsion_kummerSupport ℓ

/-- **The support contains the places above `3 h ℓ`** (the field `hS` of the calibration model).
PROVED. -/
theorem genuineKummerDataAt_support (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] (h : ℤ) (m : ℤ) (hℓ : 0 < ℓ)
    (h0 : h ≠ 0) (hm : m ≠ 0) :
    ∀ v : HeightOneSpectrum (𝓞 K), ((3 * h * ℓ : ℤ) : 𝓞 K) ∈ v.asIdeal →
      v ∈ (genuineKummerDataAt (K := K) ℓ h m hℓ h0 hm).S :=
  fun v hv => mem_kummerSupport_of_dvd (a := 3 * h * ℓ) ⟨2 * m, by ring⟩ hv

end ZInQ.Contrib.OneProof.Ms3Calibration
