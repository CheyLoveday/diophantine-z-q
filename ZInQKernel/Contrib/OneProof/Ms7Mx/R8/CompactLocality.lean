import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.LevelCone
import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.TwoAdicLift

/-!
# The compact cyclotomic top cohomology and its finite-place localization, from the prints

`nekovarIntegralCompactLocality_of_print` derives the calibration bundle's field
`NekovarIntegralCompactLocality` (exact type) from:

* `PoitouTateH2Tail`: Milne, *Arithmetic Duality Theorems*, 2nd ed., Thm I.4.10(b) at `r = 2`
  (p. 57), with `γ²` as defined on p. 56 (the cited row);
* `MilneGlobalDimensionTwo`: Thm I.4.10(c) (p. 57), no real places;
* `MilneLocalDimensionTwo` and `MilneLocalFiniteness`: I.2.3 (p. 28) and I.2.1 (p. 27).

The proof works at the finite levels `ℤ/2^k(1)` (the tail of the Poitou–Tate sequence and the
vanishing of global cohomology in degree three describe degree three of the compact cone), and
passes to `ℤ₂(1)` by lifting cocycles, two-adic completeness and separation, and Nakayama's
lemma over `ℤ₂`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R8

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.RC53Assist.IntegralDuality ZInQ.Contrib.RC53Assist.InnerLimitArith
open ZInQ.Contrib.RC53Assist.CalibrationShape
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

/-- `2` is not a unit of the ring of integers of a number field. -/
theorem two_not_isUnit (K : Type) [Field K] [NumberField K] : ¬ IsUnit (2 : 𝓞 K) := by
  intro h
  have h1 := (NumberField.isUnit_iff_norm (x := (2 : 𝓞 K))).1 h
  have h2 : ((RingOfIntegers.norm ℚ (2 : 𝓞 K) : 𝓞 ℚ) : ℚ) =
      (2 : ℚ) ^ Module.finrank ℚ K := by
    rw [show (2 : 𝓞 K) = algebraMap (𝓞 ℚ) (𝓞 K) 2 from (map_ofNat _ 2).symm]
    rw [RingOfIntegers.norm_algebraMap]
    push_cast
    rfl
  rw [h2, abs_pow, abs_two] at h1
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have : (1 : ℚ) < 2 ^ Module.finrank ℚ K := one_lt_pow₀ (by norm_num) hpos.ne'
  linarith

/-- Some finite place lies above `2`. -/
theorem exists_place_above_two (K : Type) [Field K] [NumberField K] :
    ∃ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal := by
  have hne : Ideal.span {(2 : 𝓞 K)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact two_not_isUnit K
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  have h2 : (2 : 𝓞 K) ∈ P := hle (Ideal.mem_span_singleton_self 2)
  have hbot : P ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.mem_bot] at h2
    exact two_ne_zero h2
  exact ⟨⟨P, hP.isPrime, hbot⟩, h2⟩

/-- **The calibration field `NekovarIntegralCompactLocality`, from the prints.**
Kind: PROVED. -/
theorem nekovarIntegralCompactLocality_of_print
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : MilneGlobalDimensionTwo) (hLD : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) :
    NekovarIntegralCompactLocality := by
  intro K _ _ hK S hS h2 _
  have hq : ∀ v : Places K S,
      QuasiIsoAt (GHom.toCC (integralLocalToCompactTarget K S v)) 3 := fun v =>
    integralLocalToCompact_quasiIsoAt hloc hLD v
      (fun k => levelLocalToCompact_quasiIsoAt hPT hGD hK hS h2 k v)
  refine ⟨?_, hq⟩
  obtain ⟨w, hw⟩ := exists_place_above_two K
  let v0 : Places K S := ⟨w, h2 w hw⟩
  obtain ⟨e⟩ := integralLocal_shift_equiv hloc hLD v0
    (fun k => levelLocal_two_equiv hPT hK hS h2 k v0)
  have hiso : IsIso (HomologicalComplex.homologyMap
      (GHom.toCC (integralLocalToCompactTarget K S v0)) 3) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (hq v0)
  exact ⟨(asIso (HomologicalComplex.homologyMap
    (GHom.toCC (integralLocalToCompactTarget K S v0)) 3)).toLinearEquiv.symm.trans e⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R8
