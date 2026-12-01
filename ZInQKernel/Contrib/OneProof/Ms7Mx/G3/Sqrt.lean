import ZInQKernel.Contrib.OneProof.Ms7E6.Stage.MovingInertia
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.LocalGlobal
import ZInQKernel.Contrib.TauCeti.NumberTheory.LocalField.Unramified.Maximal
import ZInQKernel.Contrib.TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The square-root input `SqrtInertiaFixed`, PROVED

Manuscript `diophantine_zq.tex`, tex 2724–2737 (the coefficient modules `M_i` carry the quadratic
character `χ_h`) and tex 4774–4777 (an inertia element at a moving prime acts on `M_i` as `1 + t`;
it fixes `√h`).

`Ms7E6.SqrtInertiaFixed` asks: for a number field `K`, a support `S`, an element `x ∈ K_S` with
`x² = h ∈ ℤ`, a prime `p ∤ 2h` and a place `v` of `K` above `p`, every element of the inertia
subgroup of `G_{K_v}` fixes `x` through the localization `G_{K_v} → G_{K,S}`. The proof is local.

* The image `y = j(x)` of `x` in `K̄_v`, along the embedding `j : K_S → K̄_v` behind the
  localization map (`KummerMaps.embS`), satisfies `y² = h`.
* Since `v` lies above `p` and `p ∤ 2h`, the integer `h` is a unit of `K_v` (it lies in the unit
  filtration of level `0`) and the residue characteristic of `K_v` does not divide `2`.
* So `y` lies in the maximal unramified extension of `K_v`
  (`TauCeti.mem_maximalUnramifiedExtension_of_pow_eq`: a root of a unit, of exponent prime to the
  residue characteristic, is unramified), and the inertia subgroup fixes that extension
  (`TauCeti.mem_inertiaSubgroup_iff`).
* The embedding `j` is injective and intertwines the localization with the local action
  (`KummerMaps.embS_locMap`), so the localized inertia element fixes `x`.

## Main results

* `not_mem_of_isCoprime` (PROVED): two coprime integers do not both lie in a prime of `𝓞 K`.
* **`sqrtInertiaFixed_proved`** (PROVED): `Ms7E6.SqrtInertiaFixed`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
  ZInQ.Manuscript.RC.KummerMaps

/-- **Coprime integers do not both lie in a prime of `𝓞 K`.** PROVED. -/
theorem not_mem_of_isCoprime {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {a b : ℤ} (hab : IsCoprime a b) (ha : (a : 𝓞 K) ∈ v.asIdeal) : (b : 𝓞 K) ∉ v.asIdeal := by
  intro hb
  obtain ⟨u, w, huw⟩ := hab
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have hmem : ((u * a + w * b : ℤ) : 𝓞 K) ∈ v.asIdeal := by
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)
  rwa [huw, Int.cast_one] at hmem

/-- **`SqrtInertiaFixed`** (tex 2724–2737, 4774–4777). PROVED: the image of `x` in `K̄_v` is a
square root of a unit of `K_v`, of exponent `2` prime to the residue characteristic, hence lies in
the maximal unramified extension, which inertia fixes. -/
theorem sqrtInertiaFixed_proved : ZInQ.Contrib.OneProof.Ms7E6.SqrtInertiaFixed := by
  intro K _ _ S x h hx p hp hph v hv σ hσ
  have hv' : ((p : ℤ) : 𝓞 K) ∈ v.asIdeal := hv
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop2 : IsCoprime (p : ℤ) 2 :=
    (hpZ.irreducible.coprime_iff_not_dvd).2 fun hd => hph (dvd_mul_of_dvd_left hd h)
  have hcoph : IsCoprime (p : ℤ) h :=
    (hpZ.irreducible.coprime_iff_not_dvd).2 fun hd => hph (dvd_mul_of_dvd_right hd 2)
  have h2 : ((2 : ℤ) : 𝓞 K) ∉ v.asIdeal := not_mem_of_isCoprime v hcop2 hv'
  have hh : ((h : ℤ) : 𝓞 K) ∉ v.asIdeal := not_mem_of_isCoprime v hcoph hv'
  have hchar : ¬ ringChar (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) ∣ 2 := by
    rw [HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff v]
    exact_mod_cast h2
  have h0 : h ≠ 0 := by
    rintro rfl
    exact hph (by simp)
  set a : Kˣ := Units.mk0 (h : K) (Int.cast_ne_zero.2 h0) with ha
  have hval : HeightOneSpectrum.valuation K v (a : K) = 1 := by
    rw [ha, Units.val_mk0, ← map_intCast (algebraMap (𝓞 K) K),
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hh
  have hu := (HeightOneSpectrum.unitsMap_algebraMap_mem_unitFiltration_zero_iff v a).2 hval
  have hy2 : (embS K S v x) ^ 2 =
      algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
        ((Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a :
          (v.adicCompletion K)ˣ) : v.adicCompletion K) := by
    rw [← map_pow, hx, AlgHom.commutes, Units.coe_map, ha, Units.val_mk0]
    exact IsScalarTower.algebraMap_apply K (v.adicCompletion K)
      (AlgebraicClosure (v.adicCompletion K)) (h : K)
  have hyU := TauCeti.mem_maximalUnramifiedExtension_of_pow_eq hchar hu hy2
  apply embS_injective K S v
  rw [embS_locMap]
  exact (TauCeti.mem_inertiaSubgroup_iff.1 hσ) _ hyU

end ZInQ.Contrib.OneProof.Ms7Mx.G3
