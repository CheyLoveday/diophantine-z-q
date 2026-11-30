import ZInQKernel.Contrib.OneProof.RC.Even.KatoLambdaRing
import ZInQKernel.Contrib.OneProof.RC.Even.AppENonvanishing

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): localizations of Kato's `ℤ₂[Δ][[T]]` through the
augmentation

The vanishing step of App E ¶7 (tex 7209–7222) works in `R ⊗_{ℤ₂[[G_∞]]} 𝐇¹` with `R = A_𝔭`. To
apply `tmul_ne_zero_of_localization_specializations`, one needs `R` to be a localization of
Kato's Iwasawa algebra `ℤ₂[Δ][[T]]` (`KatoLam`), under the algebra structure through the
augmentation `δ ↦ 1`. This file proves that, for any ring `R` (all PROVED; Mathlib and
`KatoLambdaRing` only):

* `isLocalization_katoLam`: let `e : ℤ₂[[T]] → Λ'` be a ring isomorphism (for example onto the
  cyclotomic Iwasawa ring), and `R` a localization `S'⁻¹Λ'` with `e(2) ∈ S'`, viewed as a
  `KatoLam`-algebra through `e ∘ katoAug`. Then `R` is the localization of `KatoLam` at
  `(e ∘ katoAug)⁻¹ S'`. The kernel of the augmentation is killed by `1 + δ`, whose augmentation is
  `2 ∈ S'`. A naive choice of denominators without `1 + δ` fails, since `KatoLam` has two
  `δ`-components and `A_𝔭` sees only one of them.
* `tmul_ne_zero_of_katoLam`: the nonvanishing theorem of `AppENonvanishing.lean` for
  `R ⊗_{KatoLam} H`, with `R` a localization of `Λ'` through `e ∘ katoAug`.

The instance `R = A_𝔭` is in `AppEKatoLocalizationAtPrime.lean`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even PowerSeries

attribute [local instance] Nat.fact_prime_two

/-- **`R` as a localization of Kato's Iwasawa algebra** (PROVED). The algebra structure on `R` is
through `e ∘ katoAug`, where `e` is a ring isomorphism. -/
theorem isLocalization_katoLam {Λ' : Type} [CommRing Λ'] {R : Type} [CommRing R]
    [Algebra KatoLam R] [Algebra Λ' R] (e : PowerSeries ℤ_[2] →+* Λ')
    (he : Function.Bijective e)
    (halg : ∀ a, algebraMap KatoLam R a = algebraMap Λ' R (e (katoAug a)))
    (S' : Submonoid Λ') [IsLocalization S' R] (h2 : e 2 ∈ S') :
    IsLocalization (S'.comap (e.comp katoAug)) R := by
  refine isLocalization_comap_of_surjective (e.comp katoAug) ?_ halg S' ?_
  · intro z
    obtain ⟨f, rfl⟩ := he.2 z
    exact ⟨katoIncl f, by rw [RingHom.comp_apply, katoAug_katoIncl]⟩
  · intro x hx
    refine ⟨katoSum, ?_, katoSum_mul_eq_zero ?_⟩
    · rw [RingHom.comp_apply, katoAug_katoSum]
      exact h2
    · apply he.1
      rw [map_zero]
      exact hx

/-- **`1 ⊗ y ≠ 0` over a localization of Kato's Iwasawa algebra** (PROVED; tex 7209–7222). The
`KatoLam`-algebra structure on `R` is through `e ∘ katoAug`, `R = S'⁻¹Λ'` with `e(2) ∈ S'` and
`0 ∉ S'`. The specializations `sp_i` are semilinear along `ev_i ∘ katoAug`, where the
`ev_i : ℤ₂[[T]] → F` agree with `ι₀` on constants and send `T` to pairwise distinct points,
indexed by an infinite type. If only finitely many `sp_i(y)` vanish, then `1 ⊗ y ≠ 0` in
`R ⊗_{KatoLam} H`. -/
theorem tmul_ne_zero_of_katoLam {Λ' : Type} [CommRing Λ'] {R : Type} [CommRing R]
    [Algebra KatoLam R] [Algebra Λ' R] (e : PowerSeries ℤ_[2] →+* Λ') (he : Function.Bijective e)
    (halg : ∀ a, algebraMap KatoLam R a = algebraMap Λ' R (e (katoAug a)))
    (S' : Submonoid Λ') [IsLocalization S' R] (h2 : e 2 ∈ S') (h0 : (0 : Λ') ∉ S')
    {H : Type} [AddCommGroup H] [Module KatoLam H]
    {ι : Type} [Infinite ι] {F : Type} [Field F] [CharZero F] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (ι₀ : ℤ_[2] →+* F)
    (ev : ι → PowerSeries ℤ_[2] →+* F) (hC : ∀ i (a : ℤ_[2]), ev i (C a) = ι₀ a)
    (hx : Function.Injective fun i => ev i X) (sp : ∀ i, H →+ V i)
    (hsp : ∀ i (l : KatoLam) (m : H), sp i (l • m) = (ev i).comp katoAug l • sp i m) (y : H)
    (hy : {i | sp i y = 0}.Finite) : (1 : R) ⊗ₜ[KatoLam] y ≠ 0 := by
  have hloc := isLocalization_katoLam e he halg S' h2
  refine tmul_ne_zero_of_localization_specializations (S'.comap (e.comp katoAug)) katoAug
    (fun s hs h => h0 ?_) ι₀ ev hC hx sp hsp y hy
  have hs' : e (katoAug s) ∈ S' := hs
  rwa [h, map_zero] at hs'

end ZInQ.Manuscript.RC.Even.AppE
