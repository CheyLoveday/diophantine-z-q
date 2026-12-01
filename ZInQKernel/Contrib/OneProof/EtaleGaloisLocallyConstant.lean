import ZInQKernel.Contrib.OneProof.EtaleGaloisConstantSheaf
import ZInQKernel.Contrib.OneProof.EtaleGaloisGenericStalkIso
import ZInQKernel.Contrib.OneProof.EtaleGaloisCqOne

/-! # Local constancy of `F_N`, and the canonical map in degree one

## `GaloisSheafLocallyConstant M` (proved: `galoisSheafLocallyConstant`)

For a finite discrete `G_S`-module `N` of `2`-power order, `F_N` is finite locally constant of
`2`-power order on `U = Spec 𝓞_ℚ[1/(2M)]` (`IsFiniteLocallyConstantTwoPower`). The kernel `O` of the
action of `G_S` on `N` is open (`N` is finite and discrete); it contains the image of the elements
of `Gal(ℚ̄/ℚ)` fixing finitely many fields `L_1, …, L_k` unramified outside `S` pointwise
(`exists_list_of_isOpen`). The iterated base change `V` of the `Spec 𝓞_{L_i}[1/(2M)] → U` is finite,
étale and surjective, and the stabilizers of the points of its geometric generic fiber fix every
`L_i`, hence act trivially on `N` (`exists_finite_cover_fix_list`). So `p^* F_N` is the constant
sheaf `N` (`exists_iso_constantSheaf`), and `N` is finite of order `2^k`.

## The canonical map in degree one (`etaleGaloisCqBij_one`, `etaleGaloisCqBij_one_tower`)

With the generic stalk identification (`k16GenericStalk_nonempty`), the local constancy above,
the finiteness statement of Milne, ADT II, Theorem 2.13(a) (`ADTII213aGlobal`) and the printed
instance of Milne, ADT II, Proposition 2.9, in degree `1` (`MilneADTII29Printed … 1`), the
canonical map `H¹(G_S, N) → H¹(U, F_N)` is bijective for every finite `N` of `2`-power order
(`etaleGaloisCqBij_one_of`).

Scope of the application of Proposition 2.9: it is applied only to `F = F_N` with `N` finite of
`2`-power order (the hypothesis of `EtaleGaloisCqBij`), with `hF` the proved local constancy
`galoisSheafLocallyConstant M N hN` (the leaf's hypothesis `IsFiniteLocallyConstantTwoPower F`),
with `e` the proved identification `F_η̄ = N` (`k16GenericStalk_nonempty`), at `ℓ = 2`, which is
invertible on `U` (`k16_two_isUnit`), and in degree `r = 1`. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.K16Finiteness

section Generic

variable {S : Finset ℕ} {a₀ : 𝓞 ℚ} (c : Localization.Away a₀ →+* ℚ)

/-- **Local constancy over `𝓞_ℚ[1/a₀]`.** For `c : 𝓞_ℚ[1/a₀] → ℚ` injective, `a₀ ≠ 0` and every
prime of `S` dividing `a₀`, the sheaf `F_N` of a finite discrete `G_S`-module of `2`-power order is
finite locally constant of `2`-power order. -/
theorem isFiniteLocallyConstant_of_away [IsDedekindDomain (Localization.Away a₀)]
    (hc : Function.Injective c) (ha : Rat.ringOfIntegersEquiv a₀ ≠ 0)
    (hS : ∀ p ∈ S, (p : ℤ) ∣ Rat.ringOfIntegersEquiv a₀) (N : DiscreteModCat (GS S))
    (hN : IsFiniteTwoPower N) :
    IsFiniteLocallyConstantTwoPower
      ((sModuleSheaf (Spec.map (CommRingCat.ofHom c)) Qbar (resKS S) (continuous_resKS S)).obj N) := by
  obtain ⟨hfin, k, hk⟩ := hN
  have := hfin
  let O : Subgroup (GS S) := ⨅ n : N.obj.V, stabSubgroup N.obj n
  have hO : IsOpen (O : Set (GS S)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun n => N.property n
  obtain ⟨Ls, hLs⟩ := exists_list_of_isOpen O hO
  let e : Localization.Away a₀ ≃+* Localization.Away (Rat.ringOfIntegersEquiv a₀) :=
    IsLocalization.ringEquivOfRingEquiv (Localization.Away a₀)
      (T := Submonoid.powers (Rat.ringOfIntegersEquiv a₀))
      (Localization.Away (Rat.ringOfIntegersEquiv a₀)) Rat.ringOfIntegersEquiv
      (Submonoid.map_powers _ _)
  obtain ⟨W', g, hgf, hgs, hfix⟩ := exists_finite_cover_fix_list e
    (Spec.map (CommRingCat.ofHom c)) ha hS Ls
    (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of (Localization.Away a₀)))))
  have hp : W'.hom = g.left := by
    rw [← MorphismProperty.Over.w g]
    exact Category.comp_id _
  have hW'e : Etale W'.hom := W'.prop
  refine ⟨W'.left, W'.hom, ?_, hW'e, ?_, N.obj.V, inferInstance, hfin, k, hk, ?_⟩
  · rw [hp]
    exact hgf
  · rw [hp]
    exact hgs
  · refine exists_iso_constantSheaf (c := c) (p := W'.hom) (N := N) (hπ := continuous_resKS S) hc
      fun v τ hτ n => ?_
    have h1 : resKS S τ ∈ O := hLs τ fun L hL x hx => hfix v τ hτ L hL x hx
    exact (Subgroup.mem_iInf.1 h1) n

end Generic

section K16

variable (M : ℕ) [NeZero M]

/-- The lift `𝓞_ℚ[1/(2M)] → ℚ` (the ring map of `katoGTEtaQ M`). -/
abbrev k16Lift : Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)) →+* ℚ :=
  IsLocalization.Away.lift ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)) (k16_isUnit_twoM ℚ M (NeZero.ne M))

theorem k16Lift_injective : Function.Injective (k16Lift M) := by
  let _ : Algebra (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ := (k16Lift M).toAlgebra
  have : IsScalarTower (𝓞 ℚ) (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))
      (k16_isUnit_twoM ℚ M (NeZero.ne M)) x).symm
  have : IsDomain (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) := katoCycIsDomainBaseFull M
  have : IsFractionRing (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) _ ℚ
  exact IsFractionRing.injective (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ

theorem k16_twoM_ne_zero : (2 : 𝓞 ℚ) * (M : 𝓞 ℚ) ≠ 0 := by
  intro h
  have hu := k16_isUnit_twoM ℚ M (NeZero.ne M)
  rw [h, map_zero] at hu
  exact not_isUnit_zero hu

theorem k16_isDedekindDomain : IsDedekindDomain (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) := by
  have : IsDomain (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) := katoCycIsDomainBaseFull M
  exact IsLocalization.isDedekindDomain (𝓞 ℚ)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (k16_twoM_ne_zero M)) _

omit [NeZero M] in
/-- `ℓ = 2` is invertible on `U = Spec 𝓞_ℚ[1/(2M)]`. -/
theorem k16_two_isUnit :
    IsUnit (algebraMap (𝓞 ℚ) (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) 2) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
    ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- **`GaloisSheafLocallyConstant M` holds**: the sheaf of a finite discrete `G_S`-module of
`2`-power order is finite locally constant of `2`-power order on `U = Spec 𝓞_ℚ[1/(2M)]`. -/
theorem galoisSheafLocallyConstant : GaloisSheafLocallyConstant M := by
  intro N hN
  have := k16_isDedekindDomain M
  exact isFiniteLocallyConstant_of_away (k16Lift M) (k16Lift_injective M)
    (by
      rw [map_mul, map_natCast, map_ofNat]
      exact mul_ne_zero two_ne_zero (by exact_mod_cast NeZero.ne M))
    (fun p hp => by
      rw [map_mul, map_natCast, map_ofNat]
      exact k16S_dvd M p hp) N hN

/-- **The canonical map is bijective in degree one**, for every finite discrete `G_S`-module `N`
of `2`-power order, from the finiteness statement ADT II 2.13(a) and the printed instance of
ADT II 2.9 in degree `1` (applied to `F_N` with the proved local constancy and generic stalk). -/
theorem etaleGaloisCqBij_one (hFin : ADTII213aGlobal)
    (hP : ∀ (N : DiscreteModCat (GS (k16S M))) (hN : IsFiniteTwoPower N),
      MilneADTII29Printed M ((k16SModuleSheaf M).obj N) (galoisSheafLocallyConstant M N hN) N
        (k16GenericStalk_nonempty M N) 1)
    (N : DiscreteModCat (GS (k16S M))) : EtaleGaloisCqBij M (etaleGaloisExactE M) N 1 :=
  etaleGaloisCqBij_one_of M (etaleGaloisExactE M) hFin N (galoisSheafLocallyConstant M N)
    (k16GenericStalk_nonempty M N) (hP N)

/-- **The tower form**: for a tower of finite discrete `G_S`-modules of `2`-power order, the
canonical map is bijective in degree one at every level, from ADT II 2.13(a) and the printed
instance of ADT II 2.9 in degree `1` at the levels of the tower only. -/
theorem etaleGaloisCqBij_one_tower (hFin : ADTII213aGlobal)
    (N : ℕ → DiscreteModCat (GS (k16S M))) (hN : ∀ n, IsFiniteTwoPower (N n))
    (hP : ∀ n, MilneADTII29Printed M ((k16SModuleSheaf M).obj (N n))
      (galoisSheafLocallyConstant M (N n) (hN n)) (N n) (k16GenericStalk_nonempty M (N n)) 1) :
    ∀ n, EtaleGaloisCqBij M (etaleGaloisExactE M) (N n) 1 := fun n =>
  etaleGaloisCqBij_one_of M (etaleGaloisExactE M) hFin (N n)
    (galoisSheafLocallyConstant M (N n)) (k16GenericStalk_nonempty M (N n)) fun _ => hP n

end K16

end ZInQ.Contrib.EtaleGaloisComparison
