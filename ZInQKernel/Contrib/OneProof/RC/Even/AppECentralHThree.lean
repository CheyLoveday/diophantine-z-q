import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohDelta
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9CardKill
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCoeffZ
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlRealTwo
import ZInQKernel.Contrib.OneProof.GaloisConcreteGS

/-! # `H³(G_S, E[2ⁿ])` is killed by `2`

For a compact group `G`, a finite subgroup `H` whose order divides `2`, and a discrete `G`-module
`A` such that restriction `H^{q+1}(G, A) → H^{q+1}(H, A)` (continuous cochains) is injective,
`Ext^{q+1}(ℤ, A)` is killed by `2` (`two_nsmul_ext_of_res_injective`): through the comparison
`Ext ≃ H_cont` (`extContCohEquiv`), the class restricts into the continuous cohomology of the
finite group `H`, which is killed by `|H|` (`card_smul_continuousCohomology_eq_zero`).

For `G = G_S`, `H` the image of `Gal(ℂ/ℝ)` (order dividing `2`, `card_HrealS_dvd_two`) and
`A = E[2ⁿ](K_S)` (of order `4ⁿ`, `natCard_towerA`), the injectivity in degree `3` is
NSW (8.6.10)(ii) in the form `NSW8610iiZ` (`towerA_two_nsmul_H3`).
-/

open CategoryTheory Abelian ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT
  ZInQ.Manuscript.RC.Even

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier
  instDiscreteTopologyDiscModCarrier instDistribMulActionDiscModCarrier

/-- **Classes whose restriction to a subgroup of order dividing `2` is injective are killed by
`2`.** -/
theorem two_nsmul_ext_of_res_injective {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [HasExt (DiscMod G)] (H : Subgroup G) [Fintype H]
    (hH : Fintype.card H ∣ 2) (A : DiscMod G) (q : ℕ)
    (hres : Function.Injective
      (ModuleCat.Hom.hom (resCohomology ((discModToTopRep G).obj A) H (q + 1))))
    (x : Ext (trivialZDisc G) A (q + 1)) : (2 : ℕ) • x = 0 := by
  apply (extContCohEquiv A (q + 1)).injective
  rw [map_nsmul, map_zero]
  apply hres
  rw [map_nsmul, map_zero]
  obtain ⟨c, hc⟩ := hH
  rw [hc, mul_comm, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℤ (Fintype.card H),
    card_smul_continuousCohomology_eq_zero]

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-- **`H³(G_S, E[2ⁿ](K_S))` is killed by `2`**, from NSW (8.6.10)(ii) (`NSW8610iiZ`): restriction
to the real place is bijective in degrees `≥ 3`, and the real decomposition group has order
dividing `2`. -/
theorem towerA_two_nsmul_H3 (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hNSW : NSW8610iiZ S) (n : ℕ)
    (x : (gsDataS S invv invR).H 3 ((gsTowerS S E invv invR).A n)) : (2 : ℕ) • x = 0 := by
  let A : DiscMod (GS S) := towerA S E n
  have hcard : Nat.card (DiscModCarrier (GS S) A) = 4 ^ n := natCard_towerA S E hM W hW h2 hgood n
  have : Finite (DiscModCarrier (GS S) A) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by norm_num))
  have : ContinuousSMul (GS S) (DiscModCarrier (GS S) A) :=
    (discModToTopRep_isSmoothDiscrete (GS S) A).continuousSMul
  have hprime : ∀ p ∈ (Nat.card (DiscModCarrier (GS S) A)).primeFactors, p ∈ S := by
    intro p hp
    rw [hcard] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h4 : p ∣ 4 := hpp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
    have h22 : p ∣ 2 ^ 2 := by norm_num; exact h4
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h22)
    rw [hp2]
    exact h2
  have hbij := hNSW h2 (DiscModCarrier (GS S) A) hprime 3 le_rfl
  have : Fintype (HrealS S) := Fintype.ofFinite _
  have hH : Fintype.card (HrealS S) ∣ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact ExpStar.card_HrealS_dvd_two S invv invR
  exact two_nsmul_ext_of_res_injective (HrealS S) hH A 2 hbij.1 x

end ZInQ.Manuscript.RC.Even.AppE
