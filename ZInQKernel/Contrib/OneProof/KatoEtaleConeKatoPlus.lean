import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsPlus
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoAlg

/-! # The `e₊`-comparison after base change along the augmentation `δ ↦ 1`

For a commutative `Λ`-algebra `R` (`Λ = fullIwasawaRing`) in which `2` is a unit and `δ = [-1]`
maps to `1`:

* `katoCKBC_map_smul`: base change carries `l • 𝟙` to `algebraMap l • 𝟙`;
  `katoCKEPlusMap_eq_smul`, `katoCKEPlusMap_eq_id`: `e₊ = (1 + δ)/2 = 𝟙` on `R ⊗_Λ katoKOHMod`;
  `katoCKEPlusTopIso`: `e₊(R ⊗_Λ katoKOHMod) ≅ R ⊗_Λ katoKOHMod`; `katoCKBCIso`:
  `R ⊗_Λ katoKOHMod ≅ R ⊗_Λ katoKOGamMod` (functor `katoKOBC`).
* `katoCKPlusEquiv`: the same with `TensorProduct`, `p₊ ⊗ 1` with inverse `(s₊ ⊗ 1)/2`, in every
  degree `q`.
* `katoCKAlgOfCyc`: a `cycIwasawaRing`-algebra is a `Λ`-algebra through `katoCKTwist = ι ∘ fullProj`;
  for it `δ ↦ 1` (`katoCK_cyc_fullSign`). -/

open CategoryTheory

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section BC

variable (R : Type) [CommRing R] [Algebra fullIwasawaRing R]

/-- **Base change carries the action of `l ∈ Λ` to multiplication by its image in `R`.** -/
theorem katoCKBC_map_smul (l : fullIwasawaRing) (X : ModuleCat.{0} fullIwasawaRing) :
    (katoKOBC R).map (l • 𝟙 X) = algebraMap fullIwasawaRing R l • 𝟙 _ := by
  unfold katoKOBC
  refine ModuleCat.ExtendScalars.hom_ext fun m => ?_
  erw [ModuleCat.ExtendScalars.map_tmul]
  let one : (ModuleCat.restrictScalars (algebraMap fullIwasawaRing R)).obj (ModuleCat.of R R) :=
    (1 : R)
  let z : (ModuleCat.extendScalars (algebraMap fullIwasawaRing R)).obj X := one ⊗ₜ[fullIwasawaRing] m
  change _ = algebraMap fullIwasawaRing R l • z
  erw [ModuleCat.ExtendScalars.smul_tmul]
  exact (TensorProduct.smul_tmul (R := fullIwasawaRing) (R' := fullIwasawaRing) l one m).symm

end BC

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)
  (R : Type) [CommRing R] [Algebra fullIwasawaRing R] (h2 : IsUnit (2 : R))

/-- **`e₊ = (1 + δ)/2`** on `R ⊗_Λ katoKOHMod`, `δ` the image of `[-1] ∈ Λ`. -/
theorem katoCKEPlusMap_eq_smul :
    katoKOEPlusMap M q t hA R h2 =
      (katoKOHalf R h2 * (1 + algebraMap fullIwasawaRing R fullSign)) • 𝟙 _ := by
  rw [katoKOEPlusMap, deltaCEPlus, katoKODKato_eq_smul, katoCKBC_map_smul]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [mul_smul, add_smul, one_smul, smul_add,
    smul_comm (algebraMap fullIwasawaRing R fullSign) (katoKOHalf R h2) z]

variable (hδ : algebraMap fullIwasawaRing R fullSign = 1)

include hδ in
/-- **`e₊ = 𝟙`** when `δ ↦ 1`. -/
theorem katoCKEPlusMap_eq_id : katoKOEPlusMap M q t hA R h2 = 𝟙 _ := by
  rw [katoCKEPlusMap_eq_smul, hδ, one_add_one_eq_two, IsUnit.val_inv_mul, one_smul]

/-- `e₊(R ⊗_Λ katoKOHMod)` is all of `R ⊗_Λ katoKOHMod` when `δ ↦ 1`. -/
def katoCKEPlusTopIso :
    ModuleCat.of R (katoKOEPlus M q t hA R h2) ≅ (katoKOBC R).obj (katoKOHMod M q t hA) where
  hom := katoKOEPlusI M q t hA R h2
  inv := katoKOEPlusR M q t hA R h2
  hom_inv_id := katoKOEPlus_ir M q t hA R h2
  inv_hom_id := by rw [katoKOEPlus_ri, katoCKEPlusMap_eq_id M q t hA R h2 hδ]

/-- **(F1, functor form)** `R ⊗_Λ katoKOHMod ≅ R ⊗_Λ katoKOGamMod` when `2 ∈ Rˣ` and `δ ↦ 1`
(`e₊ = 𝟙`, then `katoKOPlusIso`). -/
def katoCKBCIso :
    (katoKOBC R).obj (katoKOHMod M q t hA) ≅ (katoKOBC R).obj (katoKOGamMod M q t hA) :=
  (katoCKEPlusTopIso M q t hA R h2 hδ).symm ≪≫ katoKOPlusIso M q t hA R h2

theorem katoCKBCIso_hom :
    (katoCKBCIso M q t hA R h2 hδ).hom = (katoKOBC R).map (katoKOPKato M q t hA) := by
  rw [katoCKBCIso, Iso.trans_hom, Iso.symm_hom, katoKOPlusIso_hom, katoCKEPlusTopIso,
    ← Category.assoc, katoKOEPlus_ri, katoCKEPlusMap_eq_id M q t hA R h2 hδ, Category.id_comp]

/-- `p₊ s₊ = 2`, elementwise. -/
theorem katoCK_sp_apply (y : katoKOGamMod M q t hA) :
    (katoKOPKato M q t hA).hom ((katoKOSKato M q t hA).hom y) = (2 : ℕ) • y := by
  have h := congrArg (fun f => f.hom y) (katoKO_rel_kato M q t hA).sp
  simpa using h

/-- `s₊ p₊ = 1 + δ`, elementwise. -/
theorem katoCK_ps_apply (x : katoKOHMod M q t hA) :
    (katoKOSKato M q t hA).hom ((katoKOPKato M q t hA).hom x) = x + fullSign • x := by
  have h := congrArg (fun f => f.hom x) (katoKO_rel_kato M q t hA).ps
  rw [katoKODKato_eq_smul] at h
  simpa using h

include hδ in
theorem katoCK_tmul_fullSign (r : R) (x : katoKOHMod M q t hA) :
    r ⊗ₜ[fullIwasawaRing] (fullSign • x) = r ⊗ₜ[fullIwasawaRing] x := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, hδ, one_mul]

/-- **(F1, tensor form)** `R ⊗_Λ 𝐇^q ≃ R ⊗_Λ lim_n lim_m H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[Γ_n]))`,
`r ⊗ x ↦ r ⊗ p₊ x`, inverse `r ⊗ y ↦ r/2 ⊗ s₊ y`, when `2 ∈ Rˣ` and `δ ↦ 1`. -/
def katoCKPlusEquiv :
    R ⊗[fullIwasawaRing] katoKOHMod M q t hA ≃ₗ[R] R ⊗[fullIwasawaRing] katoKOGamMod M q t hA :=
  LinearEquiv.ofLinearMap ((katoKOPKato M q t hA).hom.baseChange R)
    (katoKOHalf R h2 • (katoKOSKato M q t hA).hom.baseChange R)
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r y =>
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          LinearMap.map_smul, katoCK_sp_apply, LinearMap.id_apply]
        rw [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_ofNat,
          IsUnit.val_inv_mul, one_smul]
      | add a b ha hb => rw [map_add, ha, hb, map_add])
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r x =>
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          katoCK_ps_apply, LinearMap.id_apply]
        rw [TensorProduct.tmul_add, katoCK_tmul_fullSign M q t hA R hδ, ← two_smul R,
          smul_smul, IsUnit.val_inv_mul, one_smul]
      | add a b ha hb => rw [map_add, ha, hb, map_add])

theorem katoCKPlusEquiv_tmul (r : R) (x : katoKOHMod M q t hA) :
    katoCKPlusEquiv M q t hA R h2 hδ (r ⊗ₜ x) = r ⊗ₜ (katoKOPKato M q t hA).hom x :=
  rfl

section Cyc

variable (S : Type) [CommRing S] [Algebra cycIwasawaRing S]

/-- A `cycIwasawaRing`-algebra as a `Λ`-algebra through `katoCKTwist = ι ∘ fullProj`. -/
abbrev katoCKAlgOfCyc : Algebra fullIwasawaRing S :=
  ((algebraMap cycIwasawaRing S).comp katoCKTwist).toAlgebra

theorem katoCK_cyc_fullSign :
    @algebraMap fullIwasawaRing S _ _ (katoCKAlgOfCyc S) fullSign = 1 := by
  change algebraMap cycIwasawaRing S (katoCKTwist fullSign) = 1
  rw [katoCKTwist_fullSign, map_one]

end Cyc

end ZInQ.Manuscript.RC.KatoSupport
