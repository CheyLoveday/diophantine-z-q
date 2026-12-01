import ZInQKernel.Contrib.OneProof.K16KatoZeta

/-! # Additivity of `katoNAHModMap` / `katoNATHMap` in the coefficient morphism

`katoNAHModMap_neg`, `katoNATHMap_neg`: the map of natural global objects induced by `-f` is the
negative of the map induced by `f` (the level functors `galoisSheaf`, the ordinary restriction and
`H^q(Y, j_*(-))` are additive). `katoNATHMap_units_smul`: the same for `±1 ∈ ℤˣ`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Neg

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- `galoisSheaf` on `U` is additive. -/
theorem katoKOSheaf_additive' : (katoKOSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

attribute [local instance] katoKOSheaf_additive'

/-- `H^q(Y_n, j_{n*} π_n^{-1}(-))` on morphisms of coefficient modules commutes with negation. -/
theorem katoKOKatoMap_neg (n : ℕ) {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (f : N ⟶ N') :
    katoKOKatoMap M q n ((katoKOSheaf M).map (-f)) = - katoKOKatoMap M q n ((katoKOSheaf M).map f) := by
  have h1 := katoK16HqY_additive (Kn n) M q
  have h2 : (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).Additive :=
    inferInstance
  simp only [katoKOKatoMap, Functor.map_neg]

variable {A A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {t : ∀ m, A (m + 1) ⟶ A m}
  {t' : ∀ m, A' (m + 1) ⟶ A' m}
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)
  (hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0)
  {f : ∀ m, A m ⟶ A' m}

omit [NeZero M] in
theorem katoNAHModMap_neg_hyp (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m) :
    ∀ m, (-f (m + 1)) ≫ t' m = t m ≫ (-f m) := by
  intro m
  rw [Preadditive.neg_comp, Preadditive.comp_neg, hf]

/-- **The map induced by `-f` is the negative of the map induced by `f`.** -/
theorem katoNAHModMap_neg (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m) (x : katoNAHMod M q t hA) :
    (katoNAHModMap M q hA hA' (f := fun m => -f m) (katoNAHModMap_neg_hyp hf)).hom x =
      -(katoNAHModMap M q hA hA' hf).hom x := by
  apply Subtype.ext
  funext n m
  change (katoKOKatoMap M q n ((katoKOSheaf M).map (-f m))).hom _ =
    -((katoKOKatoMap M q n ((katoKOSheaf M).map (f m))).hom _)
  rw [katoKOKatoMap_neg]
  rfl

end Neg

section TNeg

variable (M : ℕ) [NeZero M]
  {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
  {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
  (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ')

theorem KatoEquivariant.neg {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') :
    KatoEquivariant (-φ) ρ ρ' :=
  ⟨fun σ x => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hφ.comm]⟩

/-- **`𝐇^q(-φ) = -𝐇^q(φ)`.** -/
theorem katoNATHMap_neg {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (q : ℕ)
    (x : katoNATH M T ρ hc q) :
    katoNATHMap M hc hc' hφ.neg q x = -katoNATHMap M hc hc' hφ q x := by
  have hneg : ∀ m, katoNATAHom hc hc' hφ.neg m = -katoNATAHom hc hc' hφ m := by
    intro m
    apply DiscMod.hom_ext
    intro y
    obtain ⟨z, rfl⟩ := katoNATMk_surjective T ρ m y
    rfl
  have h1 := katoNAHModMap_congr M q (katoNATA_tors T ρ hc) (katoNATA_tors T' ρ' hc')
    (katoNATAHom_comm hc hc' hφ.neg) (f' := fun m => -katoNATAHom hc hc' hφ m)
    (katoNAHModMap_neg_hyp (katoNATAHom_comm hc hc' hφ)) hneg
  change (katoNAHModMap M q _ _ _).hom x = _
  rw [h1]
  exact katoNAHModMap_neg M q _ _ (katoNATAHom_comm hc hc' hφ) x

theorem KatoEquivariant.units_smul {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (ε : ℤˣ) :
    KatoEquivariant (((ε : ℤ) : ℤ_[2]) • φ) ρ ρ' :=
  ⟨fun σ x => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hφ.comm]⟩

/-- **`𝐇^q(ε φ) = ε 𝐇^q(φ)`** for `ε = ±1`. -/
theorem katoNATHMap_units_smul {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (ε : ℤˣ)
    (q : ℕ) (x : katoNATH M T ρ hc q) :
    katoNATHMap M hc hc' (hφ.units_smul ε) q x = (ε : ℤ) • katoNATHMap M hc hc' hφ q x := by
  rcases Int.units_eq_one_or ε with h | h
  · subst h
    have he : ((((1 : ℤˣ) : ℤ) : ℤ_[2]) • φ) = φ := by simp
    rw [katoNATHMap_congr M hc hc' (hφ.units_smul 1) hφ he, Units.val_one, one_smul]
  · subst h
    have he : ((((-1 : ℤˣ) : ℤ) : ℤ_[2]) • φ) = -φ := by simp
    rw [katoNATHMap_congr M hc hc' (hφ.units_smul (-1)) hφ.neg he, katoNATHMap_neg,
      Units.val_neg, Units.val_one, neg_one_smul]

end TNeg

end ZInQ.Manuscript.RC.KatoSupport
