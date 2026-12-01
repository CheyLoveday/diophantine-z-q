import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNaturalT

/-! # Functoriality of Kato's natural global objects in the coefficients

For a morphism of coefficient towers `f : A ⟶ A'` (levelwise morphisms of discrete
`Gal(Ω/ℚ)`-modules commuting with the transitions), `katoNAHModMap` is the induced
`fullIwasawaRing`-linear map `katoNAHMod M q t hA ⟶ katoNAHMod M q t' hA'`: on each level
`H^q(Y_n, j_{n*} π_n^{-1} F̃_m)` it is the map induced by `f m`; corestrictions, coefficient
transitions and Kato's natural action commute with it (`katoNA_cor_naturality`,
`katoNA_actK_naturality`).

For lattices: a `ℤ₂`-linear `Gal(Ω/ℚ)`-equivariant map `φ : T → T'` induces `katoNATAHom` on the
towers `T/2^m T → T'/2^m T'` and `katoNATHMap φ : 𝐇^q(T) →ₗ[Λ] 𝐇^q(T')`
(`Λ = fullIwasawaRing`), with `katoNATHMap_comp`, `katoNATHMap_congr`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Map

variable (M : ℕ) [NeZero M] (q : ℕ)
  {A A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {t : ∀ m, A (m + 1) ⟶ A m}
  {t' : ∀ m, A' (m + 1) ⟶ A' m}
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)
  (hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0)
  (f : ∀ m, A m ⟶ A' m)

/-- The levelwise maps induced by a morphism of coefficient towers. -/
def katoNALevelMap (n m : ℕ) : katoKOLevel M q A n m →+ katoKOLevel M q A' n m :=
  (katoKOKatoMap M q n ((katoKOSheaf M).map (f m))).hom

variable {f} (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m)

include hf in
/-- The levelwise maps intertwine transitions and the natural actions. -/
theorem katoNALevelMap_isHom :
    KatoKOIsHom (tn := katoKOTn M q A) (tm := katoKOTm M q A t) (ψ := katoNAKatoPsi M q hA)
      (tn' := katoKOTn M q A') (tm' := katoKOTm M q A' t') (ψ' := katoNAKatoPsi M q hA')
      (katoNALevelMap M q f) where
  fst n m x := by
    have h := congrArg (fun g => g.hom x) (katoNA_cor_naturality M q n (f m))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h
  snd n m x := by
    have h := congrArg (fun g => (katoKOKatoMap M q n ((katoKOSheaf M).map g)).hom x) (hf m)
    simp only [Functor.map_comp, katoKOKatoMap, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
      Function.comp_apply] at h
    exact h
  act n m l x := by
    change (katoNALevelMap M q f n m) (katoKOLevelAct m (katoKOLevel_torsion M q hA n m)
        (katoNAKatoG M q A n m) (katoKOTheta n m l) x) =
      katoKOLevelAct m (katoKOLevel_torsion M q hA' n m) (katoNAKatoG M q A' n m)
        (katoKOTheta n m l) ((katoNALevelMap M q f n m) x)
    refine katoKOLevelAct_compat m (katoKOLevel_torsion M q hA n m)
      (katoKOLevel_torsion M q hA' n m) (katoNAKatoG M q A n m) (katoNAKatoG M q A' n m)
      (katoNALevelMap M q f n m) (MonoidHom.id _) dvd_rfl (RingHom.id _)
      (fun γ r => ?_) (fun γ y => ?_) _ x
    · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
      congr 1
      exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
        (Subsingleton.elim (RingHom.id _) _)
    · have h := congrArg (fun g => g.hom y)
        (katoNA_actK_naturality M q n ((deltaCChi n).symm γ)⁻¹ ((katoKOSheaf M).map (f m)))
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
      exact h.symm

/-- **The `Λ`-linear map of natural global objects** induced by a morphism of coefficient towers. -/
def katoNAHModMap : katoNAHMod M q t hA ⟶ katoNAHMod M q t' hA' :=
  katoKODblHom _ _ (katoNALevelMap M q f) (katoNALevelMap_isHom M q hA hA' hf)

end Map

section MapComp

variable (M : ℕ) [NeZero M] (q : ℕ)
  {A A' A'' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {t : ∀ m, A (m + 1) ⟶ A m}
  {t' : ∀ m, A' (m + 1) ⟶ A' m} {t'' : ∀ m, A'' (m + 1) ⟶ A'' m}
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)
  (hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0)
  (hA'' : ∀ m (x : (A'' m).obj.V), (2 ^ m : ℕ) • x = 0)
  {f : ∀ m, A m ⟶ A' m} {g : ∀ m, A' m ⟶ A'' m}

omit [NeZero M] in
theorem katoNAHModMap_comp_hyp (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m)
    (hg : ∀ m, g (m + 1) ≫ t'' m = t' m ≫ g m) :
    ∀ m, (f (m + 1) ≫ g (m + 1)) ≫ t'' m = t m ≫ (f m ≫ g m) := by
  intro m
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

variable (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m) (hg : ∀ m, g (m + 1) ≫ t'' m = t' m ≫ g m)

/-- **Functoriality**: the map induced by a composite is the composite of the maps. -/
theorem katoNAHModMap_comp :
    katoNAHModMap M q hA hA'' (f := fun m => f m ≫ g m) (katoNAHModMap_comp_hyp hf hg) =
      katoNAHModMap M q hA hA' hf ≫ katoNAHModMap M q hA' hA'' hg := by
  ext x
  apply Subtype.ext
  funext n m
  change (katoKOKatoMap M q n ((katoKOSheaf M).map (f m ≫ g m))).hom _ =
    (katoKOKatoMap M q n ((katoKOSheaf M).map (g m))).hom
      ((katoKOKatoMap M q n ((katoKOSheaf M).map (f m))).hom _)
  simp only [katoKOKatoMap, Functor.map_comp]
  rfl

/-- The induced map depends only on the levelwise morphisms. -/
theorem katoNAHModMap_congr {f' : ∀ m, A m ⟶ A' m} (hf' : ∀ m, f' (m + 1) ≫ t' m = t m ≫ f' m)
    (h : ∀ m, f m = f' m) :
    katoNAHModMap M q hA hA' hf = katoNAHModMap M q hA hA' hf' := by
  have : f = f' := funext h
  subst this
  rfl

end MapComp

section TMap

variable (M : ℕ) [NeZero M]
  {T T' T'' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  [AddCommGroup T''] [Module ℤ_[2] T'']
  {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
  {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
  {ρ'' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T'' →ₗ[ℤ_[2]] T'')}
  (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ') (hc'' : KatoContinuous T'' ρ'')

/-- An equivariant `ℤ₂`-linear map of lattices with Galois action. -/
structure KatoEquivariant (φ : T →ₗ[ℤ_[2]] T') (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')) : Prop where
  comm : ∀ σ t, φ (ρ σ t) = ρ' σ (φ t)

theorem katoNATPow_map_le (φ : T →ₗ[ℤ_[2]] T') (m : ℕ) :
    katoNATPow T m ≤ (katoNATPow T' m).comap φ := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [Submodule.mem_comap, map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

variable (ρ ρ') in
/-- `φ` on `T/2^m T → T'/2^m T'`. -/
def katoNATLevelHom (φ : T →ₗ[ℤ_[2]] T') (m : ℕ) : katoNATLevel T ρ m →+ katoNATLevel T' ρ' m :=
  ((katoNATPow T m).mapQ (katoNATPow T' m) φ (katoNATPow_map_le φ m)).toAddMonoidHom

theorem katoNATLevelHom_mk (φ : T →ₗ[ℤ_[2]] T') (m : ℕ) (x : T) :
    katoNATLevelHom ρ ρ' φ m (katoNATMk T ρ m x) = katoNATMk T' ρ' m (φ x) :=
  rfl

/-- The morphism of discrete modules `T/2^m T → T'/2^m T'`. -/
def katoNATAHom {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (m : ℕ) :
    katoNATA T ρ hc m ⟶ katoNATA T' ρ' hc' m :=
  discModHomOfEquivariant _ _ (katoNATLevelHom ρ ρ' φ m) fun σ x => by
    obtain ⟨y, rfl⟩ := katoNATMk_surjective T ρ m x
    change katoNATMk T' ρ' m (φ (ρ σ y)) = katoNATMk T' ρ' m (ρ' σ (φ y))
    rw [hφ.comm]

theorem katoNATAHom_apply {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (m : ℕ) (x : T) :
    (katoNATAHom hc hc' hφ m).hom.hom.hom (katoNATMk T ρ m x) = katoNATMk T' ρ' m (φ x) :=
  rfl

theorem katoNATAHom_comm {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (m : ℕ) :
    katoNATAHom hc hc' hφ (m + 1) ≫ katoNATτ T' ρ' hc' m =
      katoNATτ T ρ hc m ≫ katoNATAHom hc hc' hφ m := by
  apply DiscMod.hom_ext
  intro x
  obtain ⟨y, rfl⟩ := katoNATMk_surjective T ρ (m + 1) x
  rfl

/-- **`𝐇^q(φ) : 𝐇^q(T) →ₗ[Λ] 𝐇^q(T')`** for an equivariant `ℤ₂`-linear map of lattices. -/
def katoNATHMap {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (q : ℕ) :
    katoNATH M T ρ hc q →ₗ[fullIwasawaRing] katoNATH M T' ρ' hc' q :=
  (katoNAHModMap M q (katoNATA_tors T ρ hc) (katoNATA_tors T' ρ' hc')
    (katoNATAHom_comm hc hc' hφ)).hom

theorem KatoEquivariant.comp {φ : T →ₗ[ℤ_[2]] T'} {ψ : T' →ₗ[ℤ_[2]] T''}
    (hφ : KatoEquivariant φ ρ ρ') (hψ : KatoEquivariant ψ ρ' ρ'') :
    KatoEquivariant (ψ ∘ₗ φ) ρ ρ'' :=
  ⟨fun σ x => by
    change ψ (φ (ρ σ x)) = ρ'' σ (ψ (φ x))
    rw [hφ.comm, hψ.comm]⟩

/-- **Functoriality of `𝐇^q`** in the lattice. -/
theorem katoNATHMap_comp {φ : T →ₗ[ℤ_[2]] T'} {ψ : T' →ₗ[ℤ_[2]] T''}
    (hφ : KatoEquivariant φ ρ ρ') (hψ : KatoEquivariant ψ ρ' ρ'') (q : ℕ) (x : katoNATH M T ρ hc q) :
    katoNATHMap M hc hc'' (hφ.comp hψ) q x =
      katoNATHMap M hc' hc'' hψ q (katoNATHMap M hc hc' hφ q x) := by
  have hcomp : ∀ m, katoNATAHom hc hc'' (hφ.comp hψ) m =
      katoNATAHom hc hc' hφ m ≫ katoNATAHom hc' hc'' hψ m := by
    intro m
    apply DiscMod.hom_ext
    intro y
    obtain ⟨z, rfl⟩ := katoNATMk_surjective T ρ m y
    rfl
  have h1 := katoNAHModMap_congr M q (katoNATA_tors T ρ hc) (katoNATA_tors T'' ρ'' hc'')
    (katoNATAHom_comm hc hc'' (hφ.comp hψ))
    (f' := fun m => katoNATAHom hc hc' hφ m ≫ katoNATAHom hc' hc'' hψ m)
    (katoNAHModMap_comp_hyp (katoNATAHom_comm hc hc' hφ) (katoNATAHom_comm hc' hc'' hψ)) hcomp
  have h2 := katoNAHModMap_comp M q (katoNATA_tors T ρ hc) (katoNATA_tors T' ρ' hc')
    (katoNATA_tors T'' ρ'' hc'') (katoNATAHom_comm hc hc' hφ) (katoNATAHom_comm hc' hc'' hψ)
  change (katoNAHModMap M q _ _ _).hom x = _
  rw [h1, h2]
  rfl

/-- `𝐇^q(φ)` depends only on `φ`. -/
theorem katoNATHMap_congr {φ φ' : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ')
    (hφ' : KatoEquivariant φ' ρ ρ') (h : φ = φ') (q : ℕ) :
    katoNATHMap M hc hc' hφ q = katoNATHMap M hc hc' hφ' q := by
  subst h
  rfl

end TMap

end ZInQ.Manuscript.RC.KatoSupport
