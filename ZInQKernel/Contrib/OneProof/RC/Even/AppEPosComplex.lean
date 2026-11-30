import Mathlib

/-!
# The positive complex of a restriction map in continuous cohomology

Generic infrastructure (no number theory).  For a topological ring `R`, a topological group `G`,
a subgroup `H ≤ G` and a topological representation `X : TopRep R G`:

* `cochainsZ X` : the continuous homogeneous cochains of `X` as a `ℤ`-indexed cochain complex of
  `R`-modules (zero in negative degrees), with `cochainsZHomologyIso` identifying its homology
  with continuous cohomology;
* `cochainsZMap φ f` : functoriality along `φ : G' →ₜ* G` and `f : res φ X ⟶ Y`, compatible with
  `ContinuousCohomology.map`;
* `posComplex X H` : the fiber (mapping cone shifted by `-1`) of the restriction map
  `resMap X H : cochainsZ X ⟶ cochainsZ (res H X)`;
* the long exact sequence
  `H^q(pos) ⟶ H^q(G, X) ⟶ H^q(H, X) ⟶ H^{q+1}(pos) ⟶ H^{q+1}(G, X)`, whose middle map is the
  restriction `ContinuousCohomology.map` itself (no sign), whose first map is `H^q` of the
  projection `posProj X H : posComplex X H ⟶ cochainsZ X`, and whose connecting map
  `H^q(H, X) ⟶ H^{q+1}(pos)` is induced by the inclusion of `C^•(H, X)` into the mapping cone.

The generic part (`mapFiber`, `fiberToSource`, `targetToFiber` and their exactness lemmas) works
for any map of `ℤ`-indexed cochain complexes in an abelian category; it is obtained from the
homology sequence of the distinguished mapping cone triangle in the homotopy category.

The topological hypotheses of the intended application (discrete `R`, profinite `G`, closed `H`,
discrete `X`) are not needed for these constructions.
-/

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

universe u v w

/-! ### Exactness transported along isomorphisms -/

section Transport

variable {C : Type*} [Category C] [Preadditive C]

/-- PROVED: if `S` is a short complex and `f, g` are conjugate to `S.f, S.g` by isomorphisms,
then `f ≫ g = 0`. -/
theorem comp_eq_zero_of_isos (S : ShortComplex C) {X₁ X₂ X₃ : C} (e₁ : S.X₁ ≅ X₁)
    (e₂ : S.X₂ ≅ X₂) (e₃ : S.X₃ ≅ X₃) {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    (hf : e₁.hom ≫ f = S.f ≫ e₂.hom) (hg : e₂.hom ≫ g = S.g ≫ e₃.hom) : f ≫ g = 0 := by
  rw [← cancel_epi e₁.hom, comp_zero, ← Category.assoc, hf, Category.assoc, hg,
    ← Category.assoc, S.zero, zero_comp]

/-- PROVED: variant of `comp_eq_zero_of_isos` reading `S` off an exactness proof. -/
theorem comp_eq_zero_of_exact_isos {S : ShortComplex C} (_hS : S.Exact) {X₁ X₂ X₃ : C}
    (e₁ : S.X₁ ≅ X₁) (e₂ : S.X₂ ≅ X₂) (e₃ : S.X₃ ≅ X₃) {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    (hf : e₁.hom ≫ f = S.f ≫ e₂.hom) (hg : e₂.hom ≫ g = S.g ≫ e₃.hom) : f ≫ g = 0 :=
  comp_eq_zero_of_isos S e₁ e₂ e₃ hf hg

/-- PROVED: exactness of a short complex is transported along isomorphisms of its objects. -/
theorem exact_of_isos {S : ShortComplex C} (hS : S.Exact) {X₁ X₂ X₃ : C} (e₁ : S.X₁ ≅ X₁)
    (e₂ : S.X₂ ≅ X₂) (e₃ : S.X₃ ≅ X₃) {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    (hf : e₁.hom ≫ f = S.f ≫ e₂.hom) (hg : e₂.hom ≫ g = S.g ≫ e₃.hom) (w : f ≫ g = 0) :
    (ShortComplex.mk f g w).Exact :=
  ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ hf hg) hS

end Transport

/-! ### Fibers of maps of `ℤ`-indexed cochain complexes -/

section Fiber

variable {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- The fiber of `φ : K ⟶ L`: the mapping cone of `φ` shifted by `-1`. -/
noncomputable def mapFiber : CochainComplex C ℤ :=
  (CochainComplex.mappingCone φ)⟦(-1 : ℤ)⟧

/-- `H^q` of the fiber of `φ` is `H^{q'}` of the mapping cone of `φ`, when `q' + 1 = q`. -/
noncomputable def mapFiberHomologyIso (q q' : ℤ) (h : q' + 1 = q) :
    (mapFiber φ).homology q ≅ (CochainComplex.mappingCone φ).homology q' :=
  ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso
    (-1) q q' (by omega)).app (CochainComplex.mappingCone φ)

/-- The map `H^{n₀}(cone φ) ⟶ H^{n₁}(K)` (`n₀ + 1 = n₁`) induced by `cone φ ⟶ K⟦1⟧`. -/
noncomputable def coneToSource (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (CochainComplex.mappingCone φ).homology n₀ ⟶ K.homology n₁ :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
    (CochainComplex.mappingCone.triangle φ).mor₃ n₀ n₁ (by omega)

/-- The map `H^q(fiber φ) ⟶ H^q(K)` induced by the projection of the fiber onto `K`. -/
noncomputable def fiberToSource (q : ℤ) : (mapFiber φ).homology q ⟶ K.homology q :=
  (mapFiberHomologyIso φ q (q - 1) (by omega)).hom ≫ coneToSource φ (q - 1) q (by omega)

/-- PROVED: `fiberToSource` may be computed through any index `q'` with `q' + 1 = q`. -/
theorem fiberToSource_eq (q q' : ℤ) (h : q' + 1 = q) :
    fiberToSource φ q = (mapFiberHomologyIso φ q q' h).hom ≫ coneToSource φ q' q h := by
  obtain rfl : q' = q - 1 := by omega
  rfl

/-- The map `H^q(L) ⟶ H^{q'}(fiber φ)` (`q + 1 = q'`) induced by the inclusion `L ⟶ cone φ`. -/
noncomputable def targetToFiber (q q' : ℤ) (h : q + 1 = q') :
    L.homology q ⟶ (mapFiber φ).homology q' :=
  HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr φ) q ≫
    (mapFiberHomologyIso φ q' q h).inv

/-- The projection `(cone φ)⟦-1⟧ ⟶ K⟦1⟧⟦-1⟧ ≅ K` of the fiber onto the source (the third
morphism of the cone triangle, shifted by `-1`). -/
noncomputable def fiberProj : mapFiber φ ⟶ K :=
  (shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map (CochainComplex.mappingCone.triangle φ).mor₃ ≫
    (shiftFunctorCompIsoId (CochainComplex C ℤ) (1 : ℤ) (-1) (by norm_num)).hom.app K

/-- PROVED: `fiberToSource φ q` is `H^q` of the chain map `fiberProj φ : fiber φ ⟶ K`. -/
theorem fiberToSource_eq_homologyMap (q : ℤ) :
    fiberToSource φ q = HomologicalComplex.homologyMap (fiberProj φ) q := by
  have h₁ := Functor.shiftIso_hom_app_comp_shiftMap
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0)
    (CochainComplex.mappingCone.triangle φ).mor₃ (-1) 0 (by norm_num) q (q - 1) q (by omega)
    (by omega)
  rw [Functor.shiftIso_zero_hom_app, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp] at h₁
  exact h₁

open HomotopyCategory

/-- PROVED: `H^n` of a map of complexes, seen through the homotopy category. -/
theorem homologyFunctorFactors_hom_naturality {X Y : CochainComplex C ℤ} (ψ : X ⟶ Y) (n : ℤ) :
    (homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app X ≫
        HomologicalComplex.homologyMap ψ n =
      ((homologyFunctor C (ComplexShape.up ℤ) 0).shift n).map ((quotient C _).map ψ) ≫
        (homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app Y :=
  ((homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality ψ).symm

/-- PROVED: the connecting map of the cone triangle, seen through the homotopy category. -/
theorem homologyFunctorFactors_hom_coneToSource (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (homologyFunctorFactors C (ComplexShape.up ℤ) n₀).hom.app (CochainComplex.mappingCone φ) ≫
        coneToSource φ n₀ n₁ h =
      (homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
          ((quotient C _).mapTriangle.obj (CochainComplex.mappingCone.triangle φ)) n₀ n₁ h ≫
        (homologyFunctorFactors C (ComplexShape.up ℤ) n₁).hom.app K := by
  rw [CochainComplex.homologySequenceδ_quotient_mapTriangle_obj]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- PROVED: `H^n(φ) ≫ H^n(inr φ) = 0`. -/
theorem homologyMap_comp_homologyMap_inr (n : ℤ) :
    HomologicalComplex.homologyMap φ n ≫
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr φ) n = 0 :=
  comp_eq_zero_of_exact_isos
    ((homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₂ _
      (mappingCone_triangleh_distinguished φ) n)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n).app K)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n).app L)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n).app (CochainComplex.mappingCone φ))
    (homologyFunctorFactors_hom_naturality φ n)
    (homologyFunctorFactors_hom_naturality (CochainComplex.mappingCone.inr φ) n)

/-- PROVED: exactness of `H^n(K) ⟶ H^n(L) ⟶ H^n(cone φ)`. -/
theorem exact_homologyMap_homologyMap_inr (n : ℤ) :
    (ShortComplex.mk _ _ (homologyMap_comp_homologyMap_inr φ n)).Exact :=
  exact_of_isos
    ((homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₂ _
      (mappingCone_triangleh_distinguished φ) n)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n).app K)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n).app L)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n).app (CochainComplex.mappingCone φ))
    (homologyFunctorFactors_hom_naturality φ n)
    (homologyFunctorFactors_hom_naturality (CochainComplex.mappingCone.inr φ) n) _

/-- PROVED: `δ ≫ H^{n₁}(φ) = 0` for the connecting map `δ : H^{n₀}(cone φ) ⟶ H^{n₁}(K)`. -/
theorem coneToSource_comp_homologyMap (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    coneToSource φ n₀ n₁ h ≫ HomologicalComplex.homologyMap φ n₁ = 0 :=
  comp_eq_zero_of_exact_isos
    ((homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₁ _
      (mappingCone_triangleh_distinguished φ) n₀ n₁ h)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app (CochainComplex.mappingCone φ))
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app K)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app L)
    (homologyFunctorFactors_hom_coneToSource φ n₀ n₁ h)
    (homologyFunctorFactors_hom_naturality φ n₁)

/-- PROVED: exactness of `H^{n₀}(cone φ) ⟶ H^{n₁}(K) ⟶ H^{n₁}(L)` (`n₀ + 1 = n₁`). -/
theorem exact_coneToSource_homologyMap (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk _ _ (coneToSource_comp_homologyMap φ n₀ n₁ h)).Exact :=
  exact_of_isos
    ((homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₁ _
      (mappingCone_triangleh_distinguished φ) n₀ n₁ h)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app (CochainComplex.mappingCone φ))
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app K)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app L)
    (homologyFunctorFactors_hom_coneToSource φ n₀ n₁ h)
    (homologyFunctorFactors_hom_naturality φ n₁) _

/-- PROVED: `H^{n₀}(inr φ) ≫ δ = 0` for the connecting map `δ : H^{n₀}(cone φ) ⟶ H^{n₁}(K)`. -/
theorem homologyMap_inr_comp_coneToSource (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr φ) n₀ ≫
      coneToSource φ n₀ n₁ h = 0 :=
  comp_eq_zero_of_exact_isos
    ((homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₃ _
      (mappingCone_triangleh_distinguished φ) n₀ n₁ h)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app L)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app (CochainComplex.mappingCone φ))
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app K)
    (homologyFunctorFactors_hom_naturality (CochainComplex.mappingCone.inr φ) n₀)
    (homologyFunctorFactors_hom_coneToSource φ n₀ n₁ h)

/-- PROVED: exactness of `H^{n₀}(L) ⟶ H^{n₀}(cone φ) ⟶ H^{n₁}(K)` (`n₀ + 1 = n₁`). -/
theorem exact_homologyMap_inr_coneToSource (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk _ _ (homologyMap_inr_comp_coneToSource φ n₀ n₁ h)).Exact :=
  exact_of_isos
    ((homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₃ _
      (mappingCone_triangleh_distinguished φ) n₀ n₁ h)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app L)
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₀).app (CochainComplex.mappingCone φ))
    ((homologyFunctorFactors C (ComplexShape.up ℤ) n₁).app K)
    (homologyFunctorFactors_hom_naturality (CochainComplex.mappingCone.inr φ) n₀)
    (homologyFunctorFactors_hom_coneToSource φ n₀ n₁ h) _

/-! #### The long exact sequence of the fiber -/

/-- PROVED: `H^q(fiber φ) ⟶ H^q(K) ⟶ H^q(L)` composes to zero. -/
theorem fiberToSource_comp_homologyMap (q : ℤ) :
    fiberToSource φ q ≫ HomologicalComplex.homologyMap φ q = 0 :=
  comp_eq_zero_of_exact_isos (exact_coneToSource_homologyMap φ (q - 1) q (by omega))
    (mapFiberHomologyIso φ q (q - 1) (by omega)).symm (Iso.refl _) (Iso.refl _)
    (by simp [fiberToSource]) (by simp)

/-- PROVED: exactness of `H^q(fiber φ) ⟶ H^q(K) ⟶ H^q(L)`. -/
theorem exact_fiberToSource_homologyMap (q : ℤ) :
    (ShortComplex.mk _ _ (fiberToSource_comp_homologyMap φ q)).Exact :=
  exact_of_isos (exact_coneToSource_homologyMap φ (q - 1) q (by omega))
    (mapFiberHomologyIso φ q (q - 1) (by omega)).symm (Iso.refl _) (Iso.refl _)
    (by simp [fiberToSource]) (by simp) _

/-- PROVED: `H^q(K) ⟶ H^q(L) ⟶ H^{q'}(fiber φ)` composes to zero (`q + 1 = q'`). -/
theorem homologyMap_comp_targetToFiber (q q' : ℤ) (h : q + 1 = q') :
    HomologicalComplex.homologyMap φ q ≫ targetToFiber φ q q' h = 0 :=
  comp_eq_zero_of_exact_isos (exact_homologyMap_homologyMap_inr φ q)
    (Iso.refl _) (Iso.refl _) (mapFiberHomologyIso φ q' q h).symm
    (by simp) (by simp [targetToFiber])

/-- PROVED: exactness of `H^q(K) ⟶ H^q(L) ⟶ H^{q'}(fiber φ)` (`q + 1 = q'`). -/
theorem exact_homologyMap_targetToFiber (q q' : ℤ) (h : q + 1 = q') :
    (ShortComplex.mk _ _ (homologyMap_comp_targetToFiber φ q q' h)).Exact :=
  exact_of_isos (exact_homologyMap_homologyMap_inr φ q)
    (Iso.refl _) (Iso.refl _) (mapFiberHomologyIso φ q' q h).symm
    (by simp) (by simp [targetToFiber]) _

/-- PROVED: `H^q(L) ⟶ H^{q'}(fiber φ) ⟶ H^{q'}(K)` composes to zero (`q + 1 = q'`). -/
theorem targetToFiber_comp_fiberToSource (q q' : ℤ) (h : q + 1 = q') :
    targetToFiber φ q q' h ≫ fiberToSource φ q' = 0 :=
  comp_eq_zero_of_exact_isos (exact_homologyMap_inr_coneToSource φ q q' h)
    (Iso.refl _) (mapFiberHomologyIso φ q' q h).symm (Iso.refl _)
    (by simp [targetToFiber]) (by simp [fiberToSource_eq φ q' q h])

/-- PROVED: exactness of `H^q(L) ⟶ H^{q'}(fiber φ) ⟶ H^{q'}(K)` (`q + 1 = q'`). -/
theorem exact_targetToFiber_fiberToSource (q q' : ℤ) (h : q + 1 = q') :
    (ShortComplex.mk _ _ (targetToFiber_comp_fiberToSource φ q q' h)).Exact :=
  exact_of_isos (exact_homologyMap_inr_coneToSource φ q q' h)
    (Iso.refl _) (mapFiberHomologyIso φ q' q h).symm (Iso.refl _)
    (by simp [targetToFiber]) (by simp [fiberToSource_eq φ q' q h]) _

/-- PROVED: if `H^q(fiber φ) = 0` then `H^q(φ)` is a monomorphism. -/
theorem mono_homologyMap_of_isZero (q : ℤ) (hz : IsZero ((mapFiber φ).homology q)) :
    Mono (HomologicalComplex.homologyMap φ q) :=
  (exact_fiberToSource_homologyMap φ q).mono_g (hz.eq_of_src _ _)

/-- PROVED: if `H^{q'}(fiber φ) = 0` with `q + 1 = q'`, then `H^q(φ)` is an epimorphism. -/
theorem epi_homologyMap_of_isZero (q q' : ℤ) (h : q + 1 = q')
    (hz : IsZero ((mapFiber φ).homology q')) : Epi (HomologicalComplex.homologyMap φ q) :=
  (exact_homologyMap_targetToFiber φ q q' h).epi_f (hz.eq_of_tgt _ _)

/-- PROVED: if `H^{q'}(φ)` is epi and `H^q(φ)` is mono (`q' + 1 = q`), then `H^q(fiber φ) = 0`. -/
theorem isZero_homology_mapFiber (q' q : ℤ) (h : q' + 1 = q)
    [Epi (HomologicalComplex.homologyMap φ q')] [Mono (HomologicalComplex.homologyMap φ q)] :
    IsZero ((mapFiber φ).homology q) :=
  (exact_targetToFiber_fiberToSource φ q' q h).isZero_X₂
    ((cancel_epi (HomologicalComplex.homologyMap φ q')).1
      (by rw [homologyMap_comp_targetToFiber, comp_zero]))
    ((cancel_mono (HomologicalComplex.homologyMap φ q)).1
      (by rw [fiberToSource_comp_homologyMap, zero_comp]))

end Fiber

/-! ### Continuous cochains as a `ℤ`-indexed complex of modules -/

section Cochains

variable {R : Type u} [Ring R] [TopologicalSpace R]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The continuous homogeneous cochains of `X`, as an `ℕ`-indexed complex of `R`-modules. -/
noncomputable abbrev cochainsN (X : TopRep.{max v w} R G) :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  ((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).obj X.homogeneousCochains

/-- The continuous homogeneous cochains of `X`, as a `ℤ`-indexed complex of `R`-modules,
zero in negative degrees. -/
noncomputable abbrev cochainsZ (X : TopRep.{max v w} R G) :
    CochainComplex (ModuleCat.{max v w} R) ℤ :=
  (cochainsN X).extend ComplexShape.embeddingUpNat

/-- PROVED: `cochainsZ X` is exact in every negative degree. -/
theorem cochainsZ_exactAt_of_neg (X : TopRep.{max v w} R G) {n : ℤ} (hn : n < 0) :
    (cochainsZ X).ExactAt n :=
  HomologicalComplex.extend_exactAt _ _ _ fun j => by
    rw [ComplexShape.embeddingUpNat_f]
    omega

/-- PROVED: `H^n(cochainsZ X) = 0` for `n < 0`. -/
theorem isZero_homology_cochainsZ_of_neg (X : TopRep.{max v w} R G) {n : ℤ} (hn : n < 0) :
    IsZero ((cochainsZ X).homology n) :=
  (cochainsZ_exactAt_of_neg X hn).isZero_homology

/-- `H^n` of the `ℕ`-indexed cochains is the underlying module of `H^n(G, X)`. -/
noncomputable def cochainsNHomologyIso (X : TopRep.{max v w} R G) (n : ℕ) :
    (cochainsN X).homology n ≅
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology n X) :=
  (X.homogeneousCochains.sc n).mapHomologyIso (forget₂ (TopModuleCat R) (ModuleCat R))

/-- `H^n(cochainsZ X)` is the underlying module of the continuous cohomology `H^n(G, X)`. -/
noncomputable def cochainsZHomologyIso (X : TopRep.{max v w} R G) (n : ℕ) :
    (cochainsZ X).homology (n : ℤ) ≅
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology n X) :=
  (cochainsN X).extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ))
      (ComplexShape.embeddingUpNat_f n) ≪≫
    cochainsNHomologyIso X n

variable {G' : Type v} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- The map `cochainsZ X ⟶ cochainsZ Y` induced by `φ : G' →ₜ* G` and `f : res φ X ⟶ Y`. -/
noncomputable def cochainsZMap {X : TopRep.{max v w} R G} {Y : TopRep.{max v w} R G'}
    (φ : G' →ₜ* G) (f : TopRep.res (φ : G' →* G) X ⟶ Y) : cochainsZ X ⟶ cochainsZ Y :=
  HomologicalComplex.extendMap
    (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
      (ContinuousCohomology.cochainsMap φ f)) ComplexShape.embeddingUpNat

/-- PROVED: `cochainsZMap` of the identity pair is the identity. -/
theorem cochainsZMap_id (X : TopRep.{max v w} R G) :
    cochainsZMap (ContinuousMonoidHom.id G) (𝟙 X) = 𝟙 (cochainsZ X) := by
  dsimp only [cochainsZMap]
  rw [ContinuousCohomology.cochainsMap_id, CategoryTheory.Functor.map_id]
  exact HomologicalComplex.extendMap_id _ _

/-- PROVED: `cochainsZMap` is compatible with composition of pairs. -/
theorem cochainsZMap_comp {G'' : Type v} [Group G''] [TopologicalSpace G'']
    [IsTopologicalGroup G''] {X : TopRep.{max v w} R G} {Y : TopRep.{max v w} R G'}
    {Z : TopRep.{max v w} R G''} (φ : G' →ₜ* G) (ψ : G'' →ₜ* G')
    (f : TopRep.res (φ : G' →* G) X ⟶ Y) (g : TopRep.res (ψ : G'' →* G') Y ⟶ Z) :
    cochainsZMap (φ.comp ψ) ((TopRep.resFunctor (ψ : G'' →* G')).map f ≫ g) =
      cochainsZMap φ f ≫ cochainsZMap ψ g := by
  dsimp only [cochainsZMap]
  rw [ContinuousCohomology.cochainsMap_comp, CategoryTheory.Functor.map_comp,
    HomologicalComplex.extendMap_comp]

/-- PROVED: under `cochainsNHomologyIso`, `H^n` of the induced map of `ℕ`-indexed cochains is
`ContinuousCohomology.map φ f n`. -/
theorem homologyMap_cochainsN_comp_iso {X : TopRep.{max v w} R G}
    {Y : TopRep.{max v w} R G'} (φ : G' →ₜ* G) (f : TopRep.res (φ : G' →* G) X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap φ f)) n ≫ (cochainsNHomologyIso Y n).hom =
      (cochainsNHomologyIso X n).hom ≫
        (forget₂ (TopModuleCat R) (ModuleCat R)).map (ContinuousCohomology.map φ f n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (ContinuousCohomology.cochainsMap φ f))
    (forget₂ (TopModuleCat R) (ModuleCat R))

/-- PROVED: under `cochainsZHomologyIso`, `H^n(cochainsZMap φ f)` is
`ContinuousCohomology.map φ f n`. -/
theorem homologyMap_cochainsZMap_comp_iso {X : TopRep.{max v w} R G}
    {Y : TopRep.{max v w} R G'} (φ : G' →ₜ* G) (f : TopRep.res (φ : G' →* G) X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap (cochainsZMap φ f) n ≫ (cochainsZHomologyIso Y n).hom =
      (cochainsZHomologyIso X n).hom ≫
        (forget₂ (TopModuleCat R) (ModuleCat R)).map (ContinuousCohomology.map φ f n) := by
  dsimp only [cochainsZHomologyIso, cochainsZMap, Iso.trans_hom]
  rw [HomologicalComplex.extendHomologyIso_hom_naturality_assoc, Category.assoc,
    homologyMap_cochainsN_comp_iso]

end Cochains

/-! ### The positive complex of the restriction to a subgroup -/

section Positive

variable {R : Type u} [Ring R] [TopologicalSpace R]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The inclusion of a subgroup `H ≤ G`, as a continuous monoid homomorphism. -/
def subgroupInclusion (H : Subgroup G) : H →ₜ* G where
  toMonoidHom := H.subtype
  continuous_toFun := continuous_subtype_val

variable (X : TopRep.{max v w} R G) (H : Subgroup G)

/-- The restriction map of cochain complexes `C^•(G, X) ⟶ C^•(H, X)`. -/
noncomputable def resMap :
    cochainsZ X ⟶ cochainsZ (TopRep.res (subgroupInclusion H : H →* G) X) :=
  cochainsZMap (subgroupInclusion H) (𝟙 _)

/-- The positive complex: the fiber of the restriction map `C^•(G, X) ⟶ C^•(H, X)`. -/
noncomputable def posComplex : CochainComplex (ModuleCat.{max v w} R) ℤ :=
  mapFiber (resMap X H)

/-- PROVED: the positive complex is the mapping cone of `resMap X H`, shifted by `-1`. -/
theorem posComplex_eq :
    posComplex X H = (CochainComplex.mappingCone (resMap X H))⟦(-1 : ℤ)⟧ :=
  rfl

/-- The restriction `H^q(G, X) ⟶ H^q(H, X)` on underlying modules. -/
noncomputable abbrev resCohomology (q : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology q X) ⟶
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj
        (continuousCohomology q (TopRep.res (subgroupInclusion H : H →* G) X)) :=
  (forget₂ (TopModuleCat R) (ModuleCat R)).map
    (ContinuousCohomology.map (subgroupInclusion H) (𝟙 _) q)

/-- PROVED: on `H^q`, `resMap X H` is the restriction of continuous cohomology. -/
theorem homologyMap_resMap_comp_iso (q : ℕ) :
    HomologicalComplex.homologyMap (resMap X H) q ≫ (cochainsZHomologyIso _ q).hom =
      (cochainsZHomologyIso X q).hom ≫ resCohomology X H q :=
  homologyMap_cochainsZMap_comp_iso _ _ q

/-- The map `H^q(pos) ⟶ H^q(G, X)` induced by the projection of the positive complex. -/
noncomputable def posToCohomology (q : ℕ) :
    (posComplex X H).homology q ⟶
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology q X) :=
  fiberToSource (resMap X H) q ≫ (cochainsZHomologyIso X q).hom

/-- The map `H^q(H, X) ⟶ H^{q+1}(pos)` induced by the inclusion `C^•(H, X) ⟶ cone`. -/
noncomputable def cohomologyToPos (q : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).obj
        (continuousCohomology q (TopRep.res (subgroupInclusion H : H →* G) X)) ⟶
      (posComplex X H).homology ((q + 1 : ℕ) : ℤ) :=
  (cochainsZHomologyIso _ q).inv ≫ targetToFiber (resMap X H) q (q + 1 : ℕ) (by push_cast; rfl)

/-- The projection `posComplex X H ⟶ C^•(G, X)` of the positive complex onto the `G`-cochains. -/
noncomputable def posProj : posComplex X H ⟶ cochainsZ X :=
  fiberProj (resMap X H)

/-- PROVED: `posToCohomology X H q` is `H^q(posProj X H)` followed by the identification of
`H^q(cochainsZ X)` with `H^q(G, X)`. -/
theorem posToCohomology_eq (q : ℕ) :
    posToCohomology X H q =
      HomologicalComplex.homologyMap (posProj X H) q ≫ (cochainsZHomologyIso X q).hom := by
  rw [posToCohomology, fiberToSource_eq_homologyMap]
  rfl

/-- PROVED: `H^q(pos) ⟶ H^q(G, X) ⟶ H^q(H, X)` composes to zero. -/
theorem posToCohomology_comp_resCohomology (q : ℕ) :
    posToCohomology X H q ≫ resCohomology X H q = 0 :=
  comp_eq_zero_of_exact_isos (exact_fiberToSource_homologyMap (resMap X H) q)
    (Iso.refl _) (cochainsZHomologyIso X q) (cochainsZHomologyIso _ q)
    (Category.id_comp _) (homologyMap_resMap_comp_iso X H q).symm

/-- PROVED: exactness of `H^q(pos) ⟶ H^q(G, X) ⟶ H^q(H, X)` (restriction on the right). -/
theorem exact_posToCohomology_resCohomology (q : ℕ) :
    (ShortComplex.mk _ _ (posToCohomology_comp_resCohomology X H q)).Exact :=
  exact_of_isos (exact_fiberToSource_homologyMap (resMap X H) q)
    (Iso.refl _) (cochainsZHomologyIso X q) (cochainsZHomologyIso _ q)
    (Category.id_comp _) (homologyMap_resMap_comp_iso X H q).symm _

/-- PROVED: `H^q(G, X) ⟶ H^q(H, X) ⟶ H^{q+1}(pos)` composes to zero. -/
theorem resCohomology_comp_cohomologyToPos (q : ℕ) :
    resCohomology X H q ≫ cohomologyToPos X H q = 0 :=
  comp_eq_zero_of_exact_isos
    (exact_homologyMap_targetToFiber (resMap X H) q (q + 1 : ℕ) (by push_cast; rfl))
    (cochainsZHomologyIso X q) (cochainsZHomologyIso _ q) (Iso.refl _)
    (homologyMap_resMap_comp_iso X H q).symm (by simp [cohomologyToPos])

/-- PROVED: exactness of `H^q(G, X) ⟶ H^q(H, X) ⟶ H^{q+1}(pos)` (restriction on the left). -/
theorem exact_resCohomology_cohomologyToPos (q : ℕ) :
    (ShortComplex.mk _ _ (resCohomology_comp_cohomologyToPos X H q)).Exact :=
  exact_of_isos
    (exact_homologyMap_targetToFiber (resMap X H) q (q + 1 : ℕ) (by push_cast; rfl))
    (cochainsZHomologyIso X q) (cochainsZHomologyIso _ q) (Iso.refl _)
    (homologyMap_resMap_comp_iso X H q).symm (by simp [cohomologyToPos]) _

/-- PROVED: `H^q(H, X) ⟶ H^{q+1}(pos) ⟶ H^{q+1}(G, X)` composes to zero. -/
theorem cohomologyToPos_comp_posToCohomology (q : ℕ) :
    cohomologyToPos X H q ≫ posToCohomology X H (q + 1) = 0 :=
  comp_eq_zero_of_exact_isos
    (exact_targetToFiber_fiberToSource (resMap X H) q (q + 1 : ℕ) (by push_cast; rfl))
    (cochainsZHomologyIso _ q) (Iso.refl _) (cochainsZHomologyIso X (q + 1))
    (by simp [cohomologyToPos]) (Category.id_comp _)

/-- PROVED: exactness of `H^q(H, X) ⟶ H^{q+1}(pos) ⟶ H^{q+1}(G, X)`. -/
theorem exact_cohomologyToPos_posToCohomology (q : ℕ) :
    (ShortComplex.mk _ _ (cohomologyToPos_comp_posToCohomology X H q)).Exact :=
  exact_of_isos
    (exact_targetToFiber_fiberToSource (resMap X H) q (q + 1 : ℕ) (by push_cast; rfl))
    (cochainsZHomologyIso _ q) (Iso.refl _) (cochainsZHomologyIso X (q + 1))
    (by simp [cohomologyToPos]) (Category.id_comp _) _

/-- PROVED: `H^q(pos) = 0` for `q < 0`. -/
theorem isZero_homology_posComplex_of_neg {q : ℤ} (hq : q < 0) :
    IsZero ((posComplex X H).homology q) :=
  (exact_targetToFiber_fiberToSource (resMap X H) (q - 1) q (by omega)).isZero_X₂
    ((isZero_homology_cochainsZ_of_neg _ (by omega)).eq_of_src _ _)
    ((isZero_homology_cochainsZ_of_neg X hq).eq_of_tgt _ _)

/-- PROVED: if `H^q(pos) = 0` then the restriction `H^q(G, X) ⟶ H^q(H, X)` is injective. -/
theorem mono_resCohomology_of_isZero (q : ℕ) (hz : IsZero ((posComplex X H).homology q)) :
    Mono (resCohomology X H q) :=
  (exact_posToCohomology_resCohomology X H q).mono_g (hz.eq_of_src _ _)

/-- PROVED: if `H^{q+1}(pos) = 0` then the restriction `H^q(G, X) ⟶ H^q(H, X)` is surjective. -/
theorem epi_resCohomology_of_isZero (q : ℕ)
    (hz : IsZero ((posComplex X H).homology ((q + 1 : ℕ) : ℤ))) : Epi (resCohomology X H q) :=
  (exact_resCohomology_cohomologyToPos X H q).epi_f (hz.eq_of_tgt _ _)

/-- PROVED: if restriction is surjective in degree `q` and injective in degree `q + 1`, then
`H^{q+1}(pos) = 0`. -/
theorem isZero_homology_posComplex_succ (q : ℕ) [Epi (resCohomology X H q)]
    [Mono (resCohomology X H (q + 1))] :
    IsZero ((posComplex X H).homology ((q + 1 : ℕ) : ℤ)) :=
  (exact_cohomologyToPos_posToCohomology X H q).isZero_X₂
    ((cancel_epi (resCohomology X H q)).1 (by rw [resCohomology_comp_cohomologyToPos, comp_zero]))
    ((cancel_mono (resCohomology X H (q + 1))).1
      (by rw [posToCohomology_comp_resCohomology, zero_comp]))

/-- PROVED: if restriction is injective in degree `0`, then `H^0(pos) = 0`. -/
theorem isZero_homology_posComplex_zero [Mono (resCohomology X H 0)] :
    IsZero ((posComplex X H).homology 0) := by
  have h₁ : posToCohomology X H 0 = 0 :=
    (cancel_mono (resCohomology X H 0)).1 (by rw [posToCohomology_comp_resCohomology, zero_comp])
  have h₂ : fiberToSource (resMap X H) 0 = 0 :=
    (Iso.cancel_iso_hom_right _ _ (cochainsZHomologyIso X 0)).1 (h₁.trans zero_comp.symm)
  exact (exact_targetToFiber_fiberToSource (resMap X H) (-1) 0 (by norm_num)).isZero_X₂
    ((isZero_homology_cochainsZ_of_neg _ (by norm_num)).eq_of_src _ _) h₂

end Positive

end ZInQ.Manuscript.RC.Even.AppE
