module

public import ZInQKernel.Contrib.OneProof.KatoEtaleExactness
public import ZInQKernel.Contrib.OneProof.KatoEtaleLerayBaseChange
public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisCohomology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # From Galois modules to étale sheaves along a generic point

Let `U` be a scheme, `K` a field, `η : Spec K ⟶ U` a morphism (in the K16
application, the generic point of `U = Spec 𝓞_K[1/(2M)]`), and `Ω` a separable
closure of `K`, with `G_K = Gal(Ω/K)`.

* `genericStalk η Ω : Sheaf(U_ét) ⥤ Mod_{G_K}` is `η^*` followed by the
  equivalence of the field package (stalk at `Spec Ω` with its Galois action);
* `galoisSheaf η Ω : Mod_{G_K} ⥤ Sheaf(U_ét)` is the inverse of that
  equivalence followed by the actual direct image `η_*`;
* `genericAdjunction η Ω : genericStalk η Ω ⊣ galoisSheaf η Ω`.

`genericStalk` is exact. This gives, for every discrete `G_K`-module `N`, the
comparison map

  `galoisComparison η Ω N q : H^q(U_ét, galoisSheaf N) →+ Ext^q_{Mod_{G_K}}(ℤ, N)`,

`e ↦ ι^* e` followed by the counit `η^*η_*Ñ → Ñ`, where `ι^*` is the map of
Ext groups induced by the exact functor `genericStalk`. It is natural in `N`
(`galoisComparison_naturality`), and in degree `0` it is a bijection
(`galoisComparison_zero_bijective`): `Γ(U, η_* Ñ) = Γ(Spec K, Ñ) = N^{G_K}`.

In higher degrees `galoisComparison` is the restriction
`H^q(U, η_*Ñ) → H^q(Spec K, η^*η_*Ñ) → H^q(Spec K, Ñ) = H^q(G_K, N)`, which is
not an isomorphism in general; the arithmetic comparison with
`H^q(G_{K,S}, M)` is in `KatoEtaleGaloisComparison`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

variable {U : Scheme.{u}} {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ U)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

/-- The Galois module at the geometric generic point: `F ↦ (η^* F)_{Spec Ω}`
with its `Gal(Ω/K)`-action. -/
def genericStalk : Sheaf U.smallEtaleTopology AddCommGrpCat.{u} ⥤ DiscreteGMod (Ω ≃ₐ[K] Ω) :=
  etaleInverseImage η ⋙ (etaleSheafEquiv K Ω).functor

/-- The étale sheaf of a discrete `Gal(Ω/K)`-module: `N ↦ η_* Ñ`, where `Ñ` is the
sheaf on `Spec K` corresponding to `N`. -/
def galoisSheaf : DiscreteGMod (Ω ≃ₐ[K] Ω) ⥤ Sheaf U.smallEtaleTopology AddCommGrpCat.{u} :=
  (etaleSheafEquiv K Ω).inverse ⋙ etaleDirectImage η AddCommGrpCat.{u}

/-- `genericStalk ⊣ galoisSheaf`. -/
def genericAdjunction : genericStalk η Ω ⊣ galoisSheaf η Ω :=
  (etaleInverseImageAdjunction η).comp (etaleSheafEquiv K Ω).toAdjunction

instance genericStalk_preservesFiniteLimits : PreservesFiniteLimits (genericStalk η Ω) :=
  comp_preservesFiniteLimits _ _

instance genericStalk_preservesFiniteColimits : PreservesFiniteColimits (genericStalk η Ω) :=
  comp_preservesFiniteColimits _ _

instance genericStalk_additive : (genericStalk η Ω).Additive :=
  Functor.additive_of_preserves_binary_products _

section Constant

/-- The constant sheaf `ℤ` on `U_ét` (Mathlib's coefficient sheaf in `Sheaf.H`). -/
abbrev constZ (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Global sections over the base change of the terminal object compute
`Γ(U, η_* −)`. -/
def directImageSectionsIso :
    etaleDirectImage η AddCommGrpCat.{u} ⋙
        (sheafSections U.smallEtaleTopology AddCommGrpCat.{u}).obj (op (⊤_ U.Etale)) ≅
      (sheafSections (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u}).obj
        (op ((etaleBaseChange η).obj (⊤_ U.Etale))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- `η^*` of the constant sheaf is the constant sheaf: both are left adjoint to
sections over a terminal object. -/
def inverseImageConstIso :
    (etaleInverseImage η).obj (constZ U) ≅ constZ (Spec (CommRingCat.of K)) :=
  let a₁ := ((constantSheafAdj U.smallEtaleTopology AddCommGrpCat.{u} terminalIsTerminal).comp
    (etaleInverseImageAdjunction η)).ofNatIsoRight (directImageSectionsIso η)
  let a₂ := constantSheafAdj (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u}
    (etaleBaseChangeTerminalIsTerminal η)
  (a₁.leftAdjointUniq a₂).app (AddCommGrpCat.of (ULift.{u} ℤ))

/-- The generic Galois module of the constant sheaf `ℤ` is the trivial module `ℤ`. -/
def genericStalkConstIso : (genericStalk η Ω).obj (constZ U) ≅ trivialZ (Ω ≃ₐ[K] Ω) :=
  (etaleSheafEquiv K Ω).functor.mapIso (inverseImageConstIso η) ≪≫
    etaleSheafEquivConstantIso K Ω

end Constant

section Comparison

/-- The comparison map `H^q(U_ét, galoisSheaf N) → Ext^q_{Mod_{G_K}}(ℤ, N)`. -/
def galoisComparison (N : DiscreteGMod (Ω ≃ₐ[K] Ω)) (q : ℕ) :
    Sheaf.H ((galoisSheaf η Ω).obj N) q →+ Ext (trivialZ (Ω ≃ₐ[K] Ω)) N q where
  toFun e := (Ext.mk₀ (genericStalkConstIso η Ω).inv).comp
    ((e.mapExactFunctor (genericStalk η Ω)).comp
      (Ext.mk₀ ((genericAdjunction η Ω).counit.app N)) (add_zero q)) (zero_add q)
  map_zero' := by simp
  map_add' a b := by simp [Ext.mapExactFunctor_add]

lemma galoisComparison_apply (N : DiscreteGMod (Ω ≃ₐ[K] Ω)) (q : ℕ)
    (e : Sheaf.H ((galoisSheaf η Ω).obj N) q) :
    galoisComparison η Ω N q e = (Ext.mk₀ (genericStalkConstIso η Ω).inv).comp
      ((e.mapExactFunctor (genericStalk η Ω)).comp
        (Ext.mk₀ ((genericAdjunction η Ω).counit.app N)) (add_zero q)) (zero_add q) := rfl

/-- In degree `0` the comparison is `f ↦ ι⁻¹ ≫ (adjunction transpose of f)`. -/
lemma galoisComparison_mk₀ (N : DiscreteGMod (Ω ≃ₐ[K] Ω))
    (f : constZ U ⟶ (galoisSheaf η Ω).obj N) :
    galoisComparison η Ω N 0 (Ext.mk₀ f) =
      Ext.mk₀ ((genericStalkConstIso η Ω).inv ≫
        ((genericAdjunction η Ω).homEquiv _ _).symm f) := by
  rw [galoisComparison_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    Adjunction.homEquiv_counit]

/-- **Naturality** of the comparison in the Galois module. -/
theorem galoisComparison_naturality {N N' : DiscreteGMod (Ω ≃ₐ[K] Ω)} (f : N ⟶ N') (q : ℕ)
    (e : Sheaf.H ((galoisSheaf η Ω).obj N) q) :
    galoisComparison η Ω N' q (Sheaf.H.map ((galoisSheaf η Ω).map f) q e) =
      (galoisComparison η Ω N q e).comp (Ext.mk₀ f) (add_zero q) := by
  have hc : (genericStalk η Ω).map ((galoisSheaf η Ω).map f) ≫
      (genericAdjunction η Ω).counit.app N' = (genericAdjunction η Ω).counit.app N ≫ f :=
    (genericAdjunction η Ω).counit.naturality f
  have hH : Sheaf.H.map ((galoisSheaf η Ω).map f) q e =
      e.comp (Ext.mk₀ ((galoisSheaf η Ω).map f)) (add_zero q) := rfl
  rw [hH]
  simp only [galoisComparison_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hc]

/-- **Degree 0.** `H^0(U_ét, η_* Ñ) → Hom_{G_K}(ℤ, N) = N^{G_K}` is bijective. -/
theorem galoisComparison_zero_bijective (N : DiscreteGMod (Ω ≃ₐ[K] Ω)) :
    Function.Bijective (galoisComparison η Ω N 0) := by
  let φ : (constZ U ⟶ (galoisSheaf η Ω).obj N) → (trivialZ (Ω ≃ₐ[K] Ω) ⟶ N) :=
    fun f => (genericStalkConstIso η Ω).inv ≫ ((genericAdjunction η Ω).homEquiv _ _).symm f
  have hφ : Function.Bijective φ :=
    ((((genericAdjunction η Ω).homEquiv _ _).symm).trans
      ((genericStalkConstIso η Ω).homFromEquiv)).bijective
  have hcomm : (galoisComparison η Ω N 0) ∘ (Ext.mk₀ (X := constZ U)) =
      (Ext.mk₀ (X := trivialZ (Ω ≃ₐ[K] Ω))) ∘ φ := by
    funext f
    exact galoisComparison_mk₀ η Ω N f
  have h₁ := Ext.mk₀_bijective (constZ U) ((galoisSheaf η Ω).obj N)
  have h₂ := Ext.mk₀_bijective (trivialZ (Ω ≃ₐ[K] Ω)) N
  let e₁ := Equiv.ofBijective _ h₁
  have hfun : ⇑(galoisComparison η Ω N 0) = (Ext.mk₀ (X := trivialZ (Ω ≃ₐ[K] Ω)) ∘ φ) ∘ e₁.symm := by
    funext x
    obtain ⟨f, rfl⟩ := h₁.2 x
    have : e₁.symm (Ext.mk₀ f) = f := e₁.symm_apply_apply f
    simp only [Function.comp_apply, this]
    exact congrFun hcomm f
  rw [hfun]
  exact (h₂.comp hφ).comp e₁.symm.bijective

end Comparison

section K16

open NumberField

/-- In `K`, the element `2M` of `𝓞_K` is a unit when `M ≠ 0`. -/
theorem k16_isUnit_twoM (K : Type u) [Field K] [NumberField K] (M : ℕ) (hM : M ≠ 0) :
    IsUnit (algebraMap (𝓞 K) K ((2 : 𝓞 K) * (M : 𝓞 K))) := by
  refine isUnit_iff_ne_zero.mpr ?_
  rw [map_mul, map_ofNat, map_natCast]
  exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hM)

/-- The generic point `Spec K ⟶ Spec 𝓞_K[1/(2M)]`. -/
def k16GenericPoint (K : Type u) [Field K] [NumberField K] (M : ℕ) (hM : M ≠ 0) :
    Spec (CommRingCat.of K) ⟶
      Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift ((2 : 𝓞 K) * (M : 𝓞 K))
    (k16_isUnit_twoM K M hM)))

end K16

end ZInQ.Contrib.EtaleGaloisComparison
