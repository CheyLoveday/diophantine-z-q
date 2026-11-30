import ZInQKernel.Contrib.OneProof.K16MjDegZero
import ZInQKernel.Contrib.OneProof.K16CoeffSheaf
import ZInQKernel.Contrib.OneProof.MjTorsionFreeEtale

/-! # `H⁰(U, η_* M̃) = M^G` for the degree-zero term of the glue

Let `U = Spec ℤ[1/(2M)]`, `Qb = AlgebraicClosure ℚ`, `G = Gal(Qb/ℚ)` and
`F = η_* ∘ inflation : Mod_G ⥤ Sh(U_ét)`.

* `etaleGamma_preservesFiniteLimits`: global sections are left exact.
* `k16TermZeroIso X : (k16TermF 0).obj X ≅ Γ(U, X)`, natural in `X`: the glue's degree-zero term
  `H⁰(RΓ⁺(X[0]))` is the group of global sections (`dTermZeroIso`).
* **`k16H0Equiv N : (k16TermF 0).obj (F N) ≃+ N^G`**: `Γ(U, F N) = H⁰(U, F N)` (Mathlib's `H.equiv₀`),
  the proved degree-zero comparison `degreeZeroEquiv` with `Ext⁰(ℤ, N)`, `Ext⁰ = Hom` and
  `Hom(ℤ, N) = N^G`.
* `k16H0Equiv_naturality`: it is natural in `N`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MjTorsionFree ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Global sections of étale sheaves are left exact. -/
instance etaleGamma_preservesFiniteLimits (X : Scheme.{u}) :
    PreservesFiniteLimits (etaleGamma X) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation (J := X.smallEtaleTopology)
    (A := AddCommGrpCat.{u}) (X := ⊤_ X.Etale)).symm

/-- **`H⁰(RΓ⁺(X[0])) ≅ Γ(U, X)`**, naturally in `X`. -/
def k16TermZeroIso (X : Scheme.{u}) : k16TermF (Xs := X) 0 ≅ etaleGamma X :=
  (dTermZeroIso (etaleGamma X)).symm

theorem k16TermZeroIso_hom_naturality {X : Scheme.{u}} {A B : EtaleAb X} (g : A ⟶ B)
    (x : (k16TermF (Xs := X) 0).obj A) :
    ((k16TermZeroIso X).hom.app B) (((k16TermF (Xs := X) 0).map g) x) =
      (etaleGamma X).map g (((k16TermZeroIso X).hom.app A) x) :=
  congrArg (fun φ => φ.hom x) ((k16TermZeroIso X).hom.naturality g)

theorem etaleGamma_map_apply {X : Scheme.{u}} {A B : EtaleAb X} (g : A ⟶ B)
    (y : (etaleGamma X).obj A) : (etaleGamma X).map g y = g.hom.app (op (⊤_ X.Etale)) y :=
  rfl

section Galois

variable {M : ℕ} [NeZero M]

theorem ext_addEquiv₀_comp_mk₀ {C : Type*} [Category C] [Abelian C] [HasExt C]
    {A B B' : C} (e : Abelian.Ext A B 0) (f : B ⟶ B') :
    Abelian.Ext.addEquiv₀ (e.comp (Abelian.Ext.mk₀ f) (add_zero 0)) =
      Abelian.Ext.addEquiv₀ e ≫ f := by
  delta Abelian.Ext.addEquiv₀
  apply (Abelian.Ext.mk₀_bijective _ _).injective
  simp only [AddEquiv.coe_mk, Abelian.Ext.mk₀_homEquiv₀_apply, ← Abelian.Ext.mk₀_comp_mk₀]

/-- **`H⁰(RΓ(U, F N)) ≃+ N^G`.** -/
def k16H0Equiv (N : DiscreteModCat Gal(AlgebraicClosure ℚ/ℚ)) :
    (k16TermF (Xs := k16U ℚ M) 0).obj
        ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _)
          continuous_id).obj N) ≃+
      invariants (ObjectProperty.FullSubcategory.obj N) ⊤ :=
  ((k16TermZeroIso (k16U ℚ M)).app _).addCommGroupIsoToAddEquiv.trans <|
    (Sheaf.H.equiv₀ _ terminalIsTerminal).symm.trans <|
      (degreeZeroEquiv (coeffEta (K := ℚ) (M := M)) (AlgebraicClosure ℚ) (MonoidHom.id _)
        continuous_id (fun x => ⟨x, rfl⟩) N).trans <|
        Abelian.Ext.addEquiv₀.trans (homTrivialEquivInvariantsS N)

/-- **Naturality of `k16H0Equiv`.** -/
theorem k16H0Equiv_naturality {N N' : DiscreteModCat Gal(AlgebraicClosure ℚ/ℚ)} (f : N ⟶ N')
    (x : (k16TermF (Xs := k16U ℚ M) 0).obj
        ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _)
          continuous_id).obj N)) :
    ((k16H0Equiv N' (((k16TermF (Xs := k16U ℚ M) 0).map
        ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _)
          continuous_id).map f)) x) : invariants (ObjectProperty.FullSubcategory.obj N') ⊤) :
        (ObjectProperty.FullSubcategory.obj N').V) =
      f.hom.hom.hom ((k16H0Equiv N x : invariants (ObjectProperty.FullSubcategory.obj N) ⊤) :
        (ObjectProperty.FullSubcategory.obj N).V) := by
  change ((homTrivialEquivInvariantsS N') (Abelian.Ext.addEquiv₀
    ((degreeZeroEquiv (coeffEta (K := ℚ) (M := M)) (AlgebraicClosure ℚ) (MonoidHom.id _)
      continuous_id (fun x => ⟨x, rfl⟩) N')
      ((Sheaf.H.equiv₀ ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _) continuous_id).obj N') terminalIsTerminal).symm
        (((k16TermZeroIso (k16U ℚ M)).hom.app ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _) continuous_id).obj N'))
          (((k16TermF (Xs := k16U ℚ M) 0).map ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _) continuous_id).map f)) x)))))).1 =
    f.hom.hom.hom ((homTrivialEquivInvariantsS N) (Abelian.Ext.addEquiv₀
    ((degreeZeroEquiv (coeffEta (K := ℚ) (M := M)) (AlgebraicClosure ℚ) (MonoidHom.id _)
      continuous_id (fun x => ⟨x, rfl⟩) N)
      ((Sheaf.H.equiv₀ ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _) continuous_id).obj N) terminalIsTerminal).symm
        (((k16TermZeroIso (k16U ℚ M)).hom.app ((coeffFunctor (K := ℚ) (M := M) (AlgebraicClosure ℚ) (MonoidHom.id _) continuous_id).obj N)) x))))).1
  rw [k16TermZeroIso_hom_naturality, etaleGamma_map_apply]
  erw [← Sheaf.H.equiv₀_symm_naturality]
  erw [degreeZeroEquiv_naturality, ext_addEquiv₀_comp_mk₀]
  rfl

end Galois

end ZInQ.Contrib.K16CoeffSheaf
