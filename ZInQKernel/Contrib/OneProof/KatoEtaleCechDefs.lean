module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityCompat
public import ZInQKernel.Contrib.OneProof.KatoEtaleExtensionByZero
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.ExtraDegeneracy

/-! Shared definitions for the higher-degree continuity step (Stacks 03Q6 for all `H^q`):
Čech complexes of an abelian étale sheaf restricted to an étale `W → Y`, computed on a family
of étale `W`-schemes with Mathlib's `cechComplexFunctor` (products in `W.Etale` are fibre
products over `W`), the augmentation from sections over the terminal object, and the class of
sheaves whose Čech complexes on finite affine families over affines are exact in positive
degrees (the hypothesis of Cartan's criterion, Stacks 03F7). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe w v u' u

/-- The augmentation `P(T) ⟶ Č⁰(U, P)` of the Čech complex of a presheaf, for `T` terminal:
on the factor indexed by `i : ⦋0⦌ → ι` it is restriction along `∏ᶜ (U ∘ i) ⟶ T`. -/
def cechAugmentation {C : Type u'} [Category.{v} C] [HasFiniteProducts C] {ι : Type v}
    (U : ι → C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v}) {T : C} (hT : IsTerminal T) :
    P.obj (op T) ⟶ ((cechComplexFunctor U).obj P).X 0 :=
  Pi.lift (fun _ => P.map (hT.from _).op)

/-- The Čech complex of an abelian sheaf `F` on `Y_et`, restricted to the étale `Y`-scheme `W`,
on a family `U` of étale `W`-schemes. -/
abbrev etaleCech {Y : Scheme.{u}} (W : Y.Etale) {ι : Type u} (U : ι → W.left.Etale)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) : CochainComplex AddCommGrpCat.{u} ℕ :=
  (cechComplexFunctor U).obj ((etaleOrdinaryRestriction W.hom AddCommGrpCat.{u}).obj F).obj

/-- Čech acyclicity on finite affine families over affines: for every étale `W → Y` with `W`
affine and every finite family of étale `W`-schemes with affine total spaces, the Čech complex
of `F|_W` is exact in every positive degree. -/
def EtaleCechAcyclic {Y : Scheme.{u}} (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  ∀ (W : Y.Etale), IsAffine W.left → ∀ (ι : Type u) [Finite ι] (U : ι → W.left.Etale),
    (∀ a, IsAffine (U a).left) → ∀ n : ℕ, 1 ≤ n → (etaleCech W U F).ExactAt n

end ZInQ.Manuscript.RC.KatoSupport
