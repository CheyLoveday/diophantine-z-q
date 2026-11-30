import ZInQKernel.Contrib.OneProof.EtaleGaloisContCohFinite
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjects

/-! # E9 global chain, part 1: descended coefficients

The shared interface of the E9 comparison chain (X3 at a character, and the family-level transport
KC4a). A *descent* of a discrete `Gal(Ω/ℚ)`-module `A` (`Ω = katoGTOmega`) to `G_S = GS (k16S M)` is a
discrete `G_S`-module `N` of finite `2`-power order with an isomorphism `e : res^* N ≅ A` along
`resKS` (`k16Infl M`). A morphism of descents over `fA : A ⟶ A'` is a morphism `fN : N ⟶ N'` with
`res^* fN ≫ e' = e ≫ fA`.

* `E9Desc M A`, `E9DescHom D D' fA`, identities and composites;
* `E9Desc.sheafIso D : F_N ≅ katoKOSheaf A`, where `F_N = (k16SModuleSheaf M).obj N` is the Galois
  sheaf of `res^* N` (definitionally), and its naturality `E9DescHom.sheafIso_naturality`.

The cohomological comparison built on this interface is in the next file of the chain.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed

variable (M : ℕ) [NeZero M]

/-- **A descent of `A` to `G_S`**: a discrete `G_S`-module of finite `2`-power order with
`res^* N ≅ A`. -/
structure E9Desc (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) where
  /-- The discrete `G_S`-module. -/
  N : DiscreteModCat (GS (k16S M))
  /-- `N` is finite of `2`-power order. -/
  fin : IsFiniteTwoPower N
  /-- The inflation of `N` is `A`. -/
  e : (k16Infl M).obj N ≅ A

variable {M}

/-- **A morphism of descents** over `fA : A ⟶ A'`. -/
structure E9DescHom {A A' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (D : E9Desc M A)
    (D' : E9Desc M A') (fA : A ⟶ A') where
  /-- The morphism of `G_S`-modules. -/
  fN : D.N ⟶ D'.N
  /-- Compatibility with the identifications. -/
  comm : (k16Infl M).map fN ≫ D'.e.hom = D.e.hom ≫ fA

namespace E9DescHom

variable {A A' A'' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {D : E9Desc M A}
  {D' : E9Desc M A'} {D'' : E9Desc M A''}

/-- The identity morphism of a descent. -/
def id (D : E9Desc M A) : E9DescHom D D (𝟙 A) where
  fN := 𝟙 D.N
  comm := by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The composite of morphisms of descents. -/
def comp {fA : A ⟶ A'} {gA : A' ⟶ A''} (f : E9DescHom D D' fA) (g : E9DescHom D' D'' gA) :
    E9DescHom D D'' (fA ≫ gA) where
  fN := f.fN ≫ g.fN
  comm := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
      Category.assoc]

end E9DescHom

namespace E9Desc

variable {A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}

/-- The Galois sheaf of `N` is that of `A`: `F_N = galoisSheaf (res^* N) ≅ galoisSheaf A`. -/
def sheafIso (D : E9Desc M A) : (k16SModuleSheaf M).obj D.N ≅ (katoKOSheaf M).obj A :=
  (katoKOSheaf M).mapIso D.e

theorem sheafIso_hom (D : E9Desc M A) : D.sheafIso.hom = (katoKOSheaf M).map D.e.hom := rfl

theorem sheafIso_inv (D : E9Desc M A) : D.sheafIso.inv = (katoKOSheaf M).map D.e.inv := rfl

end E9Desc

namespace E9DescHom

variable {A A' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {D : E9Desc M A}
  {D' : E9Desc M A'} {fA : A ⟶ A'}

/-- **Naturality of the sheaf identification.** -/
theorem sheafIso_naturality (f : E9DescHom D D' fA) :
    (k16SModuleSheaf M).map f.fN ≫ D'.sheafIso.hom = D.sheafIso.hom ≫ (katoKOSheaf M).map fA := by
  rw [E9Desc.sheafIso_hom, E9Desc.sheafIso_hom]
  change (katoKOSheaf M).map ((k16Infl M).map f.fN) ≫ (katoKOSheaf M).map D'.e.hom =
    (katoKOSheaf M).map D.e.hom ≫ (katoKOSheaf M).map fA
  rw [← Functor.map_comp, ← Functor.map_comp, f.comm]

/-- Naturality of the inverse sheaf identification. -/
theorem sheafIso_inv_naturality (f : E9DescHom D D' fA) :
    (katoKOSheaf M).map fA ≫ D'.sheafIso.inv = D.sheafIso.inv ≫ (k16SModuleSheaf M).map f.fN := by
  rw [Iso.comp_inv_eq, Category.assoc, f.sheafIso_naturality, Iso.inv_hom_id_assoc]

end E9DescHom

end ZInQ.Manuscript.RC.Even.AppE
