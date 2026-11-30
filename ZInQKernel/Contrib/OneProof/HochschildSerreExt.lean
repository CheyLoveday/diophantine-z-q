module

public import ZInQKernel.Contrib.OneProof.HochschildSerreDerived
public import ZInQKernel.Contrib.OneProof.HochschildSerreExtComparison
public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisCohomology

/-! # Derived-functor cohomology of discrete modules is `Ext(ℤ, −)`

For a topological group `G` and a discrete `G`-module `M`,
`H^n(G, M) := H^n(RΓ(G, M[0]))` (`groupCoh`) agrees with `Ext^n(ℤ, M)` computed in
the abelian category `DiscMod G`, since `M ↦ M^G` is `Hom(ℤ, −)`
(`homTrivialEquivInvariants` of the field/Galois package) and `Ext^n(X, −)` is the
`n`-th cohomology of the right derived functor of `Hom(X, −)`
(`extAddEquivHomologyRightDerivedOfIso`). This is the convention of NSW I.2 /
Serre I.2.2 (derived functors of invariants on discrete modules).

For `G = Gal(Ω/K)`, the field/Galois package defines `H^n(G, M)` as `Ext^n(ℤ, M)` in
`DiscreteGMod G` with the abelian structure transported from étale sheaves. The two
abelian structures on the same category are related by the identity equivalence,
which is exact, so their `Ext` groups agree (`galoisExtEquiv`); combined with
`etaleCohomologyEquiv` this gives `H^n_ét(Spec K, F) ≅ H^n(Gal(Ω/K), F_x̄)` in the
convention of this development (`etaleCohomologyEquivGroupCoh`).
-/

@[expose] public noncomputable section

universe w w' u

open CategoryTheory Limits Opposite Abelian ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section General

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The trivial discrete module `ℤ` of the field/Galois package, in `DiscMod G`. -/
abbrev trivialZDisc : DiscMod G := trivialZ G

/-- `Hom(ℤ, −) ≅ (−)^G` on discrete `G`-modules. -/
def coyonedaTrivialIsoInvariantsTop :
    preadditiveCoyoneda.obj (op (trivialZDisc G)) ≅ invariantsTop G :=
  NatIso.ofComponents (fun M => (homTrivialEquivInvariants (G := G) M).toAddCommGrpIso)
    (fun f => by
      ext x
      rfl)

/-- `DiscMod G` has `Ext` groups in universe `u` (enough injectives, locally small).
Not an instance, to leave the choice of `Ext` universe to the user. -/
theorem hasExt_discMod : HasExt.{u} (DiscMod G) := hasExt_of_enoughInjectives.{u} (DiscMod G)

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}] [HasExt.{w'} (DiscMod G)]

/-- **`Ext^n_{DiscMod G}(ℤ, M) ≅ H^n(G, M)`.** -/
def groupCohExtEquiv (M : DiscMod G) (n : ℕ) :
    Ext.{w'} (trivialZDisc G) M n ≃+ groupCoh G n M :=
  CategoryTheory.HochschildSerreExt.extAddEquivHomologyRightDerivedOfIso _ M n (invariantsTop G)
    (coyonedaTrivialIsoInvariantsTop G).symm

end General

section Galois

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

/-- The identity of the category of discrete `Gal(Ω/K)`-modules, from the abelian
structure of this development to the one of the field/Galois package. -/
def toFieldDiscreteGMod : DiscMod (Ω ≃ₐ[K] Ω) ≌ DiscreteGMod (Ω ≃ₐ[K] Ω) := CategoryTheory.Equivalence.refl

instance : (toFieldDiscreteGMod K Ω).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

instance : (toFieldDiscreteGMod K Ω).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

variable [HasExt.{w'} (DiscMod (Ω ≃ₐ[K] Ω))]

/-- `Ext` of the field/Galois package agrees with `Ext` in `DiscMod`. -/
def galoisExtEquiv (M : DiscMod (Ω ≃ₐ[K] Ω)) (n : ℕ) :
    Ext (trivialZ (Ω ≃ₐ[K] Ω)) ((toFieldDiscreteGMod K Ω).functor.obj M) n ≃+
      Ext.{w'} (trivialZDisc (Ω ≃ₐ[K] Ω)) M n :=
  (toFieldDiscreteGMod K Ω).toAdjunction.extEquiv

/-- The stalk `F_x̄` of an étale sheaf on `Spec K`, as a discrete Galois module. -/
def stalkDiscMod
    (F : Sheaf (AlgebraicGeometry.Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    DiscMod (Ω ≃ₐ[K] Ω) :=
  (etaleSheafEquiv K Ω).functor.obj F

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **Étale cohomology of `Spec K` in the derived-functor convention**:
`H^n_ét(Spec K, F) ≅ H^n(Gal(Ω/K), F_x̄)` with `H^n(G, −) = H^n(RΓ(G, −))`. -/
def etaleCohomologyEquivGroupCoh
    (F : Sheaf (AlgebraicGeometry.Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H F n ≃+ groupCoh (Ω ≃ₐ[K] Ω) n (stalkDiscMod K Ω F) :=
  (etaleCohomologyEquiv K Ω F n).trans
    ((galoisExtEquiv K Ω (stalkDiscMod K Ω F) n).trans
      (groupCohExtEquiv (Ω ≃ₐ[K] Ω) _ n))

end Galois

end ZInQ.Contrib.HochschildSerre
