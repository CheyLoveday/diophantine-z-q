import ZInQKernel.Contrib.OneProof.GaloisRestrictionExt
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-! # Discrete modules as coefficient modules of explicit continuous cohomology

For a discrete `G`-module `A` (an object of `DiscMod G`), `DiscMod.tauV A` is its underlying
abelian group with the action `g • x = ρ(g) x` and the discrete topology. It is a continuous
`G`-module (open stabilizers), so the explicit continuous cohomology `H¹(G, A)` of cocycles
modulo coboundaries is defined (`DiscMod.H1`). A morphism `f : A ⟶ B` gives an equivariant
continuous additive map (`DiscMod.tauMap f`), hence a map on `H¹` (`DiscMod.H1Map f`); a continuous
homomorphism `φ : H → G` gives restriction `DiscMod.H1Res φ A : H¹(G, A) → H¹(H, φ^* A)`.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The underlying abelian group of a discrete module, to carry the explicit structures. -/
def DiscMod.tauV (A : DiscMod G) : Type := A.obj.V

variable (A B : DiscMod G)

/-- The additive group of `DiscMod.tauV A`. -/
instance DiscMod.tauV.instAddCommGroup : AddCommGroup (DiscMod.tauV A) :=
  inferInstanceAs (AddCommGroup A.obj.V)

/-- The action `g • x = ρ(g) x`. -/
instance DiscMod.tauV.instDistribMulAction : DistribMulAction G (DiscMod.tauV A) where
  smul g x := (A.obj.ρ g).asHom.hom (show A.obj.V from x)
  one_smul x := by
    change (A.obj.ρ 1).asHom.hom (show A.obj.V from x) = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change (A.obj.ρ (g * h)).asHom.hom (show A.obj.V from x) =
      (A.obj.ρ g).asHom.hom ((A.obj.ρ h).asHom.hom x)
    rw [map_mul]
    rfl
  smul_zero g := map_zero (A.obj.ρ g).asHom.hom
  smul_add g x y := map_add (A.obj.ρ g).asHom.hom x y

/-- The discrete topology on `DiscMod.tauV A`. -/
instance DiscMod.tauV.instTopologicalSpace : TopologicalSpace (DiscMod.tauV A) := ⊥

/-- `DiscMod.tauV A` is discrete. -/
instance DiscMod.tauV.instDiscreteTopology : DiscreteTopology (DiscMod.tauV A) := ⟨rfl⟩

/-- `DiscMod.tauV A` is a topological additive group. -/
instance DiscMod.tauV.instIsTopologicalAddGroup : IsTopologicalAddGroup (DiscMod.tauV A) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- The action is continuous: stabilizers are open and the module is discrete. -/
instance DiscMod.tauV.instContinuousSMul : ContinuousSMul G (DiscMod.tauV A) where
  continuous_smul := by
    refine continuous_discrete_rng.mpr fun y => ?_
    rw [isOpen_prod_iff]
    rintro g x (hgx : (A.obj.ρ g).asHom.hom (show A.obj.V from x) = y)
    refine ⟨g • {σ | (A.obj.ρ σ).asHom.hom (show A.obj.V from x) = x}, {x}, ?_, isOpen_discrete _,
      ?_, rfl, ?_⟩
    · exact (DiscMod.isOpen_stab A x).smul g
    · refine ⟨1, ?_, mul_one g⟩
      change (A.obj.ρ 1).asHom.hom (show A.obj.V from x) = x
      rw [map_one]
      rfl
    · rintro ⟨σ, x'⟩ ⟨hσ, hx⟩
      obtain ⟨τ, hτ, rfl⟩ := hσ
      have hx' : x' = x := hx
      rw [hx']
      change (A.obj.ρ (g * τ)).asHom.hom (show A.obj.V from x) = y
      rw [map_mul]
      change (A.obj.ρ g).asHom.hom ((A.obj.ρ τ).asHom.hom x) = y
      rw [show (A.obj.ρ τ).asHom.hom (show A.obj.V from x) = x from hτ]
      exact hgx

omit [IsTopologicalGroup G] in
/-- The action on `DiscMod.tauV A`. -/
theorem DiscMod.tauV_smul (g : G) (x : DiscMod.tauV A) :
    g • x = (A.obj.ρ g).asHom.hom (show A.obj.V from x) := rfl

/-- **Explicit continuous `H¹(G, A)`** of a discrete module. -/
abbrev DiscMod.H1 : Type := TauCeti.ContCohomology.H1 G (DiscMod.tauV A)

variable {A B}

/-- A morphism of discrete modules as an equivariant additive map. -/
def DiscMod.tauMap (f : A ⟶ B) : DiscMod.tauV A →+[G] DiscMod.tauV B where
  toFun x := f.hom.hom.hom (show A.obj.V from x)
  map_zero' := map_zero f.hom.hom.hom
  map_add' x y := map_add f.hom.hom.hom x y
  map_smul' g x := by
    change f.hom.hom.hom ((A.obj.ρ g).asHom.hom x) = (B.obj.ρ g).asHom.hom (f.hom.hom.hom x)
    exact congrArg (fun φ => φ.hom x) (f.hom.comm g)

/-- The map on explicit `H¹` induced by a morphism. -/
def DiscMod.H1Map (f : A ⟶ B) : DiscMod.H1 A →+ DiscMod.H1 B :=
  TauCeti.ContCohomology.explicitCoeff1 G (DiscMod.tauV A) (DiscMod.tauMap f)
    continuous_of_discreteTopology

section Res

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Restriction on explicit `H¹`** along a continuous homomorphism `φ : H → G`: the class of a
cocycle `c` goes to the class of `c ∘ φ`, with values in the same group `A = φ^* A`. -/
def DiscMod.H1Res (φ : H →ₜ* G) (A : DiscMod G) :
    DiscMod.H1 A →+ DiscMod.H1 ((pullbackDisc φ).obj A) :=
  TauCeti.ContCohomology.explicitMap1 G (DiscMod.tauV A) H (DiscMod.tauV ((pullbackDisc φ).obj A))
    φ (AddMonoidHom.id _) continuous_of_discreteTopology fun _ _ => rfl

end Res

end ZInQ.Contrib.GaloisPT
