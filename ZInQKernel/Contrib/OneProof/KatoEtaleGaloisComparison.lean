module

public import ZInQKernel.Contrib.OneProof.KatoEtaleGenericGalois
public import ZInQKernel.Contrib.OneProof.KatoGaloisDiscreteModules
public import Mathlib.FieldTheory.Galois.Profinite

/-! # Étale cohomology of `Spec 𝓞_{K,S}` and `G_{K,S}`-cohomology

Setting: a scheme `U`, a field `K` with `η : Spec K ⟶ U`, a separable closure
`Ω` of `K`, a topological group `H` and a continuous homomorphism
`π : Gal(Ω/K) →* H`. In the K16 application `U = Spec 𝓞_K[1/(2M)]`, `η` is the
generic point (`k16GenericPoint`), `H = G_{K,S} = Gal(K_S/K)` with `S` the places
above `2M` and the infinite places, and `π` is restriction to `K_S`.

* `sModuleSheaf η Ω π hπ : Mod_H ⥤ Sheaf(U_ét)` sends a discrete `H`-module `M`
  to `F̃ = η_* (M̃)`, where `M̃` is the sheaf on `Spec K` of the inflated
  `Gal(Ω/K)`-module. Its sections over an étale `V → U` are the
  `Gal(Ω/K)`-equivariant maps from `V(Ω)` to `M`.
* `galoisComparison`, from the generic-point file, is a natural comparison
  `H^q(U_ét, F̃) → H^q(Gal(Ω/K), M)`. The Galois-side inflation
  `H^q(H, M) → H^q(Gal(Ω/K), M)` is `inflationExt`.

**Proved (no hypothesis).** In degree `0`, for `π` surjective, there is an
additive isomorphism `H^0(U_ét, F̃) ≃ H^0(H, M)` (`degreeZeroEquiv`). It is
compatible with inflation (`inflationExt_degreeZeroEquiv`) and natural in `M`
(`degreeZeroEquiv_naturality`).

**Cited (explicit hypothesis).** `MilneII29 η Ω π hπ P` records, for the modules
`M` satisfying `P`, isomorphisms `H^q(U_ét, F̃) ≃ H^q(H, M)` in every degree. Each
isomorphism followed by inflation is the generic-point comparison, and the family
is natural in `M`. This is Milne, *Arithmetic Duality Theorems*, 2nd ed., II,
Proposition 2.9, p. 170, for `M` finite of order invertible on `U` and
`H = G_{K,S}`. There, `H^r(U, F)(ℓ) = H^r(G_S, M)(ℓ)`, and the map is the edge
map of the Hochschild–Serre spectral sequence of `Ũ/U` (proof, p. 171). The
"K(π,1)" input is `H^s(Ũ, F|Ũ)(ℓ) = 0` for `s > 0`. Composition with inflation
into `Gal(Ω/K)` and naturality are properties of that edge map; Milne does not
state them separately. They are fields of the hypothesis, not citations. The
hypothesis is mathematically correct only when `H` really is `G_{K,S}` for
`S ⊇ {v | 2M} ∪ {v | ∞}` and `π` is the restriction map. Nothing in Lean checks
that.

`MilneII29.equiv_zero` shows that in degree `0` any such hypothesis agrees with
the proved `degreeZeroEquiv`.

**Not proved here.**
* Local constancy of `F̃` (that it is trivialised on the finite étale covers
  `U_L → U`, `L ⊂ K_S`), and hence the identification with Milne's
  `F ↦ F_η̄` equivalence.
* Degree `1` via torsors, and degrees `≥ 1` in general.
* Compatibility with restriction along `U_L → U` and with the local maps to
  `Spec K_v`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

variable {U : Scheme.{u}} {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ U)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (Ω ≃ₐ[K] Ω) →* H) (hπ : Continuous π)

/-- The étale sheaf `F̃ = η_*(M̃)` of a discrete `H`-module `M` (inflated to
`Gal(Ω/K)`). -/
def sModuleSheaf : DiscreteModCat H ⥤ Sheaf U.smallEtaleTopology AddCommGrpCat.{u} :=
  inflation π hπ ⋙ galoisSheaf η Ω

/-- A discrete `H`-module is finite of 2-power order. -/
def IsFiniteTwoPower (M : DiscreteModCat H) : Prop :=
  Finite (ObjectProperty.FullSubcategory.obj M).V ∧
    ∃ k : ℕ, Nat.card (ObjectProperty.FullSubcategory.obj M).V = 2 ^ k

section DegreeZero

variable (hsurj : Function.Surjective π)

/-- **Degree 0 (proved).** `H^0(U_ét, F̃) ≃ H^0(H, M)`: the generic-point
comparison in degree `0` (bijective), followed by the inverse of inflation
in degree `0` (bijective, since `π` is surjective). -/
def degreeZeroEquiv (M : DiscreteModCat H) :
    Sheaf.H ((sModuleSheaf η Ω π hπ).obj M) 0 ≃+ Ext (trivialZS H) M 0 :=
  (AddEquiv.ofBijective (galoisComparison η Ω ((inflation π hπ).obj M) 0)
      (galoisComparison_zero_bijective η Ω _)).trans
    (AddEquiv.ofBijective (inflationExt π hπ M 0) (inflationExt_zero_bijective π hπ hsurj M)).symm

/-- `degreeZeroEquiv` followed by inflation is the generic-point comparison. -/
theorem inflationExt_degreeZeroEquiv (M : DiscreteModCat H)
    (x : Sheaf.H ((sModuleSheaf η Ω π hπ).obj M) 0) :
    inflationExt π hπ M 0 (degreeZeroEquiv η Ω π hπ hsurj M x) =
      galoisComparison η Ω ((inflation π hπ).obj M) 0 x := by
  change (AddEquiv.ofBijective (inflationExt π hπ M 0)
    (inflationExt_zero_bijective π hπ hsurj M))
      ((AddEquiv.ofBijective (inflationExt π hπ M 0)
        (inflationExt_zero_bijective π hπ hsurj M)).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- `degreeZeroEquiv` is natural in the module. -/
theorem degreeZeroEquiv_naturality {M M' : DiscreteModCat H} (f : M ⟶ M')
    (x : Sheaf.H ((sModuleSheaf η Ω π hπ).obj M) 0) :
    degreeZeroEquiv η Ω π hπ hsurj M' (Sheaf.H.map ((sModuleSheaf η Ω π hπ).map f) 0 x) =
      (degreeZeroEquiv η Ω π hπ hsurj M x).comp (Ext.mk₀ f) (add_zero 0) := by
  apply (inflationExt_zero_bijective π hπ hsurj M').1
  rw [inflationExt_degreeZeroEquiv, inflationExt_comp_mk₀, inflationExt_degreeZeroEquiv]
  exact galoisComparison_naturality η Ω ((inflation π hπ).map f) 0 x

end DegreeZero

/-- **Milne, ADT (2nd ed.), II, Proposition 2.9, p. 170, as an explicit
hypothesis.** For every discrete `H`-module `M` with `P M`, an additive
isomorphism `H^q(U_ét, F̃) ≃ H^q(H, M)` in every degree `q`. Followed by
inflation to `Gal(Ω/K)`, it is the generic-point comparison
(`inflationExt_equiv`), and it is natural in `M` (`naturality`).

In the source, `H = G_S = Gal(K_S/K)`, `U = Spec R_{K,S}` is an open affine of
`Spec 𝓞_K`, `F` is locally constant and ℤ-constructible with `M = F_η̄`, and
the statement is `H^r(U, F)(ℓ) = H^r(G_S, M)(ℓ)` for `ℓ` invertible on `U`.
For `M` finite of 2-power order with `2` invertible on `U`, the 2-primary parts
are the whole groups. The isomorphism is the Hochschild–Serre edge map of
`Ũ/U` (proof, p. 171). Its compatibility with inflation and its naturality are
properties of that construction, not printed statements. -/
structure MilneII29 (P : DiscreteModCat H → Prop) where
  /-- The comparison isomorphisms. -/
  equiv : ∀ (M : DiscreteModCat H), P M → ∀ q : ℕ,
    Sheaf.H ((sModuleSheaf η Ω π hπ).obj M) q ≃+ Ext (trivialZS H) M q
  /-- Followed by inflation, the comparison is the restriction to the generic point. -/
  inflationExt_equiv : ∀ (M : DiscreteModCat H) (hM : P M) (q : ℕ)
    (x : Sheaf.H ((sModuleSheaf η Ω π hπ).obj M) q),
      inflationExt π hπ M q (equiv M hM q x) =
        galoisComparison η Ω ((inflation π hπ).obj M) q x
  /-- Naturality in the module. -/
  naturality : ∀ {M M' : DiscreteModCat H} (hM : P M) (hM' : P M') (f : M ⟶ M') (q : ℕ)
    (x : Sheaf.H ((sModuleSheaf η Ω π hπ).obj M) q),
      equiv M' hM' q (Sheaf.H.map ((sModuleSheaf η Ω π hπ).map f) q x) =
        (equiv M hM q x).comp (Ext.mk₀ f) (add_zero q)

namespace MilneII29

variable {η Ω π hπ} {P : DiscreteModCat H → Prop} (h : MilneII29 η Ω π hπ P)
include h

/-- In degree `0` the cited isomorphism is the proved one. -/
theorem equiv_zero (hsurj : Function.Surjective π) (M : DiscreteModCat H) (hM : P M)
    (x : Sheaf.H ((sModuleSheaf η Ω π hπ).obj M) 0) :
    h.equiv M hM 0 x = degreeZeroEquiv η Ω π hπ hsurj M x := by
  apply (inflationExt_zero_bijective π hπ hsurj M).1
  rw [h.inflationExt_equiv, inflationExt_degreeZeroEquiv]

/-- Under the hypothesis, the generic-point comparison factors through inflation. -/
theorem galoisComparison_eq (M : DiscreteModCat H) (hM : P M) (q : ℕ) :
    ⇑(galoisComparison η Ω ((inflation π hπ).obj M) q) =
      ⇑(inflationExt π hπ M q) ∘ ⇑(h.equiv M hM q) := by
  funext x
  exact (h.inflationExt_equiv M hM q x).symm

/-- Finiteness transfers from the Galois side to the étale side. -/
theorem finite_H (M : DiscreteModCat H) (hM : P M) (q : ℕ)
    [Finite (Ext (trivialZS H) M q)] :
    Finite (Sheaf.H ((sModuleSheaf η Ω π hπ).obj M) q) :=
  Finite.of_equiv _ (h.equiv M hM q).toEquiv.symm

end MilneII29

section Restriction

variable (KS : IntermediateField K Ω) [Normal K KS]

/-- The restriction `Gal(Ω/K) →* Gal(K_S/K)` to a normal subextension `K_S`. -/
abbrev restrictionToKS : (Ω ≃ₐ[K] Ω) →* (KS ≃ₐ[K] KS) :=
  AlgEquiv.restrictNormalHom KS

omit [IsSepClosed Ω] [Algebra.IsSeparable K Ω] in
theorem restrictionToKS_continuous : Continuous (restrictionToKS Ω KS) :=
  InfiniteGalois.restrictNormalHom_continuous KS

omit [IsSepClosed Ω] [Algebra.IsSeparable K Ω] in
theorem restrictionToKS_surjective [Normal K Ω] : Function.Surjective (restrictionToKS Ω KS) :=
  AlgEquiv.restrictNormalHom_surjective Ω

/-- **Degree 0 for `G = Gal(K_S/K)` (proved).** `H^0(U_ét, F̃) ≃ H^0(Gal(K_S/K), M)`. -/
def ksDegreeZeroEquiv [Normal K Ω] (M : DiscreteModCat (KS ≃ₐ[K] KS)) :
    Sheaf.H ((sModuleSheaf η Ω (restrictionToKS Ω KS) (restrictionToKS_continuous Ω KS)).obj M) 0
      ≃+ Ext (trivialZS (KS ≃ₐ[K] KS)) M 0 :=
  degreeZeroEquiv η Ω (restrictionToKS Ω KS) (restrictionToKS_continuous Ω KS)
    (restrictionToKS_surjective Ω KS) M

end Restriction

section K16

open NumberField

/-- The K16 instance of the cited comparison: `U = Spec 𝓞_K[1/(2M)]` with its
generic point, finite modules of 2-power order. It is the literature statement
(Milne, ADT II, Prop. 2.9) only when `H = Gal(K_S/K)` for `S` the places above
`2M` together with the infinite places, and `π` is restriction to `K_S`. -/
abbrev K16MilneII29 (K : Type u) [Field K] [NumberField K] (M : ℕ) (hM : M ≠ 0)
    (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (π : (Ω ≃ₐ[K] Ω) →* H) (hπ : Continuous π) :=
  MilneII29 (k16GenericPoint K M hM) Ω π hπ IsFiniteTwoPower

/-- `K16MilneII29` with `H = Gal(K_S/K)` for an intermediate field `K_S` and `π`
the restriction. It is Milne's statement when `K_S` is the maximal extension of `K`
inside `Ω` unramified outside the places above `2M` and the infinite places (this
maximality is not expressed in Lean). -/
abbrev K16MilneII29S (K : Type u) [Field K] [NumberField K] (M : ℕ) (hM : M ≠ 0)
    (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
    (KS : IntermediateField K Ω) [Normal K KS] :=
  K16MilneII29 K M hM Ω (restrictionToKS Ω KS) (restrictionToKS_continuous Ω KS)

end K16

end ZInQ.Contrib.EtaleGaloisComparison
