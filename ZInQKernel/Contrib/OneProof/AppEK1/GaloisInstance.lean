import ZInQKernel.Contrib.OneProof.AppEK1.CoinducedTensorCohomology
import ZInQKernel.Contrib.OneProof.RC.AppEK1.Comparison

/-!
# (K10) at `G_{ℚ,S}` with the actual torsion coefficients

The general isomorphism of `CoinducedTensorCohomology`, stated for the genuine Galois group
`G = G_{ℚ,S}`, an open normal subgroup `U = G_{F,S}` with finite abelian quotient `Δ = Gal(F/ℚ)`,
and the coefficients `M = E(ℚ_S)[2^i]` (`Lev ℚ S E i`, the reduction `T/2^i` of the Tate module
when the torsion is full), in degree one:

```text
H¹_cont(G_{F,S}, E[2^i]) ≅ H¹_cont(G_{ℚ,S}, ℤ[Δ] ⊗ E[2^i])     (inverse deck action).
```

The cyclotomic case `U = ker(cycS μ)` (the subgroup `G_{ℚ(ζ_m),S}` used in (K1)) is stated
unconditionally with `Δ` the image of the cyclotomic character (`cyclotomicShapiroTensorH1`), and
with `Δ = (ℤ/m)ˣ` once the cyclotomic character is known to be surjective
(`cyclotomicShapiroTensorH1'`, `cyclotomicK10Map`).

All groups here are finite-coefficient continuous cohomology of discrete torsion modules; the
rational theory is to be formed afterwards as `(lim_i H¹(·, T/2^i)) ⊗ ℚ`, never as continuous
cohomology of a discrete `ℚ`-module.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef

attribute [local instance] levTop continuousSMul_lev

section General

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} (E : WeierstrassCurve ℚ) (i : ℕ)
  {Δ : Type} [CommGroup Δ] [Fintype Δ] {U : Subgroup (GKS ℚ S)} [U.FiniteIndex]
  {q : GKS ℚ S →* Δ} [IsOpenKer (inverseDeck (R := ℤ) q)]
  (hU : IsOpen (U : Set (GKS ℚ S))) (hq : Function.Surjective q) (hker : q.ker = U)

/-- **(K10) at `G_{ℚ,S}`**: for an open normal subgroup `U` with quotient `q : G_{ℚ,S} → Δ`,
`H¹_cont(U, E[2^i]) ≅ H¹_cont(G_{ℚ,S}, ℤ[Δ] ⊗ E[2^i])` with the inverse deck action
(Shapiro's isomorphism followed by the group-ring tensor identification). -/
def galoisShapiroTensorH1 :
    subgroupH1 U (Lev ℚ S E i) ≅
      contCohomology ℤ (GKS ℚ S) (DeckTensor q (Lev ℚ S E i)) 1 :=
  shapiroTensorIso₀ (Lev ℚ S E i) hU hq hker 1

/-- At `G_{ℚ,S}`, corestriction `H¹(U, E[2^i]) → H¹(G_{ℚ,S}, E[2^i])` is the augmentation after
`galoisShapiroTensorH1`. -/
theorem galois_cor_eq_aug :
    (RightTransversal.ofFiniteIndex U).normalize.corCohomology (M := Lev ℚ S E i) (k := ℤ) hU 1 =
      (galoisShapiroTensorH1 E i hU hq hker).hom ≫
        contCohomologyMap (ContinuousMonoidHom.id (GKS ℚ S))
          (intLinearOfAddHom (augTensor (q := q) (M := Lev ℚ S E i)))
          continuous_of_discreteTopology (fun g x => augTensor_smul g x) 1 :=
  corCohomology_eq_shapiroTensorIso_aug (Lev ℚ S E i) hU hq hker _
    (RightTransversal.normalize_hat_one _) 1

end General

section Cyclotomic

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m)

/-- The image of the cyclotomic character is finite. -/
noncomputable instance fintypeRangeCycS : Fintype (cycS μ).range :=
  Fintype.ofFinite _

/-- The inverse deck action through the cyclotomic character has open kernel. -/
instance isOpenKer_inverseDeck_cycS_range :
    IsOpenKer (inverseDeck (R := ℤ) (cycS μ).rangeRestrict) :=
  isOpenKer_inverseDeck (IsOpenKer.isOpen_ker (α := cycS μ)) (MonoidHom.ker_rangeRestrict _)

/-- The inverse deck action of the cyclotomic character has open kernel. -/
instance isOpenKer_inverseDeck_cycS : IsOpenKer (inverseDeck (R := ℤ) (cycS μ)) :=
  isOpenKer_inverseDeck (IsOpenKer.isOpen_ker (α := cycS μ)) rfl

/-- **(K10) for the cyclotomic subgroup** `ker(cycS μ) = G_{ℚ(ζ_m),S}`, unconditionally, with
`Δ` the image of the cyclotomic character:
`H¹_cont(ker cycS, E[2^i]) ≅ H¹_cont(G_{ℚ,S}, ℤ[im cycS] ⊗ E[2^i])`. -/
def cyclotomicShapiroTensorH1 (E : WeierstrassCurve ℚ) (i : ℕ) :
    subgroupH1 (cycS μ).ker (Lev ℚ S E i) ≅
      contCohomology ℤ (GKS ℚ S) (DeckTensor (cycS μ).rangeRestrict (Lev ℚ S E i)) 1 :=
  galoisShapiroTensorH1 E i (IsOpenKer.isOpen_ker (α := cycS μ))
    (MonoidHom.rangeRestrict_surjective _) (MonoidHom.ker_rangeRestrict _)

/-- **(K10) for the cyclotomic subgroup with `Δ = (ℤ/m)ˣ`**, given that the cyclotomic character
is surjective: `H¹_cont(ker cycS, E[2^i]) ≅ H¹_cont(G_{ℚ,S}, ℤ[(ℤ/m)ˣ] ⊗ E[2^i])`. -/
def cyclotomicShapiroTensorH1' (hsurj : Function.Surjective (cycS μ))
    (E : WeierstrassCurve ℚ) (i : ℕ) :
    subgroupH1 (cycS μ).ker (Lev ℚ S E i) ≅
      contCohomology ℤ (GKS ℚ S) (DeckTensor (cycS μ) (Lev ℚ S E i)) 1 :=
  galoisShapiroTensorH1 E i (IsOpenKer.isOpen_ker (α := cycS μ)) hsurj rfl

/-- **Φ on genuine `H¹` at the cyclotomic level**: Shapiro, the identification with
`ℤ[(ℤ/m)ˣ] ⊗ E[2^i]`, and the change of coefficients along `f : ℤ[(ℤ/m)ˣ] →+* B` (for (K10),
the weighted family map `familyMap`, whose transported action is
`weightedMap_transported_action`). -/
def cyclotomicK10Map (hsurj : Function.Surjective (cycS μ)) (E : WeierstrassCurve ℚ) (i : ℕ)
    {B : Type} [CommRing B] (f : MonoidAlgebra ℤ (ZMod m)ˣ →+* B) :
    subgroupH1 (cycS μ).ker (Lev ℚ S E i) ⟶
      contCohomology ℤ (GKS ℚ S)
        (CoefMod B (mapAction f (inverseDeck (R := ℤ) (cycS μ))) (Lev ℚ S E i)) 1 :=
  k10Map (Lev ℚ S E i) (IsOpenKer.isOpen_ker (α := cycS μ)) hsurj rfl f
    (RightTransversal.ofFiniteIndex (cycS μ).ker).normalize 1

/-- `cyclotomicK10Map` is the coefficient change after the isomorphism
`cyclotomicShapiroTensorH1'`. -/
theorem cyclotomicK10Map_eq (hsurj : Function.Surjective (cycS μ)) (E : WeierstrassCurve ℚ)
    (i : ℕ) {B : Type} [CommRing B] (f : MonoidAlgebra ℤ (ZMod m)ˣ →+* B) :
    cyclotomicK10Map μ hsurj E i f =
      (cyclotomicShapiroTensorH1' μ hsurj E i).hom ≫
        tensorCoeffH1 (T := Lev ℚ S E i) f (inverseDeck (R := ℤ) (cycS μ)) :=
  k10Map_eq_shapiroTensorIso (Lev ℚ S E i) (IsOpenKer.isOpen_ker (α := cycS μ)) hsurj rfl f _
    (RightTransversal.normalize_hat_one _) 1

end Cyclotomic

end ZInQ.Manuscript.AppEK1
