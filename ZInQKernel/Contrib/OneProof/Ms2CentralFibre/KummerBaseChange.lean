import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage
import ZInQKernel.Contrib.OneProof.GenuineSelmerB.Core

/-!
# The rational Kummer complex is the Selmer complex of the rational Kummer data

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986):
"Let `K₀` be the ordinary rational Kummer complex" (tex 3955). The comparison `i : K₀ → R₀` of
the proof keeps the global cochains, the full local complexes and the restriction, and changes
only the local conditions; so `K₀` must be a Selmer complex of rational local-condition data.

In the tree, `K₀ = rationalKummerComplex S W hFull` is the extension of scalars along `ℤ₂ → ℚ₂`
of the integral compact Kummer complex `selCx (tateKummerSelData S W hFull)`, a Selmer complex
over `ℤ₂`. Here that complex is identified with the Selmer complex of the base-changed data:

* `scalarChangedBcIso ρ X` (definition): `ρ^*(X) ≅ B ⊗_A X` for a complex `X` over `A`, degreewise
  the identity (extension of scalars along `ρ` is `B ⊗_A −` with `B` an `A`-algebra by `ρ`);
* `selBcIso B D` (definition): `B ⊗_A selCx D ≅ selCx (D ⊗_A B)`, from the degreewise
  identification `B ⊗ (G × U × L₋₁) ≅ (B ⊗ G) × (B ⊗ U) × (B ⊗ L₋₁)` and its compatibility with
  the differentials;
* **`scalarChangedSelIso ρ D`** (definition): `ρ^*(selCx D) ≅ selCx (D ⊗_A B)`;
* `kummerSelQ S W hFull` (definition): the rational Kummer data `tateKummerSelData S W hFull ⊗ ℚ₂`;
* **`rationalKummerIso S W hFull`** (definition, G1): `K₀ ≅ selCx (kummerSelQ S W hFull)`;
  `kummerK0Iso` is the same for `kummerK0`;
* `rationalKummerHomologyEquiv` (definition): the induced `Hⁿ(K₀) ≃ Hⁿ(selCx (kummerSelQ …))`.

Kinds: definitions (isomorphisms, whose compatibilities are PROVED in the constructions).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open CategoryTheory TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx SelData.bc selBcEquiv selBcEquiv_comm)
open ZInQ.Manuscript.RC53Assist.CentralSelmer (scalarChangedComplex)
open ZInQ.Manuscript.RC53Assist.CentralKummer (rationalKummerComplex tateKummerSelData)

section General

variable {A B : Type} [CommRing A] [CommRing B]

/-- **Extension of scalars of a complex is its base change** (tex 3922–3950): along
`ρ : A →+* B`, with `B` an `A`-algebra by `ρ`, `ρ^*(X) ≅ B ⊗_A X`, degreewise the identity.
Definition. -/
def scalarChangedBcIso (ρ : A →+* B) (X : GCx A) :
    letI := ρ.toAlgebra
    scalarChangedComplex ρ X.toCC ≅ (bcCx B X).toCC :=
  letI := ρ.toAlgebra
  HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl _) (by
    intro i j hij
    have h : i + 1 = j := hij
    subst h
    have e1 : (bcCx B X).toCC.d i (i + 1) = ModuleCat.ofHom ((X.d i (i + 1) rfl).baseChange B) := by
      simp [GCx.toCC]
      rfl
    have e2 : X.toCC.d i (i + 1) = ModuleCat.ofHom (X.d i (i + 1) rfl) := by
      simp [GCx.toCC]
    have e3 : (scalarChangedComplex ρ X.toCC).d i (i + 1) =
        (ModuleCat.extendScalars ρ).map (X.toCC.d i (i + 1)) := rfl
    refine (Category.id_comp _).trans ((?_ : _ = _).trans (Category.comp_id _).symm)
    rw [e1, e3, e2]
    rfl)

variable (B) [Algebra A B]

/-- **Base change commutes with the Selmer cone** (tex 3922–3950):
`B ⊗_A selCx D ≅ selCx (D ⊗_A B)`. Definition. -/
def selBcIso (D : SelData A) : (bcCx B (selCx D)).toCC ≅ (selCx (SelData.bc B D)).toCC :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (selBcEquiv B D n).toModuleIso) (by
    intro i j hij
    have h : i + 1 = j := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((selCx (SelData.bc B D)).toCC.d i j).hom (selBcEquiv B D i x) =
      selBcEquiv B D j (((bcCx B (selCx D)).toCC.d i j).hom x)
    exact (fun (z : (bcCx B (selCx D)).X i) =>
      show ((selCx (SelData.bc B D)).toCC.d i j).hom (selBcEquiv B D i z) =
          selBcEquiv B D j (((bcCx B (selCx D)).toCC.d i j).hom z) by
        rw [GCx.toCC_d_hom _ _ _ h, GCx.toCC_d_hom _ _ _ h, selBcEquiv_comm B D i j h z]) x)

end General

section Scalar

variable {A B : Type} [CommRing A] [CommRing B]

/-- **The extension of scalars of a Selmer complex is the Selmer complex of the base-changed
data** (tex 3922–3955): `ρ^*(selCx D) ≅ selCx (D ⊗_A B)`. Definition. -/
def scalarChangedSelIso (ρ : A →+* B) (D : SelData A) :
    letI := ρ.toAlgebra
    scalarChangedComplex ρ (selCx D).toCC ≅ (selCx (SelData.bc B D)).toCC :=
  letI := ρ.toAlgebra
  scalarChangedBcIso ρ (selCx D) ≪≫ selBcIso B D

end Scalar

/-! ### The rational Kummer complex (G1) -/

section Kummer

variable {K : Type} [Field K] [NumberField K]

/-- **The rational Kummer data** `tateKummerSelData S W hFull ⊗_{ℤ₂} ℚ₂`: the global cochains,
the full local complexes, the Kummer local conditions and the two maps, each base-changed to
`ℚ₂` (tex 3955, 4005–4018). Definition. -/
abbrev kummerSelQ (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)) :
    SelData ℚ_[2] :=
  SelData.bc ℚ_[2] (tateKummerSelData S W hFull)

/-- **G1: the ordinary rational Kummer complex is a rational Selmer complex** (tex 3955):
`K₀ = (C_K) ⊗_{ℤ₂} ℚ₂ ≅ selCx (kummerSelQ S W hFull)`. Definition (an isomorphism of complexes). -/
def rationalKummerIso (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)) :
    rationalKummerComplex S W hFull ≅ (selCx (kummerSelQ S W hFull)).toCC :=
  scalarChangedSelIso PadicInt.Coe.ringHom (tateKummerSelData S W hFull)

/-- The induced isomorphisms `Hⁿ(K₀) ≃ Hⁿ(selCx (kummerSelQ S W hFull))`. Definition. -/
def rationalKummerHomologyEquiv
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)) (n : ℤ) :
    (rationalKummerComplex S W hFull).homology n ≃ₗ[ℚ_[2]]
      (selCx (kummerSelQ S W hFull)).toCC.homology n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ_[2]) (ComplexShape.up ℤ) n).mapIso
    (rationalKummerIso S W hFull)).toLinearEquiv

/-- **G1 for `kummerK0`** (the complex of the base-zero core): `K₀ ≅ selCx (kummerSelQ …)` for
`E_ℓ` over `K`. Definition. -/
def kummerK0Iso {ℓ : ℕ} (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) (K : Type) [Field K]
    [NumberField K] (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S
      (ZInQ.Manuscript.RC.BaseZeroLeaf.curveOver ℓ K) (2 ^ n)) :
    haveI := ZInQ.Manuscript.RC.BaseZeroLeaf.isElliptic_curveOver hE K
    GenuineSelmerB.kummerK0 hE K S hFull ≅
      (selCx (kummerSelQ S (ZInQ.Manuscript.RC.BaseZeroLeaf.curveOver ℓ K) hFull)).toCC :=
  haveI := ZInQ.Manuscript.RC.BaseZeroLeaf.isElliptic_curveOver hE K
  rationalKummerIso S _ hFull

end Kummer

end ZInQ.Contrib.OneProof.Ms2CentralFibre
