import ZInQKernel.Contrib.OneProof.MsLemma88.Tie
import ZInQKernel.Contrib.OneProof.MsLemma88.Functional

/-!
# The field `central` reduced to Lemma 8.8 and an identification of the central fibre

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986) and
its consumer, the field `central` of the base-zero core (tex 3952–3974, 4350–4352).

The field `central : CentralKummerDims C K₀` asks for the dimensions `(0,1,1,0)` of `Hⁱ(K₀)` and
isomorphisms `Hⁱ(K₀) ≃ Hⁱ(C)` with the matrix cohomology of the central fibre `C` of the step-0
model. In the text these isomorphisms are `i : K₀ → R₀` (Lemma 8.8) followed by the identification
of `R₀ = C_U(M)₀` with the central fibre of its retained model. `CentralRealization C K₀` records
exactly that: a complex `R₀`, a quasi-isomorphism `i : K₀ → R₀`, and the identifications
`Hⁱ(R₀) ≃ Hⁱ(C)`.

* `CentralRealization` (definition, data);
* `CentralRealization.e` (definition): the induced `Hⁱ(K₀) ≃ Hⁱ(C)` in degree `1`;
* **`centralKummerDims_of_realization`** (PROVED): `central` from the dimensions and a
  realization;
* **`iotaTied_of_realization`** (PROVED): a tied `ι` exists for the degree-one isomorphism of a
  realization.

What a realization still needs on the actual objects: the quasi-isomorphism
`i` is Lemma 8.8 (`centralSpecialization`) once `K₀` and `R₀` are presented as Selmer complexes of
rational local-condition data with the local vanishing; the identifications `Hⁱ(R₀) ≃ Hⁱ(C)` need
a Selmer complex `C_U(M)` over `Λ_(t)` whose central specialization is computed by the step-0 model.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsLemma88

open CategoryTheory ZInQ.Contrib.CloudB3RC53.Torsion ZInQ.Contrib.OneProof.GenuineSelmerB

variable {K : Type} [Field K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- **A realization of the central fibre** (tex 3951–3962, 4353–4360): a complex `R₀`, the
comparison `i : K₀ → R₀`, a quasi-isomorphism, and identifications of `Hⁱ(R₀)` with the matrix
cohomology of `C`. Definition (data). -/
structure CentralRealization (C : FourCx K ι0 ι1 ι2 ι3)
    (K₀ : CochainComplex (ModuleCat.{0} K) ℤ) where
  /-- the central specialization `R₀` -/
  R₀ : CochainComplex (ModuleCat.{0} K) ℤ
  /-- the comparison `i` -/
  i : K₀ ⟶ R₀
  /-- `i` is a quasi-isomorphism (Lemma 8.8) -/
  qi : QuasiIso i
  /-- `H⁰(R₀) ≃ ker d⁰` -/
  f0 : R₀.homology 0 ≃ₗ[K] LinearMap.ker C.d0.mulVecLin
  /-- `H¹(R₀) ≃ H¹(C)` -/
  f1 : R₀.homology 1 ≃ₗ[K] matH1 C
  /-- `H²(R₀) ≃ H²(C)` -/
  f2 : R₀.homology 2 ≃ₗ[K] matH2 C
  /-- `H³(R₀) ≃ H³(C)` -/
  f3 : R₀.homology 3 ≃ₗ[K] matH3 C

namespace CentralRealization

variable {C : FourCx K ι0 ι1 ι2 ι3} {K₀ : CochainComplex (ModuleCat.{0} K) ℤ}
  (R : CentralRealization C K₀)

instance : QuasiIso R.i := R.qi

/-- The degree-`n` cohomology isomorphism induced by `i`. Definition. -/
abbrev hi (n : ℤ) : K₀.homology n ≃ₗ[K] R.R₀.homology n := homologyEquiv R.i n

/-- The degree-one isomorphism `H¹(K₀) ≃ H¹(C)` of the realization. Definition. -/
def e1 : K₀.homology 1 ≃ₗ[K] matH1 C := (R.hi 1).trans R.f1

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
theorem e1_apply (x : K₀.homology 1) :
    R.e1 x = R.f1 ((HomologicalComplex.homologyMap R.i 1).hom x) :=
  rfl

end CentralRealization

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **`central` from the dimensions and a realization** (tex 3952–3974). PROVED. -/
theorem centralKummerDims_of_realization {C : FourCx K ι0 ι1 ι2 ι3}
    {K₀ : CochainComplex (ModuleCat.{0} K) ℤ}
    (dim0 : Module.finrank K (K₀.homology 0) = 0) (dim1 : Module.finrank K (K₀.homology 1) = 1)
    (dim2 : Module.finrank K (K₀.homology 2) = 1) (dim3 : Module.finrank K (K₀.homology 3) = 0)
    (R : CentralRealization C K₀) : CentralKummerDims C K₀ :=
  centralKummerDims_of dim0 dim1 dim2 dim3 ((R.hi 0).trans R.f0) R.e1 ((R.hi 2).trans R.f2)
    ((R.hi 3).trans R.f3)

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **A tied `ι` exists for the degree-one isomorphism of a realization.** PROVED. -/
theorem iotaTied_of_realization {C : FourCx K ι0 ι1 ι2 ι3}
    {K₀ : CochainComplex (ModuleCat.{0} K) ℤ} (R : CentralRealization C K₀) {N : ℕ}
    (r : ι1 ≃ Fin N) : ∃ iota : K₀.homology 1 →ₗ[K] (Fin N → K), IotaTied C R.e1 r iota :=
  exists_iotaTied C R.e1 r

end ZInQ.Contrib.OneProof.MsLemma88
