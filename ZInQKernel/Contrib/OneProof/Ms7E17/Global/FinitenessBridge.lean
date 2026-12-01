import ZInQKernel.Contrib.CloudB3RC53.RankCounts.GlobalPrints
import ZInQKernel.Contrib.RC53Assist.InnerLimitArith.StageInputs
import ZInQKernel.Contrib.CloudB3RC53.GenuineInst.NatHomology

/-!
# Milne ADT I.4.15 (the existing leaf `MilneGlobalFiniteness`) in the form used for Theorem 5.1

The leaf `MilneGlobalFiniteness` (Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I,
Corollary 4.15, p. 62: for `S` finite and `M` a finite `G_S`-module whose order is a unit in
`R_{K,S}`, the groups `H^r(G_S, M)` are finite) is stated for the `ℤ`-indexed extension by zero
`natCx` of the standard continuous cochains of `GKS K S` (the same group as `GaloisGroupS K S`).
This file reads it off in degrees `0, 1, 2` for the `ℕ`-indexed standard complex
(`contCohomology`) of a finite discrete `𝔽₂`-module, when `S` contains the primes above `2`:

* `natSc2Iso`, `natH2Iso`: `H²` of the extension by zero is `H²` of the `ℕ`-indexed complex (as
  `natH1Iso` in degree `1`);
* `finite_contCohomology_of_globalFiniteness`: the finiteness of `H⁰, H¹, H²(G_S, M)`.

All declarations are definitions or proved statements.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.RankCounts

variable {k : Type} [CommRing k] (K : CochainComplex (ModuleCat.{0} k) ℕ)

/-- The degree-`2` short complexes of `(natCx K).toCC` and of `K` agree. -/
def natSc2Iso : (natCx K).toCC.sc' 1 2 3 ≅ K.sc' 1 2 3 :=
  ShortComplex.isoMk (Iso.refl (K.X 1)) (Iso.refl (K.X 2)) (Iso.refl (K.X 3))
    (by ext x; exact (GCx.toCC_d_hom (natCx K) 1 2 rfl x).trans rfl)
    (by ext x; exact (GCx.toCC_d_hom (natCx K) 2 3 rfl x).trans rfl)

/-- **`H²` of the extension by zero is `H²` of the `ℕ`-indexed complex.** -/
def natH2Iso : (natCx K).toCC.homology 2 ≅ K.homology 2 :=
  (natCx K).toCC.homologyIsoSc' 1 2 3 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (natSc2Iso K) ≪≫ (K.homologyIsoSc' 1 2 3 (by simp) (by simp)).symm

/-- A finite module transported along an isomorphism in `ModuleCat` is finite. -/
theorem finite_of_iso {A B : ModuleCat.{0} k} (e : A ≅ B) (h : Finite A) : Finite B :=
  Finite.of_equiv _ e.toLinearEquiv.toEquiv

/-- **`H⁰, H¹, H²(G_S, M)` are finite**, from the leaf `MilneGlobalFiniteness`, for a finite
discrete `𝔽₂`-module `M` and `S` finite containing the primes above `2` (then the order `2^{dim M}`
of `M` is a unit in `R_{K,S}`). -/
theorem finite_contCohomology_of_globalFiniteness
    (hF : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hS2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction (GaloisGroupS K S) M]
    [SMulCommClass (GaloisGroupS K S) (ZMod 2) M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DiscreteTopology M] [ContinuousSMul (GaloisGroupS K S) M]
    (hM : Finite M) :
    Finite (contCohomology (ZMod 2) (GaloisGroupS K S) M 0) ∧
      Finite (contCohomology (ZMod 2) (GaloisGroupS K S) M 1) ∧
      Finite (contCohomology (ZMod 2) (GaloisGroupS K S) M 2) := by
  have hunit : ∀ v : HeightOneSpectrum (𝓞 K), ((Nat.card M : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S := by
    intro v hv
    have := Module.Finite.of_finite (R := ZMod 2) (M := M)
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Nat.cast_pow,
      Nat.cast_ofNat] at hv
    exact hS2 v (v.isPrime.mem_of_pow_mem _ hv)
  let _ : DistribMulAction (GKS K S) M := (inferInstance : DistribMulAction (GaloisGroupS K S) M)
  have _ : SMulCommClass (GKS K S) (ZMod 2) M :=
    (inferInstance : SMulCommClass (GaloisGroupS K S) (ZMod 2) M)
  have _ : ContinuousSMul (GKS K S) M := (inferInstance : ContinuousSMul (GaloisGroupS K S) M)
  have h := fun n : ℤ => hF K S hS (ZMod 2) M hM hunit n
  exact ⟨finite_of_iso (ZInQ.Contrib.CloudB3RC53.GenuineInst.natH0Iso _) (h 0),
    finite_of_iso (ZInQ.Contrib.CloudB3RC53.GenuineInst.natH1Iso _) (h 1),
    finite_of_iso (natH2Iso _) (h 2)⟩

end ZInQ.Contrib.OneProof.Ms7E17
