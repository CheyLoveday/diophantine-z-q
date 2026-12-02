import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.NSWPoitouTate

/-!
# The local invariant modulo two, as printed

This file records, as a proposition with no inhabitant, the statement that for a finite place
`v` of a number field the group `H²(K_v, μ₂)` is cyclic of order two: Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, (7.1.8)(ii) with `n = 2` (pp. 376–377), `H²(k, μ_n) ≅ (1/n)ℤ/ℤ`.
Its printed proof is the Kummer sequence with (7.1.4) (`inv : H²(k̄|k) ≅ ℚ/ℤ`) and Hilbert 90;
(7.1.6) identifies `H²(k̄|k)` with `Br(k)`. Equivalently, (7.2.6) (local Tate duality,
pp. 380–381) with `A = ℤ/2` gives `H²(K_v, μ₂) ≅ H⁰(K_v, ℤ/2)^∨ ≅ ℤ/2`.

The coefficient module `T` is any module with two elements and trivial action (it is `μ₂`). On
continuous cochains over `ℤ/2` the statement takes the following form: there is a functional on
local `2`-cochains of `T` that kills coboundaries and induces an isomorphism
`H²(K_v, T) ≅ ℤ/2`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWLocInv

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT

/-- **NSW (7.1.8)(ii) with `n = 2`** (or (7.2.6) with `A = ℤ/2`): for a number field, a set of
finite places, a module `T` with two elements and trivial action, and a place `v ∈ S`, there is a
local invariant `t_v` on continuous `2`-cochains of `T` over `G_{K_v}`: it kills coboundaries
and induces an isomorphism `H²(K_v, T) ≅ ℤ/2`. -/
def NSWLocalInvariantMod2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (T : Type)
    [AddCommGroup T] [Module (ZMod 2) T]
    [DistribMulAction (GKS K S) T] [SMulCommClass (GKS K S) (ZMod 2) T]
    [TopologicalSpace T] [DiscreteTopology T] [ContinuousAdd T]
    [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T],
    Nonempty (T ≃ₗ[ZMod 2] ZMod 2) → (∀ (g : GKS K S) (x : T), g • x = x) →
    ∀ v : Places K S, ∃ t : (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2,
      (∀ y : (lc K S T v).X 1, t ((lc K S T v).d 1 2 rfl y) = 0) ∧ InducesIsoH2 t

end ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWLocInv
