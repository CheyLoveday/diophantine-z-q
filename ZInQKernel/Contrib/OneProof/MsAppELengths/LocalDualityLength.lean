import ZInQKernel.Contrib.OneProof.MsAppELengths.LocalDuality
import ZInQKernel.Contrib.OneProof.MsAppELengths.CharacterLength

/-!
# `ℓ H²(ℚ_v, M) = ℓ H⁰(ℚ_v, M^D)` from local duality, at finite level

Manuscript App. E, (E.6) (tex 7634–7636, 7722–7726): "`g_v = ℓ E^h(ℚ_v)[2^∞]`" enters the
alternating sum through `ℓ H²(ℚ_v, T) = g_v`, by local duality. At a finite level `M`
(a finite discrete `G_v`-module) the printed leaf `MilneADTI23` (Milne, ADT I Cor. 2.3, p. 28,
READ; recorded as `LocalDualityData v` in `LocalDuality.lean`) gives
`H⁰(G_v, M^D) ≃ H²(G_v, M)^*`. This file proves:

* `finite_H0Dual` — `H⁰(G_v, M^D)` is finite for finite `M` (its values are `#M`-th roots of
  unity in `K̄_v`);
* `finite_H2v` — then `H²(G_v, M)` is finite (its character module is finite);
* `length_H2v_eq_length_H0Dual` — `ℓ_ℤ H²(G_v, M) = ℓ_ℤ H⁰(G_v, M^D)`.

Kinds: PROVED (from the data `LocalDualityData v`).
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.AppEK1

variable {v : HeightOneSpectrum (𝓞 ℚ)}
variable {M : Type} [AddCommGroup M] [DistribMulAction (Gloc ℚ v) M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (Gloc ℚ v) M] [Finite M]

/-- The values of a homomorphism `M → K̄_vˣ` are `#M`-th roots of unity. -/
def toRoots (φ : M →+ Additive (Kbar v)ˣ) (m : M) : rootsOfUnity (Nat.card M) (Kbar v) :=
  ⟨Additive.toMul (φ m), by
    have h : Nat.card M • m = 0 := card_nsmul_eq_zero'
    rw [mem_rootsOfUnity, ← toMul_nsmul, ← map_nsmul, h, map_zero, toMul_zero]⟩

omit [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (Gloc ℚ v) M]
  [Finite M] in
theorem toRoots_injective :
    Function.Injective (fun φ : H0Dual v M => fun m => toRoots φ.1 m) := by
  intro φ ψ h
  refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
  have := congrArg Subtype.val (congrFun h m)
  exact this

/-- **`H⁰(G_v, M^D)` is finite** for finite `M`. PROVED. -/
instance finite_H0Dual : Finite (H0Dual v M) := by
  have : NeZero (Nat.card M) := ⟨Nat.card_pos.ne'⟩
  exact Finite.of_injective _ toRoots_injective

variable (D : LocalDualityData v)

include D in
/-- **`H²(G_v, M)` is finite** for finite `M`, from local duality. PROVED. -/
theorem finite_H2v : Finite (H2v v M) := by
  have : Finite (CharacterModule (H2v v M)) := Finite.of_equiv _ (D.e M).toEquiv
  exact finite_of_characterModule

include D in
/-- **`ℓ H²(G_v, M) = ℓ H⁰(G_v, M^D)`** for a finite discrete `G_v`-module `M`: the length form
of local duality used in (E.6). PROVED. -/
theorem length_H2v_eq_length_H0Dual :
    length ℤ (H2v v M) = length ℤ (H0Dual v M) := by
  have := finite_H2v D (M := M)
  have h := (length_characterModule (H2v v M)).symm.trans ((D.e M).symm.toIntLinearEquiv).length_eq
  convert h using 2
  exact Subsingleton.elim _ _

end ZInQ.Manuscript.MsAppELengths
