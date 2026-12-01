import ZInQKernel.Contrib.OneProof.K16LocalConeTwist
import ZInQKernel.Contrib.OneProof.K16InertiaH1

/-!
# K16 lane L4d: assembly at a good inactive prime (finite coefficient level)

Manuscript (Deicyde/diophantine-z-q, commit fd94625), ¶8, tex 7272–7273: "At a good inactive
prime, `W_q = Vχ(-1)`, so `D_q = E_q(χ)` with exactly the convention of (K9)."

At a finite coefficient level the inputs are:
* `G` the inertia group with `HasTwoAdicFrobenius N F` (imported structure of inertia);
* `M` a 2-primary module over a commutative ring `R` (e.g. `R = ℤ/2^k`, `M = E[2^k] ⊗ χ`),
  free of rank two, on which inertia acts trivially (good reduction, `χ` unramified at `q`:
  the inactive case);
* `Fr₀` the arithmetic Frobenius on `M` before the `χ`-twist, with characteristic polynomial
  `X² - a X + q` (explicit hypothesis; the book page was not read in this lane), `χq` with
  `χq² = 1` the value `χ(q)`, so the Frobenius of `M` is `χq • Fr₀`;
* `ψ` the conjugation by the inverse Frobenius lift on `G`, with the tame relation
  `ψ(F)^q ≡ F` (explicit hypothesis `htame`), and `q · qinv = 1` in `R`.

Then (`inactive_assembly`) the Frobenius of `H¹(I, M)`, transported to `M` by
`[f] ↦ f(F)` (`h1TrivEquiv`), is the `R`-linear map `χq · qinv · Fr₀` (so
`H¹(I, M) ≅ M(-1)` with its Frobenius), and the cone determinant of (K16) computed with it is
`E_q(χ) = 1 - (a χ(q)/q) σ⁻¹ + (1/q) σ⁻²`, in the repository's `eulerFactor` convention.
-/

universe u v w x

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open Polynomial ZInQ.Contrib.TwoAdicCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] {N : Subgroup G} {F : G}
variable {R : Type v} [CommRing R] [Nontrivial R]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [DistribMulAction G M]
variable {Γ : Type x} [CommGroup Γ]

omit [Nontrivial R] [Module.Free R M] [Module.Finite R M] in
/-- The Frobenius of `H¹(I, M)` transported along evaluation at `F` is `qinv • Fr_M`. -/
theorem evalAt_frobCocycle_eq (hq : HasTwoAdicFrobenius N F)
    (htriv : ∀ (g : G) (m : M), g • m = m) (hM : IsTwoPrimary M) (ψ : G →* G)
    (hψ : Continuous ψ) (FrM : M →ₗ[R] M) (q : ℕ) (qinv : R) (hqinv : (q : R) * qinv = 1)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U)
    (f : contCocycles1 G M) :
    evalAt F (frobCocycle htriv ψ hψ FrM.toAddMonoidHom f) = qinv • FrM (evalAt F f) := by
  have h := frobCocycle_compat hq htriv hM ψ hψ FrM.toAddMonoidHom q htame f
  rw [LinearMap.toAddMonoidHom_coe] at h
  rw [← h, ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm, hqinv, one_smul]

/-- **L4d, assembly at a good inactive prime.** The Frobenius of `H¹(I, M)` corresponds, under
`[f] ↦ f(F)`, to the `R`-linear endomorphism `(χq * qinv) • Fr₀` of `M` (the Frobenius of
`Mχ(-1)`), and the cone determinant `det(1 - σ⁻¹ Fr | R[Γ] ⊗ M)` of this endomorphism is
`E_q(χ)`, in the repository's Euler-factor convention. -/
theorem inactive_assembly (hq : HasTwoAdicFrobenius N F)
    (htriv : ∀ (g : G) (m : M), g • m = m) (hM : IsTwoPrimary M)
    (b : Module.Basis (Fin 2) R M) (Fr₀ : M →ₗ[R] M) (a : R) (q : ℕ)
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X + C (q : R)) (χq qinv : R) (hχ : χq ^ 2 = 1)
    (hqinv : (q : R) * qinv = 1) (ψ : G →* G) (hψ : Continuous ψ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) (σ : Γ) :
    (∀ f : contCocycles1 G M,
        evalAt F (frobCocycle htriv ψ hψ (χq • Fr₀).toAddMonoidHom f) =
          ((χq * qinv) • Fr₀) (evalAt F f)) ∧
      LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : R) •
          ((χq * qinv) • Fr₀).baseChange (MonoidAlgebra R Γ)) =
        1 - MonoidAlgebra.single σ⁻¹ (a * χq * qinv) + MonoidAlgebra.single (σ⁻¹ ^ 2) qinv ∧
      LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : R) •
          ((χq * qinv) • Fr₀).baseChange (MonoidAlgebra R Γ)) =
        eulerFactorL4 (revCharPoly (a * χq) (q : R)) qinv σ := by
  refine ⟨fun f => ?_, ?_, ?_⟩
  · rw [evalAt_frobCocycle_eq hq htriv hM ψ hψ (χq • Fr₀) q qinv hqinv htame f,
      LinearMap.smul_apply, smul_smul, mul_comm]
    rfl
  · exact coneDet_inactive b Fr₀ a q hchar χq qinv hχ hqinv (LinearEquiv.refl R M)
      ((χq * qinv) • Fr₀) (fun _ => rfl) σ
  · exact coneDet_inactive_eq_eulerFactorL4 b Fr₀ a q hchar χq qinv hχ hqinv
      (LinearEquiv.refl R M) ((χq * qinv) • Fr₀) (fun _ => rfl) σ

omit [Nontrivial R] [Module R M] [Module.Free R M] [Module.Finite R M] in
/-- **L4d, active prime, finite coefficient level.** If inertia acts through a ramified
quadratic character (the generator `F` acts by `-1`, `N` and an open `K ⊇ N` trivially), then
`H¹(I, M)` and `H⁰(I, M)` are killed by `2` for every 2-primary `M` (L4c), and on the rational
side `W_q = 0` gives cone determinant `1`. -/
theorem active_assembly (hq : HasTwoAdicFrobenius N F) {K : Subgroup G}
    (hKo : IsOpen (K : Set G)) (hK : ∀ g ∈ K, ∀ m : M, g • m = m) (hNK : N ≤ K)
    (hF : ∀ m : M, F • m = -m) (hM : IsTwoPrimary M)
    {W : Type x} [AddCommGroup W] [Module R W] [Subsingleton W] (FrW : W →ₗ[R] W)
    {B : Type x} [CommRing B] [Algebra R B] (t : B) :
    (∀ y : contH1 G M, 2 • y = 0) ∧ (∀ m ∈ invariants0 G M, 2 • m = 0) ∧
      LinearMap.det (1 - t • FrW.baseChange B) = 1 :=
  ⟨active_two_nsmul_h1 hq hKo hK hNK hF hM, active_two_nsmul_invariants hF,
    coneDet_active FrW t⟩

end ZInQ.Contrib.K16LocalCone
