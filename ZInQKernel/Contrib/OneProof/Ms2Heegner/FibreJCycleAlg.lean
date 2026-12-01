import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreLocalFacts

/-!
# Cycles of a base-changed Selmer cone from congruences modulo a principal kernel

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3895–3925): the Kummer
cycle `j_s(b₁)` is a cycle of the Selmer cone of the fibre. The fibre is the base change along
`fib0 s : A_s → ℤ₂/2^s`, which is onto with kernel `(t)` (`ker_fib0`); an element `1 ⊗ x` vanishes
iff `x ∈ t · X` (`one_tmul_eq_zero_iff`). A cycle of the fibre cone is therefore produced by a
triple of the stage cone satisfying the cycle equations modulo `t`.

* **`selBc_cycle_of_mod`** (PROVED): for a Selmer datum `D` over `A`, a ring map `f : A → B` onto
  with kernel `(τ)` and `c ∈ G¹`, `u ∈ U¹`, `ℓ ∈ L⁰` with `dc ∈ τ G²`, `du ∈ τ U²` and
  `res c − ι u − d ℓ ∈ τ L¹`, the triple `(1 ⊗ c, 1 ⊗ u, 1 ⊗ ℓ)` satisfies the three cycle
  equations of the base-changed cone.
* **`exists_smul_eq_contCochain`** (PROVED): a continuous cochain with values in a discrete module,
  every value of which is divisible by `τ`, is `τ` times a continuous cochain (divide value by
  value through a fixed choice on the module, which is continuous since the module is discrete).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.SelmerComplex

/-- **The cycle equations of the base-changed cone from congruences modulo `τ`** (tex 3912–3918).
PROVED. -/
theorem selBc_cycle_of_mod {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (τ : A) (hker : RingHom.ker f = Ideal.span {τ}) (D : SelData A)
    (c : D.G.X 1) (u : D.U.X 1) (ℓ : D.L.X 0)
    (hc : ∃ c' : D.G.X 2, D.G.d 1 2 rfl c = τ • c')
    (hu : ∃ u' : D.U.X 2, D.U.d 1 2 rfl u = τ • u')
    (hl : ∃ ℓ' : D.L.X 1, D.res.f 1 1 rfl c - D.ι.f 1 1 rfl u - D.L.d 0 1 rfl ℓ = τ • ℓ') :
    letI := f.toAlgebra
    (SelData.bc B D).G.d 1 2 rfl ((1 : B) ⊗ₜ[A] c : B ⊗[A] D.G.X 1) = 0 ∧
      (SelData.bc B D).U.d 1 2 rfl ((1 : B) ⊗ₜ[A] u : B ⊗[A] D.U.X 1) = 0 ∧
      (SelData.bc B D).res.f 1 1 rfl ((1 : B) ⊗ₜ[A] c : B ⊗[A] D.G.X 1) -
          (SelData.bc B D).ι.f 1 1 rfl ((1 : B) ⊗ₜ[A] u : B ⊗[A] D.U.X 1) =
        (SelData.bc B D).L.d 0 1 rfl ((1 : B) ⊗ₜ[A] ℓ : B ⊗[A] D.L.X 0) := by
  let _ := f.toAlgebra
  obtain ⟨c', hc'⟩ := hc
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨ℓ', hℓ'⟩ := hl
  refine ⟨?_, ?_, ?_⟩
  · change (1 : B) ⊗ₜ[A] (D.G.d 1 2 rfl c) = 0
    exact (one_tmul_eq_zero_iff f hf τ hker _).2 ⟨c', hc'⟩
  · change (1 : B) ⊗ₜ[A] (D.U.d 1 2 rfl u) = 0
    exact (one_tmul_eq_zero_iff f hf τ hker _).2 ⟨u', hu'⟩
  · change (1 : B) ⊗ₜ[A] (D.res.f 1 1 rfl c) - (1 : B) ⊗ₜ[A] (D.ι.f 1 1 rfl u) =
      (1 : B) ⊗ₜ[A] (D.L.d 0 1 rfl ℓ)
    rw [← sub_eq_zero, ← tmul_sub, ← tmul_sub]
    exact (one_tmul_eq_zero_iff f hf τ hker _).2 ⟨ℓ', hℓ'⟩

section Cochain

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousConstSMul k M]

/-- **A continuous cochain with values divisible by `τ` is divisible by `τ`** (the module is
discrete). PROVED. -/
theorem exists_smul_eq_contCochain (τ : k) {n : ℕ} (c : contCochain k G M n)
    (h : ∀ y, ∃ m : M, τ • m = asFun k G M (c : (groupCohomology.inhomogeneousCochains
      (rep k G M)).X n) y) :
    ∃ c' : contCochain k G M n, c = τ • c' := by
  classical
  let σ : M → M := fun x => if hx : ∃ m : M, τ • m = x then hx.choose else 0
  have hσ : ∀ y, τ • σ (asFun k G M (c : (groupCohomology.inhomogeneousCochains
      (rep k G M)).X n) y) = asFun k G M (c : (groupCohomology.inhomogeneousCochains
        (rep k G M)).X n) y := by
    intro y
    have hy := h y
    simp only [σ, hy, ↓reduceDIte]
    exact hy.choose_spec
  refine ⟨⟨(fun y => σ (asFun k G M (c : (groupCohomology.inhomogeneousCochains
    (rep k G M)).X n) y) : (Fin n → G) → M),
    (continuous_of_discreteTopology (f := σ)).comp c.2⟩, ?_⟩
  apply Subtype.ext
  funext y
  exact (hσ y).symm

end Cochain

end ZInQ.Contrib.OneProof.Ms2Heegner
