import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTower

/-!
# Appendix E: the levels `T_k` with a twisted action

For a tower `D` and a character `χ : G_S → ℤˣ`, `TowTw D χ k` is `T_k` with the action
`σ ⋆ t = χ(σ) • (σ • t)` (local instances `TowTw.inst…`; the smoothness needs `χ` continuous).
`towChiX D x = χ₀ · sgn_x ∘ ψ` is the character through which `G_S` acts on `M_k ⊗_{σ_x} ℤ/2^{k+1}`
(`towSigma_wt`), so `towSigmaEquiv D k` identifies `M_k ⊗_{σ_x} ℤ/2^{k+1}` with `TowTw D (towChiX D x) k`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- The character `χ_x = χ₀ · sgn_x ∘ ψ`. -/
def towChiX (x : Fin nb → ZMod 2) : GS S →* ℤˣ := D.χ₀ * (sgnChar x).comp D.ψ

theorem towChiX_apply (x : Fin nb → ZMod 2) (σ : GS S) :
    towChiX D x σ = D.χ₀ σ * sgnChar x (D.ψ σ) := rfl

/-- `χ_x` is continuous (PROVED). -/
theorem continuous_towChiX (x : Fin nb → ZMod 2) : Continuous (towChiX D x) :=
  D.χ₀_cont.mul ((continuous_of_discreteTopology (f := sgnChar x)).comp D.ψ_cont)

/-- **`T_k` with the action twisted by `χ`.** -/
def TowTw (_χ : GS S →* ℤˣ) (k : ℕ) : Type := D.T k

namespace TowTw

variable (χ : GS S →* ℤˣ) (k : ℕ)

/-- The additive group (a local instance). -/
@[instance_reducible] def instAddCommGroup : AddCommGroup (TowTw D χ k) := D.instAddCommGroup k

attribute [local instance] instAddCommGroup

/-- The `ℤ/2^{k+1}`-module structure (a local instance). -/
@[instance_reducible] def instModule : Module (ZMod (2 ^ (k + 1))) (TowTw D χ k) := D.instModule k

/-- The discrete topology (local instances). -/
@[instance_reducible] def instTopologicalSpace : TopologicalSpace (TowTw D χ k) :=
  D.instTopologicalSpace k

attribute [local instance] instTopologicalSpace

theorem instDiscreteTopology : DiscreteTopology (TowTw D χ k) := D.instDiscreteTopology k

theorem instFinite : Finite (TowTw D χ k) := D.instFinite k

/-- The point of `T_k` underlying `t`. -/
def pt (t : TowTw D χ k) : D.T k := t

/-- The element of `TowTw D χ k` with underlying point `t`. -/
def mk (t : D.T k) : TowTw D χ k := t

/-- **The twisted action** `σ ⋆ t = χ(σ) • (σ • t)` (a local instance). -/
@[instance_reducible] def instDistribMulAction : DistribMulAction (GS S) (TowTw D χ k) where
  smul σ t := mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • pt D χ k t))
  one_smul t := by
    change mk D χ k (((χ 1 : ℤˣ) : ℤ) • ((1 : GS S) • pt D χ k t)) = t
    rw [map_one, Units.val_one, one_smul, one_smul]
    rfl
  mul_smul σ τ t := by
    change mk D χ k (((χ (σ * τ) : ℤˣ) : ℤ) • ((σ * τ) • pt D χ k t)) =
      mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • (((χ τ : ℤˣ) : ℤ) • (τ • pt D χ k t))))
    rw [map_mul, Units.val_mul, mul_smul, mul_smul, smul_comm σ ((χ τ : ℤˣ) : ℤ)]
  smul_zero σ := by
    change mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • (0 : D.T k))) = mk D χ k 0
    rw [smul_zero, smul_zero]
  smul_add σ t u := by
    change mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • (pt D χ k t + pt D χ k u))) =
      mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • pt D χ k t) + ((χ σ : ℤˣ) : ℤ) • (σ • pt D χ k u))
    rw [smul_add, smul_add]

attribute [local instance] instDistribMulAction instModule

theorem smul_def (σ : GS S) (t : TowTw D χ k) :
    σ • t = mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • pt D χ k t)) := rfl

/-- The twisted action commutes with the scalars (PROVED). -/
theorem instSMulCommClass : SMulCommClass (GS S) (ZMod (2 ^ (k + 1))) (TowTw D χ k) where
  smul_comm σ c t := by
    change mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • (c • pt D χ k t))) =
      c • mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • pt D χ k t))
    rw [smul_comm σ c, smul_comm ((χ σ : ℤˣ) : ℤ) c]
    rfl

/-- The twisted action is smooth when `χ` is continuous (PROVED). -/
theorem instContinuousSMul (hχ : Continuous χ) : ContinuousSMul (GS S) (TowTw D χ k) := by
  have := instDiscreteTopology D χ k
  refine ⟨?_⟩
  have h1 : Continuous fun p : GS S × D.T k => (χ p.1, p.1 • p.2) :=
    (hχ.comp continuous_fst).prodMk (continuous_smul (M := GS S) (X := D.T k))
  have h2 : Continuous fun q : ℤˣ × D.T k => mk D χ k (((q.1 : ℤˣ) : ℤ) • q.2) :=
    continuous_of_discreteTopology
  exact h2.comp h1

end TowTw

end ZInQ.Manuscript.RC.Even.AppE

end
