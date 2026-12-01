import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule

/-!
# Theorem 5.3, Lane RC11-even: the Tate representation as additive endomorphisms

The local cone inputs of (K16) take a Galois action on `T` as a monoid map into `AddMonoid.End T`,
with two-adic continuity in the form "for every `n` and `x`, the `σ` with `σ x − x ∈ 2ⁿ T` form an
open set". This file restates `ellTateRepRestrict` (`EllipticTateModule.lean`) in that shape:

* `ellTateRepAddEnd E Qbar : Gal(Qbar/ℚ) →* AddMonoid.End (ellTate E Qbar)`, with
  `ellTateRepAddEnd_map_smul` / `ellTateRepAddEnd_comp_map_smul` (`ℤ₂`-linearity), and
  `ellTateRepAddEnd_twoAdicOpen` and `ellTateRepAddEnd_comp_twoAdicOpen` (two-adic openness along any
  continuous `ρ : D →* Gal(Qbar/ℚ)`, the form used at a decomposition group through its own
  restriction map) (PROVED);
* `ellTateRepRestrictAddEnd E F Ω : (Ω ≃ₐ[F] Ω) →* AddMonoid.End (ellTate E (algebraicClosure ℚ Ω))`;
* `ellTateRepRestrictAddEnd_apply`: it is the Tate action (by `rfl`);
* `ellTateRepRestrictAddEnd_twoAdicOpen` (PROVED): two-adic openness in that form;
* `ellTateRepRestrictAddEnd_twoAdicOpen_subgroup` (PROVED): the same, restricted to any subgroup
  `D` (for the decomposition groups of the local cones).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

section Unrestricted

variable (E : WeierstrassCurve ℚ) (Qbar : Type*) [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]

/-- **The Tate representation of `Gal(Qbar/ℚ)` as additive endomorphisms.** -/
def ellTateRepAddEnd : Gal(Qbar/ℚ) →* AddMonoid.End (ellTate E Qbar) :=
  (DistribMulAction.toAddMonoidEnd (ellTate E Qbar ≃ₗ[ℤ_[2]] ellTate E Qbar) (ellTate E Qbar)).comp
    (ellTateRep E Qbar)

theorem ellTateRepAddEnd_apply (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) :
    ellTateRepAddEnd E Qbar σ t = ellTateRep E Qbar σ t :=
  rfl

/-- **The additive action is `ℤ₂`-linear** (PROVED). -/
theorem ellTateRepAddEnd_map_smul (σ : Gal(Qbar/ℚ)) (c : ℤ_[2]) (x : ellTate E Qbar) :
    ellTateRepAddEnd E Qbar σ (c • x) = c • ellTateRepAddEnd E Qbar σ x :=
  (ellTateRep E Qbar σ).map_smul c x

/-- **`ℤ₂`-linearity along any `ρ : D →* Gal(Qbar/ℚ)`** (PROVED). -/
theorem ellTateRepAddEnd_comp_map_smul {D : Type*} [Group D] (ρ : D →* Gal(Qbar/ℚ)) (g : D)
    (c : ℤ_[2]) (x : ellTate E Qbar) :
    ((ellTateRepAddEnd E Qbar).comp ρ) g (c • x) = c • ((ellTateRepAddEnd E Qbar).comp ρ) g x :=
  ellTateRepAddEnd_map_smul E Qbar (ρ g) c x

variable [IsAlgClosure ℚ Qbar]

/-- **Two-adic openness, additive-endomorphism form** (PROVED). -/
theorem ellTateRepAddEnd_twoAdicOpen (n : ℕ) (x : ellTate E Qbar) :
    IsOpen {σ : Gal(Qbar/ℚ) | ellTateRepAddEnd E Qbar σ x - x ∈
      (nsmulAddMonoidHom (α := ellTate E Qbar) (2 ^ n)).range} :=
  ellTateRep_twoAdicOpen E Qbar n x

/-- **Two-adic openness along any continuous `ρ : D →* Gal(Qbar/ℚ)`** (PROVED). This is the form
used at a decomposition group `D_v` through its own restriction map `ρ_v`. -/
theorem ellTateRepAddEnd_comp_twoAdicOpen {D : Type*} [Group D] [TopologicalSpace D]
    (ρ : D →* Gal(Qbar/ℚ)) (hρ : Continuous ρ) (n : ℕ) (x : ellTate E Qbar) :
    IsOpen {g : D | ((ellTateRepAddEnd E Qbar).comp ρ) g x - x ∈
      (nsmulAddMonoidHom (α := ellTate E Qbar) (2 ^ n)).range} :=
  (ellTateRepAddEnd_twoAdicOpen E Qbar n x).preimage hρ

end Unrestricted

variable (E : WeierstrassCurve ℚ) (F : Type*) [Field F] [CharZero F] (Ω : Type*) [Field Ω]
  [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω] [DecidableEq Ω]

/-- **The Tate representation as additive endomorphisms.** -/
def ellTateRepRestrictAddEnd :
    (Ω ≃ₐ[F] Ω) →* AddMonoid.End (ellTate E (algebraicClosure ℚ Ω)) :=
  (DistribMulAction.toAddMonoidEnd
    (ellTate E (algebraicClosure ℚ Ω) ≃ₗ[ℤ_[2]] ellTate E (algebraicClosure ℚ Ω))
    (ellTate E (algebraicClosure ℚ Ω))).comp (ellTateRepRestrict E F Ω)

theorem ellTateRepRestrictAddEnd_apply (σ : Ω ≃ₐ[F] Ω) (t : ellTate E (algebraicClosure ℚ Ω)) :
    ellTateRepRestrictAddEnd E F Ω σ t = ellTateRepRestrict E F Ω σ t :=
  rfl

/-- **Two-adic openness, additive-endomorphism form** (PROVED). -/
theorem ellTateRepRestrictAddEnd_twoAdicOpen (n : ℕ) (x : ellTate E (algebraicClosure ℚ Ω)) :
    IsOpen {σ : Ω ≃ₐ[F] Ω | ellTateRepRestrictAddEnd E F Ω σ x - x ∈
      (nsmulAddMonoidHom (α := ellTate E (algebraicClosure ℚ Ω)) (2 ^ n)).range} :=
  ellTateRepRestrict_twoAdicOpen E F Ω n x

/-- **Two-adic openness on a subgroup** (PROVED), with the subspace topology on `D`. -/
theorem ellTateRepRestrictAddEnd_twoAdicOpen_subgroup (D : Subgroup (Ω ≃ₐ[F] Ω)) (n : ℕ)
    (x : ellTate E (algebraicClosure ℚ Ω)) :
    IsOpen {g : D | ((ellTateRepRestrictAddEnd E F Ω).comp D.subtype) g x - x ∈
      (nsmulAddMonoidHom (α := ellTate E (algebraicClosure ℚ Ω)) (2 ^ n)).range} :=
  (ellTateRepRestrictAddEnd_twoAdicOpen E F Ω n x).preimage continuous_subtype_val

end ZInQ.Manuscript.RC.Even
