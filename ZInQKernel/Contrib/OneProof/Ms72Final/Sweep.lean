import ZInQKernel.Contrib.OneProof.Ms72Final.Intertwining

/-!
# Satisfiability checks for `TateRepIntertwining`

Lean evidence for the checks on the one changed input of edition MS7.2.

* `isElliptic_qbar`, **`tateModule_qbar_rank_two`** (rank convention): for `E/ℚ` with `Δ ≠ 0`, the
  target `T₂(E(ℚ̄))` is free of rank `2` over `ℤ₂` (from `natCard_torsTwoPow`), the rank
  of a Tate module of an elliptic curve; so the residual asks for an isomorphism onto a module of
  the expected rank.
* `t2Act`, **`t2Act_one`**, **`t2Act_mul`** (consistency): `σ ↦ T₂(σ)` is a representation of
  `Gal(ℚ̄/ℚ)` on `T₂(E(ℚ̄))`, so the intertwining asks `tateRep E 2` to be conjugate to a genuine
  representation, the classical statement; it puts no extra multiplicative constraint on
  `tateRep E 2`.
* **`frobClause_all`** (domain): the Frobenius half of `TateRepInterface` holds for every
  automorphism `σ` and every prime `r` with `IsFrobAt σ r`, by `FrobPlace.frobClause`; the
  residual is the intertwining alone.

All results are PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms72Final.Sweep

open WeierstrassCurve WeierstrassCurve.Affine TauCeti

attribute [local instance] Classical.propDecidable

/-- An elliptic `E/ℚ` stays elliptic over `ℚ̄`. -/
theorem isElliptic_qbar (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) :
    (E.toAffine.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  infer_instance

/-- **`T₂(E(ℚ̄))` is free of rank `2`** for `E/ℚ` with `Δ ≠ 0` (from `#E(ℚ̄)[2ⁿ] = 4ⁿ`). -/
theorem tateModule_qbar_rank_two (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) :
    Nonempty (TateModule 2 (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point ≃ₗ[ℤ_[2]]
      (Fin 2 → ℤ_[2])) := by
  have := isElliptic_qbar E hΔ
  exact TateModule.nonempty_linearEquiv_of_natCard
    (fun n => Ms7HK.natCard_torsTwoPow _ two_ne_zero n)

/-- The action `T₂(σ)` of an automorphism `σ` of `ℚ̄` on `T₂(E(ℚ̄))`, as in the residual. -/
abbrev t2Act (E : WeierstrassCurve ℚ) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    TateModule 2 (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point →ₗ[ℤ_[2]]
      TateModule 2 (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point :=
  TateModule.mapLinearMap
    (Point.map (W' := E.toAffine) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ))

/-- `Point.map` along a composite is the composite of the maps. -/
theorem pointMap_comp (E : WeierstrassCurve ℚ)
    (f g : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) :
    Point.map (W' := E.toAffine) (g.comp f) =
      (Point.map (W' := E.toAffine) g).comp (Point.map (W' := E.toAffine) f) :=
  AddMonoidHom.ext fun P => (Point.map_map f g P).symm

/-- `T₂(1) = 1`. -/
theorem t2Act_one (E : WeierstrassCurve ℚ) : t2Act E 1 = LinearMap.id := by
  have h1 : Point.map (W' := E.toAffine)
      ((1 : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
        AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) = AddMonoidHom.id _ := by
    ext P
    cases P <;> rfl
  ext x
  rw [t2Act, TateModule.mapLinearMap_apply, h1, TateModule.map_id]
  rfl

/-- `T₂(σ τ) = T₂(σ) T₂(τ)`. -/
theorem t2Act_mul (E : WeierstrassCurve ℚ) (σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    t2Act E (σ * τ) = t2Act E σ ∘ₗ t2Act E τ := by
  have hc : ((σ * τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
      AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) =
        (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ).comp
          (τ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) :=
    AlgHom.ext fun _ => rfl
  ext x
  rw [LinearMap.comp_apply, t2Act, t2Act, t2Act, TateModule.mapLinearMap_apply,
    TateModule.mapLinearMap_apply, TateModule.mapLinearMap_apply, hc, pointMap_comp,
    TateModule.map_comp, AddMonoidHom.comp_apply]

/-- **The Frobenius half asks nothing** (domain check): for every automorphism `σ` of `ℚ̄` and
every prime `r` with `IsFrobAt σ r`, the place clause of `TateRepInterface` holds for `σ`. -/
theorem frobClause_all (σ : ZInQ.Contrib.ChebFD.C10.GQ) (r : ℕ) (hr : r.Prime)
    (hF : ZInQ.Contrib.ChebFD.C10.IsFrobAt σ r) :
    ∃ O : ValuationSubring (AlgebraicClosure ℚ),
      O.valuation (r : AlgebraicClosure ℚ) < 1 ∧ (∀ x, x ∈ O ↔ σ x ∈ O) ∧
        ∀ x ∈ O, O.valuation (σ x - x ^ r) < 1 :=
  ZInQ.Contrib.ChebFD.FrobPlace.frobClause σ r hr hF

end ZInQ.Contrib.OneProof.Ms72Final.Sweep
