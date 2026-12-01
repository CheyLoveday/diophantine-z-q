import ZInQKernel.Contrib.OneProof.MsHeegnerStages.StageOfAnchor
import ZInQKernel.Contrib.OneProof.RC.Wiring.Height

/-!
# The conductor-one point of the height formula versus the anchored point

The base-zero leaf uses the conductor-one data `HeegnerDataSqrt` (tex 4330–4346): an embedding
`ι' : H_1 → ℂ`, a point `y ∈ E(H_1)` with `ι'(y) = φ(τ)` for some Heegner form of discriminant
`D_K`, and `P ∈ E(K)` with `P = Tr_{H_1/K} y`. The stage of `StageOfAnchor.lean` uses the anchored
point `y_1` of the datum and `anchorBasePoint = Tr_{H_1/K} y_1`.

* `eq_anchorBasePoint_of_orbit` (PROVED): if `y` is a `Gal(H_1/K)`-conjugate of `y_1`
  (`ConductorOneOrbitMatch`), then `P = anchorBasePoint`.
* `SqrtCMPointInAnchorOrbit` (definition of the missing statement, NOT assumed anywhere): with the
  anchor's parametrization `p` and embedding `ι` (through `κ⁻¹`), every point of `E(H_1)` that
  evaluates to a CM point of a Heegner form with the same orientation (`B ≡ B₀ mod 2N`) as the
  anchored form lies in the `Gal(H_1/K)`-orbit of `y_1`. This is the CM-theory input (Shimura
  reciprocity on Heegner points of a fixed orientation; Gross, "Heegner points on X₀(N)", 1984,
  §1–§3, UNREAD) that the library does not provide.
* `eq_anchorBasePoint_of_sqrtData` (PROVED from the missing statement): a point `P` given by the
  data of `HeegnerDataSqrt` *with the anchor's parametrization and embedding* and the anchored
  orientation is `anchorBasePoint`.

`HeegnerDataSqrt` itself is an existential proposition: its newform, lattice, scale, embedding and
form are not pinned to the anchor's, so no comparison with `anchorBasePoint` follows from it alone;
the comparison has to be made where both are constructed with the same `p` and `ι`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields NumberField
open WeierstrassCurve WeierstrassCurve.Affine

open Classical

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ} {p : CSTParam E}
  {ι : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

/-- `y` is a `Gal(H_1/K)`-conjugate of the anchored point `y_1`. Kind: definition. -/
def ConductorOneOrbitMatch (hA : FullAnchor E K p ι κ D)
    (y : (E.baseChange (ringField K 1)).toAffine.Point) : Prop :=
  ∃ σ : ringField K 1 ≃ₐ[K] ringField K 1,
    Point.map (W' := E.toAffine) (σ.toAlgHom.restrictScalars ℚ)
      (anchorPt hA 1 (Nat.coprime_one_left _)) = y

/-- **The trace does not see the `Gal(H_1/K)`-orbit** (PROVED): if `P = Tr_{H_1/K} y` and `y` is a
conjugate of `y_1`, then `P = anchorBasePoint`. -/
theorem eq_anchorBasePoint_of_orbit (hA : FullAnchor E K p ι κ D)
    {y : (E.baseChange (ringField K 1)).toAffine.Point} {P : (E.baseChange K).toAffine.Point}
    (hP : Point.baseChange K (ringField K 1) P =
      ∑ ρ : ringField K 1 ≃ₐ[K] ringField K 1,
        Point.map (W' := E.toAffine) (ρ.toAlgHom.restrictScalars ℚ) y)
    (hy : ConductorOneOrbitMatch hA y) : P = anchorBasePoint hA := by
  obtain ⟨σ, rfl⟩ := hy
  apply Point.map_injective (W' := E.toAffine) (Algebra.ofId K (ringField K 1))
  change Point.baseChange K (ringField K 1) P = Point.baseChange K (ringField K 1) _
  rw [hP, anchorBasePoint_spec]
  simp_rw [Point.map_map]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl

/-- **The missing statement** (definition; NOT assumed): with the anchor's parametrization `p`
and embedding `ι` (read on `H_1` through `κ⁻¹`), a point of `E(H_1)` evaluating to the CM point of
a Heegner form of discriminant `D_K` whose orientation `B mod 2N` is that of a form `(A₀, B₀, C₀)`
of the anchored evaluation of `y_1` lies in the `Gal(H_1/K)`-orbit of `y_1` (Shimura reciprocity
for Heegner points of fixed orientation; Gross 1984, §1–§3, UNREAD). -/
def SqrtCMPointInAnchorOrbit (hA : FullAnchor E K p ι κ D) : Prop :=
  ∀ (y : (E.baseChange (ringField K 1)).toAffine.Point) (A B C' A₀ B₀ C₀ : ℤ),
    IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A B C' →
    IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A₀ B₀ C₀ →
    Point.map (W' := E.toAffine) ι (D.y 1) =
      phiAn E p.f p.Lat p.κ (cmPoint A₀ B₀ (discr K * (1 : ℕ) ^ 2)) →
    B ≡ B₀ [ZMOD 2 * (newformLevel E : ℤ)] →
    Point.map (W' := E.toAffine) (ι.comp (embQ κ (ringField K 1))) y =
      phiAn E p.f p.Lat p.κ (cmPoint A B (discr K * (1 : ℕ) ^ 2)) →
    ConductorOneOrbitMatch hA y

/-- **The conductor-one point is the anchored point, given the missing statement** (PROVED from
`SqrtCMPointInAnchorOrbit`): the data of `HeegnerDataSqrt` with the anchor's parametrization and
embedding, at a form with the anchored orientation, give `P = anchorBasePoint`. -/
theorem eq_anchorBasePoint_of_sqrtData (hA : FullAnchor E K p ι κ D)
    (hgap : SqrtCMPointInAnchorOrbit hA)
    {y : (E.baseChange (ringField K 1)).toAffine.Point} {P : (E.baseChange K).toAffine.Point}
    {A B C' A₀ B₀ C₀ : ℤ} (hH : IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A B C')
    (hH₀ : IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A₀ B₀ C₀)
    (h₀ : Point.map (W' := E.toAffine) ι (D.y 1) =
      phiAn E p.f p.Lat p.κ (cmPoint A₀ B₀ (discr K * (1 : ℕ) ^ 2)))
    (hB : B ≡ B₀ [ZMOD 2 * (newformLevel E : ℤ)])
    (hy : Point.map (W' := E.toAffine) (ι.comp (embQ κ (ringField K 1))) y =
      phiAn E p.f p.Lat p.κ (cmPoint A B (discr K * (1 : ℕ) ^ 2)))
    (hP : Point.baseChange K (ringField K 1) P =
      ∑ ρ : ringField K 1 ≃ₐ[K] ringField K 1,
        Point.map (W' := E.toAffine) (ρ.toAlgHom.restrictScalars ℚ) y) :
    P = anchorBasePoint hA :=
  eq_anchorBasePoint_of_orbit hA hP (hgap y A B C' A₀ B₀ C₀ hH hH₀ h₀ hB hy)

/-- The anchored evaluation of `y_1` does exist (PROVED from `FullAnchor.anchor`): some Heegner
form `(A₀, B₀, C₀)` of discriminant `D_K` has `ι(y_1) = φ(τ_{A₀,B₀})`. -/
theorem exists_anchored_form (hA : FullAnchor E K p ι κ D) :
    ∃ A₀ B₀ C₀ : ℤ, IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A₀ B₀ C₀ ∧
      Point.map (W' := E.toAffine) ι (D.y 1) =
        phiAn E p.f p.Lat p.κ (cmPoint A₀ B₀ (discr K * (1 : ℕ) ^ 2)) := by
  have h := (hA.anchor.2.2 1 one_pos (Nat.coprime_one_left _)).2
  rw [hA.anchor.1, hA.anchor.2.1] at h
  exact h

end ZInQ.Contrib.OneProof.MsHeegnerStages
