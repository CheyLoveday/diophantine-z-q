import ZInQKernel.Contrib.OneProof.MsHeegnerStages.ConductorOne

/-!
# The conductor-one point and the anchored orbit: the printed orientation statement

Manuscript `diophantine_zq.tex`, tex 2914–2917 ("Choose the CM points `x_d ∈ X₀(N)(H_d)` by
compatible proper ideal lattices and the fixed orientations at `N`") and tex 4345 (the specified
point is the unaveraged ring-class point). The base-zero leaf compares the conductor-one point of
`HeegnerDataSqrt` with the anchored trace `anchorBasePoint`; the comparison needs that two Heegner
points of discriminant `D_K` with the same orientation at `N` are `Gal(H_1/K)`-conjugate.

Without the orientation condition this is false in general: when `N` has `ω(N) = s` prime factors
there are `2^s` orientations `𝔫` (the ideals `(N, (β + √D)/2)` with `β² ≡ D mod 4N`, `β` taken
mod `2N`), and the Heegner points of discriminant `D_K` fall into `2^s` orbits of `Gal(H_1/K)`,
one for each `𝔫`.

## The printed leaf

`GrossHeegnerOrbitOrientation E p ι κ` (definition of a printed statement; UNREAD, printed form
paraphrased): B. H. Gross, *Heegner points on X₀(N)*, in: R. A. Rankin (ed.), *Modular Forms*
(Durham, 1983), Ellis Horwood, Chichester, 1984, pp. 87–105, §1–§3 (Heegner points as triples
`(𝒪, 𝔫, [𝔞])`; `Gal(H/K) ≅ Pic(𝒪)` acts by `σ_𝔟 (𝒪, 𝔫, [𝔞]) = (𝒪, 𝔫, [𝔞 𝔟⁻¹])`, so that for
fixed `𝒪` and `𝔫` the Heegner points form one principal homogeneous space); the same description
is recalled in B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*,
Invent. Math. 84 (1986), 225–320, Chapter II, §1. Section and page locators are as recalled and
are UNVERIFIED (neither text was read here).

In the form used here (the modular parametrization `φ` is defined over `ℚ`, so it commutes with
`G_ℚ`, and a Heegner form `[A, B, C]` with `N ∣ A` has orientation `𝔫 = (N, (B + √D)/2)`, which
depends only on `B mod 2N`): for `D = D_K` prime to `N`, if `y₀ ∈ E(ℚ̄)` maps under `ι` to
`φ(τ_{A₀,B₀})`, then for every Heegner form `[A, B, C]` of discriminant `D_K` with
`B ≡ B₀ (mod 2N)` there is `g ∈ G_ℚ` fixing `K` with `ι(g y₀) = φ(τ_{A,B})`.

## Results

* `GrossHeegnerOrbitOrientation` (definition of the printed leaf; NOT assumed anywhere);
* **`sqrtCMPointInAnchorOrbit_of_gross`** (PROVED): the printed leaf and `(N, D_K) = 1` give
  `SqrtCMPointInAnchorOrbit hA`;
* **`eq_anchorBasePoint_of_gross`** (PROVED): the data of `HeegnerDataSqrt` with the anchor's
  parametrization and embedding, at a form with the anchored orientation, give
  `P = anchorBasePoint hA`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Contrib.OneProof.MsHeegnerStages
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields NumberField
open WeierstrassCurve WeierstrassCurve.Affine

open Classical

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ} {p : CSTParam E}
  {ι : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

variable (E K) in
/-- **PRINT (UNREAD; printed form paraphrased): Heegner points of discriminant `D_K` with a fixed
orientation at `N` form one `Gal(H_1/K)`-orbit** (Gross, *Heegner points on X₀(N)*, 1984, §1–§3;
Gross–Zagier, Invent. Math. 84 (1986), Ch. II §1; locators UNVERIFIED). With the modular
parametrization `p` and the complex embedding `ι`, and `K` placed in `ℚ̄` by `κ`: for `D_K` prime
to `N`, if `y₀ ∈ E(ℚ̄)` has `ι(y₀) = φ(τ_{A₀,B₀})` for a Heegner form `[A₀, B₀, C₀]` of discriminant
`D_K`, then for every Heegner form `[A, B, C]` of discriminant `D_K` with `B ≡ B₀ mod 2N` some
`g ∈ G_ℚ` fixing `K` has `ι(g y₀) = φ(τ_{A,B})`. Kind: definition (NOT assumed). -/
def GrossHeegnerOrbitOrientation (p : CSTParam E) (ι : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) : Prop :=
  Nat.Coprime (newformLevel E) (discr K).natAbs →
  ∀ (A B C' A₀ B₀ C₀ : ℤ),
    IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A B C' →
    IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A₀ B₀ C₀ →
    B ≡ B₀ [ZMOD 2 * (newformLevel E : ℤ)] →
    ∀ y₀ : (E.baseChange Qbar).toAffine.Point,
      Point.map (W' := E.toAffine) ι y₀ =
        phiAn E p.f p.Lat p.κ (cmPoint A₀ B₀ (discr K * (1 : ℕ) ^ 2)) →
      ∃ g : GalQ, FixesK κ g ∧
        Point.map (W' := E.toAffine) ι (Point.map (W' := E.toAffine) (g : Qbar →ₐ[ℚ] Qbar) y₀) =
          phiAn E p.f p.Lat p.κ (cmPoint A B (discr K * (1 : ℕ) ^ 2))

/-- **The missing statement of the conductor-one comparison, from the printed leaf** (PROVED):
`GrossHeegnerOrbitOrientation` with `(N, D_K) = 1` gives `SqrtCMPointInAnchorOrbit hA`. The
conjugating `g ∈ G_ℚ` fixes `K`, so it induces `σ ∈ Gal(H_1/K)` (`liftQ`), and `σ y_1 = y` since
`ι` and `ℚ̄ ← H_1` are injective on points. -/
theorem sqrtCMPointInAnchorOrbit_of_gross (hA : FullAnchor E K p ι κ D)
    (hG : GrossHeegnerOrbitOrientation K E p ι κ)
    (hcop : Nat.Coprime (newformLevel E) (discr K).natAbs) :
    SqrtCMPointInAnchorOrbit hA := by
  intro y A B C' A₀ B₀ C₀ hH hH₀ h₀ hB hy
  obtain ⟨g, hgK, hg⟩ := hG hcop A B C' A₀ B₀ C₀ hH hH₀ hB (D.y 1) h₀
  have hy' : Point.map (W' := E.toAffine) ι
      (Point.map (W' := E.toAffine) (embQ κ (ringField K 1)) y) =
        phiAn E p.f p.Lat p.κ (cmPoint A B (discr K * (1 : ℕ) ^ 2)) := by
    rw [Point.map_map]
    exact hy
  have hQ : Point.map (W' := E.toAffine) (g : Qbar →ₐ[ℚ] Qbar) (D.y 1) =
      Point.map (W' := E.toAffine) (embQ κ (ringField K 1)) y :=
    Point.map_injective (W' := E.toAffine) ι (hg.trans hy'.symm)
  refine ⟨liftQ κ (ringField K 1) g hgK, ?_⟩
  apply Point.map_injective (W' := E.toAffine) (embQ κ (ringField K 1))
  have h1 := map_embQ_galAct κ E (ringField K 1) g (liftQ κ (ringField K 1) g hgK)
    (liftQ_spec κ (ringField K 1) g hgK) (anchorPt hA 1 (Nat.coprime_one_left _))
  rw [anchorPt_spec, hQ, galAct_apply] at h1
  exact h1.symm

/-- **The conductor-one point is the anchored point, from the printed leaf** (PROVED): the data of
`HeegnerDataSqrt` with the anchor's parametrization and embedding, at a form with the anchored
orientation, give `P = anchorBasePoint hA`. -/
theorem eq_anchorBasePoint_of_gross (hA : FullAnchor E K p ι κ D)
    (hG : GrossHeegnerOrbitOrientation K E p ι κ)
    (hcop : Nat.Coprime (newformLevel E) (discr K).natAbs)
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
  eq_anchorBasePoint_of_sqrtData hA (sqrtCMPointInAnchorOrbit_of_gross hA hG hcop) hH hH₀ h₀ hB
    hy hP

end ZInQ.Contrib.OneProof.Ms2Heegner
