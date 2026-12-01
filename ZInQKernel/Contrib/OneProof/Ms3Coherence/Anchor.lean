import ZInQKernel.Contrib.OneProof.Ms2Heegner.ConductorOneOrbit
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.StageOfAnchor

/-!
# The anchor pinned to the fixed orientation at `N`

Manuscript `diophantine_zq.tex`, tex 2914–2917 ("Choose the CM points `x_d ∈ X₀(N)(H_d)` by
compatible proper ideal lattices and the fixed orientations at `N`, and put `y_d = π(x_d)`"),
tex 2931–2946 (other CM conventions change the points by an Atkin–Lehner sign and a cuspidal
term) and tex 3912–3916 (the weighted point `W_{r_i} = Tr y_{r_i}` at the base).

The anchor of the tree, `FullAnchor` (through `GenuineHeegnerAnchor`), asks only that
`ι(y_d) = φ(τ_{A,B})` for SOME Heegner form `[A, B, C]` of level `N` and discriminant `D_K d²`. The
text fixes the orientation at `N`. A Heegner form `[A, B, C]` with `N ∣ A` has the orientation
`(N, (B + √D)/2)`, which depends only on `B mod 2N`. For the base point `P = Tr_{H_1/K} y_1` only
the orientation at conductor one enters (by the norm relations (4.1), `W_r = (a_r − 2) P`), so the
pin records the class `β mod 2N` of the middle coefficient at conductor one; the compatibility of
the lattices at the higher conductors is what the printed theorem of Cai–Chen–Liu uses to give the
norm relations (4.1), which the datum carries (`HeegnerPointData.NormRelations`).

* `OrientedAtOne p ι β D` (definition): `ι(y_1) = φ(τ_{A,B})` for a Heegner form of discriminant
  `D_K` with `B ≡ β (mod 2N)`;
* `OrientedAnchor p ι κ β D` (definition): `FullAnchor` together with `OrientedAtOne` — the anchor
  pinned to tex 2915–2917; **`OrientedAnchor.toFullAnchor`** (PROVED): the adapter to the anchor
  of the tree;
* `PinnedHeegnerAnchor E K` (data): the anchor with its Heegner datum as a field (parametrization,
  embedding, identification, orientation, datum, norm relations, pinned anchor, and the printed
  leaf of Cai–Chen–Liu over the tree's anchor predicate);
* **`exists_orientedAtOne`** (PROVED): every anchored datum is oriented at some `β`;
* **`anchorBasePoint_congr`** (PROVED): the base point depends only on the datum;
* **`anchorBasePoint_eq_of_oriented`** (PROVED from the printed orientation leaf
  `GrossHeegnerOrbitOrientation`): two anchored data with the same parametrization, embedding and
  orientation at conductor one have the same base point `P = Tr_{H_1/K} y_1`;
* **`admissible_of_anchor`**, **`split_of_anchor`** (PROVED);
* **`stageW_eq_of_oriented`** (PROVED): for two such data with the norm relations, the weighted
  points `W_r = Tr_{H_r/K} y_r` agree at every admissible split prime `r`.

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Coherence

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner (GrossHeegnerOrbitOrientation eq_anchorBasePoint_of_gross)
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields NumberField
open WeierstrassCurve WeierstrassCurve.Affine

open Classical

variable {E : WeierstrassCurve ℚ} {K : Type} [Field K] [NumberField K]

variable (K) in
/-- **The orientation at conductor one** (tex 2915–2917 at `d = 1`): `ι(y_1) = φ(τ_{A,B})` for a
Heegner form `[A, B, C]` of level `N` and discriminant `D_K` with `B ≡ β (mod 2N)`, i.e. with the
orientation `(N, (β + √D_K)/2)`. Kind: definition. -/
def OrientedAtOne (p : CSTParam E) (ι : Qbar →ₐ[ℚ] ℂ) (β : ℤ) (D : HeegnerPointData E) : Prop :=
  ∃ A B C' : ℤ, IsHeegnerForm (newformLevel E) (discr K * (1 : ℕ) ^ 2) A B C' ∧
    B ≡ β [ZMOD 2 * (newformLevel E : ℤ)] ∧
    Point.map (W' := E.toAffine) ι (D.y 1) =
      phiAn E p.f p.Lat p.κ (cmPoint A B (discr K * (1 : ℕ) ^ 2))

variable (E K) in
/-- **The anchor pinned to tex 2915–2917**: the anchor of the tree (`FullAnchor`: the CM points,
the ring class fields, the lifts and the Frobenius elements) with the fixed orientation `β mod 2N`
at conductor one. Kind: definition. -/
structure OrientedAnchor (p : CSTParam E) (ι : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) (β : ℤ) (D : HeegnerPointData E) : Prop where
  /-- the anchor of the tree -/
  full : FullAnchor E K p ι κ D
  /-- the fixed orientation at conductor one -/
  orient : OrientedAtOne K p ι β D

/-- **The pinned anchor gives the anchor of the tree** (PROVED). -/
theorem OrientedAnchor.toFullAnchor {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {β : ℤ} {D : HeegnerPointData E}
    (h : OrientedAnchor E K p ι κ β D) : FullAnchor E K p ι κ D :=
  h.full

variable (E K) in
/-- **The anchor with its Heegner datum as a field** (tex 2914–2936): the modular
parametrization, the complex embedding of `ℚ̄`, the identification `ℚ̄ ≃ K̄`, the orientation
`β mod 2N`, the datum of CM points `y_d` with the norm relations (4.1), the pinned anchor, and the
printed leaf of Cai–Chen–Liu, Theorem 2.15, over the tree's anchor predicate (needed by the
tree's stage inputs). Kind: definition (data). -/
structure PinnedHeegnerAnchor : Type 1 where
  /-- the modular parametrization data -/
  cp : CSTParam E
  /-- the complex embedding of `ℚ̄` -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the identification `ℚ̄ ≃ K̄` -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K
  /-- the orientation at `N` (the class of `B mod 2N`) -/
  β : ℤ
  /-- the datum of CM points -/
  H : HeegnerPointData E
  /-- the norm relations (4.1) of the datum -/
  hNR : H.NormRelations
  /-- the pinned anchor of the datum -/
  hA : OrientedAnchor E K cp emb κ β H
  /-- PRINT: Cai–Chen–Liu, Thm 2.15, through the parametrization with the tree's anchor -/
  print : CCLThm2_15AppliedWithUnits E K (FullAnchor E K cp emb κ)

/-- **Every anchored datum is oriented at some `β`** (PROVED: the anchor's Heegner form at
conductor one). -/
theorem exists_orientedAtOne {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E} (hA : FullAnchor E K p ι κ D) :
    ∃ β : ℤ, OrientedAtOne K p ι β D := by
  obtain ⟨hN, hD, h⟩ := hA.anchor
  obtain ⟨A, B, C', hF, hφ⟩ := (h 1 one_pos (Nat.coprime_one_left _)).2
  rw [hN, hD] at hF
  rw [hD] at hφ
  exact ⟨B, A, B, C', hF, Int.ModEq.refl _, hφ⟩

/-- **The base point depends only on the datum** (PROVED). -/
theorem anchorBasePoint_congr {p p' : CSTParam E} {ι ι' : Qbar →ₐ[ℚ] ℂ}
    {κ κ' : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E} (hp : p = p') (hι : ι = ι')
    (hκ : κ = κ') (hA : FullAnchor E K p ι κ D) (hA' : FullAnchor E K p' ι' κ' D) :
    anchorBasePoint hA = anchorBasePoint hA' := by
  subst hp hι hκ
  rfl

/-- **Two anchored data with the same orientation at conductor one have the same base point**
(tex 2915–2917, 4345; PROVED from the printed orientation leaf `GrossHeegnerOrbitOrientation`:
Gross, *Heegner points on X₀(N)*, 1984, §1–§3, printed form, UNREAD). Both conductor-one points are
`Gal(H_1/K)`-conjugate, so their traces `P = Tr_{H_1/K} y_1` agree. -/
theorem anchorBasePoint_eq_of_oriented {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D D' : HeegnerPointData E}
    (hG : GrossHeegnerOrbitOrientation K E p ι κ)
    (hcop : Nat.Coprime (newformLevel E) (discr K).natAbs) {β : ℤ}
    (hA : FullAnchor E K p ι κ D) (hA' : FullAnchor E K p ι κ D')
    (hO : OrientedAtOne K p ι β D) (hO' : OrientedAtOne K p ι β D') :
    anchorBasePoint hA' = anchorBasePoint hA := by
  obtain ⟨A₀, B₀, C₀, hH₀, hB₀, h₀⟩ := hO
  obtain ⟨A, B, C', hH, hB, hy⟩ := hO'
  refine eq_anchorBasePoint_of_gross hA hG hcop (y := anchorPt hA' 1 (Nat.coprime_one_left _))
    hH hH₀ h₀ (hB.trans hB₀.symm) ?_ (anchorBasePoint_spec hA')
  rw [← Point.map_map, anchorPt_spec]
  exact hy

/-- **Admissibility of `(1, r)` for an anchored datum** (PROVED from the anchor's `D.N = N`,
`D.DK = D_K`). -/
theorem admissible_of_anchor {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E} (hA : FullAnchor E K p ι κ D)
    {r : ℕ} (hr : r.Prime) (hr6 : ¬ r ∣ 6 * newformLevel E * (discr K).natAbs) :
    D.Admissible 1 r := by
  refine ⟨one_pos, Nat.coprime_one_left _, hr, ?_⟩
  rw [hA.anchor.1, hA.anchor.2.1, mul_one]
  exact hr6

/-- **A split prime of `K` splits for an anchored datum** (PROVED). -/
theorem split_of_anchor {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E} (hA : FullAnchor E K p ι κ D)
    {r : ℕ} (hspl : jacobiSym (discr K) r = 1) : jacobiSym D.DK r = 1 := by
  rw [hA.anchor.2.1]
  exact hspl

/-- **The weighted points of two data with the same orientation agree** (tex 3912–3916: `W_r =
(a_r − 2) P`; PROVED from `splitNormStageOfAnchor_weightedPoint` for each datum and
`anchorBasePoint_eq_of_oriented`). -/
theorem stageW_eq_of_oriented {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D D' : HeegnerPointData E}
    (hG : GrossHeegnerOrbitOrientation K E p ι κ)
    (hcop : Nat.Coprime (newformLevel E) (discr K).natAbs) {β : ℤ}
    (hN : D.NormRelations) (hN' : D'.NormRelations)
    (hA : FullAnchor E K p ι κ D) (hA' : FullAnchor E K p ι κ D')
    (hO : OrientedAtOne K p ι β D) (hO' : OrientedAtOne K p ι β D') {r : ℕ} [NeZero r]
    (hadm : D.Admissible 1 r) (hadm' : D'.Admissible 1 r) (hspl : jacobiSym (discr K) r = 1) :
    stageW hA hadm = stageW hA' hadm' := by
  rw [splitNormStageOfAnchor_weightedPoint hA r hadm hN (split_of_anchor hA hspl),
    splitNormStageOfAnchor_weightedPoint hA' r hadm' hN' (split_of_anchor hA' hspl),
    anchorBasePoint_eq_of_oriented hG hcop hA hA' hO hO']

/-- **The base point is determined by `y_1`** (PROVED: `anchorPt` is determined by its image
`D.y 1`, and `E(K) → E(H_1)` is injective). -/
theorem anchorBasePoint_eq_of_y1 {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D D' : HeegnerPointData E}
    (hA : FullAnchor E K p ι κ D) (hA' : FullAnchor E K p ι κ D') (hy : D.y 1 = D'.y 1) :
    anchorBasePoint hA = anchorBasePoint hA' := by
  have hpt : anchorPt hA 1 (Nat.coprime_one_left _) = anchorPt hA' 1 (Nat.coprime_one_left _) :=
    Point.map_injective (W' := E.toAffine) (embQ κ (ringField K 1))
      ((anchorPt_spec hA 1 _).trans (hy.trans (anchorPt_spec hA' 1 _).symm))
  apply Point.map_injective (W' := E.toAffine) (Algebra.ofId K (ringField K 1))
  change Point.baseChange K (ringField K 1) (anchorBasePoint hA) =
    Point.baseChange K (ringField K 1) (anchorBasePoint hA')
  rw [anchorBasePoint_spec, anchorBasePoint_spec, hpt]

/-- **Equal conductor-one points have the same orientation** (PROVED). -/
theorem orientedAtOne_of_y1_eq {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ} {β : ℤ}
    {D D' : HeegnerPointData E} (hy : D.y 1 = D'.y 1) (h : OrientedAtOne K p ι β D') :
    OrientedAtOne K p ι β D := by
  obtain ⟨A, B, C', hF, hB, hφ⟩ := h
  exact ⟨A, B, C', hF, hB, hy ▸ hφ⟩

end ZInQ.Contrib.OneProof.Ms3Coherence
