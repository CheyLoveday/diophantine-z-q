import ZInQKernel.Contrib.OneProof.MsThetaCM.RowCore

/-!
# Hecke packets whose generic chart is the actual Hecke correspondence

Manuscript, Proposition F.2 (proof, p. 112): "The good Hecke correspondences also extend. Writing
`π` as the Abel–Jacobi map based at infinity followed by the elliptic quotient gives, for
`p ∤ N ℓ₀`, `∑_{z' a p-neighbor of z} π_{ℓ₀}(z') = a_p(E) π_{ℓ₀}(z)`. Indeed the quotient
intertwines `T_p` with `[a_p(E)]` and `T_p(∞) = (p+1)∞`."

A `GoodRow.HeckePacket` is pinned only on the special fibre: its source, targets and lift are
compared with the coarse points, and nothing ties its generic chart to the Hecke correspondence.
This file adds that tie.

* `heckeTau q τ j`: the `q + 1` Hecke translates of `τ ∈ ℍ`, namely `(τ + j)/q` for `j < q` and
  `q τ` for `j = q` (definition).
* `GenericChartIsHecke`: at every complex point of the generic chart, the source is the point of
  `X₀(N)` at some `τ` and the targets are, up to a permutation of the index, the points at the
  Hecke translates of that `τ` (definition).
* `ActualHeckePacket`: a `HeckePacket` whose generic chart is the Hecke correspondence in this
  sense (definition); it forgets to a `HeckePacket`.
* `heckeIdentity_of_chart` (PROVED): the Hecke identity of an actual packet at an eigenvalue `a`
  follows from the analytic Hecke relation of the complex chart of `π` at `a`, from detection of
  morphisms out of the generic chart by complex points, and from a rational origin of the target. These two inputs are stated as Lean
  propositions (`AnalyticHecke`, `ComplexPointsDetect`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve CartesianMonoidalCategory
open scoped MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj WeierstrassCurve
open FreeAbelianGroup (of)

namespace ZInQ.Manuscript.RC.Ms2ThetaRows

open ZInQ.Manuscript.RC.GoodReduction (generic)
open ZInQ.Manuscript.RC.PMWire
open ZInQ.Manuscript.RC.PreparedParam (projectiveValue)
open ZInQ.Manuscript.RC.PMQuotient (residueSource)

/-! ## The Hecke translates -/

/-- **The `q + 1` Hecke translates of `τ`** (definition): for `q > 0`, `(τ + j)/q` for `j < q`, and
`q τ` for `j = q`. These are the points `T_q τ` of the upper half-plane. (For `q = 0`, which never
occurs below, the value is `τ`.) -/
def heckeTau (q : ℕ) (τ : UpperHalfPlane) (j : Fin (q + 1)) : UpperHalfPlane :=
  if hq : q = 0 then τ else
  if (j : ℕ) < q then
    ⟨((τ : ℂ) + (j : ℕ)) / (q : ℂ), by
      have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
      rw [Complex.div_natCast_im]
      simpa using div_pos τ.im_pos hq'⟩
  else
    ⟨(q : ℂ) * τ, by
      have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
      simpa using mul_pos hq' τ.im_pos⟩

theorem heckeTau_lt {q : ℕ} (hq : q ≠ 0) (τ : UpperHalfPlane) (j : Fin (q + 1)) (hj : (j : ℕ) < q) :
    (heckeTau q τ j : ℂ) = ((τ : ℂ) + (j : ℕ)) / (q : ℂ) := by
  simp [heckeTau, hq, hj]

theorem heckeTau_last {q : ℕ} (hq : q ≠ 0) (τ : UpperHalfPlane) :
    (heckeTau q τ (Fin.last q) : ℂ) = (q : ℂ) * τ := by
  simp [heckeTau, hq]

/-! ## The generic chart of a packet -/

variable {R : Type} [CommRing R] [Algebra R ℚ] {N : ℕ} [NeZero N]

/-- **The generic chart is the Hecke correspondence** (definition): for a chart `B` over the base
with a source map and `q + 1` target maps into a model `M` whose generic fibre is identified with an
open of `X₀(N)_ℚ` by `jX`, at every complex point `b` of the generic chart there are `τ ∈ ℍ` and a
permutation `σ` of the index such that the source of `b` is the point of `X₀(N)` at `τ` and the
`σ j`-th target of `b` is the point at the `j`-th Hecke translate of `τ`. -/
def GenericChartIsHecke {M B : Over (Spec (.of R))} (jX : (generic R ℚ).obj M ⟶ rationalSource N)
    (q : ℕ) (source : B ⟶ M) (target : Fin (q + 1) → (B ⟶ M)) : Prop :=
  ∀ b : complexBase ⟶ (generic R ℚ).obj B, ∃ (τ : UpperHalfPlane) (σ : Equiv.Perm (Fin (q + 1))),
    (b ≫ (generic R ℚ).map source ≫ jX).left = ((X0Branch.model N).complexPoint τ).val ∧
    ∀ j, (b ≫ (generic R ℚ).map (target (σ j)) ≫ jX).left =
      ((X0Branch.model N).complexPoint (heckeTau q τ j)).val

variable {ell : ℕ} [Fact ell.Prime] {K : Type} [Field K] [Algebra (ZMod ell) K] [DecidableEq K]
  {Ebar : WeierstrassCurve (ZMod ell)} {X : PMAdelic.CoarseFibre}
  {E₀ : WeierstrassCurve ℚ} [E₀.IsElliptic] {π : rationalSource N ⟶ ellipticTarget E₀}

/-- **A Hecke packet whose generic chart is the actual Hecke correspondence** (definition): a
`GoodRow.HeckePacket` at `q` and `x`, together with `GenericChartIsHecke` for its source and
targets through the generic identification `G.jX` of the row. -/
structure ActualHeckePacket (G : GoodRow R ell N K Ebar X π) (q : ℕ) (x : X.Point)
    extends G.HeckePacket q x where
  chart : GenericChartIsHecke G.jX q source target

/-! ## The two inputs of the Hecke identity -/

/-- **The analytic Hecke relation at `a`** (statement): the complex chart `Φ` of the parametrization
satisfies `∑_j Φ(T_q^{(j)} τ) = a • Φ(τ)` for every `τ ∈ ℍ`. With `Φ = φ_an` (the analytic
parametrization of the newform) and `a = a_q(E)` this is the manuscript's "the quotient intertwines
`T_p` with `[a_p(E)]` and `T_p(∞) = (p+1)∞`", in the analytic chart. -/
def AnalyticHecke (q : ℕ) (Φ : UpperHalfPlane → (E₀.baseChange ℂ).toAffine.Point)
    (a : ℤ) : Prop :=
  ∀ τ, ∑ j : Fin (q + 1), Φ (heckeTau q τ j) = a • Φ τ

/-- **Detection by complex points** (statement): two morphisms `A ⟶ Y` over `ℚ` that agree at
every complex point of `A` are equal. For `A` smooth over `ℚ` and `Y` separated this is the
standard consequence of the Nullstellensatz (closed points have number-field residue fields, which
embed in `ℂ`) and of reducedness. -/
def ComplexPointsDetect (A Y : Over (Spec (.of ℚ))) : Prop :=
  ∀ f g : A ⟶ Y, (∀ b : complexBase ⟶ A, b ≫ f = b ≫ g) → f = g

/-- **Detection from one dominant complex point** (PROVED): if the source is reduced, the target
is separated, and some complex point of the source is dominant (for instance at the generic point
of an integral source, whose function field is finitely generated over `ℚ` and so embeds in `ℂ`),
then complex points detect morphisms. -/
theorem complexPointsDetect_of_dominantPoint {A Y : Over (Spec (.of ℚ))} [IsReduced A.left]
    [IsSeparated Y.hom] (b₀ : complexBase ⟶ A) [IsDominant b₀.left] : ComplexPointsDetect A Y := by
  intro f g h
  apply Over.OverMorphism.ext
  refine ext_of_isDominant_of_isSeparated Y.hom ?_ b₀.left ?_
  · rw [Over.w f, Over.w g]
  · have := congrArg CommaMorphism.left (h b₀)
    simpa using this

/-! ## The Hecke identity from the chart -/

private theorem toAdd_ofFn_prod {A : Type} [AddCommGroup A] {n : ℕ} (f : Fin n → Multiplicative A) :
    (List.ofFn f).prod.toAdd = ∑ i, (f i).toAdd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    change (f 0).toAdd + (List.ofFn fun j => f j.succ).prod.toAdd = _
    rw [ih]

section Identity

variable (G : GoodRow R ell N K Ebar X π)

/-- Precomposition with a complex point, as a monoid homomorphism (definition). -/
def atPoint {A : Over (Spec (.of ℚ))} (b : complexBase ⟶ A) :
    (A ⟶ G.genericE) →* (complexBase ⟶ G.genericE) where
  toFun f := b ≫ f
  map_one' := MonObj.comp_one b
  map_mul' f g := MonObj.comp_mul b f g

/-- The complex reading of the generic composite through a map into the model, at a complex point:
it is the value of `π` at the image point (PROVED). -/
theorem readComplex_comp {B : Over (Spec (.of R))} (b : complexBase ⟶ (generic R ℚ).obj B)
    (t : B ⟶ G.M) :
    (G.readComplex (b ≫ (generic R ℚ).map (t ≫ G.πInt))).toAdd =
      projectiveValue ((b ≫ (generic R ℚ).map t ≫ G.jX).left ≫ π.left) := by
  rw [G.readComplex_eq]
  congr 1
  have h := G.hInt_target
  have : b ≫ (generic R ℚ).map (t ≫ G.πInt) ≫ G.jE.hom = b ≫ (generic R ℚ).map t ≫ G.jX ≫ π := by
    rw [Functor.map_comp, Category.assoc, h]
  have h2 := congrArg CommaMorphism.left this
  simpa [Over.comp_left, Category.assoc] using h2

/-- **The complex reading of the generic elliptic model is injective** (PROVED) as soon as the
target has a rational point of value zero (the origin; for the fixed parametrization it is the
image of the cusp at infinity). -/
theorem readComplex_injective
    (ho : ∃ o : Spec (.of ℚ) ⟶ Proj E₀.toProjective.grading, projectiveValue o = 0) :
    Function.Injective G.readComplex := by
  obtain ⟨o, ho⟩ := ho
  intro c d hcd
  have h1 := congrArg Multiplicative.toAdd hcd
  rw [G.readComplex_eq, G.readComplex_eq] at h1
  have h2 := AtkinRational.projectiveValue_injective_of_origin E₀ o ho h1
  have h3 : c.left = d.left := by
    rw [← cancel_mono G.jE.hom.left]
    exact h2
  exact Over.OverMorphism.ext h3

/-- **The Hecke identity of an actual packet** (PROVED): if the complex chart `Φ` of `π` satisfies
the analytic Hecke relation at `a`, and complex points detect morphisms out of the generic chart,
then the packet satisfies the Hecke identity at `a`. -/
theorem heckeIdentity_of_chart {q : ℕ} {x : X.Point} (T : ActualHeckePacket G q x)
    {Φ : UpperHalfPlane → (E₀.baseChange ℂ).toAffine.Point}
    (hΦ : ∀ τ, projectiveValue (((X0Branch.model N).complexPoint τ).val ≫ π.left) = Φ τ)
    {a : ℤ} (hH : AnalyticHecke q Φ a)
    (hdet : ComplexPointsDetect ((generic R ℚ).obj T.B) G.genericE)
    (ho : ∃ o : Spec (.of ℚ) ⟶ Proj E₀.toProjective.grading, projectiveValue o = 0) :
    G.HeckeIdentity T.toHeckePacket a := by
  apply hdet
  intro b
  obtain ⟨τ, σ, hs, ht⟩ := T.chart b
  apply_fun (fun c => (G.readComplex c).toAdd)
  · change (G.readComplex (atPoint G b _)).toAdd = (G.readComplex (atPoint G b _)).toAdd
    rw [map_list_prod, map_zpow, List.map_ofFn, map_list_prod, List.map_ofFn, map_zpow,
      toAdd_zpow, toAdd_ofFn_prod]
    change ∑ j, (G.readComplex (b ≫ (generic R ℚ).map (T.target j ≫ G.πInt))).toAdd =
      a • (G.readComplex (b ≫ (generic R ℚ).map (T.source ≫ G.πInt))).toAdd
    simp only [readComplex_comp]
    rw [hs, hΦ, ← hH τ, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ht j, hΦ]
  · intro c d hcd
    exact readComplex_injective G ho hcd

end Identity

end ZInQ.Manuscript.RC.Ms2ThetaRows
