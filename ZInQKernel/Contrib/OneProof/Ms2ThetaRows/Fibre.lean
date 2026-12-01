import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Packet
import ZInQKernel.Contrib.OneProof.RC.GoodRowWire.Row

/-!
# The coarse special fibre of the pinned model and its Hecke packets

At a detector `ℓ ≥ 5` with `ℓ ∤ N φ(N)`, the repository's integral model of `Y₀(N)` over `ℤ_(ℓ)` is
`Pinned.Y0Level` (smooth over `ℤ_(ℓ)`, with generic source `ModelNeron.source`). This file builds
the coarse special fibre on its points, so that the same-place data of the row are the identity:

* `SpecialPoint`, `QuadPoint`: the `K`-points of the special fibre of the pinned model, and those
  fixed by the square of the arithmetic Frobenius (defined over `𝔽_{ℓ²}`) (definitions);
* `modelW q`, `modelFrob`: the integral Atkin–Lehner operator `ModelGeneric5.Wint` and the
  arithmetic Frobenius acting on quadratic points (definitions);
* `ModelPacket q x`: a Hecke packet on the pinned model at `x`, whose generic chart is the Hecke
  correspondence (`GenericChartIsHecke`) (definition);
* `modelFibre ss P`: the coarse fibre with points `QuadPoint`, supersingular set `ss`, Hecke
  divisor the neighbours of the packets `P`, Atkin–Lehner `modelW` and Frobenius `modelFrob`
  (definition);
* `modelSamePlace`: the same-place data of `GoodRowWire` on this fibre; `point` is the inclusion,
  `point_W` and `point_frob` hold by definition and `frobenius_sq` by quadraticity (PROVED).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open FreeAbelianGroup (of)
open scoped Classical

namespace ZInQ.Manuscript.RC.Ms2ThetaRows

open ZInQ.Manuscript.RC.GoodReduction (generic)
open ZInQ.Manuscript.RC.PMWire
open ZInQ.Manuscript.RC.PMQuotient (residueSource residueFrob)

variable {ell N : ℕ} [Fact ell.Prime] [NeZero N]
  (h₅ : 5 ≤ ell) (htame : ¬ ell ∣ N * N.totient) (h₂ : 2 ≤ N)
  (K : Type) [Field K] [Algebra (ZMod ell) K]

/-- The special fibre functor at the detector (definition). -/
abbrev specialAt (ell : ℕ) [Fact ell.Prime] :=
  Over.pullback (Spec.map (CommRingCat.ofHom (ModelNeron.closed ell)))

/-- **The `K`-points of the special fibre of the pinned model** (definition). -/
abbrev SpecialPoint : Type :=
  residueSource ell K ⟶ (specialAt ell).obj (Pinned.Y0Level h₅ htame h₂)

/-- A special point is **quadratic** if it is fixed by the square of the arithmetic Frobenius,
i.e. it is defined over `𝔽_{ℓ²}` (definition). -/
def IsQuadratic (x : SpecialPoint h₅ htame h₂ K) : Prop :=
  residueFrob ell K ≫ residueFrob ell K ≫ x = x

/-- **The quadratic special points** (definition): the points of the special fibre defined over
`𝔽_{ℓ²}`. The manuscript (p. 112, and p. 122: "the supersingular pairs and their parametrization
values are defined over `𝔽_{ℓ₀²}`") uses only these. -/
abbrev QuadPoint : Type := {x : SpecialPoint h₅ htame h₂ K // IsQuadratic h₅ htame h₂ K x}

/-- The integral Atkin–Lehner operator at `q ^ v_q(N)` on quadratic special points
(definition). -/
def modelW (q : ℕ) (x : QuadPoint h₅ htame h₂ K) : QuadPoint h₅ htame h₂ K :=
  ⟨x.1 ≫ (specialAt ell).map
    (ModelGeneric5.Wint h₅ htame h₂ (TauCeti.Nat.isExactDivisor_primePow (N := N) (p := q))), by
    change residueFrob ell K ≫ residueFrob ell K ≫ x.1 ≫ _ = _
    rw [← Category.assoc, ← Category.assoc, Category.assoc (residueFrob ell K), x.2]⟩

/-- The arithmetic Frobenius on quadratic special points (definition). -/
def modelFrob (x : QuadPoint h₅ htame h₂ K) : QuadPoint h₅ htame h₂ K :=
  ⟨residueFrob ell K ≫ x.1, by
    change residueFrob ell K ≫ residueFrob ell K ≫ residueFrob ell K ≫ x.1 = _
    rw [x.2]⟩

/-- The Frobenius is an involution on quadratic special points (PROVED). -/
theorem modelFrob_involutive : Function.Involutive (modelFrob h₅ htame h₂ K) := fun x =>
  Subtype.ext x.2

/-- **A Hecke packet on the pinned model at a quadratic special point `x`** (definition): a smooth
chart `B` over `ℤ_(ℓ)` with a source and `q + 1` target maps to the model, a `K`-point of its special
fibre over `x`, the `q + 1` neighbours of `x` (the targets at that point, all quadratic), and the
generic chart of `(source, targets)` is the Hecke correspondence through the generic source of the
model. -/
structure ModelPacket (q : ℕ) (x : QuadPoint h₅ htame h₂ K) where
  B : Over (Spec (.of (LocalIntegers ell)))
  [smoothB : Smooth B.hom]
  source : B ⟶ Pinned.Y0Level h₅ htame h₂
  target : Fin (q + 1) → (B ⟶ Pinned.Y0Level h₅ htame h₂)
  lift : residueSource ell K ⟶ (specialAt ell).obj B
  source_eq : lift ≫ (specialAt ell).map source = x.1
  neighbour : Fin (q + 1) → QuadPoint h₅ htame h₂ K
  target_eq : ∀ j, lift ≫ (specialAt ell).map (target j) = (neighbour j).1
  chart : GenericChartIsHecke (ModelNeron.source h₅ htame h₂).jX q source target

attribute [instance] ModelPacket.smoothB

/-- **Hecke packets at the good primes and the supersingular points** (definition). -/
structure HeckeExtension (ss : Set (QuadPoint h₅ htame h₂ K)) where
  packet : ∀ q, q.Prime → ¬ q ∣ N * ell → ∀ x ∈ ss, ModelPacket h₅ htame h₂ K q x

variable {h₅ htame h₂ K}

/-- **The coarse special fibre of the pinned model** (definition): its points are the quadratic
special points. -/
def modelFibre {ss : Set (QuadPoint h₅ htame h₂ K)} (P : HeckeExtension h₅ htame h₂ K ss) :
    PMAdelic.CoarseFibre where
  Point := QuadPoint h₅ htame h₂ K
  ss := ss
  T q x := if h : q.Prime ∧ ¬ q ∣ N * ell ∧ x ∈ ss then
      ∑ j, of ((P.packet q h.1 h.2.1 x h.2.2).neighbour j) else 0
  W := modelW h₅ htame h₂ K
  frobenius := modelFrob h₅ htame h₂ K

theorem modelFibre_T {ss : Set (QuadPoint h₅ htame h₂ K)} (P : HeckeExtension h₅ htame h₂ K ss)
    (q : ℕ) (hq : q.Prime) (hg : ¬ q ∣ N * ell) (x : QuadPoint h₅ htame h₂ K) (hx : x ∈ ss) :
    (modelFibre P).T q x = ∑ j, of ((P.packet q hq hg x hx).neighbour j) := by
  exact dite_eq_left_of_eq_true (eq_true ⟨hq, hg, hx⟩)

/-- **The same-place data on the coarse special fibre of the pinned model** (definition): the
special-fibre point of a coarse point is the point itself; `point_W` and `point_frob` hold by
definition, `frobenius_sq` by quadraticity. -/
def modelSamePlace {ss : Set (QuadPoint h₅ htame h₂ K)} (P : HeckeExtension h₅ htame h₂ K ss) :
    GoodRowWire.SamePlaceData h₅ htame h₂ K (modelFibre P) where
  point x := x.1
  point_W _ _ _ _ := rfl
  point_frob _ := rfl
  frobenius_sq := modelFrob_involutive h₅ htame h₂ K

end ZInQ.Manuscript.RC.Ms2ThetaRows
