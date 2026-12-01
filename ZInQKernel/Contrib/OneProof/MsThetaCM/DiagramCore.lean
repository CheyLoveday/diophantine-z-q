import ZInQKernel.Contrib.OneProof.MsThetaCM.ApMod

/-!
# The integral CM diagram from its core comparisons

`PMWire.CMDiagram` (the `diagram` field of `RowReference`) has twelve fields. Two of them are
consequences of the others:

* `base` (the integral source lift and the elliptic lift lie over the same point of the local base)
  follows from `source`, `source_lift` and `target`: the two composites to `Spec R` agree after the
  dominant generic point of the CM valuation ring, and `Spec R` is separated over `Spec ℤ`
  (`base_of_core`, PROVED);
* `targetOver` (the elliptic lift specializes over the detector's residue point) follows from
  `base` and `sourceResidue` (`targetOver_of_core`, PROVED).

`CMDiagramCore` is the diagram without these two fields; `CMDiagramCore.toCMDiagram` builds the
diagram (definition). What remains in the core is the manuscript's CM reduction data
(Proposition F.3, p. 122: "Sections 4.9–4.10 of [Cornut–Jetchev] identify the projection of this
adelic map with geometric reduction of the corresponding enhanced elliptic curve on `X₀(N)`"):
the CM point over its field with its analytic chart (`x`, `analytic`), its lifts to the generic
open of the model and to the integral model over the CM valuation ring (`xGeneric`, `xInt`,
`source`, `source_lift`), the elliptic lift (`yInt`, `target`), the reduction of the integral lift
at the coarse CM reduction `r c` (`sourceResidue`), and the coordinate comparison on the good
Weierstrass model (`targetResidue`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Contrib.ChebFD.C10 (GQ)
open scoped MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj WeierstrassCurve Classical

namespace ZInQ.Manuscript.RC.MsThetaCM

open ZInQ.Manuscript.RC.GoodReduction (generic)
open PMWire PreparedParam PMGeometry WitnessSpec Stages
open PMQuotient (residueSource genericInclusion cmRing cmGeneric cmResidue cmGeneric_dominant)

section Core

variable {C : WeierstrassCurve ℤ} [(C⁄ℚ).IsElliptic]
    [NeZero (newformLevel (C⁄ℚ))]
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (C⁄ℚ)) :
      Subgroup (GL (Fin 2) ℝ)) 2} {Lat : PeriodPair} {κ : ℂ} {D d₁ : ℤ}
    (dat : HeegnerDatum (C⁄ℚ) f Lat κ (D * d₁) 1 d₁)
    {g : GQ} {p : ℕ} [Fact p.Prime] (v : FrobeniusPlace g p)
    (w : DatumPlace dat v) (hg : ¬ (p : ℤ) ∣ C.Δ)
    (π : (X0Model3.model (newformLevel (C⁄ℚ))).X ⟶ Proj (C⁄ℚ).toProjective.grading)
    (hQ : π ≫ projectiveOverQ (C⁄ℚ) = (X0Model3.model (newformLevel (C⁄ℚ))).overQ)
    {R : Type} [CommRing R] [Algebra R ℚ] {X : PMAdelic.CoarseFibre}
    (G : GoodRow R p (newformLevel (C⁄ℚ)) (ResidueAt v) (ReducedEquation C p) X (fixedMap π hQ))
    {Cl : Type} (r : Cl → X.Point) (artin : Cl → DatumGalois dat)

/-- **`base` from the generic comparisons** (PROVED): if the generic lift maps to the conjugated
CM point (`source`), agrees with the integral lift at the generic point (`source_lift`), and the
elliptic lift is the image of the conjugated CM point at the generic point (`target`), then the
integral lift followed by the Néron extension and the elliptic lift lie over the same point of the
local base. -/
theorem base_of_core
    (x : letI := dat.field; letI := dat.nf; letI := dat.nz
      FieldPoint (X0Model3.model (newformLevel (C⁄ℚ))).overQ (DatumField dat))
    (xGeneric : letI := dat.field; letI := dat.nf
      Cl → (Spec (.of (DatumField dat)) ⟶ ((generic R ℚ).obj G.M).left))
    (xInt : Cl → (Spec (.of (cmRing dat v w)) ⟶ G.M.left))
    (yInt : Cl → (Spec (.of (cmRing dat v w)) ⟶ G.E.left))
    (source : letI := dat.field; letI := dat.nf; letI := dat.nz
      ∀ c, xGeneric c ≫ G.jX.left = (x.map ((artin c).toAlgHom.restrictScalars ℚ)).val)
    (source_lift : letI := dat.field; letI := dat.nf
      ∀ c, cmGeneric dat v w ≫ xInt c = xGeneric c ≫ genericProjection G.M)
    (target : letI := dat.field; letI := dat.nf; letI := dat.nz
      ∀ c, cmGeneric dat v w ≫ yInt c =
        ((x.map ((artin c).toAlgHom.restrictScalars ℚ)).comp π hQ).val ≫ genericInclusion G.jE)
    (c : Cl) : (xInt c ≫ G.πInt.left) ≫ G.E.hom = yInt c ≫ G.E.hom := by
  let := dat.field
  let := dat.nf
  let := dat.nz
  let := cmGeneric_dominant dat v w
  have hgen : cmGeneric dat v w ≫ (xInt c ≫ G.πInt.left) = cmGeneric dat v w ≫ yInt c := by
    rw [← Category.assoc, source_lift, Category.assoc, genericProjection_comp,
      ← Category.assoc (xGeneric c), source, target]
    rfl
  refine ext_of_isDominant_of_isSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℤ R)))
    ?_ (cmGeneric dat v w) ?_
  · exact (specZIsTerminal.hom_ext _ _)
  · rw [← Category.assoc, hgen, Category.assoc]

/-- **`targetOver` from `base` and `sourceResidue`** (PROVED). -/
theorem targetOver_of_core
    (xInt : Cl → (Spec (.of (cmRing dat v w)) ⟶ G.M.left))
    (yInt : Cl → (Spec (.of (cmRing dat v w)) ⟶ G.E.left))
    (base : ∀ c, (xInt c ≫ G.πInt.left) ≫ G.E.hom = yInt c ≫ G.E.hom)
    (sourceResidue : ∀ c, G.rawSection (G.point (r c)) = cmResidue dat v w ≫ xInt c)
    (c : Cl) : (cmResidue dat v w ≫ yInt c) ≫ G.E.hom = G.geometricResidue := by
  rw [Category.assoc, ← base c, Category.assoc, Over.w G.πInt, ← Category.assoc,
    ← sourceResidue c]
  exact G.rawSection_over _

/-- **The core of the integral CM diagram**: `CMDiagram` without `base` and `targetOver`, which
are proved from the other fields. -/
structure CMDiagramCore where
  /-- Field of definition of the selected conductor-one CM point. -/
  x : letI := dat.field; letI := dat.nf; letI := dat.nz
    FieldPoint (X0Model3.model (newformLevel (C⁄ℚ))).overQ (DatumField dat)
  /-- The chosen CM embedding and the analytic level chart. -/
  analytic : letI := dat.field; letI := dat.nf; letI := dat.nz
    x.map dat.ι = (X0Model3.model (newformLevel (C⁄ℚ))).complexPoint
      (cmPoint dat.A dat.B ((D * d₁) * (1 : ℤ) ^ 2))
  /-- The lift of the generic CM point to the generic open of the model. -/
  xGeneric : letI := dat.field; letI := dat.nf
    Cl → (Spec (.of (DatumField dat)) ⟶ ((generic R ℚ).obj G.M).left)
  /-- Integral source lifts. -/
  xInt : Cl → (Spec (.of (cmRing dat v w)) ⟶ G.M.left)
  /-- Good elliptic lifts. -/
  yInt : Cl → (Spec (.of (cmRing dat v w)) ⟶ G.E.left)
  /-- The generic lift maps to the actual rational-model point. -/
  source : letI := dat.field; letI := dat.nf; letI := dat.nz
    ∀ c, xGeneric c ≫ G.jX.left = (x.map ((artin c).toAlgHom.restrictScalars ℚ)).val
  /-- The lift agrees with the integral source at the contracted place. -/
  source_lift : letI := dat.field; letI := dat.nf
    ∀ c, cmGeneric dat v w ≫ xInt c = xGeneric c ≫ genericProjection G.M
  /-- The fixed generic target, in the chosen Weierstrass equation. -/
  target : letI := dat.field; letI := dat.nf; letI := dat.nz
    ∀ c, cmGeneric dat v w ≫ yInt c =
      ((x.map ((artin c).toAlgHom.restrictScalars ℚ)).comp π hQ).val ≫ genericInclusion G.jE
  /-- The source reading of the actual reduced CM lift, before applying `π`. -/
  sourceResidue : ∀ c, G.rawSection (G.point (r c)) = cmResidue dat v w ≫ xInt c
  /-- The coordinate comparison for the good Weierstrass model, with the exact reduction used by
  the detector. -/
  targetResidue : letI := dat.field; letI := dat.nf; letI := dat.nz
    letI := Classical.decEq (DatumField dat)
    ∀ c, (G.read (G.sectionOf (cmResidue dat v w ≫ yInt c)
      (targetOver_of_core dat v w π hQ G r xInt yInt
        (base_of_core dat v w π hQ G artin x xGeneric xInt yInt source source_lift target)
        sourceResidue c))).toAdd =
      (datumReduction dat v w hg
        (projectiveValue (((x.map ((artin c).toAlgHom.restrictScalars ℚ)).comp π hQ).val))).val

/-- **The integral CM diagram from its core** (definition): `base` and `targetOver` are the
proved consequences. -/
def CMDiagramCore.toCMDiagram (B : CMDiagramCore dat v w hg π hQ G r artin) :
    CMDiagram dat v w hg π hQ G r artin where
  x := B.x
  analytic := B.analytic
  xGeneric := B.xGeneric
  xInt := B.xInt
  yInt := B.yInt
  base := base_of_core dat v w π hQ G artin B.x B.xGeneric B.xInt B.yInt B.source B.source_lift
    B.target
  source := B.source
  source_lift := B.source_lift
  target := B.target
  sourceResidue := B.sourceResidue
  targetOver := targetOver_of_core dat v w π hQ G r B.xInt B.yInt
    (base_of_core dat v w π hQ G artin B.x B.xGeneric B.xInt B.yInt B.source B.source_lift
      B.target) B.sourceResidue
  targetResidue := B.targetResidue

/-- Every diagram has its core (definition); `toCMDiagram` is a left inverse (PROVED). -/
def CMDiagram.toCore (B : CMDiagram dat v w hg π hQ G r artin) :
    CMDiagramCore dat v w hg π hQ G r artin where
  x := B.x
  analytic := B.analytic
  xGeneric := B.xGeneric
  xInt := B.xInt
  yInt := B.yInt
  source := B.source
  source_lift := B.source_lift
  target := B.target
  sourceResidue := B.sourceResidue
  targetResidue := B.targetResidue

theorem CMDiagram.toCore_toCMDiagram (B : CMDiagram dat v w hg π hQ G r artin) :
    (CMDiagram.toCore dat v w hg π hQ G r artin B).toCMDiagram = B := rfl

/-- **The specialization identity from the core** (PROVED, through `hpi_of_cmDiagram`). -/
theorem hpi_of_cmDiagramCore (B : CMDiagramCore dat v w hg π hQ G r artin)
    (han : ∀ τ : UpperHalfPlane, projectiveValue
      (((X0Model3.model (newformLevel (C⁄ℚ))).complexPoint τ).comp π hQ).val =
        phiAn (C⁄ℚ) f Lat κ τ) :
    ∀ c, G.value (r c) = datumReduction dat v w hg (conjugate dat (artin c)) :=
  hpi_of_cmDiagram dat v w hg π hQ G r artin B.toCMDiagram han

end Core

end ZInQ.Manuscript.RC.MsThetaCM
