import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Stage
import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.Basic

/-!
# The start pin at the retained limit (variant (ii): limit objects tied to the stage objects)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` and its proof
(tex 3705–3714: the retained inner-limit diagrams, `z` transported by conjugation, lifted through
the orthogonal comparison at the generic point, paired by the retained duality; tex 3723–3724:
these concern the inner limit and its localizations; tex 3837–3870: `j : C_{U^⊥} → τ^*C_U` is an
integral homotopy equivalence over `S`, `z^⊥ = j^{-1}c(z)`, `λ_z = PD(−, j^{-1}c(z))` integral
and closed; tex 3925–3950: specialization through `Λ_(t)`).

The limit objects are fields, each tied by an explicit ultralimit equation to the genuine stage
objects (the retained models of the stage complexes, the comparison `jD`, the Weil cup-product
pairing `pairD` with its trace, and the stage classes); the class `z^⊥` and the functional `λ` are
then pinned over `S` by `j z^⊥ ≡ c(z)` and `λ = PD(−, z^⊥)`, with the text's defining property
that `j` is a homotopy equivalence over `S`.

* `StagePin N s` (data): at the stage `s`, Nekovář's isotropy homotopies `I` into `τ≥2` (fixing the Weil
  cup-product pair data `pairD N s I`) and the global trace `tr`, closed and inducing an
  isomorphism on `H³` (tex 3820–3831, 3980–3981; existence from the global trace print);
* `RModel m0 m1 m2 X` (data): a retained model of a stage complex (the block matrices with a
  strict retraction, as in `CMState`, without the start's class and functional);
* `liftS`, `liftMat` (definitions): a lift of the stage coefficients to `Λ`;
* `modelPair` (definition): the matrix of a pairing in the model coordinates;
* **`StartPinLim N U S O c`** (data): the start pin at the retained limit, with the manuscript's
  integrality as printed: one closed representative over `𝒪` with `a = 0` (tex 3864–3866, scope
  3872) and separate representatives at the height-one primes `𝔭 ≠ (2)` with the same generic
  value (tex 3715–3718, 3750–3756, 3773–3774); no single `Λ`-valued cochain is asserted.

Kinds: definitions and data.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPF

open NumberField IsDedekindDomain Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion stageEquiv ulimMat GRetract)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (pairedFun)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **The stage objects of the start pin** at the stage `s` (data): Nekovář's isotropy
homotopies on the local conditions, into `τ≥2` of the local complexes (6.2.1.3, 6.3.1), which fix the Weil cup-product pair data `pairD N s I`
(tex 3821–3833), and the global trace on its cone, closed and inducing an isomorphism on `H³`
(integral, with perfect induced pairing; tex 3750–3752, 3820–3831, 3980–3981). -/
structure StagePin (s : ℕ) : Type 1 where
  /-- the isotropy homotopies, into the truncation `τ≥2` of the local complexes (Nekovář 6.2.1.3) -/
  I : TruncIsotropyData (StageRing s) (GKS C.K (N.S₀ s))
    (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s))
    (betaD N s s) (betaD_smul N s s) (betaD_continuous N s s) (presCondD N s) (condsE N s)
  /-- the global trace on the cone of the pair data -/
  tr : ↑((coneCx (pairD N s I).resE).X 3) →ₗ[StageRing s] StageRing s
  /-- it is closed -/
  htr : ∀ y : ↑((coneCx (pairD N s I).resE).X 2),
    tr (((coneCx (pairD N s I).resE).d 2 3 rfl) y) = 0
  /-- it induces an isomorphism on `H³` -/
  hiso : InducesIsoH3 tr

/-- **A retained model** of a stage complex `X` of the shape `(m0, m1, m2)` (data): the block
matrices and a strict retraction of `X` onto the block complex (tex 4391–4406; as `CMState`,
without the start's class and functional). -/
structure RModel {A : Type} [CommRing A] (m0 m1 m2 : ℕ) (X : GCx A) : Type where
  /-- the differential in degree 0 -/
  d0 : Matrix (cD1 m0 m1 0) (Fin m0) A
  /-- the differential in degree 1 -/
  d1 : Matrix (cD2 m1 m2 0) (cD1 m0 m1 0) A
  /-- the differential in degree 2 -/
  d2 : Matrix (Fin m2) (cD2 m1 m2 0) A
  /-- they form a complex -/
  h10 : d1 * d0 = 0
  /-- (in degrees 1 and 2) -/
  h21 : d2 * d1 = 0
  /-- the strict retraction of the stage complex onto the model -/
  R : GRetract X (shapeBlock m0 m1 m2 0 d0 d1 d2 h10 h21).toGCx

/-- **A lift of the stage coefficients to `Λ`** (any representative: the ultralimits below do not
depend on it, the stage ideals shrink to zero). Kind: definition. -/
def liftS (s : ℕ) (a : StageRing s) : Lambda :=
  Quotient.out a

/-- The entrywise lift of a stage matrix. Kind: definition. -/
def liftMat {m n : Type} (s : ℕ) (M : Matrix m n (StageRing s)) : Matrix m n Lambda :=
  M.map (liftS s)

/-- **The ultralimit of the lifts of stage matrices given on a set `G` of stages** (zero off
`G`; only a set in the ultrafilter matters). Kind: definition. -/
def ulimOn {m n : Type} (U : Ultrafilter ℕ) (G : Set ℕ)
    (M : ∀ s ∈ G, Matrix m n (StageRing s)) : Matrix m n Lambda :=
  ulimMat U fun s => if h : s ∈ G then liftMat s (M s h) else 0

/-- The ultralimit of the lifts of stage vectors given on a set `G` of stages. Kind:
definition. -/
def ulimVecOn {m : Type} (U : Ultrafilter ℕ) (G : Set ℕ) (z : ∀ s ∈ G, m → StageRing s) :
    m → Lambda := fun a =>
  ulimMat U (fun s => if h : s ∈ G then Matrix.of fun (b : m) (_ : Unit) => liftS s (z s h b)
    else 0) a ()

/-- **`C_∅`'s datum** at the stage `s` (that of `cx0 N s`). Kind: definition. -/
abbrev selE (s : ℕ) : SelData (StageRing s) :=
  suppDataS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famM0 N s s) (famConds0 N s s) (placeE N s)
    (famXE N s s) (famEUE N s s) ∅

section Coordinates

variable {A : Type} [CommRing A] {X Y : GCx A} {a0 a1 a2 b0 b1 b2 : ℕ}

/-- **The model coordinates of a degree-one cochain** (its projection to the model). Kind:
definition. -/
def classCoord (R : RModel a0 a1 a2 X) (z : ↑(X.X 1)) : cD1 a0 a1 0 → A :=
  (R.R.p.f 1 1 rfl) z

/-- **The model matrix of a map of complexes in degree `0`** (`p ∘ f ∘ i` on the basis). Kind:
definition. -/
def mapCoord0 (RX : RModel a0 a1 a2 X) (RY : RModel b0 b1 b2 Y) (f : GHom X Y) :
    Matrix (Fin b0) (Fin a0) A := fun c b =>
  (RY.R.p.f 0 0 rfl ((f.f 0 0 rfl) ((RX.R.i.f 0 0 rfl) (Pi.single b 1)))) c

/-- The model matrix of a map of complexes in degree `1`. Kind: definition. -/
def mapCoord1 (RX : RModel a0 a1 a2 X) (RY : RModel b0 b1 b2 Y) (f : GHom X Y) :
    Matrix (cD1 b0 b1 0) (cD1 a0 a1 0) A := fun c b =>
  (RY.R.p.f 1 1 rfl ((f.f 1 1 rfl) ((RX.R.i.f 1 1 rfl) (Pi.single b 1)))) c

/-- The model matrix of a map of complexes in degree `2`. Kind: definition. -/
def mapCoord2 (RX : RModel a0 a1 a2 X) (RY : RModel b0 b1 b2 Y) (f : GHom X Y) :
    Matrix (cD2 b1 b2 0) (cD2 a1 a2 0) A := fun c b =>
  (RY.R.p.f 2 2 rfl ((f.f 2 2 rfl) ((RX.R.i.f 2 2 rfl) (Pi.single b 1)))) c

/-- The model matrix of a map of complexes in degree `3`. Kind: definition. -/
def mapCoord3 (RX : RModel a0 a1 a2 X) (RY : RModel b0 b1 b2 Y) (f : GHom X Y) :
    Matrix (Fin b2) (Fin a2) A := fun c b =>
  (RY.R.p.f 3 3 rfl ((f.f 3 3 rfl) ((RX.R.i.f 3 3 rfl) (Pi.single b 1)))) c

end Coordinates

/-- **The model matrix of the retained duality** `PD(w, y)` for `w` in degree two of `C_∅` and
`y` in degree one of `C_{∅^⊥}` (tex 3743–3747, 3837–3848): the paired functional of the Weil
cup-product pair data and the trace, on the model bases. Kind: definition. -/
def pairCoord (s : ℕ) {a0 a1 a2 b0 b1 b2 : ℕ} (RX : RModel a0 a1 a2 (selCx (selE N s)))
    (RY : RModel b0 b1 b2 (selCx (selD N s))) (P : StagePin N s) :
    Matrix (cD2 a1 a2 0) (cD1 b0 b1 0) (StageRing s) := fun b c =>
  pairedFun (pairD N s P.I) P.tr ((RY.R.i.f 1 1 rfl) (Pi.single c 1))
    ((RX.R.i.f 2 2 rfl) (Pi.single b 1))

/-- **The start pin at the retained limit** (data; variant (ii)), for the stage classes `c s` of
the conjugate datum (the Kummer classes of the τ-conjugate Heegner points, tex 3843–3848,
3941–3943, 3966; an input) and the generic point `S` over `𝒪[G]` (a field over `Frac Λ`, with
`O` the integral elements over the completion `𝒪` of `Λ_(2)`; tex 3705–3714, 3837–3872):

* the stage objects `st s` (isotropy homotopies and trace);
* retained models of `C_∅`, `C_{∅^⊥}` and `τ^*C_∅` of fixed shapes on a set `G` of positive
  stages in the ultrafilter;
* the limit models `X`, `Y`, `Z`, the comparison `j` (in all degrees), the class `c(z)` and the
  duality matrix `PD`, each the ultralimit of the stage model coordinates;
* over `S`: the text's property that `j` induces an isomorphism on `H¹` (tex 3837–3848,
  3757–3762), the class `z^⊥` (a cycle with `j z^⊥ ≡ c(z)` modulo boundaries), and the closed
  functional `λ = PD(−, z^⊥)` (tex 3743–3747, 3843–3848);
* **as printed**: one integral closed representative over `𝒪` with `a = 0` (`ha`; tex 3864–3866,
  scope tex 3872), and, for this scalar primitive constituent, an integral representative at every
  height-one prime `𝔭 ≠ (2)` with the same generic value (`hrep`: closed over `Λ_𝔭` and equal to
  `λ` up to a coboundary; tex 3715–3718, proof 3759–3769; the representatives are separate per
  localization, tex 3750–3756, 3773–3774). No single `Λ`-valued cochain is asserted. -/
structure StartPinLim (U : Ultrafilter ℕ) (S : Type) [CommRing S] [Algebra Lambda S]
    [Algebra (FractionRing Lambda) S]
    (O : Subring S) (c : ∀ s, ↑((selCx (selT N s)).X 1)) : Type 1 where
  /-- the stage objects -/
  st : ∀ s, StagePin N s
  /-- the retained stages -/
  G : Set ℕ
  /-- they are in the ultrafilter -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  /-- they are positive -/
  hpos : ∀ s ∈ G, 0 < s
  /-- the shape of the models of `C_∅` -/
  mX : ℕ × ℕ × ℕ
  /-- the shape of the models of `C_{∅^⊥}` -/
  mY : ℕ × ℕ × ℕ
  /-- the shape of the models of `τ^*C_∅` -/
  mZ : ℕ × ℕ × ℕ
  /-- the retained models of `C_∅` -/
  RX : ∀ s ∈ G, RModel mX.1 mX.2.1 mX.2.2 (selCx (selE N s))
  /-- the retained models of `C_{∅^⊥}` -/
  RY : ∀ s ∈ G, RModel mY.1 mY.2.1 mY.2.2 (selCx (selD N s))
  /-- the retained models of `τ^*C_∅` -/
  RZ : ∀ s ∈ G, RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selT N s))
  /-- the limit model of `C_∅` -/
  X : FourCx Lambda (Fin mX.1) (cD1 mX.1 mX.2.1 0) (cD2 mX.2.1 mX.2.2 0) (Fin mX.2.2)
  /-- it is the ultralimit of the stage models -/
  hX : X.d0 = ulimOn U G (fun s h => (RX s h).d0) ∧ X.d1 = ulimOn U G (fun s h => (RX s h).d1) ∧
    X.d2 = ulimOn U G (fun s h => (RX s h).d2)
  /-- the limit model of `C_{∅^⊥}` -/
  Y : FourCx Lambda (Fin mY.1) (cD1 mY.1 mY.2.1 0) (cD2 mY.2.1 mY.2.2 0) (Fin mY.2.2)
  /-- it is the ultralimit of the stage models -/
  hY : Y.d0 = ulimOn U G (fun s h => (RY s h).d0) ∧ Y.d1 = ulimOn U G (fun s h => (RY s h).d1) ∧
    Y.d2 = ulimOn U G (fun s h => (RY s h).d2)
  /-- the limit model of `τ^*C_∅` -/
  Z : FourCx Lambda (Fin mZ.1) (cD1 mZ.1 mZ.2.1 0) (cD2 mZ.2.1 mZ.2.2 0) (Fin mZ.2.2)
  /-- it is the ultralimit of the stage models -/
  hZ : Z.d0 = ulimOn U G (fun s h => (RZ s h).d0) ∧ Z.d1 = ulimOn U G (fun s h => (RZ s h).d1) ∧
    Z.d2 = ulimOn U G (fun s h => (RZ s h).d2)
  /-- the limit comparison `j : C_{∅^⊥} → τ^*C_∅` in degree `0` -/
  j0 : Matrix (Fin mZ.1) (Fin mY.1) Lambda
  /-- the limit comparison in degree `1` -/
  j1 : Matrix (cD1 mZ.1 mZ.2.1 0) (cD1 mY.1 mY.2.1 0) Lambda
  /-- the limit comparison in degree `2` -/
  j2 : Matrix (cD2 mZ.2.1 mZ.2.2 0) (cD2 mY.2.1 mY.2.2 0) Lambda
  /-- the limit comparison in degree `3` -/
  j3 : Matrix (Fin mZ.2.2) (Fin mY.2.2) Lambda
  /-- it is the ultralimit of the model coordinates of the stage comparisons -/
  hj : j0 = ulimOn U G (fun s h => mapCoord0 (RY s h) (RZ s h) (jD N s)) ∧
    j1 = ulimOn U G (fun s h => mapCoord1 (RY s h) (RZ s h) (jD N s)) ∧
    j2 = ulimOn U G (fun s h => mapCoord2 (RY s h) (RZ s h) (jD N s)) ∧
    j3 = ulimOn U G (fun s h => mapCoord3 (RY s h) (RZ s h) (jD N s))
  /-- the limit class `c(z)` -/
  cL : cD1 mZ.1 mZ.2.1 0 → Lambda
  /-- it is the ultralimit of the model coordinates of the stage classes -/
  hcL : cL = ulimVecOn U G (fun s h => classCoord (RZ s h) (c s))
  /-- the limit duality matrix -/
  PD : Matrix (cD2 mX.2.1 mX.2.2 0) (cD1 mY.1 mY.2.1 0) Lambda
  /-- it is the ultralimit of the model matrices of the stage dualities -/
  hPD : PD = ulimOn U G (fun s h => pairCoord N s (RX s h) (RY s h) (st s))
  /-- `j` induces an isomorphism on `H¹` over `S` (injective) -/
  hjinj : ∀ y : cD1 mY.1 mY.2.1 0 → S, (Y.d1.map (algebraMap Lambda S)) *ᵥ y = 0 →
    (∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ y =
      (Z.d0.map (algebraMap Lambda S)) *ᵥ w) →
    ∃ u : Fin mY.1 → S, y = (Y.d0.map (algebraMap Lambda S)) *ᵥ u
  /-- `j` induces an isomorphism on `H¹` over `S` (surjective) -/
  hjsurj : ∀ z : cD1 mZ.1 mZ.2.1 0 → S, (Z.d1.map (algebraMap Lambda S)) *ᵥ z = 0 →
    ∃ y : cD1 mY.1 mY.2.1 0 → S, (Y.d1.map (algebraMap Lambda S)) *ᵥ y = 0 ∧
      ∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ y =
        z + (Z.d0.map (algebraMap Lambda S)) *ᵥ w
  /-- the class `z^⊥ = j^{-1}c(z)` over `S` -/
  zPerp : cD1 mY.1 mY.2.1 0 → S
  /-- it is a cycle -/
  hzc : (Y.d1.map (algebraMap Lambda S)) *ᵥ zPerp = 0
  /-- it lifts `c(z)` through `j` modulo boundaries -/
  hz : ∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ zPerp =
    (algebraMap Lambda S ∘ cL) + (Z.d0.map (algebraMap Lambda S)) *ᵥ w
  /-- the start functional on the limit model of `C_∅`, closed, integral after `2^a` -/
  lam : LimClosedFunctional S O X
  /-- it is `PD(−, z^⊥)` -/
  hlam : lam.lam = (PD.map (algebraMap Lambda S)) *ᵥ zPerp
  /-- **one integral closed representative over `𝒪`, with `a = 0`** (tex 3864–3866; the
  conclusion concerns `S = 𝒪[G]`, tex 3872) -/
  ha : lam.a = 0
  /-- **an integral representative at every height-one prime `𝔭 ≠ (2)`, with the same generic
  value** (the scalar primitive constituent, tex 3715–3718, proof 3759–3769): a functional over
  `Λ_𝔭`, closed on the localized limit model, equal to `λ` over `S` up to a coboundary (the
  representatives are separate per localization, tex 3750–3756, 3773–3774) -/
  hrep : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
    ∃ lamP : cD2 mX.2.1 mX.2.2 0 → Localization.AtPrime P,
      lamP ᵥ* X.d1.map (algebraMap Lambda (Localization.AtPrime P)) = 0 ∧
      ∃ ν : Fin mX.2.2 → S,
        (fun b => algebraMap (FractionRing Lambda) S (toFracAt P (lamP b))) =
          lam.lam + ν ᵥ* X.d2.map (algebraMap Lambda S)

end ZInQ.Contrib.OneProof.Ms7Mx.SPF
