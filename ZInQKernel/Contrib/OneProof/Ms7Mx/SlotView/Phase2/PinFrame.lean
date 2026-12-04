import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pin

/-!
# The start pin over a frame of stage complexes, and its no-chain instance

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` and its proof
(tex 3705–3724, 3837–3872, 3925–3950).

The start pin at the retained limit (`SPF.StartPinLim`) reads its presentation only through the
three stage Selmer data (`C_U`, `C_{U^⊥}`, `τ^*C_U`), the comparison `j`, the stage objects and
the paired functional of the retained duality. A `PinFrame` records exactly these, so that the pin
can be stated once for the no-chain presentation and for the staged presentation of a chain
address (where `C_∅` carries the places above the unused primes with the unramified condition,
tex 3765–3767, 4142–4166).

* **`PinFrame`** (data): the stage Selmer data `E`, `D`, `T`, the comparison `j`, the stage
  objects `Obj` and the paired functional `pair`;
* `PinFrame.pairCoord` (definition): the model matrix of the retained duality;
* **`StartPinLimF Fr U S O c`** (data): the start pin at the retained limit over a frame, with the
  fields of `SPF.StartPinLim` (same names);
* **`noChainFrame N`** (definition): the frame of a no-chain presentation;
  **`startPinLimEquiv`** (definition): `SPF.StartPinLim N U S O c ≃ StartPinLimF (noChainFrame N) …`,
  field by field, both round trips `rfl` (`startPinLimEquiv_symm_apply_apply`,
  `startPinLimEquiv_apply_symm_apply`, PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal ulimMat)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (pairedFun)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel ulimOn ulimVecOn classCoord mapCoord0 mapCoord1
  mapCoord2 mapCoord3 StagePin StartPinLim selE selT jD pairD pairCoord)
open scoped Classical

/-- **A frame of stage complexes for the start pin** (tex 3705–3714, 3837–3848): at every stage
`s`, the Selmer data of `C_U` (`E`), of the orthogonal complex `C_{U^⊥}` (`D`) and of the
conjugate datum `τ^*C_U` (`T`), the comparison `j : C_{U^⊥} → τ^*C_U`, the stage objects (isotropy
homotopies and trace) and the paired functional of the retained duality `PD(w, y)` for `y` in
degree one of `C_{U^⊥}` and `w` in degree two of `C_U`. Definition (data). -/
structure PinFrame : Type 2 where
  /-- the Selmer datum of `C_U` at the stage `s` -/
  E : ∀ s, SelData (StageRing s)
  /-- the orthogonal Selmer datum `C_{U^⊥}` -/
  D : ∀ s, SelData (StageRing s)
  /-- the conjugate Selmer datum `τ^*C_U` -/
  T : ∀ s, SelData (StageRing s)
  /-- the comparison `j : C_{U^⊥} → τ^*C_U` -/
  j : ∀ s, GHom (selCx (D s)) (selCx (T s))
  /-- the stage objects (isotropy homotopies and trace) -/
  Obj : ℕ → Type 1
  /-- the paired functional of the retained duality -/
  pair : ∀ s, Obj s → ↑((selCx (D s)).X 1) → ↑((selCx (E s)).X 2) → StageRing s

namespace PinFrame

variable (Fr : PinFrame)

/-- **The model matrix of the retained duality** over a frame (as `SPF.pairCoord`).
Definition. -/
def pairCoord (s : ℕ) {a0 a1 a2 b0 b1 b2 : ℕ} (RX : RModel a0 a1 a2 (selCx (Fr.E s)))
    (RY : RModel b0 b1 b2 (selCx (Fr.D s))) (P : Fr.Obj s) :
    Matrix (cD2 a1 a2 0) (cD1 b0 b1 0) (StageRing s) := fun b c =>
  Fr.pair s P ((RY.R.i.f 1 1 rfl) (Pi.single c 1)) ((RX.R.i.f 2 2 rfl) (Pi.single b 1))

end PinFrame

/-- **The start pin at the retained limit over a frame** (data; as `SPF.StartPinLim`, field by
field): the stage objects; retained models of `C_U`, `C_{U^⊥}` and `τ^*C_U` on a set `G` of
positive stages in the ultrafilter; the limit models, the comparison, the class `c(z)` and the
duality matrix as ultralimits of the stage model coordinates; over `S`, `j` an isomorphism on
`H¹`, the class `z^⊥` lifting `c(z)` and the closed functional `λ = PD(−, z^⊥)`; one integral
closed representative over `𝒪` with `a = 0` and representatives at every height-one prime
`𝔭 ≠ (2)` with the same generic value (tex 3705–3722, 3750–3774, 3837–3872). -/
structure StartPinLimF (Fr : PinFrame) (U : Ultrafilter ℕ) (S : Type) [CommRing S]
    [Algebra Lambda S] [Algebra (FractionRing Lambda) S]
    (O : Subring S) (c : ∀ s, ↑((selCx (Fr.T s)).X 1)) : Type 1 where
  /-- the stage objects -/
  st : ∀ s, Fr.Obj s
  /-- the retained stages -/
  G : Set ℕ
  /-- they are in the ultrafilter -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  /-- they are positive -/
  hpos : ∀ s ∈ G, 0 < s
  /-- the shape of the models of `C_U` -/
  mX : ℕ × ℕ × ℕ
  /-- the shape of the models of `C_{U^⊥}` -/
  mY : ℕ × ℕ × ℕ
  /-- the shape of the models of `τ^*C_U` -/
  mZ : ℕ × ℕ × ℕ
  /-- the retained models of `C_U` -/
  RX : ∀ s ∈ G, RModel mX.1 mX.2.1 mX.2.2 (selCx (Fr.E s))
  /-- the retained models of `C_{U^⊥}` -/
  RY : ∀ s ∈ G, RModel mY.1 mY.2.1 mY.2.2 (selCx (Fr.D s))
  /-- the retained models of `τ^*C_U` -/
  RZ : ∀ s ∈ G, RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (Fr.T s))
  /-- the limit model of `C_U` -/
  X : FourCx Lambda (Fin mX.1) (cD1 mX.1 mX.2.1 0) (cD2 mX.2.1 mX.2.2 0) (Fin mX.2.2)
  /-- it is the ultralimit of the stage models -/
  hX : X.d0 = ulimOn U G (fun s h => (RX s h).d0) ∧ X.d1 = ulimOn U G (fun s h => (RX s h).d1) ∧
    X.d2 = ulimOn U G (fun s h => (RX s h).d2)
  /-- the limit model of `C_{U^⊥}` -/
  Y : FourCx Lambda (Fin mY.1) (cD1 mY.1 mY.2.1 0) (cD2 mY.2.1 mY.2.2 0) (Fin mY.2.2)
  /-- it is the ultralimit of the stage models -/
  hY : Y.d0 = ulimOn U G (fun s h => (RY s h).d0) ∧ Y.d1 = ulimOn U G (fun s h => (RY s h).d1) ∧
    Y.d2 = ulimOn U G (fun s h => (RY s h).d2)
  /-- the limit model of `τ^*C_U` -/
  Z : FourCx Lambda (Fin mZ.1) (cD1 mZ.1 mZ.2.1 0) (cD2 mZ.2.1 mZ.2.2 0) (Fin mZ.2.2)
  /-- it is the ultralimit of the stage models -/
  hZ : Z.d0 = ulimOn U G (fun s h => (RZ s h).d0) ∧ Z.d1 = ulimOn U G (fun s h => (RZ s h).d1) ∧
    Z.d2 = ulimOn U G (fun s h => (RZ s h).d2)
  /-- the limit comparison in degree `0` -/
  j0 : Matrix (Fin mZ.1) (Fin mY.1) Lambda
  /-- the limit comparison in degree `1` -/
  j1 : Matrix (cD1 mZ.1 mZ.2.1 0) (cD1 mY.1 mY.2.1 0) Lambda
  /-- the limit comparison in degree `2` -/
  j2 : Matrix (cD2 mZ.2.1 mZ.2.2 0) (cD2 mY.2.1 mY.2.2 0) Lambda
  /-- the limit comparison in degree `3` -/
  j3 : Matrix (Fin mZ.2.2) (Fin mY.2.2) Lambda
  /-- it is the ultralimit of the model coordinates of the stage comparisons -/
  hj : j0 = ulimOn U G (fun s h => mapCoord0 (RY s h) (RZ s h) (Fr.j s)) ∧
    j1 = ulimOn U G (fun s h => mapCoord1 (RY s h) (RZ s h) (Fr.j s)) ∧
    j2 = ulimOn U G (fun s h => mapCoord2 (RY s h) (RZ s h) (Fr.j s)) ∧
    j3 = ulimOn U G (fun s h => mapCoord3 (RY s h) (RZ s h) (Fr.j s))
  /-- the limit class `c(z)` -/
  cL : cD1 mZ.1 mZ.2.1 0 → Lambda
  /-- it is the ultralimit of the model coordinates of the stage classes -/
  hcL : cL = ulimVecOn U G (fun s h => classCoord (RZ s h) (c s))
  /-- the limit duality matrix -/
  PD : Matrix (cD2 mX.2.1 mX.2.2 0) (cD1 mY.1 mY.2.1 0) Lambda
  /-- it is the ultralimit of the model matrices of the stage dualities -/
  hPD : PD = ulimOn U G (fun s h => Fr.pairCoord s (RX s h) (RY s h) (st s))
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
  /-- the start functional on the limit model of `C_U`, closed, integral after `2^a` -/
  lam : LimClosedFunctional S O X
  /-- it is `PD(−, z^⊥)` -/
  hlam : lam.lam = (PD.map (algebraMap Lambda S)) *ᵥ zPerp
  /-- one integral closed representative over `𝒪`, with `a = 0` (tex 3864–3866) -/
  ha : lam.a = 0
  /-- an integral representative at every height-one prime `𝔭 ≠ (2)`, with the same generic
  value (tex 3715–3718, 3759–3769) -/
  hrep : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
    ∃ lamP : cD2 mX.2.1 mX.2.2 0 → Localization.AtPrime P,
      lamP ᵥ* X.d1.map (algebraMap Lambda (Localization.AtPrime P)) = 0 ∧
      ∃ ν : Fin mX.2.2 → S,
        (fun b => algebraMap (FractionRing Lambda) S (toFracAt P (lamP b))) =
          lam.lam + ν ᵥ* X.d2.map (algebraMap Lambda S)

section NoChain

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}

/-- **The frame of a no-chain presentation** (`C_∅` over the text's support `S₀`): the data,
comparison, stage objects and duality of `SPF`. Definition. -/
def noChainFrame (N : NoChainPres C D F x Ψ) : PinFrame where
  E := selE N
  D := ZInQ.Contrib.OneProof.Ms7Mx.SPF.selD N
  T := selT N
  j := jD N
  Obj := StagePin N
  pair := fun s P y w => pairedFun (pairD N s P.I) P.tr y w

/-- The model matrix of the duality of the no-chain frame is `SPF.pairCoord`. PROVED (`rfl`). -/
theorem noChainFrame_pairCoord (N : NoChainPres C D F x Ψ) (s : ℕ) {a0 a1 a2 b0 b1 b2 : ℕ}
    (RX : RModel a0 a1 a2 (selCx (selE N s)))
    (RY : RModel b0 b1 b2 (selCx (ZInQ.Contrib.OneProof.Ms7Mx.SPF.selD N s)))
    (P : StagePin N s) : (noChainFrame N).pairCoord s RX RY P = pairCoord N s RX RY P :=
  rfl

variable (N : NoChainPres C D F x Ψ) (U : Ultrafilter ℕ) (S : Type) [CommRing S]
  [Algebra Lambda S] [Algebra (FractionRing Lambda) S] (O : Subring S)
  (c : ∀ s, ↑((selCx (selT N s)).X 1))

/-- **The start pin of `SPF` is the start pin over the no-chain frame**, field by field.
Definition. -/
def startPinLimEquiv : StartPinLim N U S O c ≃ StartPinLimF (noChainFrame N) U S O c where
  toFun P :=
    { st := P.st, G := P.G, hG := P.hG, hpos := P.hpos, mX := P.mX, mY := P.mY, mZ := P.mZ,
      RX := P.RX, RY := P.RY, RZ := P.RZ, X := P.X, hX := P.hX, Y := P.Y, hY := P.hY,
      Z := P.Z, hZ := P.hZ, j0 := P.j0, j1 := P.j1, j2 := P.j2, j3 := P.j3, hj := P.hj,
      cL := P.cL, hcL := P.hcL, PD := P.PD, hPD := P.hPD, hjinj := P.hjinj,
      hjsurj := P.hjsurj, zPerp := P.zPerp, hzc := P.hzc, hz := P.hz, lam := P.lam,
      hlam := P.hlam, ha := P.ha, hrep := P.hrep }
  invFun P :=
    { st := P.st, G := P.G, hG := P.hG, hpos := P.hpos, mX := P.mX, mY := P.mY, mZ := P.mZ,
      RX := P.RX, RY := P.RY, RZ := P.RZ, X := P.X, hX := P.hX, Y := P.Y, hY := P.hY,
      Z := P.Z, hZ := P.hZ, j0 := P.j0, j1 := P.j1, j2 := P.j2, j3 := P.j3, hj := P.hj,
      cL := P.cL, hcL := P.hcL, PD := P.PD, hPD := P.hPD, hjinj := P.hjinj,
      hjsurj := P.hjsurj, zPerp := P.zPerp, hzc := P.hzc, hz := P.hz, lam := P.lam,
      hlam := P.hlam, ha := P.ha, hrep := P.hrep }
  left_inv _ := rfl
  right_inv _ := rfl

/-- One round trip is the identity. PROVED (`rfl`). -/
theorem startPinLimEquiv_symm_apply_apply (P : StartPinLim N U S O c) :
    (startPinLimEquiv N U S O c).symm (startPinLimEquiv N U S O c P) = P :=
  rfl

/-- The other round trip is the identity. PROVED (`rfl`). -/
theorem startPinLimEquiv_apply_symm_apply (P : StartPinLimF (noChainFrame N) U S O c) :
    startPinLimEquiv N U S O c ((startPinLimEquiv N U S O c).symm P) = P :=
  rfl

/-- The equivalence keeps the limit model and the start functional. PROVED (`rfl`). -/
theorem startPinLimEquiv_lam (P : StartPinLim N U S O c) :
    (startPinLimEquiv N U S O c P).X = P.X ∧ (startPinLimEquiv N U S O c P).lam = P.lam :=
  ⟨rfl, rfl⟩

end NoChain

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
