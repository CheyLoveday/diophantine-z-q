import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.PinJF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CompJ

/-!
# The start pin over a frame from its `j`-part: `PD`, `λ`, `a = 0` and `hrep`

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` and its proof
(tex 3705–3722: one generic closed functional with integral representatives over `𝒪` and at every
height-one prime `𝔭 ≠ (2)`; tex 3743–3756: `λ_z = PD(−, z^⊥)`, the same generic functional at every
localization; tex 3756–3768: the representatives at `𝔭` are built separately from the contractions
integral at `𝔭`; tex 3837–3866: `z^⊥ = j^{-1}c(z)` over `S`, `a = 0`).

Frame-generic over `SlotView.PinFrame`:

* **`PairAdj Fr st`** (Prop): at every stage the frame pairing is bilinear and satisfies the two
  Leibniz forms used here (degree one: `PD(y, dw) = B₁(dy, w)`; degree zero:
  `PD(dy₀, w) = B₃(y₀, dw)`);
* **`LocInv Fr U G P`** (data): a stage δ-inverse of `j` (a3-i's frozen `CompJ` shape, surjectivity
  side) whose limit scalar is outside the prime `P`;
* `A3ii.lim_pd_closed`, `A3ii.lim_pd_bdry` (PROVED): the limit duality matrix sends limit cycles to
  closed functionals and limit boundaries to coboundaries;
* `A3ii.hrep_of_locInv` (PROVED): a localized δ-inverse at `𝔭` gives the representative at `𝔭`;
* **`exists_startPinLimF`** (PROVED): from a3-i's record `PinJF`, the stage objects, `PairAdj` and a
  `LocInv` at every height-one `𝔭 ≠ (2)`, the start pin over the frame at any `S`, `O` (`λ = PD(−,
  z^⊥)`, `a = 0`); **`exists_startPinLimF_KHat`** at `KHat`, `OAt2`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Manuscript.RC.Limits (ulimMat ulimMat_apply)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel ulimOn ulimVecOn classCoord mapCoord0 mapCoord1
  mapCoord2 mapCoord3 liftMat)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (LimClosedFunctional)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (PinFrame StartPinLimF)
open scoped PowerSeries.WithPiTopology

/-- **The stage adjunction of a frame's pairing** (tex 3743–3756, the Leibniz rule of the cup
product with a trace killing coboundaries): at every stage the pairing of the stage objects `st s`
is bilinear, `PD(y, dw) = B₁(dy, w)` in degree one and `PD(dy₀, w) = B₃(y₀, dw)` in degree zero,
for bilinear `B₁`, `B₃`. Definition (a `Prop`). -/
structure PairAdj (Fr : PinFrame) (st : ∀ s, Fr.Obj s) : Prop where
  /-- the pairing is bilinear -/
  bil : ∀ s, ∃ B : ↑((selCx (Fr.D s)).X 1) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 2) →ₗ[StageRing s]
    StageRing s, ∀ y w, Fr.pair s (st s) y w = B y w
  /-- the degree-one Leibniz form -/
  deg1 : ∀ s, ∃ B1 : ↑((selCx (Fr.D s)).X 2) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 1) →ₗ[StageRing s]
    StageRing s, ∀ y w,
      Fr.pair s (st s) y ((selCx (Fr.E s)).d 1 2 rfl w) = B1 ((selCx (Fr.D s)).d 1 2 rfl y) w
  /-- the degree-zero Leibniz form -/
  deg0 : ∀ s, ∃ B3 : ↑((selCx (Fr.D s)).X 0) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 3) →ₗ[StageRing s]
    StageRing s, ∀ y w,
      Fr.pair s (st s) ((selCx (Fr.D s)).d 0 1 rfl y) w = B3 y ((selCx (Fr.E s)).d 2 3 rfl w)

/-- **A localized stage δ-inverse of `j`** (tex 3756–3768: the representatives at `𝔭` use the
contractions that are integral at `𝔭`): on a set `G` of stages, a scalar `δ`, a cochain map `k¹`
and a homotopy `H` with `δ z − j k¹ z = d H z` on cycles (a3-i's `CompJ` shape, surjectivity
side), whose limit scalar lies outside `P`. Definition (data). -/
structure LocInv (Fr : PinFrame) (U : Ultrafilter ℕ) (G : Set ℕ) (P : Ideal Lambda) : Type 1 where
  /-- the stage scalars -/
  δ : ∀ s ∈ G, StageRing s
  /-- the stage inverse in degree one -/
  k1 : ∀ s ∈ G, ↑((selCx (Fr.T s)).X 1) →ₗ[StageRing s] ↑((selCx (Fr.D s)).X 1)
  /-- the stage homotopy -/
  H : ∀ s ∈ G, ↑((selCx (Fr.T s)).X 1) →ₗ[StageRing s] ↑((selCx (Fr.T s)).X 0)
  /-- `k¹` sends cycles to cycles -/
  hP2 : ∀ s (h : s ∈ G) z, (selCx (Fr.T s)).d 1 2 rfl z = 0 →
    (selCx (Fr.D s)).d 1 2 rfl (k1 s h z) = 0
  /-- `δ z − j k¹ z` is a boundary on cycles -/
  hP4 : ∀ s (h : s ∈ G) z, (selCx (Fr.T s)).d 1 2 rfl z = 0 →
    δ s h • z - (Fr.j s).f 1 1 rfl (k1 s h z) = (selCx (Fr.T s)).d 0 1 rfl (H s h z)
  /-- the limit scalar is outside `P` -/
  hδ : ulimS U G δ ∉ P

namespace A3ii

section Expand

variable {A : Type} [CommRing A]

/-- A linear map on coordinate vectors, expanded on the standard basis. PROVED. -/
theorem lin_expand {M : Type} [AddCommGroup M] [Module A M] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → A) →ₗ[A] M) (v : ι → A) : L v = ∑ i, v i • L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- A matrix times a standard basis vector. PROVED. -/
theorem mulVec_single_apply {m n : Type} [Fintype n] [DecidableEq n] (M : Matrix m n A) (j : n)
    (i : m) : (M *ᵥ Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end Expand

section Model

variable {A : Type} [CommRing A] {X : GCx A} {m0 m1 m2 : ℕ} (R : RModel m0 m1 m2 X)

/-- The inclusion of the model in degree `3`. Definition. -/
def in3 : (Fin m2 → A) →ₗ[A] ↑(X.X 3) := R.R.i.f 3 3 rfl

/-- The inclusion commutes with the differential in degree `2`. PROVED. -/
theorem d_in2 (v : cD2 m1 m2 0 → A) : X.d 2 3 rfl (in2 R v) = in3 R (R.d2 *ᵥ v) :=
  (R.R.i.comm 2 3 2 3 rfl rfl rfl rfl v).symm

end Model

section Stage

variable {Fr : PinFrame} (s : ℕ) {a0 a1 a2 b0 b1 b2 : ℕ}
  (RX : RModel a0 a1 a2 (selCx (Fr.E s))) (RY : RModel b0 b1 b2 (selCx (Fr.D s)))

/-- The model matrix of the degree-one adjoint `B₁`. Definition. -/
def q1Coord (B1 : ↑((selCx (Fr.D s)).X 2) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 1) →ₗ[StageRing s]
    StageRing s) : Matrix (cD1 a0 a1 0) (cD2 b1 b2 0) (StageRing s) := fun b c =>
  B1 (in2 RY (Pi.single c 1)) (in1 RX (Pi.single b 1))

/-- The model matrix of the degree-zero adjoint `B₃`. Definition. -/
def q3Coord (B3 : ↑((selCx (Fr.D s)).X 0) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 3) →ₗ[StageRing s]
    StageRing s) : Matrix (Fin a2) (Fin b0) (StageRing s) := fun b c =>
  B3 (in0 RY (Pi.single c 1)) (in3 RX (Pi.single b 1))

/-- The model matrix of the pairing, through the model inclusions. PROVED (`rfl`). -/
theorem pairCoord_apply (P : Fr.Obj s) (b : cD2 a1 a2 0) (c : cD1 b0 b1 0) :
    Fr.pairCoord s RX RY P b c = Fr.pair s P (in1 RY (Pi.single c 1)) (in2 RX (Pi.single b 1)) := by
  unfold PinFrame.pairCoord in1 in2
  congr <;> exact Subsingleton.elim _ _

variable {s RX RY}

/-- **The stage degree-one identity** `d¹ᵀ PD = Q₁ d¹` on the models. PROVED. -/
theorem stage_closed (P : Fr.Obj s)
    (B : ↑((selCx (Fr.D s)).X 1) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 2) →ₗ[StageRing s]
      StageRing s) (hB : ∀ y w, Fr.pair s P y w = B y w)
    (B1 : ↑((selCx (Fr.D s)).X 2) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 1) →ₗ[StageRing s]
      StageRing s)
    (hB1 : ∀ y w, Fr.pair s P y ((selCx (Fr.E s)).d 1 2 rfl w) =
      B1 ((selCx (Fr.D s)).d 1 2 rfl y) w) :
    RX.d1ᵀ * Fr.pairCoord s RX RY P = q1Coord s RX RY B1 * RY.d1 := by
  refine Matrix.ext fun b1 c => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have e1 : ∑ b, RX.d1ᵀ b1 b * Fr.pairCoord s RX RY P b c =
      Fr.pair s P (in1 RY (Pi.single c 1))
        ((selCx (Fr.E s)).d 1 2 rfl (in1 RX (Pi.single b1 1))) := by
    rw [d_in1 RX, hB, lin_expand (in2 RX) (RX.d1 *ᵥ Pi.single b1 1), map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, mulVec_single_apply, pairCoord_apply, hB, Matrix.transpose_apply]
  have e2 : B1 ((selCx (Fr.D s)).d 1 2 rfl (in1 RY (Pi.single c 1))) (in1 RX (Pi.single b1 1)) =
      ∑ c2, q1Coord s RX RY B1 b1 c2 * RY.d1 c2 c := by
    rw [d_in1 RY, lin_expand (in2 RY) (RY.d1 *ᵥ Pi.single c 1), map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mulVec_single_apply, mul_comm]
    rfl
  rw [e1, hB1, e2]

/-- **The stage degree-zero identity** `PD d⁰ = d²ᵀ Q₃` on the models. PROVED. -/
theorem stage_bdry (P : Fr.Obj s)
    (B : ↑((selCx (Fr.D s)).X 1) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 2) →ₗ[StageRing s]
      StageRing s) (hB : ∀ y w, Fr.pair s P y w = B y w)
    (B3 : ↑((selCx (Fr.D s)).X 0) →ₗ[StageRing s] ↑((selCx (Fr.E s)).X 3) →ₗ[StageRing s]
      StageRing s)
    (hB3 : ∀ y w, Fr.pair s P ((selCx (Fr.D s)).d 0 1 rfl y) w =
      B3 y ((selCx (Fr.E s)).d 2 3 rfl w)) :
    Fr.pairCoord s RX RY P * RY.d0 = RX.d2ᵀ * q3Coord s RX RY B3 := by
  refine Matrix.ext fun b a => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have e1 : ∑ c, Fr.pairCoord s RX RY P b c * RY.d0 c a =
      Fr.pair s P ((selCx (Fr.D s)).d 0 1 rfl (in0 RY (Pi.single a 1))) (in2 RX (Pi.single b 1)) := by
    rw [d_in0 RY, hB, lin_expand (in1 RY) (RY.d0 *ᵥ Pi.single a 1), map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mulVec_single_apply, pairCoord_apply, hB,
      mul_comm]
  have e2 : B3 (in0 RY (Pi.single a 1)) ((selCx (Fr.E s)).d 2 3 rfl (in2 RX (Pi.single b 1))) =
      ∑ b3, RX.d2ᵀ b b3 * q3Coord s RX RY B3 b3 a := by
    rw [d_in2 RX, lin_expand (in3 RX) (RX.d2 *ᵥ Pi.single b 1), map_sum]
    refine Finset.sum_congr rfl fun b3 _ => ?_
    rw [map_smul, smul_eq_mul, mulVec_single_apply, Matrix.transpose_apply]
    rfl
  rw [e1, hB3, e2]

end Stage

section Limit

variable (U : Ultrafilter ℕ) (G : Set ℕ)

/-- Ultralimits commute with transposes. PROVED. -/
theorem ulimOn_transpose {m n : Type} (M : ∀ s ∈ G, Matrix m n (StageRing s)) :
    (ulimOn U G M)ᵀ = ulimOn U G (fun s h => (M s h)ᵀ) := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.transpose_apply, ulimOn, ulimOn, ulimMat_apply, ulimMat_apply]
  congr 1
  funext s
  by_cases h : s ∈ G
  · simp only [h, dite_true, liftMat, Matrix.map_apply, Matrix.transpose_apply]
  · simp only [h, dite_false, Matrix.zero_apply]

end Limit

section Pin

variable {Fr : PinFrame} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) {S : Type}
  [CommRing S] [Algebra Lambda S] {O : Subring S} {c : ∀ s, ↑((selCx (Fr.T s)).X 1)}
  (J : PinJF Fr U S O c) (st : ∀ s, Fr.Obj s) (hA : PairAdj Fr st)

/-- **The limit duality matrix** `PD` (tex 3743–3747): the ultralimit of the model matrices of the
stage pairings. Definition. -/
def limPD : Matrix (cD2 J.mX.2.1 J.mX.2.2 0) (cD1 J.mY.1 J.mY.2.1 0) Lambda :=
  ulimOn U J.G (fun s h => Fr.pairCoord s (J.RX s h) (J.RY s h) (st s))

/-- The limit matrix of `B₁`. Definition. -/
def limQ1 : Matrix (cD1 J.mX.1 J.mX.2.1 0) (cD2 J.mY.2.1 J.mY.2.2 0) Lambda :=
  ulimOn U J.G (fun s h => q1Coord s (J.RX s h) (J.RY s h) (Classical.choose (hA.deg1 s)))

/-- The limit matrix of `B₃`. Definition. -/
def limQ3 : Matrix (Fin J.mX.2.2) (Fin J.mY.1) Lambda :=
  ulimOn U J.G (fun s h => q3Coord s (J.RX s h) (J.RY s h) (Classical.choose (hA.deg0 s)))

include hU in
/-- **The limit degree-one identity** `Xd¹ᵀ PD = Q₁ Yd¹`. PROVED. -/
theorem lim_closed_eq : J.X.d1ᵀ * limPD J st = limQ1 J st hA * J.Y.d1 := by
  rw [J.hX.2.1, J.hY.2.1, limPD, limQ1, ulimOn_transpose, ← ulimOn_mul U hU, ← ulimOn_mul U hU]
  refine congrArg (ulimOn U J.G) (funext fun s => funext fun h => ?_)
  exact stage_closed (st s) _ (Classical.choose_spec (hA.bil s)) _
    (Classical.choose_spec (hA.deg1 s))

include hU in
/-- **The limit degree-zero identity** `PD Yd⁰ = Xd²ᵀ Q₃`. PROVED. -/
theorem lim_bdry_eq : limPD J st * J.Y.d0 = J.X.d2ᵀ * limQ3 J st hA := by
  rw [J.hX.2.2, J.hY.1, limPD, limQ3, ulimOn_transpose, ← ulimOn_mul U hU, ← ulimOn_mul U hU]
  refine congrArg (ulimOn U J.G) (funext fun s => funext fun h => ?_)
  exact stage_bdry (st s) _ (Classical.choose_spec (hA.bil s)) _
    (Classical.choose_spec (hA.deg0 s))

include hU hA in
/-- **`PD(−, z)` is closed for every limit cycle `z`** over any `Λ`-algebra. PROVED. -/
theorem lim_pd_closed (R : Type) [CommRing R] [Algebra Lambda R] (z : cD1 J.mY.1 J.mY.2.1 0 → R)
    (hz : (J.Y.d1.map (algebraMap Lambda R)) *ᵥ z = 0) :
    ((limPD J st).map (algebraMap Lambda R) *ᵥ z) ᵥ* J.X.d1.map (algebraMap Lambda R) = 0 := by
  rw [← Matrix.mulVec_transpose, ← Matrix.transpose_map, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    lim_closed_eq hU J st hA, Matrix.map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

include hU in
/-- **`PD(−, d⁰u)` is a coboundary** over any `Λ`-algebra. PROVED. -/
theorem lim_pd_bdry (R : Type) [CommRing R] [Algebra Lambda R] (u : Fin J.mY.1 → R) :
    (limPD J st).map (algebraMap Lambda R) *ᵥ ((J.Y.d0.map (algebraMap Lambda R)) *ᵥ u) =
      ((limQ3 J st hA).map (algebraMap Lambda R) *ᵥ u) ᵥ* J.X.d2.map (algebraMap Lambda R) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, lim_bdry_eq hU J st hA, Matrix.map_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_map]

include hU in
/-- **The limit class `c(z)` is a cycle** of the limit model of `τ^*C_U`. PROVED. -/
theorem lim_cL_cycle (hc : ∀ s, (selCx (Fr.T s)).d 1 2 rfl (c s) = 0) : J.Z.d1 *ᵥ J.cL = 0 := by
  rw [J.hZ.2.1, J.hcL, ulimOn_mulVec U hU]
  have e : (fun s h => (J.RZ s h).d1 *ᵥ classCoord (J.RZ s h) (c s)) =
      fun s (_ : s ∈ J.G) => (0 : cD2 J.mZ.2.1 J.mZ.2.2 0 → StageRing s) := by
    funext s h
    rw [show classCoord (J.RZ s h) (c s) = pr1 (J.RZ s h) (c s) from rfl, ← pr2_d, hc, map_zero]
  rw [e]
  funext a
  rw [ulimVecOn_eq, show (fun s (_ : s ∈ J.G) => colOf (0 : cD2 J.mZ.2.1 J.mZ.2.2 0 → StageRing s)) =
    fun s _ => (0 : Matrix (cD2 J.mZ.2.1 J.mZ.2.2 0) Unit (StageRing s)) from rfl,
    ulimOn_zero U hU J.G]
  rfl

variable [Algebra (FractionRing Lambda) S]

include hU hA in
/-- **The representative at a height-one prime from a localized δ-inverse** (tex 3756–3768): over
`Λ_𝔭`, `z_𝔭 = δ_𝔭⁻¹ K¹ c(z)` is a cycle lifting `c(z)`, `λ_𝔭 = PD(−, z_𝔭)` is closed, and its
generic value differs from `PD(−, z^⊥)` by a coboundary (`hjinj` and the degree-zero adjunction).
PROVED. -/
theorem hrep_of_locInv (hc : ∀ s, (selCx (Fr.T s)).d 1 2 rfl (c s) = 0)
    (hcompat : ∀ a : Lambda, algebraMap (FractionRing Lambda) S
      (algebraMap Lambda (FractionRing Lambda) a) = algebraMap Lambda S a)
    (P : Ideal Lambda) [P.IsPrime] (L : LocInv Fr U J.G P) :
    ∃ lamP : cD2 J.mX.2.1 J.mX.2.2 0 → Localization.AtPrime P,
      lamP ᵥ* J.X.d1.map (algebraMap Lambda (Localization.AtPrime P)) = 0 ∧
      ∃ ν : Fin J.mX.2.2 → S,
        (fun b => algebraMap (FractionRing Lambda) S (toFracAt P (lamP b))) =
          ((limPD J st).map (algebraMap Lambda S) *ᵥ J.zPerp) +
            ν ᵥ* J.X.d2.map (algebraMap Lambda S) := by
  set R := Localization.AtPrime P
  set φ := algebraMap Lambda R
  set fS := algebraMap Lambda S
  have hδu : IsUnit (φ (ulimS U J.G L.δ)) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff R P _).mpr L.hδ
  have hcz : ((ulimOn U J.G fun s h => (J.RZ s h).d1).map φ) *ᵥ (φ ∘ J.cL) = 0 := by
    rw [← J.hZ.2.1]
    funext b
    rw [Pi.zero_apply, ← RingHom.map_mulVec, lim_cL_cycle hU J hc, Pi.zero_apply, map_zero]
  obtain ⟨hcyc, hlift⟩ := lim_surj_core (U := U) (hU := hU) (G := J.G) (j := fun s => Fr.j s)
    (RY := J.RY) (RZ := J.RZ) (δ := L.δ) (k1 := L.k1) (H := L.H) (hP2 := L.hP2) (hP4 := L.hP4)
    R hδu (φ ∘ J.cL) hcz
  rw [← J.hY.2.1] at hcyc
  rw [← J.hj.2.1, ← J.hZ.1] at hlift
  set zP := ((hδu.unit⁻¹ : Rˣ) : R) • ((ulimOn U J.G (sK1 J.G (fun s => Fr.j s) J.RY J.RZ L.δ
    L.k1 L.H L.hP2 L.hP4)).map φ *ᵥ (φ ∘ J.cL)) with hzP
  set wP := ((hδu.unit⁻¹ : Rˣ) : R) • ((ulimOn U J.G (sH1 J.G (fun s => Fr.j s) J.RY J.RZ L.δ
    L.k1 L.H L.hP2 L.hP4)).map φ *ᵥ (φ ∘ J.cL)) with hwP
  refine ⟨(limPD J st).map φ *ᵥ zP, lim_pd_closed hU J st hA R zP hcyc, ?_⟩
  set ψ : R →+* S := (algebraMap (FractionRing Lambda) S).comp (toFracAt P) with hψdef
  have hψ : ∀ a, ψ (φ a) = fS a := fun a => by
    rw [hψdef, RingHom.comp_apply, ZInQ.Contrib.OneProof.MsProp96.toFracAt_algebraMap]
    exact hcompat a
  have hmap : ∀ {m n : Type} (M : Matrix m n Lambda), (M.map φ).map ψ = M.map fS := fun M => by
    ext a b
    simp only [Matrix.map_apply, hψ]
  have hvec : ∀ {m n : Type} [Fintype n] (M : Matrix m n Lambda) (v : n → R),
      (fun b => ψ ((M.map φ *ᵥ v) b)) = M.map fS *ᵥ (ψ ∘ v) := fun M v => by
    funext b
    rw [RingHom.map_mulVec, hmap]
  have hcycS : J.Y.d1.map fS *ᵥ (ψ ∘ zP) = 0 := by
    rw [← hvec, hcyc]
    funext b
    exact map_zero ψ
  have hliftS : J.j1.map fS *ᵥ (ψ ∘ zP) = fS ∘ J.cL + J.Z.d0.map fS *ᵥ (ψ ∘ wP) := by
    rw [← hvec, hlift, ← hvec]
    funext b
    simp only [Pi.add_apply, map_add, Function.comp_apply, hψ]
    rfl
  obtain ⟨wJ, hwJ⟩ := J.hz
  have hd : J.Y.d1.map fS *ᵥ (J.zPerp - ψ ∘ zP) = 0 := by
    rw [Matrix.mulVec_sub, J.hzc, hcycS, sub_zero]
  obtain ⟨u, hu⟩ := J.hjinj _ hd ⟨wJ - ψ ∘ wP, by
    rw [Matrix.mulVec_sub, hwJ, hliftS, Matrix.mulVec_sub]
    abel⟩
  refine ⟨-((limQ3 J st hA).map fS *ᵥ u), ?_⟩
  have hz' : J.zPerp = ψ ∘ zP + J.Y.d0.map fS *ᵥ u := by
    rw [← hu]
    abel
  have hL : (fun b => algebraMap (FractionRing Lambda) S (toFracAt P
      (((limPD J st).map φ *ᵥ zP) b))) = (limPD J st).map fS *ᵥ (ψ ∘ zP) := hvec _ _
  rw [hL, hz', Matrix.mulVec_add, lim_pd_bdry hU J st hA S u, Matrix.neg_vecMul]
  abel

end Pin

end A3ii

/-- **The start pin built from the a3-i part `J`** (its limit models are `J`'s). Definition. -/
def A3ii.startPinLimFOf {Fr : PinFrame} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {S : Type} [CommRing S] [Algebra Lambda S] [Algebra (FractionRing Lambda) S] {O : Subring S}
    {c : ∀ s, ↑((selCx (Fr.T s)).X 1)} (hc : ∀ s, (selCx (Fr.T s)).d 1 2 rfl (c s) = 0)
    (hΛO : ∀ a : Lambda, algebraMap Lambda S a ∈ O)
    (hcompat : ∀ a : Lambda, algebraMap (FractionRing Lambda) S
      (algebraMap Lambda (FractionRing Lambda) a) = algebraMap Lambda S a)
    (J : PinJF Fr U S O c) (st : ∀ s, Fr.Obj s) (hA : PairAdj Fr st)
    (hloc : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
      LocInv Fr U J.G P) :
    StartPinLimF Fr U S O c :=
  { st := st, G := J.G, hG := J.hG, hpos := J.hpos, mX := J.mX, mY := J.mY, mZ := J.mZ,
      RX := J.RX, RY := J.RY, RZ := J.RZ, X := J.X, hX := J.hX, Y := J.Y, hY := J.hY,
      Z := J.Z, hZ := J.hZ, j0 := J.j0, j1 := J.j1, j2 := J.j2, j3 := J.j3, hj := J.hj,
      cL := J.cL, hcL := J.hcL, PD := limPD J st, hPD := rfl, hjinj := J.hjinj,
      hjsurj := J.hjsurj, zPerp := J.zPerp, hzc := J.hzc, hz := J.hz,
      lam := { a := 0
               lam := (limPD J st).map (algebraMap Lambda S) *ᵥ J.zPerp
               closed := lim_pd_closed hU J st hA S J.zPerp J.hzc
               integral := fun b => by
                 rw [pow_zero, one_mul]
                 simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
                 exact Subring.sum_mem _ fun c _ => O.mul_mem (hΛO _) (J.hzO c) },
      hlam := rfl, ha := rfl,
      hrep := fun P _ hP hne => hrep_of_locInv hU J st hA hc hcompat P (hloc P hP hne) }

/-- **The start pin over a frame** (tex 3705–3722, 3743–3768, 3837–3866): from a3-i's record
`J` (models, `j`, `z^⊥` with `hzO`), the stage objects `st` with the adjunction `PairAdj`, the
cycle property of the conjugate classes `c`, and a localized δ-inverse at every height-one prime
`𝔭 ≠ (2)`, the start pin at the retained limit over the frame, with `PD` the ultralimit of the
stage pairings, `λ = PD(−, z^⊥)`, `a = 0`, and the representatives `hrep`. PROVED. -/
theorem exists_startPinLimF {Fr : PinFrame} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {S : Type} [CommRing S] [Algebra Lambda S] [Algebra (FractionRing Lambda) S] {O : Subring S}
    {c : ∀ s, ↑((selCx (Fr.T s)).X 1)} (hc : ∀ s, (selCx (Fr.T s)).d 1 2 rfl (c s) = 0)
    (hΛO : ∀ a : Lambda, algebraMap Lambda S a ∈ O)
    (hcompat : ∀ a : Lambda, algebraMap (FractionRing Lambda) S
      (algebraMap Lambda (FractionRing Lambda) a) = algebraMap Lambda S a)
    (J : PinJF Fr U S O c) (st : ∀ s, Fr.Obj s) (hA : PairAdj Fr st)
    (hloc : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
      LocInv Fr U J.G P) :
    Nonempty (StartPinLimF Fr U S O c) :=
  ⟨A3ii.startPinLimFOf hU hc hΛO hcompat J st hA hloc⟩

/-- **The start pin over a frame, tied to the a3-i part** (for the chain assembler): its limit
models are `J`'s. PROVED. -/
theorem exists_startPinLimF_tied {Fr : PinFrame} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite)
    {S : Type} [CommRing S] [Algebra Lambda S] [Algebra (FractionRing Lambda) S] {O : Subring S}
    {c : ∀ s, ↑((selCx (Fr.T s)).X 1)} (hc : ∀ s, (selCx (Fr.T s)).d 1 2 rfl (c s) = 0)
    (hΛO : ∀ a : Lambda, algebraMap Lambda S a ∈ O)
    (hcompat : ∀ a : Lambda, algebraMap (FractionRing Lambda) S
      (algebraMap Lambda (FractionRing Lambda) a) = algebraMap Lambda S a)
    (J : PinJF Fr U S O c) (st : ∀ s, Fr.Obj s) (hA : PairAdj Fr st)
    (hloc : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
      LocInv Fr U J.G P) :
    ∃ pin : StartPinLimF Fr U S O c, pin.G = J.G ∧ pin.mX = J.mX ∧ pin.mY = J.mY ∧
      pin.mZ = J.mZ ∧ HEq pin.X J.X ∧ HEq pin.RX J.RX ∧ HEq pin.Y J.Y ∧ HEq pin.RY J.RY ∧
      HEq pin.Z J.Z ∧ HEq pin.RZ J.RZ :=
  ⟨A3ii.startPinLimFOf hU hc hΛO hcompat J st hA hloc, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl,
    HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun in
/-- **The start pin over a frame at `KHat`, `OAt2`** (the headline's generic point). PROVED. -/
theorem exists_startPinLimF_KHat {Fr : PinFrame} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) {c : ∀ s, ↑((selCx (Fr.T s)).X 1)}
    (hc : ∀ s, (selCx (Fr.T s)).d 1 2 rfl (c s) = 0)
    (J : PinJF Fr U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c)
    (st : ∀ s, Fr.Obj s) (hA : PairAdj Fr st)
    (hloc : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
      LocInv Fr U J.G P) :
    Nonempty (StartPinLimF Fr U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c) :=
  exists_startPinLimF hU hc ZInQ.Contrib.OneProof.Ms7Mx.LimFun.algebraMap_lambda_mem_OAt2
    (fun a => (IsScalarTower.algebraMap_apply Lambda (FractionRing Lambda)
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat a).symm) J st hA hloc

open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun in
/-- **The tied start pin over a frame at `KHat`, `OAt2`.** PROVED. -/
theorem exists_startPinLimF_KHat_tied {Fr : PinFrame} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) {c : ∀ s, ↑((selCx (Fr.T s)).X 1)}
    (hc : ∀ s, (selCx (Fr.T s)).d 1 2 rfl (c s) = 0)
    (J : PinJF Fr U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c)
    (st : ∀ s, Fr.Obj s) (hA : PairAdj Fr st)
    (hloc : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
      LocInv Fr U J.G P) :
    ∃ pin : StartPinLimF Fr U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c, pin.G = J.G ∧ pin.mX = J.mX ∧ pin.mY = J.mY ∧
      pin.mZ = J.mZ ∧ HEq pin.X J.X ∧ HEq pin.RX J.RX ∧ HEq pin.Y J.Y ∧ HEq pin.RY J.RY ∧
      HEq pin.Z J.Z ∧ HEq pin.RZ J.RZ :=
  exists_startPinLimF_tied hU hc ZInQ.Contrib.OneProof.Ms7Mx.LimFun.algebraMap_lambda_mem_OAt2
    (fun a => (IsScalarTower.algebraMap_apply Lambda (FractionRing Lambda)
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat a).symm) J st hA hloc

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
