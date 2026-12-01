import ZInQKernel.Contrib.OneProof.Ms2Retained.RiRetained
import ZInQKernel.Contrib.OneProof.Ms2Retained.FamFree
import ZInQKernel.Contrib.OneProof.MsRetarget.ClearingStagewise

/-!
# Stage family models from retained models, and the clearing leaf with pinned stage models

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451: retained finite
free models with actual inclusion, projection and homotopy; transport of classes and functionals
by `f ↦ p' f i`, tex 4436–4440; the inner limit over one nonprincipal ultrafilter, tex 4441–4451),
Lemma `ex:limits-fixed-field-budget` (tex 5394–5398: "The lift is made over `R = Λ[G]` before
passing to `𝒪[G]`. Let `C` be the retained finite free family model") and Proposition
`ex:limits-fixed-field-clearing` (tex 5509–5516).

The clearing leaf `ClearingModelS` (`MsRetarget/ClearingStagewise.lean`) carries its stage family
models `Mst : FamModels F.b` as data: full-condition pre-cancellation matrices over `A_i[G]` with a
cycle and a closed row, pinned only by the limit, Frobenius-block and coordinate clauses. Here the
stage models are computed from retained models of genuine complexes:

* `transportRowG`, `transportRowG_closed` (definition, PROVED): the transport `λ ∘ i` of a closed
  functional to a retained model with any finite index types;
* `adaptedD0`, `adaptedD1`, `adaptedD2` (definitions) and `adapted_d10`, `adapted_d21`,
  `adapted_hz`, `adapted_hlam` (PROVED): the matrices of a retained model whose degree-one and
  degree-two bases are indexed by `D₁ ⊕ N`, `D₂ ⊕ N` (the shape of a full-condition model, `N` the
  new summands), with the transported class and functional;
* `RetainedFamilySource b N` (definition): at every stage a complex over `(StageRing i)[G]`, a
  `U`-large set of stages, and at those stages a retained model of the complex in the full-condition
  shape, a cycle and a closed functional of the genuine complex;
* **`RetainedFamilySource.models`** (definition): the stage family models `FamModels b` whose
  stage matrices are the retained models' matrices carried to `A_i[G]` (zero off the set), with
  class `p(x_i)` and functional `λ_i ∘ i`;
* `ClearingModelSR` (definition): the stagewise clearing data with the stage family models PINNED
  to the retained models of a source (`hMst : Mst = src.models`), the source's complexes being the
  family stage complexes `famCxU` of a staged presentation at its support sets (`hX`);
* **`ClearingLeafSR.toLeafS`**, **`ClearingLeafSR.toTarget`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.Limits (StageA)
open ZInQ.Manuscript.RC.Determinant (SignGroup)
open ZInQ.Contrib.OneProof.MsFamilySelmer (FamModels)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing famRingEquiv)

/-! ### Transport to a retained model with arbitrary index types -/

section Transport

variable {A : Type} [CommRing A] {X : GCx A} {B0 B1 B2 B3 : Type}

/-- `∑ᵢ L(eᵢ) vᵢ = L v` over a finite index type. Kind: PROVED. -/
theorem sum_single_mulG {ι : Type} [Fintype ι] [DecidableEq ι] (L : (ι → A) →ₗ[A] A) (v : ι → A) :
    ∑ i, L (Pi.single i 1) * v i = L v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (v i) : ι → A) = v i • Pi.single i 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

variable [DecidableEq B2]

/-- **The transported functional** `λ ∘ i` on a retained model in degree two, in coordinates
(tex 4436–4440). Kind: definition. -/
def transportRowG (RM : RetainedModel X B0 B1 B2 B3) (lam : X.X 2 →ₗ[A] A) : B2 → A :=
  fun i => lam (RM.R.i.f 2 2 rfl (RM.b.e2.symm (Pi.single i 1)))

/-- **The transported functional is closed** (tex 4436–4440). Kind: PROVED. -/
theorem transportRowG_closed [Fintype B1] [DecidableEq B1] [Fintype B2]
    (RM : RetainedModel X B0 B1 B2 B3) (lam : X.X 2 →ₗ[A] A) (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    transportRowG RM lam ᵥ* matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num)) = 0 := by
  funext j
  let L : (B2 → A) →ₗ[A] A := lam ∘ₗ (RM.R.i.f 2 2 rfl) ∘ₗ RM.b.e2.symm.toLinearMap
  have hM : ∀ i, matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num)) i j =
      RM.b.e2 (RM.Y.d 1 2 (by norm_num) (RM.b.e1.symm (Pi.single j 1))) i := by
    intro i
    rw [matIn, LinearMap.toMatrix'_apply]
    rfl
  change ∑ i, transportRowG RM lam i * matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num)) i j = 0
  simp only [hM]
  have hT : ∀ i, transportRowG RM lam i = L (Pi.single i 1) := fun i => rfl
  simp only [hT]
  rw [sum_single_mulG L]
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  have hc := RM.R.i.comm 1 2 1 2 rfl (by norm_num) (by norm_num) rfl
    (RM.b.e1.symm (Pi.single j 1))
  rw [hc]
  exact congrFun (congrArg DFunLike.coe hlam) _

end Transport

/-! ### The matrices of a retained model in the full-condition shape -/

section Adapted

variable {A : Type} [CommRing A] {X : GCx A} {m0 m1 m2 : ℕ} {N : Type} [Fintype N] [DecidableEq N]

/-- The index of degree one: `(Fin m₀ ⊕ Unit ⊕ Fin m₁) ⊕ N`. -/
abbrev Ix1 (m0 m1 : ℕ) (N : Type) : Type := (Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N

/-- The index of degree two: `(Fin m₁ ⊕ Unit ⊕ Fin m₂) ⊕ N`. -/
abbrev Ix2 (m1 m2 : ℕ) (N : Type) : Type := (Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ N

/-- A retained model of `X` with bases in the full-condition shape. -/
abbrev AdaptedModel (X : GCx A) (m0 m1 m2 : ℕ) (N : Type) : Type 1 :=
  RetainedModel X (Fin m0) (Ix1 m0 m1 N) (Ix2 m1 m2 N) (Fin m2)

/-- The matrix of `d⁰` of the model. Kind: definition. -/
def adaptedD0 (RM : AdaptedModel X m0 m1 m2 N) : Matrix (Ix1 m0 m1 N) (Fin m0) A :=
  matIn RM.b.e0 RM.b.e1 (RM.Y.d 0 1 (by norm_num))

/-- The matrix of `d¹` of the model. Kind: definition. -/
def adaptedD1 (RM : AdaptedModel X m0 m1 m2 N) : Matrix (Ix2 m1 m2 N) (Ix1 m0 m1 N) A :=
  matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num))

/-- The matrix of `d²` of the model. Kind: definition. -/
def adaptedD2 (RM : AdaptedModel X m0 m1 m2 N) : Matrix (Fin m2) (Ix2 m1 m2 N) A :=
  matIn RM.b.e2 RM.b.e3 (RM.Y.d 2 3 (by norm_num))

/-- `d¹ d⁰ = 0` on the model. Kind: PROVED. -/
theorem adapted_d10 (RM : AdaptedModel X m0 m1 m2 N) : adaptedD1 RM * adaptedD0 RM = 0 := by
  unfold adaptedD1 adaptedD0
  rw [matIn_comp]
  have e : (RM.Y.d 1 2 (by norm_num)) ∘ₗ (RM.Y.d 0 1 (by norm_num)) = 0 :=
    LinearMap.ext fun y => RM.Y.d_d 0 1 2 (by norm_num) (by norm_num) y
  rw [e, matIn_zero]

/-- `d² d¹ = 0` on the model. Kind: PROVED. -/
theorem adapted_d21 (RM : AdaptedModel X m0 m1 m2 N) : adaptedD2 RM * adaptedD1 RM = 0 := by
  unfold adaptedD2 adaptedD1
  rw [matIn_comp]
  have e : (RM.Y.d 2 3 (by norm_num)) ∘ₗ (RM.Y.d 1 2 (by norm_num)) = 0 :=
    LinearMap.ext fun y => RM.Y.d_d 1 2 3 (by norm_num) (by norm_num) y
  rw [e, matIn_zero]

/-- The transported class `p(x)` in coordinates. Kind: definition. -/
def adaptedZ (RM : AdaptedModel X m0 m1 m2 N) (x : X.X 1) : Ix1 m0 m1 N → A :=
  RM.b.e1 (RM.R.p.f 1 1 rfl x)

/-- The transported class of a cycle is a cycle (tex 4436–4440). Kind: PROVED. -/
theorem adapted_hz (RM : AdaptedModel X m0 m1 m2 N) (x : X.X 1)
    (hx : X.d 1 2 (by norm_num) x = 0) : adaptedD1 RM *ᵥ adaptedZ RM x = 0 := by
  unfold adaptedD1 adaptedZ
  rw [ZInQ.Manuscript.MsEq35.matIn_mulVec]
  have hc := RM.R.p.comm 1 2 1 2 rfl (by norm_num) (by norm_num) rfl x
  rw [← hc, hx, map_zero, map_zero]

/-- The transported functional of a closed functional is closed (tex 4436–4440). Kind: PROVED. -/
theorem adapted_hlam (RM : AdaptedModel X m0 m1 m2 N) (lam : X.X 2 →ₗ[A] A)
    (hlam : lam ∘ₗ X.d 1 2 rfl = 0) : transportRowG RM lam ᵥ* adaptedD1 RM = 0 :=
  transportRowG_closed RM lam hlam

end Adapted

/-! ### Stage family models from retained models -/

section Source

/-- The ring map `(StageRing i)[G] → A_i[G]`. Kind: definition. -/
abbrev famToStageA (i b : ℕ) : FamRing i b →+* MonoidAlgebra (StageA i) (SignGroup b) :=
  (famRingEquiv i b).toRingHom

/-- **A retained family source** (tex 4391–4451, 5394–5398): at every stage `i` a complex `X i`
over `(StageRing i)[G]`, a set `G` of stages, and at every stage of `G` a retained model of
`X i` in the full-condition shape (ranks `m₀`, `m₀ + 1 + m₁ + |N|`, `m₁ + 1 + m₂ + |N|`, `m₂`), a
cycle `x i` and a closed functional `λ i` of the genuine complex. Kind: definition (data). -/
structure RetainedFamilySource (b : ℕ) (N : Type) [Fintype N] [DecidableEq N] : Type 1 where
  X : ∀ i, GCx (FamRing i b)
  G : Set ℕ
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  RM : ∀ i, i ∈ G → AdaptedModel (X i) m0 m1 m2 N
  x : ∀ i, ((X i).X 1 : Type)
  hx : ∀ i, (X i).d 1 2 (by norm_num) (x i) = 0
  lam : ∀ i, (X i).X 2 →ₗ[FamRing i b] FamRing i b
  hlam : ∀ i, lam i ∘ₗ (X i).d 1 2 rfl = 0

namespace RetainedFamilySource

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (Sr : RetainedFamilySource b N)

open scoped Classical in
/-- The stage matrix of `d⁰` carried to `A_i[G]` (zero off `G`). Kind: definition. -/
def d0 (i : ℕ) : Matrix (Ix1 Sr.m0 Sr.m1 N) (Fin Sr.m0) (MonoidAlgebra (StageA i) (SignGroup b)) :=
  if h : i ∈ Sr.G then (adaptedD0 (Sr.RM i h)).map (famToStageA i b) else 0

open scoped Classical in
/-- The stage matrix of `d¹` carried to `A_i[G]` (zero off `G`). Kind: definition. -/
def d1 (i : ℕ) :
    Matrix (Ix2 Sr.m1 Sr.m2 N) (Ix1 Sr.m0 Sr.m1 N) (MonoidAlgebra (StageA i) (SignGroup b)) :=
  if h : i ∈ Sr.G then (adaptedD1 (Sr.RM i h)).map (famToStageA i b) else 0

open scoped Classical in
/-- The stage matrix of `d²` carried to `A_i[G]` (zero off `G`). Kind: definition. -/
def d2 (i : ℕ) : Matrix (Fin Sr.m2) (Ix2 Sr.m1 Sr.m2 N) (MonoidAlgebra (StageA i) (SignGroup b)) :=
  if h : i ∈ Sr.G then (adaptedD2 (Sr.RM i h)).map (famToStageA i b) else 0

open scoped Classical in
/-- The transported stage class carried to `A_i[G]` (zero off `G`). Kind: definition. -/
def z (i : ℕ) : Ix1 Sr.m0 Sr.m1 N → MonoidAlgebra (StageA i) (SignGroup b) :=
  if h : i ∈ Sr.G then famToStageA i b ∘ adaptedZ (Sr.RM i h) (Sr.x i) else 0

open scoped Classical in
/-- The transported stage functional carried to `A_i[G]` (zero off `G`). Kind: definition. -/
def row (i : ℕ) : Ix2 Sr.m1 Sr.m2 N → MonoidAlgebra (StageA i) (SignGroup b) :=
  if h : i ∈ Sr.G then famToStageA i b ∘ transportRowG (Sr.RM i h) (Sr.lam i) else 0

theorem d10 (i : ℕ) : Sr.d1 i * Sr.d0 i = 0 := by
  unfold d1 d0
  split_ifs with h
  · rw [← Matrix.map_mul, adapted_d10, Matrix.map_zero _ (map_zero _)]
  · simp

theorem d21 (i : ℕ) : Sr.d2 i * Sr.d1 i = 0 := by
  unfold d2 d1
  split_ifs with h
  · rw [← Matrix.map_mul, adapted_d21, Matrix.map_zero _ (map_zero _)]
  · simp

theorem hz (i : ℕ) : Sr.d1 i *ᵥ Sr.z i = 0 := by
  unfold d1 z
  split_ifs with h
  · funext a
    rw [← RingHom.map_mulVec, adapted_hz (Sr.RM i h) (Sr.x i) (Sr.hx i)]
    simp
  · simp

theorem hrow (i : ℕ) : Sr.row i ᵥ* Sr.d1 i = 0 := by
  unfold row d1
  split_ifs with h
  · funext a
    rw [← RingHom.map_vecMul, adapted_hlam (Sr.RM i h) (Sr.lam i) (Sr.hlam i)]
    simp
  · simp

/-- **The stage family models of a retained source** (tex 4401–4451, 5394–5398): the stage
matrices are those of the retained models carried to `A_i[G]`, in the full-condition shape, with
the transported class and functional; zero off the set of stages (which the nonprincipal
ultrafilter does not see). Kind: definition. -/
def models : FamModels b where
  m0 := Sr.m0
  m1 := Sr.m1
  m2 := Sr.m2
  N := N
  c0 i := (Sr.d0 i).toRows₁
  Y i := (Sr.d0 i).toRows₂
  P i := (Sr.d1 i).toBlocks₁₁
  Q i := (Sr.d1 i).toBlocks₁₂
  T i := (Sr.d1 i).toBlocks₂₁
  B i := (Sr.d1 i).toBlocks₂₂
  U i := (Sr.d2 i).toCols₁
  V i := (Sr.d2 i).toCols₂
  c1_c0 i := by rw [Matrix.fromBlocks_toBlocks, Matrix.fromRows_toRows]; exact Sr.d10 i
  c2_c1 i := by rw [Matrix.fromBlocks_toBlocks, Matrix.fromCols_toCols]; exact Sr.d21 i
  z i := Sr.z i
  hz i := by rw [Matrix.fromBlocks_toBlocks]; exact Sr.hz i
  lam i := Sr.row i
  hlam i := by rw [Matrix.fromBlocks_toBlocks]; exact Sr.hrow i

/-- At a stage of `G` the stage model's `d¹` is the retained model's `d¹` carried to `A_i[G]`.
Kind: PROVED. -/
theorem models_d1 (i : ℕ) (h : i ∈ Sr.G) :
    Matrix.fromBlocks (Sr.models.P i) (Sr.models.Q i) (Sr.models.T i) (Sr.models.B i) =
      (adaptedD1 (Sr.RM i h)).map (famToStageA i b) := by
  change Matrix.fromBlocks (Sr.d1 i).toBlocks₁₁ (Sr.d1 i).toBlocks₁₂ (Sr.d1 i).toBlocks₂₁
    (Sr.d1 i).toBlocks₂₂ = _
  rw [Matrix.fromBlocks_toBlocks]
  unfold d1
  simp [h]

end RetainedFamilySource

end Source

end ZInQ.Contrib.OneProof.Ms2Retained

/-! ### The clearing leaf with the stage family models pinned to retained models -/

namespace ZInQ.Contrib.OneProof.Ms2Retained

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces Places)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsRetarget (ClearingModelS ClearingLeafS)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famCxU SquaresFixedAbove2N)

section Pinned

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The source's complexes are the family stage complexes** (tex 2728–2729, 3430–3440,
3470–3498): there are an address `x`, a family moving character `Ψ`, a staged presentation `P`
over `C`, the square roots `√q*` at every stage with the common local squareclasses at `2N`, and a
support set `T` such that at every stage `i` the source's complex is `famCxU P i … T`.
Kind: definition (a proposition). -/
def IsFamCxUSource {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {N : Type} [Fintype N]
    [DecidableEq N] (src : RetainedFamilySource F.b N) : Prop :=
  ∃ (x : Addr F.b) (Ψ : FamilyMovingCharacter C.K ℓ F.Q) (P : StagedPresentation C D F x Ψ)
    (sq : ∀ i, F.Q → CoefModules.KS C.K (P.S₀ i))
    (hsq : ∀ i (q : F.Q), sq i q ^ 2 =
      algebraMap C.K (CoefModules.KS C.K (P.S₀ i)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ i (q : F.Q), sq i q ≠ 0) (hfix : ∀ i, SquaresFixedAbove2N P i (sq i))
    (T : Finset P.ι), ∀ i, src.X i = famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T

variable {W : WData ℓ}

/-- **The stagewise clearing data with the stage family models pinned to retained models**
(Lemma 9.1 at the family level, tex 4391–4451, 4444–4448, 5394–5398; Lemma 9.7 and
Proposition 9.8, tex 5208–5645): the data `ClearingModelS` together with a retained family source
whose complexes are the family stage complexes `famCxU` (`hX`), and the clause that the stage
family models of the data ARE the models computed from the source's retained models (`hMst`).
The stage matrices, class and functional are therefore not free: they are the matrices of actual
retained models of the actual family stage complexes in a basis of the full-condition shape, with
the transported actual stage class and functional. Kind: definition (data). -/
structure ClearingModelSR (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  base : ClearingModelS pkg hF dK hK cE tK
  src : RetainedFamilySource F.b (NewPlaces pkg.C.K base.S base.S')
  hX : IsFamCxUSource (C := pkg.C) (D := W.toRCData) src
  hMst : base.Mst = src.models

/-- **The stagewise clearing leaf with pinned stage models** (tex 5208–5645). Kind: definition. -/
def ClearingLeafSR (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (ClearingModelSR pkg hF dK hK cE tK)

/-- The pinned leaf gives the stagewise leaf. Kind: PROVED. -/
theorem ClearingLeafSR.toLeafS {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafSR pkg cE) : ClearingLeafS pkg cE := by
  obtain ⟨dK, hK, tK, hF⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hFam => ⟨(hF Co Ce F hFam).some.base⟩⟩

/-- **The pinned leaf and height-one regularity give the clearing target** (tex 5487–5645).
Kind: PROVED. -/
theorem ClearingLeafSR.toTarget {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafSR pkg cE) (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  h.toLeafS.toTarget h1

end Pinned

end ZInQ.Contrib.OneProof.Ms2Retained
