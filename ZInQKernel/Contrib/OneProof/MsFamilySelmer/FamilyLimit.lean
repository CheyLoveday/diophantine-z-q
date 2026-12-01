import ZInQKernel.Contrib.OneProof.MsFamilySelmer.GroupRingLimit
import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FrobLimit

/-!
# The retained family model as the inner limit of stage family models, its class and functional

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-inner-limit` (tex 4401–4451: "For one fixed
active support and binary family, retain a tuple whose model ranks are bounded over the finite
coefficient stages. One fixed nonprincipal ultrafilter gives a diagram over `Λ` at all coefficient
precisions, preserving its matrix identities"), tex 5394–5398 ("The lift is made over `R = Λ[G]`
before passing to `𝒪[G]`. Let `C` be the retained finite free family model. Its augmentation `C₀`
is the actual scalar cochain model, by the retained coefficient-change maps"), and Proposition
`ex:limits-fixed-field-clearing` (tex 5514–5516: "Transport the actual cycle `z` and the closed
functional `μ = 2^a λ_z` to the remaining complex").

The clearing model of the manuscript is not a model of a Galois complex over `𝒪[G]` on one support
(the moving characters have moving ramification, tex 2740–2742); it is the ultralimit of retained
stage models over `A_i[G]`. This file builds that limit and its class and functional:

* `StageModels R` (definition): full-condition pre-cancellation models over rings `R i`, one per
  stage, with one shape (ranks `m₀, m₁, m₂` and new index `N`), each with its cycle `z i` and closed
  functional `λ i` (the retained class and functional of the stage, tex 5514–5516);
* `StageModels.stage`, `StageModels.prod` (definitions): the stage complexes and their product
  over `∀ i, R i`; `StageModels.limit L` (definition): the image under a ring hom `L` out of the
  product (the ultralimit `ulimGA U hU` for `R i = A_i[G]`, `ulimA U hU` for `R i = A_i`);
* **`StageModels.limitCycle`, `StageModels.limit_hz`, `StageModels.limitRow`,
  `StageModels.limit_hlam`** (definitions, PROVED): the class `z = lim z_i` and the functional
  `λ = lim λ_i` of the limit model are a cycle and a closed row;
* `StageModels.map f` (definition): the stagewise change of coefficients; **`StageModels.limit_map`**
  (PROVED): if `g ∘ L = L' ∘ ∏ f_i`, the coefficient change of the limit is the limit of the
  coefficient changes, with the same class and functional (`limitCycle_map`, `limitRow_map`);
* **`signEval_limit`** (PROVED): for stage family models over `A_i[G]` and any sign character `χ`,
  the sign specialisation of the family limit model is the scalar inner limit of the specialised
  stage models, with the specialised class and functional (`signEval_limitCycle`,
  `signEval_limitRow`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFamilySelmer

open Matrix Filter
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.Limits (StageA Lambda)
open ZInQ.Manuscript.RC.Determinant (signEval)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA ulimA signEval_ulimGA)
open scoped PowerSeries.WithPiTopology

/-- **Stage models of one shape, with their class and functional** (tex 4401–4451, 5394–5398,
5514–5516): at each stage `i` a full-condition pre-cancellation model over `R i` (new summands
`N` in degrees one and two), a cycle `z i` of `d¹` and a closed row `λ i`. Kind: definition. -/
structure StageModels (R : ℕ → Type) [∀ i, CommRing (R i)] where
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  N : Type
  [fN : Fintype N]
  [dN : DecidableEq N]
  c0 : ∀ i, Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0) (R i)
  Y : ∀ i, Matrix N (Fin m0) (R i)
  P : ∀ i, Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) (R i)
  Q : ∀ i, Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) N (R i)
  T : ∀ i, Matrix N (Fin m0 ⊕ Unit ⊕ Fin m1) (R i)
  B : ∀ i, Matrix N N (R i)
  U : ∀ i, Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) (R i)
  V : ∀ i, Matrix (Fin m2) N (R i)
  c1_c0 : ∀ i, Matrix.fromBlocks (P i) (Q i) (T i) (B i) * (c0 i).fromRows (Y i) = 0
  c2_c1 : ∀ i, (U i).fromCols (V i) * Matrix.fromBlocks (P i) (Q i) (T i) (B i) = 0
  /-- the retained class of the stage -/
  z : ∀ i, (Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N → R i
  hz : ∀ i, Matrix.fromBlocks (P i) (Q i) (T i) (B i) *ᵥ z i = 0
  /-- the retained closed functional of the stage -/
  lam : ∀ i, (Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ N → R i
  hlam : ∀ i, lam i ᵥ* Matrix.fromBlocks (P i) (Q i) (T i) (B i) = 0

attribute [instance] StageModels.fN StageModels.dN

namespace StageModels

variable {R : ℕ → Type} [∀ i, CommRing (R i)] (M : StageModels R)

/-- The stage model at the stage `i`. Kind: definition. -/
def stage (i : ℕ) : FullPreComplex (R i) where
  m0 := M.m0
  m1 := M.m1
  m2 := M.m2
  N := M.N
  c0 := M.c0 i
  Y := M.Y i
  P := M.P i
  Q := M.Q i
  T := M.T i
  B := M.B i
  U := M.U i
  V := M.V i
  c1_c0 := M.c1_c0 i
  c2_c1 := M.c2_c1 i

/-- Entrywise packing of a stage family of matrices over the product ring. -/
def pack {m n : Type} (A : ∀ i, Matrix m n (R i)) : Matrix m n (∀ i, R i) :=
  Matrix.of fun a b i => A i a b

theorem pack_map_eval {m n : Type} (A : ∀ i, Matrix m n (R i)) (i : ℕ) :
    (pack A).map (Pi.evalRingHom R i) = A i := rfl

/-- A matrix over the product ring is zero when all its stage evaluations are. -/
theorem eq_zero_of_eval {m n : Type} (A : Matrix m n (∀ i, R i))
    (h : ∀ i, A.map (Pi.evalRingHom R i) = 0) : A = 0 := by
  refine Matrix.ext fun a b => funext fun i => ?_
  exact congrFun (congrFun (h i) a) b

/-- **The product of the stage models** over `∀ i, R i`. Kind: definition. -/
def prod : FullPreComplex (∀ i, R i) where
  m0 := M.m0
  m1 := M.m1
  m2 := M.m2
  N := M.N
  c0 := pack M.c0
  Y := pack M.Y
  P := pack M.P
  Q := pack M.Q
  T := pack M.T
  B := pack M.B
  U := pack M.U
  V := pack M.V
  c1_c0 := eq_zero_of_eval _ fun i => by
    rw [Matrix.map_mul, Matrix.fromBlocks_map, Matrix.fromRows_map]
    exact M.c1_c0 i
  c2_c1 := eq_zero_of_eval _ fun i => by
    rw [Matrix.map_mul, Matrix.fromBlocks_map, Matrix.fromCols_map]
    exact M.c2_c1 i

/-- **The limit model**: the image of the product under a ring hom `L` out of the product (the
inner limit, tex 4441–4451). Kind: definition. -/
def limit {R' : Type} [CommRing R'] (L : (∀ i, R i) →+* R') : FullPreComplex R' :=
  M.prod.map L

/-- **The class of the limit model**: `z = lim z_i` (tex 5514–5516). Kind: definition. -/
def limitCycle {R' : Type} [CommRing R'] (L : (∀ i, R i) →+* R') :
    (M.limit L).D1 ⊕ (M.limit L).N → R' :=
  fun a => L (fun i => M.z i a)

/-- **The functional of the limit model**: `λ = lim λ_i` (tex 5514–5516). Kind: definition. -/
def limitRow {R' : Type} [CommRing R'] (L : (∀ i, R i) →+* R') :
    (M.limit L).D2 ⊕ (M.limit L).N → R' :=
  fun a => L (fun i => M.lam i a)

theorem prod_d1_apply (a : M.prod.D2 ⊕ M.prod.N) (b : M.prod.D1 ⊕ M.prod.N) (i : ℕ) :
    M.prod.toFour.d1 a b i = Matrix.fromBlocks (M.P i) (M.Q i) (M.T i) (M.B i) a b := by
  rcases a with a | a <;> rcases b with b | b <;> rfl

theorem limit_d1_apply {R' : Type} [CommRing R'] (L : (∀ i, R i) →+* R')
    (a : (M.limit L).D2 ⊕ (M.limit L).N) (b : (M.limit L).D1 ⊕ (M.limit L).N) :
    (M.limit L).toFour.d1 a b = L (M.prod.toFour.d1 a b) := by
  rcases a with a | a <;> rcases b with b | b <;> rfl

/-- **The limit class is a cycle** (PROVED: the stage identities hold in the product ring and are
carried by the ring hom). -/
theorem limit_hz {R' : Type} [CommRing R'] (L : (∀ i, R i) →+* R') :
    (M.limit L).toFour.d1 *ᵥ M.limitCycle L = 0 := by
  funext a
  have h0 : ∑ b, M.prod.toFour.d1 a b * (fun i => M.z i b) = 0 := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, Pi.zero_apply]
    have h := congrFun (M.hz i) a
    simp only [Matrix.mulVec, dotProduct] at h
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
    exact congrArg (· * M.z i x) (prod_d1_apply M a x i)
  simp only [Matrix.mulVec, dotProduct, limit_d1_apply, limitCycle, Pi.zero_apply]
  simp_rw [← map_mul, ← map_sum]
  exact (congrArg L h0).trans (map_zero L)

/-- **The limit functional is closed** (PROVED). -/
theorem limit_hlam {R' : Type} [CommRing R'] (L : (∀ i, R i) →+* R') :
    M.limitRow L ᵥ* (M.limit L).toFour.d1 = 0 := by
  funext b
  have h0 : ∑ a, (fun i => M.lam i a) * M.prod.toFour.d1 a b = 0 := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, Pi.zero_apply]
    have h := congrFun (M.hlam i) b
    simp only [Matrix.vecMul, dotProduct] at h
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
    exact congrArg (M.lam i x * ·) (prod_d1_apply M x b i)
  simp only [Matrix.vecMul, dotProduct, limit_d1_apply, limitRow, Pi.zero_apply]
  simp_rw [← map_mul, ← map_sum]
  exact (congrArg L h0).trans (map_zero L)

/-! ### Change of coefficients -/

variable {R₂ : ℕ → Type} [∀ i, CommRing (R₂ i)]

/-- **The stagewise change of coefficients** `f i : R i →+* R₂ i`. Kind: definition. -/
def map (f : ∀ i, R i →+* R₂ i) : StageModels R₂ where
  m0 := M.m0
  m1 := M.m1
  m2 := M.m2
  N := M.N
  c0 i := (M.c0 i).map (f i)
  Y i := (M.Y i).map (f i)
  P i := (M.P i).map (f i)
  Q i := (M.Q i).map (f i)
  T i := (M.T i).map (f i)
  B i := (M.B i).map (f i)
  U i := (M.U i).map (f i)
  V i := (M.V i).map (f i)
  c1_c0 i := by
    rw [← Matrix.fromBlocks_map, ← Matrix.fromRows_map, ← Matrix.map_mul, M.c1_c0 i,
      Matrix.map_zero _ (map_zero _)]
  c2_c1 i := by
    rw [← Matrix.fromBlocks_map, ← Matrix.fromCols_map, ← Matrix.map_mul, M.c2_c1 i,
      Matrix.map_zero _ (map_zero _)]
  z i a := f i (M.z i a)
  hz i := by
    have h := congrArg (fun v => (f i) ∘ v) (M.hz i)
    funext a
    have h2 := congrFun h a
    simp only [Function.comp_apply, Pi.zero_apply, map_zero, Matrix.mulVec, dotProduct,
      map_sum, map_mul] at h2 ⊢
    rw [← h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases a with a | a <;> rcases b with b | b <;> rfl
  lam i a := f i (M.lam i a)
  hlam i := by
    have h := congrArg (fun v => (f i) ∘ v) (M.hlam i)
    funext a
    have h2 := congrFun h a
    simp only [Function.comp_apply, Pi.zero_apply, map_zero, Matrix.vecMul, dotProduct,
      map_sum, map_mul] at h2 ⊢
    rw [← h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases a with a | a <;> rcases b with b | b <;> rfl

/-- The product ring hom of a stagewise family. -/
def piMap (f : ∀ i, R i →+* R₂ i) : (∀ i, R i) →+* (∀ i, R₂ i) :=
  RingHom.pi fun i => (f i).comp (Pi.evalRingHom R i)

/-- **The coefficient change of the limit is the limit of the coefficient changes** (PROVED), for
`g ∘ L = L' ∘ ∏ f_i`. -/
theorem limit_map {R' R'' : Type} [CommRing R'] [CommRing R''] (L : (∀ i, R i) →+* R')
    (f : ∀ i, R i →+* R₂ i) (L' : (∀ i, R₂ i) →+* R'') (g : R' →+* R'')
    (hg : ∀ a, g (L a) = L' (piMap f a)) :
    (M.limit L).map g = (M.map f).limit L' := by
  have e : ∀ {m n : Type} (A : ∀ i, Matrix m n (R i)),
      ((pack A).map L).map g = (pack fun i => (A i).map (f i)).map L' := by
    intro m n A
    exact Matrix.ext fun a b => hg _
  simp only [limit, FullPreComplex.map, prod, map, e]

theorem limitCycle_map {R' R'' : Type} [CommRing R'] [CommRing R''] (L : (∀ i, R i) →+* R')
    (f : ∀ i, R i →+* R₂ i) (L' : (∀ i, R₂ i) →+* R'') (g : R' →+* R'')
    (hg : ∀ a, g (L a) = L' (piMap f a)) :
    g ∘ M.limitCycle L = (M.map f).limitCycle L' := funext fun _ => hg _

theorem limitRow_map {R' R'' : Type} [CommRing R'] [CommRing R''] (L : (∀ i, R i) →+* R')
    (f : ∀ i, R i →+* R₂ i) (L' : (∀ i, R₂ i) →+* R'') (g : R' →+* R'')
    (hg : ∀ a, g (L a) = L' (piMap f a)) :
    g ∘ M.limitRow L = (M.map f).limitRow L' := funext fun _ => hg _

end StageModels

/-! ### The sign specialisation of the family limit -/

section Sign

variable {G : Type} [CommGroup G] [Fintype G]
  (M : StageModels fun i => MonoidAlgebra (StageA i) G) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite) (χ : G →* ℤˣ)

/-- **The sign specialisation of the family limit model is the inner limit of the specialised
stage models** (tex 4401–4451, 5394–5398): `(lim C_i) ⊗_χ Λ = lim (C_i ⊗_χ A_i)`. PROVED
(`signEval_ulimGA`). -/
theorem signEval_limit :
    (M.limit (ulimGA U hU)).map (signEval χ).toRingHom =
      (M.map fun i => (signEval (O := StageA i) χ).toRingHom).limit (ulimA U hU) :=
  M.limit_map _ _ _ _ fun a => signEval_ulimGA hU χ a

/-- The specialised class is the limit of the specialised stage classes (PROVED). -/
theorem signEval_limitCycle :
    (signEval χ).toRingHom ∘ M.limitCycle (ulimGA U hU) =
      (M.map fun i => (signEval (O := StageA i) χ).toRingHom).limitCycle (ulimA U hU) :=
  M.limitCycle_map _ _ _ _ fun a => signEval_ulimGA hU χ a

/-- The specialised functional is the limit of the specialised stage functionals (PROVED). -/
theorem signEval_limitRow :
    (signEval χ).toRingHom ∘ M.limitRow (ulimGA U hU) =
      (M.map fun i => (signEval (O := StageA i) χ).toRingHom).limitRow (ulimA U hU) :=
  M.limitRow_map _ _ _ _ fun a => signEval_ulimGA hU χ a

end Sign

end ZInQ.Contrib.OneProof.MsFamilySelmer
