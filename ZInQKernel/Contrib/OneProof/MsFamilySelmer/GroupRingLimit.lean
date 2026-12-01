import ZInQKernel.Contrib.OneProof.RC.Limits.Ultralimit
import ZInQKernel.Contrib.OneProof.RC.Determinant.GroupRingUnits

/-!
# The inner limit over the group ring `Λ[G]`, and its sign specialisation

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451): one fixed
nonprincipal ultrafilter on the coefficient stages gives, from stage data with bounded ranks, a
diagram over `Λ` at all coefficient precisions preserving its matrix identities. With the binary
family the stage coefficient ring is `A_i[G]` (tex 2728, 2758–2770) and the lift is made over
`R = Λ[G]` (tex 5394–5395). This file passes the scalar ultralimit of
`ZInQ.Manuscript.RC.Limits` (`ulim`, `ulimHom`, `stageMap`, `stageIdeal`) to the group ring,
coefficientwise, for an arbitrary finite group `G` (commutative where the determinant or the sign
evaluations need it; the binary family uses `G = Multiplicative (Fin b → ZMod 2)`).

* `coeffLim L`: for any ring hom `L : (∀ i, S i) →+* R`, the coefficientwise map
  `(∀ i, S i[G]) →+* R[G]`; multiplicativity is the finite convolution formula over `G`.
* `ulimG U`: the coefficientwise ultralimit `(ℕ → Λ[G]) →+* Λ[G]` of a sequence of lifts
  (`coeffLim (ulimHom U)`), the group-ring form of the repo's `ulimHom`.
* `ulimA U hU : (∀ i, A_i) →+* Λ` and `ulimGA U hU : (∀ i, A_i[G]) →+* Λ[G]`: the same limit
  taken directly on the stage data through chosen lifts; `ulim_eq_ulimA`, `ulimG_eq_ulimGA`:
  any `U`-eventual lifts give the same limit (independence of lifts, from
  `ulim_eq_ulim_of_sub_mem` and `ker_stageMap`).
* Stage reduction, exactly what the scalar API gives (`eventually_sub_ulim_mem`,
  `ulim_eq_iff_forall_eventually_sub_mem`): at every fixed precision `n`, the reductions of the
  lifts agree with the reduction of the limit for `U`-many stages (`ulimA_spec`, `ulimGA_spec`,
  `stageMap_ulimHom_spec`), the limit is the unique such element (`eq_ulimA_of_spec`,
  `eq_ulimGA_of_spec`), and compatible data `a i = stageMap i x` have limit `x`
  (`ulimA_eq_of_eventually`, `ulimGA_eq_of_eventually`). No diagonal statement
  `stageMap i (limit) = a i` is claimed: it is not given by the scalar API and fails for
  incompatible data.
* Matrices (`matLim`, `scalarMatLim`, `ulimMatG`): products, sums, identity and determinants
  commute with the limit.
* Sign evaluations (`signEval`, `aug` of `RC.Determinant.GroupRingUnits`): the sign evaluation of
  the limit is the scalar limit of the sign evaluations (`signEval_ulimG`, `signEval_ulimGA`,
  `aug_ulimG`, `aug_ulimGA`, and entrywise for matrices); the trivial character evaluates as
  the augmentation (`signEval_one_eq_aug`), which is the address `x = 0` case.
* Local blocks (tex 5455–5463): stage matrices `Φ mod A_i - q` (or lifts equal to, or reducing
  to, `Φ - q`) for `U`-many stages have limit `Φ - q` (`localBlock_limit`, `localBlock_ulimMat`,
  `localBlock_ulimMat_of_stage`).

DEPARTURE (scope): only the ring-hom and matrix-identity part of the lemma is formalised here;
the retained homotopy inverses pass to the limit through `matLim_mul`/`matLim_one` applied to
their defining identities, and are not packaged separately. The sign characters are arbitrary
monoid homs `G →* ℤˣ`; the address characters of the binary family are instances.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit

open Filter Matrix
open scoped PowerSeries.WithPiTopology
open ZInQ.Manuscript.RC.Limits

section Generic

variable {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)] {R : Type*} [CommRing R]
  {G : Type*} [Group G] [Fintype G]

omit [Group G] [Fintype G] in
/-- Extensionality through the coefficients. -/
theorem ext_coeff {T : Type*} [Semiring T] {x y : MonoidAlgebra T G}
    (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  MonoidAlgebra.coeff_inj.1 (Finsupp.ext h)

/-- The convolution formula over a finite group. -/
theorem coeff_mul_fintype {T : Type*} [Semiring T] (x y : MonoidAlgebra T G) (g : G) :
    (x * y).coeff g = ∑ h : G, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]

/-- The underlying function of `coeffLim`. -/
def coeffLimFun (L : (∀ i, S i) →+* R) (a : ∀ i, MonoidAlgebra (S i) G) : MonoidAlgebra R G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => L (fun i => (a i).coeff g))

omit [Group G] in
/-- Coefficients of `coeffLimFun`. -/
theorem coeff_coeffLimFun (L : (∀ i, S i) →+* R) (a : ∀ i, MonoidAlgebra (S i) G) (g : G) :
    (coeffLimFun L a).coeff g = L (fun i => (a i).coeff g) := by
  simp [coeffLimFun]

/-- **The coefficientwise limit** `(∀ i, S i[G]) →+* R[G]` of a ring hom on the product of the
coefficient rings (tex 4444–4448, over the group ring of tex 5394–5395). Kind: definition. -/
def coeffLim (L : (∀ i, S i) →+* R) : (∀ i, MonoidAlgebra (S i) G) →+* MonoidAlgebra R G where
  toFun := coeffLimFun L
  map_one' := by
    classical
    refine ext_coeff fun g => ?_
    rw [coeff_coeffLimFun]
    by_cases h : (1 : G) = g
    · have : (fun i => ((1 : ∀ i, MonoidAlgebra (S i) G) i).coeff g) = 1 := by
        funext i
        simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, h]
      rw [this, map_one]
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, h]
    · have : (fun i => ((1 : ∀ i, MonoidAlgebra (S i) G) i).coeff g) = 0 := by
        funext i
        simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, h]
      rw [this, map_zero]
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, h]
  map_mul' a b := by
    refine ext_coeff fun g => ?_
    rw [coeff_mul_fintype, coeff_coeffLimFun]
    have : (fun i => ((a * b) i).coeff g) =
        ∑ h : G, (fun i => (a i).coeff h) * (fun i => (b i).coeff (h⁻¹ * g)) := by
      funext i
      rw [Pi.mul_apply, coeff_mul_fintype, Finset.sum_apply]
      rfl
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_mul, coeff_coeffLimFun, coeff_coeffLimFun]
  map_zero' := by
    refine ext_coeff fun g => ?_
    rw [coeff_coeffLimFun, MonoidAlgebra.coeff_zero]
    exact map_zero L
  map_add' a b := by
    refine ext_coeff fun g => ?_
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_coeffLimFun, coeff_coeffLimFun,
      coeff_coeffLimFun, ← map_add]
    rfl

/-- Coefficients of `coeffLim`. -/
@[simp]
theorem coeff_coeffLim (L : (∀ i, S i) →+* R) (a : ∀ i, MonoidAlgebra (S i) G) (g : G) :
    (coeffLim L a).coeff g = L (fun i => (a i).coeff g) :=
  coeff_coeffLimFun L a g

end Generic


section GenericEval

variable {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)] {R : Type*} [CommRing R]
  {G : Type*} [Group G] [Fintype G]

/-- An evaluation given by fixed integer weights on the group commutes with `coeffLim`. -/
theorem coeffLim_eval_of_sum (L : (∀ i, S i) →+* R) (c : G → ℤ)
    (φ : ∀ i, MonoidAlgebra (S i) G → S i) (ψ : MonoidAlgebra R G → R)
    (hφ : ∀ i y, φ i y = ∑ g, y.coeff g * (c g : S i))
    (hψ : ∀ y, ψ y = ∑ g, y.coeff g * (c g : R)) (a : ∀ i, MonoidAlgebra (S i) G) :
    ψ (coeffLim L a) = L (fun i => φ i (a i)) := by
  have : (fun i => φ i (a i)) = ∑ g, (fun i => (a i).coeff g) * ((c g : ℤ) : ∀ i, S i) := by
    funext i
    rw [hφ, Finset.sum_apply]
    rfl
  rw [hψ, this, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, map_intCast, coeff_coeffLim]

end GenericEval

section Matrices

variable {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)] {R : Type*} [CommRing R]
  {G : Type*} [Group G] [Fintype G] {m n k : Type*}

/-- Entrywise `coeffLim` of a family of group-ring matrices. -/
def matLim (L : (∀ i, S i) →+* R) (A : ∀ i, Matrix m n (MonoidAlgebra (S i) G)) :
    Matrix m n (MonoidAlgebra R G) :=
  Matrix.of fun a b => coeffLim L (fun i => A i a b)

/-- Entrywise limit of a family of scalar matrices. -/
def scalarMatLim (L : (∀ i, S i) →+* R) (A : ∀ i, Matrix m n (S i)) : Matrix m n R :=
  Matrix.of fun a b => L (fun i => A i a b)

omit [Group G] [Fintype G] in
theorem scalarMatLim_apply (L : (∀ i, S i) →+* R) (A : ∀ i, Matrix m n (S i)) (a : m) (b : n) :
    scalarMatLim L A a b = L (fun i => A i a b) := rfl

/-- Entries of `matLim`. -/
theorem matLim_apply (L : (∀ i, S i) →+* R) (A : ∀ i, Matrix m n (MonoidAlgebra (S i) G))
    (a : m) (b : n) : matLim L A a b = coeffLim L (fun i => A i a b) := rfl

/-- `matLim` is the entrywise image of the product-ring matrix. -/
theorem matLim_eq_mapMatrix (L : (∀ i, S i) →+* R) (A : ∀ i, Matrix m n (MonoidAlgebra (S i) G)) :
    matLim L A = (Matrix.of fun a b i => A i a b).map (coeffLim L) := rfl

/-- Products of matrices pass to the limit (finite inner index). -/
theorem matLim_mul [Fintype k] (L : (∀ i, S i) →+* R)
    (A : ∀ i, Matrix m k (MonoidAlgebra (S i) G)) (B : ∀ i, Matrix k n (MonoidAlgebra (S i) G)) :
    matLim L (fun i => A i * B i) = matLim L A * matLim L B := by
  refine Matrix.ext fun a b => ?_
  rw [matLim_apply, Matrix.mul_apply]
  have : (fun i => (A i * B i) a b) = ∑ c, (fun i => A i a c) * (fun i => B i c b) := by
    funext i
    rw [Matrix.mul_apply, Finset.sum_apply]
    rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]
  rfl

/-- Sums pass to the limit. -/
theorem matLim_add (L : (∀ i, S i) →+* R) (A B : ∀ i, Matrix m n (MonoidAlgebra (S i) G)) :
    matLim L (fun i => A i + B i) = matLim L A + matLim L B := by
  refine Matrix.ext fun a b => ?_
  exact map_add (coeffLim L) (fun i => A i a b) (fun i => B i a b)

/-- Differences pass to the limit. -/
theorem matLim_sub (L : (∀ i, S i) →+* R) (A B : ∀ i, Matrix m n (MonoidAlgebra (S i) G)) :
    matLim L (fun i => A i - B i) = matLim L A - matLim L B := by
  refine Matrix.ext fun a b => ?_
  exact map_sub (coeffLim L) (fun i => A i a b) (fun i => B i a b)

/-- The identity passes to the limit. -/
theorem matLim_one [DecidableEq n] (L : (∀ i, S i) →+* R) :
    matLim L (fun _ => (1 : Matrix n n (MonoidAlgebra (S _) G))) = 1 := by
  refine Matrix.ext fun a b => ?_
  rw [matLim_apply]
  by_cases h : a = b
  · subst h
    have : (fun i => (1 : Matrix n n (MonoidAlgebra (S i) G)) a a) = 1 := by
      funext i
      simp
    rw [this, map_one, Matrix.one_apply_eq]
  · have : (fun i => (1 : Matrix n n (MonoidAlgebra (S i) G)) a b) = 0 := by
      funext i
      simp [Matrix.one_apply_ne h]
    rw [this, map_zero, Matrix.one_apply_ne h]

/-- Products of scalar matrices pass to the limit. -/
theorem scalarMatLim_mul [Fintype k] (L : (∀ i, S i) →+* R)
    (A : ∀ i, Matrix m k (S i)) (B : ∀ i, Matrix k n (S i)) :
    scalarMatLim L (fun i => A i * B i) = scalarMatLim L A * scalarMatLim L B := by
  refine Matrix.ext fun a b => ?_
  rw [scalarMatLim_apply, Matrix.mul_apply]
  have : (fun i => (A i * B i) a b) = ∑ c, (fun i => A i a c) * (fun i => B i c b) := by
    funext i
    rw [Matrix.mul_apply, Finset.sum_apply]
    rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]
  rfl

/-- Determinants of scalar matrices pass to the limit. -/
theorem scalarMatLim_det [Fintype n] [DecidableEq n] (L : (∀ i, S i) →+* R)
    (A : ∀ i, Matrix n n (S i)) :
    (scalarMatLim L A).det = L (fun i => (A i).det) := by
  have hM : (fun i => (A i).det) = (Matrix.of fun a b i => A i a b).det := by
    funext i
    have := (Pi.evalRingHom S i).map_det (Matrix.of fun a b i => A i a b)
    rw [Pi.evalRingHom_apply] at this
    rw [this]
    rfl
  rw [hM, L.map_det]
  rfl

/-- Entrywise evaluation of the limit matrix, for an evaluation commuting with `coeffLim`. -/
theorem matLim_map_eval (L : (∀ i, S i) →+* R) (φ : ∀ i, MonoidAlgebra (S i) G → S i)
    (ψ : MonoidAlgebra R G → R)
    (h : ∀ a : ∀ i, MonoidAlgebra (S i) G, ψ (coeffLim L a) = L (fun i => φ i (a i)))
    (A : ∀ i, Matrix m n (MonoidAlgebra (S i) G)) :
    (matLim L A).map ψ = scalarMatLim L (fun i => (A i).map (φ i)) := by
  refine Matrix.ext fun a b => ?_
  exact h (fun i => A i a b)

end Matrices

section Det

variable {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)] {R : Type*} [CommRing R]
  {G : Type*} [CommGroup G] [Fintype G] {n : Type*} [Fintype n] [DecidableEq n]

/-- Determinants over the group ring pass to the limit. -/
theorem matLim_det (L : (∀ i, S i) →+* R) (A : ∀ i, Matrix n n (MonoidAlgebra (S i) G)) :
    (matLim L A).det = coeffLim L (fun i => (A i).det) := by
  let M : Matrix n n (∀ i, MonoidAlgebra (S i) G) := Matrix.of fun a b i => A i a b
  have hM : (fun i => (A i).det) = M.det := by
    funext i
    have := (Pi.evalRingHom (fun i => MonoidAlgebra (S i) G) i).map_det M
    rw [Pi.evalRingHom_apply] at this
    rw [this]
    rfl
  rw [hM, RingHom.map_det]
  rfl

end Det


section Stage

/-- A chosen lift `A_i → Λ` along the surjection `stageMap i`. -/
def liftA (i : ℕ) : StageA i → Lambda :=
  Function.surjInv (stageMap_surjective i)

/-- `liftA` is a section of `stageMap`. -/
theorem stageMap_liftA (i : ℕ) (a : StageA i) : stageMap i (liftA i a) = a :=
  Function.surjInv_eq (stageMap_surjective i) a

variable {U : Ultrafilter ℕ}

/-- Lifts with the same stage reductions for `U`-many stages have the same ultralimit. -/
theorem ulim_eq_ulim_of_stageMap (hU : (U : Filter ℕ) ≤ cofinite) {x y : ℕ → Lambda}
    (h : ∀ᶠ i in (U : Filter ℕ), stageMap i (x i) = stageMap i (y i)) :
    ulim U x = ulim U y :=
  ulim_eq_ulim_of_sub_mem stageIdeal_tendsToZero hU (h.mono fun i hi => by
    rw [← ker_stageMap, RingHom.mem_ker, map_sub, hi, sub_self])

/-- **The ultralimit of stage data** `(∀ i, A_i) →+* Λ`, through chosen lifts (tex 4444–4447).
Kind: definition. -/
def ulimA (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) : (∀ i, StageA i) →+* Lambda where
  toFun a := ulim U (fun i => liftA i (a i))
  map_one' := (ulim_eq_ulim_of_stageMap hU (y := fun _ => 1) (Eventually.of_forall fun i => by
    rw [stageMap_liftA, Pi.one_apply, map_one])).trans (ulim_const U 1)
  map_mul' a b := by
    show ulim U _ = ulim U _ * ulim U _
    rw [← ulim_mul]
    exact ulim_eq_ulim_of_stageMap hU (Eventually.of_forall fun i => by
      rw [map_mul, stageMap_liftA, stageMap_liftA, stageMap_liftA, Pi.mul_apply])
  map_zero' := (ulim_eq_ulim_of_stageMap hU (y := fun _ => 0) (Eventually.of_forall fun i => by
    rw [stageMap_liftA, Pi.zero_apply, map_zero])).trans (ulim_const U 0)
  map_add' a b := by
    show ulim U _ = ulim U _ + ulim U _
    rw [← ulim_add]
    exact ulim_eq_ulim_of_stageMap hU (Eventually.of_forall fun i => by
      rw [map_add, stageMap_liftA, stageMap_liftA, stageMap_liftA, Pi.add_apply])

/-- Unfolding `ulimA`. -/
theorem ulimA_apply (hU : (U : Filter ℕ) ≤ cofinite) (a : ∀ i, StageA i) :
    ulimA U hU a = ulim U (fun i => liftA i (a i)) := rfl

/-- Independence of lifts: any `U`-eventual lifts of the stage data have ultralimit `ulimA`. -/
theorem ulim_eq_ulimA (hU : (U : Filter ℕ) ≤ cofinite) {x : ℕ → Lambda} {a : ∀ i, StageA i}
    (h : ∀ᶠ i in (U : Filter ℕ), stageMap i (x i) = a i) :
    ulim U x = ulimA U hU a :=
  ulim_eq_ulim_of_stageMap hU (h.mono fun i hi => by rw [hi, stageMap_liftA])

/-- Compatible data: if `a i = stageMap i x` for `U`-many `i`, the limit is `x`. -/
theorem ulimA_eq_of_eventually (hU : (U : Filter ℕ) ≤ cofinite) {a : ∀ i, StageA i}
    {x : Lambda} (h : ∀ᶠ i in (U : Filter ℕ), a i = stageMap i x) : ulimA U hU a = x :=
  (ulim_eq_ulimA hU (x := fun _ => x) (h.mono fun _ hi => hi.symm)).symm.trans (ulim_const U x)

/-- The limit of the reductions of a fixed element of `Λ` is that element. -/
theorem ulimA_stageMap (hU : (U : Filter ℕ) ≤ cofinite) (x : Lambda) :
    ulimA U hU (fun i => stageMap i x) = x :=
  ulimA_eq_of_eventually hU (Eventually.of_forall fun _ => rfl)

/-- Compatibility at every precision: lifts of the stage data agree with the limit modulo the
stage ideal of every fixed precision `n`, for `U`-many stages. -/
theorem ulimA_spec (hU : (U : Filter ℕ) ≤ cofinite) {x : ℕ → Lambda} {a : ∀ i, StageA i}
    (h : ∀ᶠ i in (U : Filter ℕ), stageMap i (x i) = a i) (n : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), stageMap n (x i) = stageMap n (ulimA U hU a) := by
  rw [← ulim_eq_ulimA hU h]
  refine (eventually_sub_ulim_mem (stageIdeal_isOpen n) U x).mono fun i hi => ?_
  rw [← ker_stageMap, RingHom.mem_ker, map_sub, sub_eq_zero] at hi
  exact hi

/-- Uniqueness: the limit is the only element compatible with the lifts at every precision. -/
theorem eq_ulimA_of_spec (hU : (U : Filter ℕ) ≤ cofinite) {x : ℕ → Lambda} {a : ∀ i, StageA i}
    (h : ∀ᶠ i in (U : Filter ℕ), stageMap i (x i) = a i) {y : Lambda}
    (hy : ∀ n, ∀ᶠ i in (U : Filter ℕ), stageMap n (x i) = stageMap n y) : y = ulimA U hU a := by
  rw [← ulim_eq_ulimA hU h]
  refine ((ulim_eq_iff_forall_eventually_sub_mem stageIdeal_tendsToZero stageIdeal_isOpen U x
    y).2 fun n => (hy n).mono fun i hi => ?_).symm
  rw [← ker_stageMap, RingHom.mem_ker, map_sub, hi, sub_self]

end Stage

section GroupRingStage

variable {G : Type*} [Group G] [Fintype G] {U : Ultrafilter ℕ}

/-- The coefficientwise ultralimit of a sequence of lifts over `Λ[G]`. -/
def ulimG (U : Ultrafilter ℕ) : (ℕ → MonoidAlgebra Lambda G) →+* MonoidAlgebra Lambda G :=
  coeffLim (S := fun _ : ℕ => Lambda) (ulimHom U)

/-- The coefficientwise ultralimit of the stage data over `A_i[G]`, valued in `Λ[G]`. -/
def ulimGA (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    (∀ i, MonoidAlgebra (StageA i) G) →+* MonoidAlgebra Lambda G :=
  coeffLim (ulimA U hU)

/-- Coefficients of `ulimG`. -/
theorem coeff_ulimG (x : ℕ → MonoidAlgebra Lambda G) (g : G) :
    (ulimG U x).coeff g = ulim U (fun i => (x i).coeff g) :=
  coeff_coeffLim _ x g

/-- Coefficients of `ulimGA`. -/
theorem coeff_ulimGA (hU : (U : Filter ℕ) ≤ cofinite) (a : ∀ i, MonoidAlgebra (StageA i) G)
    (g : G) : (ulimGA U hU a).coeff g = ulimA U hU (fun i => (a i).coeff g) :=
  coeff_coeffLim _ a g

/-- Independence of lifts over `Λ[G]`. -/
theorem ulimG_eq_ulimGA (hU : (U : Filter ℕ) ≤ cofinite) {x : ℕ → MonoidAlgebra Lambda G}
    {a : ∀ i, MonoidAlgebra (StageA i) G}
    (h : ∀ᶠ i in (U : Filter ℕ), MonoidAlgebra.mapRingHom G (stageMap i) (x i) = a i) :
    ulimG U x = ulimGA U hU a :=
  ext_coeff fun g => by
    rw [coeff_ulimG, coeff_ulimGA]
    exact ulim_eq_ulimA hU (h.mono fun i hi => by rw [← hi, MonoidAlgebra.coeff_mapRingHom])

/-- Compatible data over `Λ[G]`. -/
theorem ulimGA_eq_of_eventually (hU : (U : Filter ℕ) ≤ cofinite)
    {a : ∀ i, MonoidAlgebra (StageA i) G} {y : MonoidAlgebra Lambda G}
    (h : ∀ᶠ i in (U : Filter ℕ), a i = MonoidAlgebra.mapRingHom G (stageMap i) y) :
    ulimGA U hU a = y :=
  ext_coeff fun g => by
    rw [coeff_ulimGA]
    exact ulimA_eq_of_eventually hU (h.mono fun i hi => by rw [hi, MonoidAlgebra.coeff_mapRingHom])

/-- The limit of the coefficientwise reductions of a fixed element of `Λ[G]`. -/
theorem ulimGA_stageMap (hU : (U : Filter ℕ) ≤ cofinite) (y : MonoidAlgebra Lambda G) :
    ulimGA U hU (fun i => MonoidAlgebra.mapRingHom G (stageMap i) y) = y :=
  ulimGA_eq_of_eventually hU (Eventually.of_forall fun _ => rfl)

/-- Stage reduction over `Λ[G]`, at every fixed precision `n`, simultaneously for all the
(finitely many) coefficients, for `U`-many stages. -/
theorem ulimGA_spec (hU : (U : Filter ℕ) ≤ cofinite) {x : ℕ → MonoidAlgebra Lambda G}
    {a : ∀ i, MonoidAlgebra (StageA i) G}
    (h : ∀ᶠ i in (U : Filter ℕ), MonoidAlgebra.mapRingHom G (stageMap i) (x i) = a i) (n : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), MonoidAlgebra.mapRingHom G (stageMap n) (x i) =
      MonoidAlgebra.mapRingHom G (stageMap n) (ulimGA U hU a) := by
  have hg : ∀ g, ∀ᶠ i in (U : Filter ℕ),
      stageMap n ((x i).coeff g) = stageMap n ((ulimGA U hU a).coeff g) := fun g => by
    rw [coeff_ulimGA]
    exact ulimA_spec hU (h.mono fun i hi => by rw [← hi, MonoidAlgebra.coeff_mapRingHom]) n
  refine (eventually_all.2 hg).mono fun i hi => ext_coeff fun g => ?_
  rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom, hi g]

/-- Uniqueness over `Λ[G]`. -/
theorem eq_ulimGA_of_spec (hU : (U : Filter ℕ) ≤ cofinite) {x : ℕ → MonoidAlgebra Lambda G}
    {a : ∀ i, MonoidAlgebra (StageA i) G}
    (h : ∀ᶠ i in (U : Filter ℕ), MonoidAlgebra.mapRingHom G (stageMap i) (x i) = a i)
    {y : MonoidAlgebra Lambda G}
    (hy : ∀ n, ∀ᶠ i in (U : Filter ℕ), MonoidAlgebra.mapRingHom G (stageMap n) (x i) =
      MonoidAlgebra.mapRingHom G (stageMap n) y) : y = ulimGA U hU a :=
  ext_coeff fun g => by
    rw [coeff_ulimGA]
    refine eq_ulimA_of_spec hU (h.mono fun i hi => by rw [← hi, MonoidAlgebra.coeff_mapRingHom])
      fun n => (hy n).mono fun i hi => ?_
    rw [← MonoidAlgebra.coeff_mapRingHom, hi, MonoidAlgebra.coeff_mapRingHom]

end GroupRingStage

section StageMatrices

variable {U : Ultrafilter ℕ} {m n : Type*}

/-- The repo's entrywise ultralimit of lifts is the stage limit of the reductions. -/
theorem ulimMat_eq_scalarMatLim (hU : (U : Filter ℕ) ≤ cofinite) {M : ℕ → Matrix m n Lambda}
    {A : ∀ i, Matrix m n (StageA i)}
    (h : ∀ᶠ i in (U : Filter ℕ), (M i).map (stageMap i) = A i) :
    ulimMat U M = scalarMatLim (ulimA U hU) A :=
  Matrix.ext fun a b => ulim_eq_ulimA hU (h.mono fun i hi => by rw [← hi]; rfl)

/-- Compatible matrices: if `A i = Φ.map (stageMap i)` for `U`-many `i`, the limit is `Φ`. -/
theorem scalarMatLim_eq_of_eventually (hU : (U : Filter ℕ) ≤ cofinite) {Φ : Matrix m n Lambda}
    {A : ∀ i, Matrix m n (StageA i)} (h : ∀ᶠ i in (U : Filter ℕ), A i = Φ.map (stageMap i)) :
    scalarMatLim (ulimA U hU) A = Φ :=
  Matrix.ext fun a b => ulimA_eq_of_eventually hU (h.mono fun i hi => by rw [hi]; rfl)

/-- Local blocks (tex 5455–5463): stage matrices `Φ mod A_i - q` have limit `Φ - q`. -/
theorem localBlock_limit [Fintype n] [DecidableEq n] (hU : (U : Filter ℕ) ≤ cofinite)
    (Φ : Matrix n n Lambda) (q : ℕ) {A : ∀ i, Matrix n n (StageA i)}
    (h : ∀ᶠ i in (U : Filter ℕ), A i = Φ.map (stageMap i) - (q : StageA i) • 1) :
    scalarMatLim (ulimA U hU) A = Φ - (q : Lambda) • 1 := by
  refine scalarMatLim_eq_of_eventually hU (h.mono fun i hi => ?_)
  rw [hi]
  refine Matrix.ext fun a b => ?_
  by_cases hab : a = b
  · subst hab
    simp
  · simp [Matrix.one_apply_ne hab]

/-- `localBlock_limit` for the `2 × 2` local blocks of tex 5455–5463. -/
theorem localBlock_limit_fin2 (hU : (U : Filter ℕ) ≤ cofinite)
    (Φ : Matrix (Fin 2) (Fin 2) Lambda) (q : ℕ) {A : ∀ i, Matrix (Fin 2) (Fin 2) (StageA i)}
    (h : ∀ᶠ i in (U : Filter ℕ), A i = Φ.map (stageMap i) - (q : StageA i) • 1) :
    scalarMatLim (ulimA U hU) A = Φ - (q : Lambda) • 1 :=
  localBlock_limit hU Φ q h

/-- Compatible matrices over the group ring. -/
theorem matLim_eq_of_eventually {G : Type*} [Group G] [Fintype G]
    (hU : (U : Filter ℕ) ≤ cofinite) {Φ : Matrix m n (MonoidAlgebra Lambda G)}
    {A : ∀ i, Matrix m n (MonoidAlgebra (StageA i) G)}
    (h : ∀ᶠ i in (U : Filter ℕ), A i = Φ.map (MonoidAlgebra.mapRingHom G (stageMap i))) :
    matLim (ulimA U hU) A = Φ :=
  Matrix.ext fun a b => ulimGA_eq_of_eventually hU (h.mono fun i hi => by rw [hi]; rfl)

end StageMatrices

section LiftMatrices

variable {U : Ultrafilter ℕ} {m n : Type*}

/-- What the scalar API gives at a fixed precision: the reductions of the lifts agree with the
reduction of their ultralimit for `U`-many stages. -/
theorem stageMap_ulimHom_spec (f : ℕ → Lambda) (n : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), stageMap n (f i) = stageMap n (ulimHom U f) := by
  refine (eventually_sub_ulim_mem (stageIdeal_isOpen n) U f).mono fun i hi => ?_
  rw [← ker_stageMap, RingHom.mem_ker, map_sub, sub_eq_zero] at hi
  exact hi

/-- Lifted matrices equal to `Φ` for `U`-many stages have limit `Φ`. -/
theorem ulimMat_eq_of_eventually {M : ℕ → Matrix m n Lambda} {Φ : Matrix m n Lambda}
    (h : ∀ᶠ i in (U : Filter ℕ), M i = Φ) : ulimMat U M = Φ := by
  rw [← ulimMat_const U Φ]
  exact Matrix.ext fun a b => ulim_congr (h.mono fun i hi => by rw [hi])

/-- Local blocks, lift form (tex 5455–5463): if the lifted matrices are `Φ - q` for `U`-many
stages, the limit is `Φ - q`. -/
theorem localBlock_ulimMat [Fintype n] [DecidableEq n] (Φ : Matrix n n Lambda) (q : ℕ)
    {M : ℕ → Matrix n n Lambda} (h : ∀ᶠ i in (U : Filter ℕ), M i = Φ - (q : Lambda) • 1) :
    ulimMat U M = Φ - (q : Lambda) • 1 :=
  ulimMat_eq_of_eventually h

/-- Local blocks, stage form: if the reductions of the lifts agree with those of `Φ - q` at the
stage `i`, for `U`-many `i`, the limit is `Φ - q`. -/
theorem localBlock_ulimMat_of_stage [Fintype n] [DecidableEq n] (hU : (U : Filter ℕ) ≤ cofinite)
    (Φ : Matrix n n Lambda) (q : ℕ) {M : ℕ → Matrix n n Lambda}
    (h : ∀ᶠ i in (U : Filter ℕ),
      (M i).map (stageMap i) = (Φ - (q : Lambda) • 1).map (stageMap i)) :
    ulimMat U M = Φ - (q : Lambda) • 1 := by
  rw [ulimMat_eq_scalarMatLim hU h]
  exact scalarMatLim_eq_of_eventually hU (Eventually.of_forall fun _ => rfl)

/-- Entrywise coefficientwise ultralimit of lifted group-ring matrices. -/
def ulimMatG {G : Type*} [Group G] [Fintype G] (U : Ultrafilter ℕ)
    (M : ℕ → Matrix m n (MonoidAlgebra Lambda G)) : Matrix m n (MonoidAlgebra Lambda G) :=
  matLim (S := fun _ : ℕ => Lambda) (ulimHom U) M

/-- Entries of `ulimMatG`. -/
theorem ulimMatG_apply {G : Type*} [Group G] [Fintype G]
    (M : ℕ → Matrix m n (MonoidAlgebra Lambda G)) (a : m) (b : n) :
    ulimMatG U M a b = ulimG U (fun i => M i a b) := rfl

/-- Products pass to `ulimMatG`. -/
theorem ulimMatG_mul {G : Type*} [Group G] [Fintype G] {k : Type*} [Fintype k]
    (M : ℕ → Matrix m k (MonoidAlgebra Lambda G)) (N : ℕ → Matrix k n (MonoidAlgebra Lambda G)) :
    ulimMatG U (fun i => M i * N i) = ulimMatG U M * ulimMatG U N :=
  matLim_mul _ M N

/-- Determinants pass to `ulimMatG`. -/
theorem ulimMatG_det {G : Type*} [CommGroup G] [Fintype G] [Fintype n] [DecidableEq n]
    (M : ℕ → Matrix n n (MonoidAlgebra Lambda G)) :
    (ulimMatG U M).det = ulimG U (fun i => (M i).det) :=
  matLim_det _ M

/-- Lifted group-ring matrices whose coefficientwise reductions are the stage data have the
stage limit. -/
theorem ulimMatG_eq_matLim {G : Type*} [Group G] [Fintype G] (hU : (U : Filter ℕ) ≤ cofinite)
    {M : ℕ → Matrix m n (MonoidAlgebra Lambda G)}
    {A : ∀ i, Matrix m n (MonoidAlgebra (StageA i) G)}
    (h : ∀ᶠ i in (U : Filter ℕ), (M i).map (MonoidAlgebra.mapRingHom G (stageMap i)) = A i) :
    ulimMatG U M = matLim (ulimA U hU) A :=
  Matrix.ext fun a b => ulimG_eq_ulimGA hU (h.mono fun i hi => by rw [← hi]; rfl)

end LiftMatrices

section Sign

open ZInQ.Manuscript.RC.Determinant (signEval aug)

variable {G : Type*} [CommGroup G] [Fintype G]

/-- The sign evaluation as a finite sum over the group. -/
theorem signEval_eq_fintype_sum {O : Type*} [CommRing O] (χ : G →* ℤˣ) (s : MonoidAlgebra O G) :
    signEval χ s = ∑ g, s.coeff g * (((χ g : ℤˣ) : ℤ) : O) := by
  rw [signEval, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by intro; simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [smul_eq_mul]

/-- The augmentation as a finite sum over the group. -/
theorem aug_eq_fintype_sum {O : Type*} [CommRing O] (s : MonoidAlgebra O G) :
    aug s = ∑ g, s.coeff g * ((1 : ℤ) : O) := by
  rw [aug, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by intro; simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp

/-- The trivial sign character evaluates as the augmentation. -/
theorem signEval_one_eq_aug {O : Type*} [CommRing O] (s : MonoidAlgebra O G) :
    signEval (1 : G →* ℤˣ) s = aug s := by
  rw [signEval_eq_fintype_sum, aug_eq_fintype_sum]
  simp

variable {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)] {R : Type*} [CommRing R]

/-- Sign evaluation commutes with the coefficientwise limit. -/
theorem signEval_coeffLim (L : (∀ i, S i) →+* R) (χ : G →* ℤˣ) (a : ∀ i, MonoidAlgebra (S i) G) :
    signEval χ (coeffLim L a) = L (fun i => signEval χ (a i)) :=
  coeffLim_eval_of_sum L (fun g => ((χ g : ℤˣ) : ℤ)) (fun _ => signEval χ) (signEval χ)
    (fun _ y => signEval_eq_fintype_sum χ y) (fun y => signEval_eq_fintype_sum χ y) a

/-- The augmentation commutes with the coefficientwise limit. -/
theorem aug_coeffLim (L : (∀ i, S i) →+* R) (a : ∀ i, MonoidAlgebra (S i) G) :
    aug (coeffLim L a) = L (fun i => aug (a i)) :=
  coeffLim_eval_of_sum L (fun _ => 1) (fun _ => aug) aug
    (fun _ y => aug_eq_fintype_sum y) (fun y => aug_eq_fintype_sum y) a

/-- Entrywise sign evaluation of a limit matrix. -/
theorem matLim_map_signEval {m n : Type*} (L : (∀ i, S i) →+* R) (χ : G →* ℤˣ)
    (A : ∀ i, Matrix m n (MonoidAlgebra (S i) G)) :
    (matLim L A).map (signEval χ) = scalarMatLim L (fun i => (A i).map (signEval χ)) :=
  matLim_map_eval L (fun _ => signEval χ) (signEval χ) (signEval_coeffLim L χ) A

/-- Entrywise augmentation of a limit matrix. -/
theorem matLim_map_aug {m n : Type*} (L : (∀ i, S i) →+* R)
    (A : ∀ i, Matrix m n (MonoidAlgebra (S i) G)) :
    (matLim L A).map aug = scalarMatLim L (fun i => (A i).map aug) :=
  matLim_map_eval L (fun _ => aug) aug (aug_coeffLim L) A

variable {U : Ultrafilter ℕ}

/-- Sign evaluation of the limit over `Λ[G]` is the scalar ultralimit of the sign evaluations. -/
theorem signEval_ulimG (χ : G →* ℤˣ) (x : ℕ → MonoidAlgebra Lambda G) :
    signEval χ (ulimG U x) = ulimHom U (fun i => signEval χ (x i)) :=
  signEval_coeffLim _ χ x

/-- Augmentation of the limit over `Λ[G]`. -/
theorem aug_ulimG (x : ℕ → MonoidAlgebra Lambda G) :
    aug (ulimG U x) = ulimHom U (fun i => aug (x i)) :=
  aug_coeffLim _ x

/-- Sign evaluation of the stage limit over `Λ[G]`. -/
theorem signEval_ulimGA (hU : (U : Filter ℕ) ≤ cofinite) (χ : G →* ℤˣ)
    (a : ∀ i, MonoidAlgebra (StageA i) G) :
    signEval χ (ulimGA U hU a) = ulimA U hU (fun i => signEval χ (a i)) :=
  signEval_coeffLim _ χ a

/-- Augmentation of the stage limit over `Λ[G]`. -/
theorem aug_ulimGA (hU : (U : Filter ℕ) ≤ cofinite) (a : ∀ i, MonoidAlgebra (StageA i) G) :
    aug (ulimGA U hU a) = ulimA U hU (fun i => aug (a i)) :=
  aug_coeffLim _ a

/-- Entrywise sign evaluation of the limit matrix is the repo's entrywise ultralimit of the
entrywise sign evaluations. -/
theorem ulimMatG_map_signEval {m n : Type*} (χ : G →* ℤˣ)
    (M : ℕ → Matrix m n (MonoidAlgebra Lambda G)) :
    (ulimMatG U M).map (signEval χ) = ulimMat U (fun i => (M i).map (signEval χ)) :=
  matLim_map_signEval _ χ M

/-- Entrywise augmentation of `ulimMatG`. -/
theorem ulimMatG_map_aug {m n : Type*} (M : ℕ → Matrix m n (MonoidAlgebra Lambda G)) :
    (ulimMatG U M).map aug = ulimMat U (fun i => (M i).map aug) :=
  matLim_map_aug _ M

/-- Sign evaluation of the determinant of the limit matrix. -/
theorem signEval_det_ulimMatG {n : Type*} [Fintype n] [DecidableEq n] (χ : G →* ℤˣ)
    (M : ℕ → Matrix n n (MonoidAlgebra Lambda G)) :
    signEval χ (ulimMatG U M).det = ulimHom U (fun i => signEval χ (M i).det) := by
  rw [ulimMatG_det, signEval_ulimG]

/-- Entrywise sign evaluation of the stage limit matrix. -/
theorem matLim_ulimA_map_signEval {m n : Type*} (hU : (U : Filter ℕ) ≤ cofinite)
    (χ : G →* ℤˣ) (A : ∀ i, Matrix m n (MonoidAlgebra (StageA i) G)) :
    (matLim (ulimA U hU) A).map (signEval χ) =
      scalarMatLim (ulimA U hU) (fun i => (A i).map (signEval χ)) :=
  matLim_map_signEval _ χ A

/-- The binary family's group `G = 𝔽₂^b` (written multiplicatively, as `SignGroup b` of
`RC.Determinant`): the sign evaluation at any character, in particular at an address character
`sgnChar x`, commutes with the limit; the address `x = 0` is the trivial character, evaluated by
`signEval_one_eq_aug`. -/
theorem signEval_ulimG_binary {b : ℕ} (χ : Multiplicative (Fin b → ZMod 2) →* ℤˣ)
    (x : ℕ → MonoidAlgebra Lambda (Multiplicative (Fin b → ZMod 2))) :
    signEval χ (ulimG U x) = ulimHom U (fun i => signEval χ (x i)) :=
  signEval_ulimG χ x

/-- Stage form of `signEval_ulimG_binary`. -/
theorem signEval_ulimGA_binary {b : ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (χ : Multiplicative (Fin b → ZMod 2) →* ℤˣ)
    (a : ∀ i, MonoidAlgebra (StageA i) (Multiplicative (Fin b → ZMod 2))) :
    signEval χ (ulimGA U hU a) = ulimA U hU (fun i => signEval χ (a i)) :=
  signEval_ulimGA hU χ a

end Sign

end ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit
