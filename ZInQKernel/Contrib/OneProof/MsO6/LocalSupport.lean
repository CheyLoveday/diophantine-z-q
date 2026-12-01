import ZInQKernel.Contrib.OneProof.ThetaSide.StageCore

/-!
# The local support of the actual Schwartz function at the split primes

Manuscript: `diophantine_zq.tex`, Appendix F, paragraph "The finite Schwartz function"
(tex 8495–8561) and the support statement used in Proposition `ex:app-coefficient-rules`
(tex 9473–9476: the coefficients vanish at indices not prime to `S`, forced at `2, N, h_*` by the
local Schwartz support and the extraction at `|h_*|`).

At a split prime `q ≠ ℓ₀` of the support, a trace-zero `x` with nonzero local weight has
* `q ∣ N` (odd or even): `x = 2e - 1` with `e` of trace one and a unit root `r = 2a - 1`, so
  `det x = -(2a - 1)²` is a unit (tex 8499–8534);
* `q = 2 ∤ N`: the same with `det e ≡ 0 (mod 2)` (tex 8517–8534);
* `q ∣ m`: `v_q(det x) = 1` (tex 8536–8549).

Since `det x = Q_B(x)` is the reduced norm, an index `n` with `q ∣ n` (so `v_q(m n) ≥ v_q(m) + 1`)
has local weight zero at `q` (`splitFactor_eq_zero`, PROVED).
-/

noncomputable section

open ZInQ.Manuscript ZInQ.Manuscript.RC

namespace ZInQ.Manuscript.RC.MsO6

/-- A pure quaternion squares to minus its reduced norm (PROVED). -/
theorem mul_self_of_re_zero {K : Type*} [Field K] (a b : K) (y : QuaternionAlgebra K a 0 b)
    (hy : y.re = 0) : y * y = algebraMap K _ (-(ThetaJoin.reducedNorm a b y)) := by
  ext <;> simp [ThetaJoin.reducedNorm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, hy] <;> ring

/-- A trace-zero `2 × 2` matrix squares to minus its determinant (PROVED). -/
theorem mat_mul_self_of_trace_zero {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K)
    (hA : A.trace = 0) : A * A = algebraMap K _ (-A.det) := by
  rw [Matrix.trace_fin_two] at hA
  have hd : A 1 1 = -A 0 0 := by linear_combination hA
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.algebraMap_matrix_apply,
      hd] <;> ring

/-- An algebra isomorphism onto `2 × 2` matrices carries the reduced norm of a pure quaternion
with trace-zero image to the determinant (PROVED). -/
theorem det_algEquiv_of_re_zero {K : Type*} [Field K] (a b : K)
    (φ : QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)
    (y : QuaternionAlgebra K a 0 b) (hy : y.re = 0) (htr : (φ y).trace = 0) :
    (φ y).det = ThetaJoin.reducedNorm a b y := by
  have h1 := mat_mul_self_of_trace_zero (φ y) htr
  rw [← map_mul, mul_self_of_re_zero a b y hy, AlgEquiv.commutes] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [Matrix.algebraMap_matrix_apply] at h2
  linear_combination -h2

/-- `det (2A - 1) = 4 det A - 2 tr A + 1` for `2 × 2` matrices (PROVED). -/
theorem det_two_smul_sub_one {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    ((2 : ℕ) • A - 1).det = 4 * A.det - 2 * A.trace + 1 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two A, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
  ring

/-- The determinant of `2e - 1` for `e` of trace one (PROVED). -/
theorem det_affineInclusion {p : ℕ} [Fact p.Prime] {e : ℕ} (y : LocalWeights.eichler p e)
    (htr : Matrix.trace (y : LocalWeights.Mat ℤ_[p]) = 1) :
    (LocalWeights.affineInclusion p y).det =
      ((4 * Matrix.det (y : LocalWeights.Mat ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) := by
  have h1 : LocalWeights.affineInclusion p y =
      (2 : ℕ) • (LocalWeights.integralMat p (y : LocalWeights.Mat ℤ_[p])) - 1 := rfl
  have hdet : (LocalWeights.integralMat p (y : LocalWeights.Mat ℤ_[p])).det =
      ((Matrix.det (y : LocalWeights.Mat ℤ_[p]) : ℤ_[p]) : ℚ_[p]) :=
    (RingHom.map_det PadicInt.Coe.ringHom _).symm
  have htr' : (LocalWeights.integralMat p (y : LocalWeights.Mat ℤ_[p])).trace = 1 := by
    have : (LocalWeights.integralMat p (y : LocalWeights.Mat ℤ_[p])).trace =
        ((Matrix.trace (y : LocalWeights.Mat ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
      simp [LocalWeights.integralMat, Matrix.trace_fin_two]
    rw [this, htr]
    rfl
  rw [h1, det_two_smul_sub_one, hdet, htr']
  push_cast
  have h4 : ((4 : ℤ_[p]) : ℚ_[p]) = 4 := map_ofNat PadicInt.Coe.ringHom 4
  rw [h4]
  ring

/-- A split support element `e` (unit root `2a - 1`) has `4 det e - 1 = -(2a - 1)²`, a unit
(PROVED). -/
theorem isUnit_of_splitSupport {p : ℕ} [Fact p.Prime] {e : ℕ} (y : LocalWeights.eichler p e)
    (hs : LocalWeights.SplitSupport y) :
    IsUnit (4 * Matrix.det (y : LocalWeights.Mat ℤ_[p]) - 1) := by
  obtain ⟨a, ha, hu⟩ := hs
  have : 4 * Matrix.det (y : LocalWeights.Mat ℤ_[p]) - 1 = -((2 * a - 1) ^ 2) := by
    linear_combination 4 * ha
  rw [this]
  exact (hu.pow 2).neg

/-- A natural number divisible by `p` is not a `p`-adic unit (PROVED). -/
theorem not_isUnit_of_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (h : p ∣ n) :
    ¬ IsUnit (n : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have : ‖(n : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]
    exact Nat.cast_dvd_cast h
  exact ne_of_lt this

/-- A `p`-adic integer whose image is a natural number divisible by `p` is not a unit
(PROVED). -/
theorem not_isUnit_of_coe_eq {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} {n : ℕ}
    (hu : (u : ℚ_[p]) = (n : ℚ_[p])) (h : p ∣ n) : ¬ IsUnit u := by
  have : u = (n : ℤ_[p]) := by
    apply Subtype.ext
    rw [hu]
    simp
  rw [this]
  exact not_isUnit_of_dvd h

/-- **Level primes** (PROVED): the level weight vanishes on a trace-zero `X` whose determinant is
a natural number divisible by `p`. -/
theorem levelSchwartz_eq_zero {O : Type} [CommRing O] [Nontrivial O] {p : ℕ} [Fact p.Prime]
    {e k : ℕ} (he : 0 < e) (χ : (ZMod (p ^ k))ˣ →* Oˣ) (X : LocalWeights.TraceZero ℚ_[p])
    {n₀ : ℕ} (hX : Matrix.det X.1 = (n₀ : ℚ_[p])) (hdvd : p ∣ n₀) :
    LocalWeights.levelSchwartz (e := e) p χ X = 0 := by
  by_contra hne
  unfold LocalWeights.levelSchwartz LocalWeights.extendWeight at hne
  classical
  rw [Function.extend_def] at hne
  split_ifs at hne with hex
  · set a := Classical.choose hex with ha_def
    have ha : LocalWeights.affineZero p a = X := Classical.choose_spec hex
    have hs := (LocalWeights.levelWeight_nonzero_iff he _ a.1 a.2).mp hne
    have hu := isUnit_of_splitSupport a.1 hs
    have hdet : Matrix.det X.1 = ((4 * Matrix.det (a.1 : LocalWeights.Mat ℤ_[p]) - 1 : ℤ_[p])
        : ℚ_[p]) := by
      rw [← ha]
      exact det_affineInclusion a.1 a.2
    exact not_isUnit_of_coe_eq (hdet.symm.trans hX) hdvd hu
  · exact hne rfl

/-- **The dyadic prime off the level** (PROVED): the dyadic weight vanishes on a trace-zero `X`
whose determinant is an even natural number. -/
theorem dyadicSchwartz_eq_zero {O : Type} [CommRing O] [Nontrivial O]
    (X : LocalWeights.TraceZero ℚ_[2]) {n₀ : ℕ} (hX : Matrix.det X.1 = (n₀ : ℚ_[2]))
    (hdvd : 2 ∣ n₀) : (LocalWeights.dyadicSchwartz X : O) = 0 := by
  by_contra hne
  unfold LocalWeights.dyadicSchwartz LocalWeights.extendWeight at hne
  classical
  rw [Function.extend_def] at hne
  split_ifs at hne with hex
  · set a := Classical.choose hex with ha_def
    have ha : LocalWeights.affineZero 2 a = X := Classical.choose_spec hex
    have hw : (PadicInt.toZModPow 1) (Matrix.det (a.1 : LocalWeights.Mat ℤ_[2])) = 0 := by
      by_contra h0
      apply hne
      simp [LocalWeights.dyadicWeight, h0]
    have hs := (LocalWeights.dyadic_split_iff a.1).mpr hw
    have hu := isUnit_of_splitSupport a.1 hs
    have hdet : Matrix.det X.1 = ((4 * Matrix.det (a.1 : LocalWeights.Mat ℤ_[2]) - 1 : ℤ_[2])
        : ℚ_[2]) := by
      rw [← ha]
      exact det_affineInclusion a.1 a.2
    exact not_isUnit_of_coe_eq (hdet.symm.trans hX) hdvd hu
  · exact hne rfl

/-- **Primes of `m`** (PROVED): the nilpotent weight vanishes on a trace-zero `X` whose
determinant is a natural number divisible by `p²`. -/
theorem nilSchwartz_eq_zero {O : Type} [Ring O] [Nontrivial O] {p : ℕ} [Fact p.Prime]
    (X : LocalWeights.TraceZero ℚ_[p]) {n₀ : ℕ} (hX : Matrix.det X.1 = (n₀ : ℚ_[p]))
    (hdvd : p ^ 2 ∣ n₀) : (LocalWeights.nilSchwartz p X : O) = 0 := by
  by_contra hne
  unfold LocalWeights.nilSchwartz LocalWeights.extendWeight at hne
  classical
  rw [Function.extend_def] at hne
  split_ifs at hne with hex
  · set a := Classical.choose hex with ha_def
    have ha : LocalWeights.integralZero p a = X := Classical.choose_spec hex
    have hs := (LocalWeights.nilWeight_nonzero_iff (O := O) a).mp hne
    have hdet : Matrix.det X.1 = ((Matrix.det (a.1 : LocalWeights.Mat ℤ_[p]) : ℤ_[p])
        : ℚ_[p]) := by
      rw [← ha]
      exact (RingHom.map_det PadicInt.Coe.ringHom _).symm
    have heq : Matrix.det (a.1 : LocalWeights.Mat ℤ_[p]) = (n₀ : ℤ_[p]) := by
      apply Subtype.ext
      rw [← hdet, hX]
      simp
    apply hs.2
    rw [heq]
    exact_mod_cast Nat.cast_dvd_cast hdvd
  · exact hne rfl

/-- The determinant of the trace-zero chart image of a pure quaternion is its reduced norm
(PROVED). -/
theorem det_chart {K : Type*} [Field K] (a b : K)
    (φ : QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)
    (y : QuaternionAlgebra K a 0 b) (hy : y.re = 0) (X : {A : Matrix (Fin 2) (Fin 2) K //
      A.trace = 0}) (hX : X.1 = φ y) : X.1.det = ThetaJoin.reducedNorm a b y := by
  have htr : (φ y).trace = 0 := hX ▸ X.2
  rw [hX]
  exact det_algEquiv_of_re_zero a b φ y hy htr

/-- **The local weight at a split prime of the support vanishes at indices divisible by it**
(PROVED): for `q ≠ ℓ₀` dividing `2 m N` and a local `y` whose reduced norm is a natural number
`n₀` with `q ∣ n₀` (and `q² ∣ n₀` when `q ∣ m`), the split local factor of the actual Schwartz
function is zero (tex 8495–8549). -/
theorem splitFactor_eq_zero {O : Type} [CommRing O] [Nontrivial O] {ell N : ℕ} [Fact ell.Prime]
    (h : ell % 4 = 3) (hN : 0 < N) (C : ThetaJoin.LevelRoots O N) (m : ℕ) (q : Adelic.Prime)
    (hq : (q : ℕ) ≠ ell) (hqd : (q : ℕ) ∣ 2 * m * N) (y : Eichler.Bp q (-1) (-(ell : ℚ)))
    (n₀ : ℕ) (hn₀ : ThetaJoin.reducedNorm _ _ y = (n₀ : ℚ_[q])) (hdvd : (q : ℕ) ∣ n₀)
    (hdvd2 : (q : ℕ) ∣ m → (q : ℕ) ^ 2 ∣ n₀) :
    ThetaJoin.splitFactor h C m q hq y = 0 := by
  have hqp : (q : ℕ).Prime := q.2
  unfold ThetaJoin.splitFactor
  split_ifs with hx hNq h2 hm hmq
  · exact levelSchwartz_eq_zero (hqp.factorization_pos_of_dvd hN.ne' hNq) _ _
      ((det_chart _ _ (Adelic.splitChart ell h q hq) y hx _ rfl).trans hn₀) hdvd
  · exact levelSchwartz_eq_zero (hqp.factorization_pos_of_dvd hN.ne' hNq) _ _
      ((det_chart _ _ (Adelic.splitChart ell h q hq) y hx _ rfl).trans hn₀) hdvd
  · obtain ⟨qv, hqv⟩ := q
    simp only at hm
    subst hm
    exact dyadicSchwartz_eq_zero _
      ((det_chart _ _ (Adelic.splitChart ell h _ hq) y hx _ rfl).trans hn₀) hdvd
  · exact nilSchwartz_eq_zero _
      ((det_chart _ _ (Adelic.splitChart ell h q hq) y hx _ rfl).trans hn₀) (hdvd2 hmq)
  · exfalso
    rcases (Nat.Prime.dvd_mul hqp).mp hqd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hqp).mp h1 with h3 | h3
      · exact hm ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h3)
      · exact hmq h3
    · exact hNq h1
  · rfl

/-- **The local support at the division prime** (statement): a pure quaternion of `B_{ℓ₀}` with
nonzero division weight has reduced norm a `ℓ₀`-adic unit whose residue is a square
(tex 8551–8561: the reduction is `tβ ≠ 0` in the trace-zero line and `Q_B = -t²β²`). -/
def DivisionSupport (O : Type) [CommRing O] (ell : ℕ) [Fact ell.Prime] (h : ell % 4 = 3) :
    Prop :=
  ∀ y : Eichler.Bp ell (-1) (-(ell : ℚ)), y.re = 0 →
    ThetaJoin.divisionFactor (O := O) h y ≠ 0 →
      ∃ u : ℤ_[ell], (u : ℚ_[ell]) = ThetaJoin.reducedNorm _ _ y ∧ IsUnit u ∧
        IsSquare (PadicInt.toZMod u)

/-- **The local factor at a prime of the support vanishes at indices divisible by it**
(PROVED, given `DivisionSupport` at `ℓ₀`). -/
theorem localFactor_eq_zero {O : Type} [CommRing O] [Nontrivial O] {ell N : ℕ} [Fact ell.Prime]
    (h : ell % 4 = 3) (hN : 0 < N) (C : ThetaJoin.LevelRoots O N) (m : ℕ)
    (hdiv : DivisionSupport O ell h) (q : Adelic.Prime) (hqd : (q : ℕ) ∣ 2 * m * N * ell)
    (y : Eichler.Bp q (-1) (-(ell : ℚ))) (n : ℕ)
    (hn : ThetaJoin.reducedNorm _ _ y = ((m * n : ℕ) : ℚ_[q])) (hqn : (q : ℕ) ∣ n) :
    ThetaJoin.localFactor h C m q y = 0 := by
  have hqp : (q : ℕ).Prime := q.2
  unfold ThetaJoin.localFactor
  split_ifs with hqe
  · obtain ⟨qv, hqv⟩ := q
    simp only at hqe
    subst hqe
    show ThetaJoin.divisionFactor h y = 0
    by_contra hne
    by_cases hy : y.re = 0
    · obtain ⟨u, hu, hunit, -⟩ := hdiv y hy hne
      exact not_isUnit_of_coe_eq (hu.trans hn) (Dvd.dvd.mul_left hqn m) hunit
    · exact hne (by simp [ThetaJoin.divisionFactor, hy])
  · have hq2 : (q : ℕ) ∣ 2 * m * N := by
      rcases (Nat.Prime.dvd_mul hqp).mp hqd with h1 | h1
      · exact h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Fact.out).mp h1) hqe
    exact splitFactor_eq_zero h hN C m q hqe hq2 y (m * n) hn (Dvd.dvd.mul_left hqn m)
      (fun hm => by rw [pow_two]; exact Nat.mul_dvd_mul hm hqn)

/-- **The actual Schwartz function vanishes on the sphere `nrd x = m n` when a prime of the
support divides `n`** (PROVED, given `DivisionSupport` at `ℓ₀`). -/
theorem schwartz_eq_zero_of_dvd {O : Type} [CommRing O] [Nontrivial O] {ell N : ℕ}
    [Fact ell.Prime] (h : ell % 4 = 3) (C : ThetaJoin.LevelRoots O N) (m : ℕ) (hN : 0 < N)
    (hne : 2 * m * N * ell ≠ 0) (hdiv : DivisionSupport O ell h)
    (z : Eichler.ClassSet (Adelic.levelOrder ell h N hN)) (x : Eichler.B (-1) (-(ell : ℚ)))
    (n : ℕ) (hx : Visibility.nrd x = ((m * n : ℕ) : ℚ)) (q : Adelic.Prime)
    (hq : q ∈ ThetaJoin.exceptionalPlaces m N ell hne) (hqn : (q : ℕ) ∣ n) :
    ThetaJoin.schwartz h C m hN hne z x = 0 := by
  unfold ThetaJoin.schwartz ThetaJoin.weight ThetaJoin.weightAt
  split_ifs
  · apply Finset.prod_eq_zero hq
    apply localFactor_eq_zero h hN C m hdiv q
      ((ThetaJoin.mem_exceptionalPlaces m N ell hne q).mp hq) _ n _ hqn
    rw [ThetaJoin.atRep, ThetaJoin.norm_atRep, hx]
    push_cast
    rfl
  · rfl

/-- **The division-prime test on the sphere** (PROVED, given `DivisionSupport` at `ℓ₀`): if
`(m D / ℓ₀) ≠ 1`, the actual Schwartz function vanishes on the sphere `nrd x = m D`
(tex 8556–8561: `Q_B(x) = -t²β²` is a nonzero square modulo `ℓ₀`). -/
theorem schwartz_eq_zero_of_legendre {O : Type} [CommRing O] [Nontrivial O] {ell N : ℕ}
    [Fact ell.Prime] (h : ell % 4 = 3) (C : ThetaJoin.LevelRoots O N) (m : ℕ) (hN : 0 < N)
    (hne : 2 * m * N * ell ≠ 0) (hdiv : DivisionSupport O ell h)
    (z : Eichler.ClassSet (Adelic.levelOrder ell h N hN)) (x : Eichler.B (-1) (-(ell : ℚ)))
    (D : ℕ) (hx : Visibility.nrd x = ((m * D : ℕ) : ℚ))
    (hleg : legendreSym ell ((m * D : ℕ) : ℤ) ≠ 1) :
    ThetaJoin.schwartz h C m hN hne z x = 0 := by
  have hp : ell.Prime := Fact.out
  unfold ThetaJoin.schwartz ThetaJoin.weight ThetaJoin.weightAt
  split_ifs
  · apply Finset.prod_eq_zero (i := ⟨ell, hp⟩)
    · exact (ThetaJoin.mem_exceptionalPlaces m N ell hne _).mpr (dvd_mul_left _ _)
    · unfold ThetaJoin.localFactor
      split_ifs with hqe
      swap
      · exact absurd rfl hqe
      show ThetaJoin.divisionFactor h _ = 0
      by_contra hne'
      by_cases hy : (ThetaJoin.atRep (Adelic.classRepresentative z) ⟨ell, hp⟩ x).re = 0
      · obtain ⟨u, hu, hunit, hsq⟩ := hdiv _ hy hne'
        have hn : ThetaJoin.reducedNorm _ _
            (ThetaJoin.atRep (Adelic.classRepresentative z) ⟨ell, hp⟩ x) =
            ((m * D : ℕ) : ℚ_[ell]) := by
          rw [ThetaJoin.atRep, ThetaJoin.norm_atRep, hx]
          push_cast
          rfl
        have hu' : u = ((m * D : ℕ) : ℤ_[ell]) := by
          apply Subtype.ext
          rw [hu.trans hn]
          simp
        have hz : (((m * D : ℕ) : ℤ) : ZMod ell) = PadicInt.toZMod u := by
          rw [hu']
          simp
        apply hleg
        rw [legendreSym.eq_one_iff ell, hz]
        · exact hsq
        · rw [hz]
          exact (hunit.map PadicInt.toZMod).ne_zero
      · exact hne' (by simp [ThetaJoin.divisionFactor, hy])
  · rfl

end ZInQ.Manuscript.RC.MsO6
