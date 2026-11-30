import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeBadDet
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigmaLim
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigma

/-!
# Appendix E: constant coefficients of bad-place cone determinants

PROVED:
* `constantCoeff_badConeDet` — the constant coefficient of the power series of a bad-place cone
  determinant at a group-like unit is `det (1 - Fr)` on the torsion-free quotient;
* two-by-two matrix facts over `ℤ_[2]`, and the odd-order and unipotent arguments used for the
  nonvanishing of `det (1 - Fr)`.
-/

namespace ZInQ.Manuscript.RC.Even.ConeBad

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.TwoAdicCohomology ZInQ.Manuscript.RC.IwasawaLimit

open scoped Matrix

attribute [local instance] Nat.fact_prime_two

/-! ## The augmentation at a finite level -/

section Aug

/-- Projection to level `k + 1` followed by the augmentation. -/
noncomputable def augLevel (k : ℕ) : cycIwasawaRing →+* ZMod (2 ^ (k + 1)) :=
  (ZInQ.Manuscript.RC.Even.AppE.cycAugTow k).comp (seqRingLimProj cycTransition (k + 1))

/-- The augmentation at level `k + 1`, unfolded (PROVED). -/
theorem augLevel_apply (k : ℕ) (x : cycIwasawaRing) :
    augLevel k x = ZInQ.Manuscript.RC.Even.AppE.cycAugTow k ((x : (n : ℕ) → cycLevel n) (k + 1)) :=
  rfl

/-- The augmentation of a scalar is its reduction (PROVED). -/
theorem augLevel_algebraMap (k : ℕ) (a : ℤ_[2]) :
    augLevel k (algebraMap ℤ_[2] cycIwasawaRing a) = PadicInt.toZModPow (k + 1) a := by
  rw [augLevel_apply, ZInQ.Manuscript.RC.K16Shapiro.algebraMap_cycIwasawaRing_apply_coe]
  exact ZInQ.Manuscript.RC.Even.AppE.cycAugTow_algebraMap' k (PadicInt.toZModPow (k + 1) a)

/-- The augmentation of the inverse of a group-like unit is one (PROVED). -/
theorem augLevel_unit_inv (k : ℕ) (g : (n : ℕ) → CycGroup n) (hg : IsCycCompat g) :
    augLevel k (↑(cycGroupUnit g hg)⁻¹) = 1 := by
  show ZInQ.Manuscript.RC.Even.AppE.cycAugTow k
    (MonoidAlgebra.of (ZMod (2 ^ (k + 1))) (CycGroup (k + 1)) (g (k + 1))⁻¹) = 1
  exact ZInQ.Manuscript.RC.Even.AppE.cycAugTow_of' k _

/-- **Constant coefficient of a bad-place cone determinant** (PROVED). At a group-like unit, the
constant coefficient of the power series of `badConeDet W Fr σ` is `det (1 - Fr)` on the
torsion-free quotient of `W`. -/
theorem constantCoeff_badConeDet (W : Type) [AddCommGroup W] [Module ℤ_[2] W]
    [Module.Finite ℤ_[2] W] (Fr : W →ₗ[ℤ_[2]] W) (g : (n : ℕ) → CycGroup n)
    (hg : IsCycCompat g) :
    PowerSeries.constantCoeff
        (ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.symm (badConeDet W Fr (cycGroupUnit g hg))) =
      LinearMap.det (LinearMap.id - badFreeFr W Fr) := by
  classical
  have := badFree_free W
  have := badFree_finite W
  set b := badFreeBasis W
  set A := LinearMap.toMatrix b b (badFreeFr W Fr) with hA
  set d := badConeDet W Fr (cycGroupUnit g hg) with hd
  have hdet : d = Matrix.det (1 - (↑(cycGroupUnit g hg)⁻¹ : cycIwasawaRing) •
      A.map (algebraMap ℤ_[2] cycIwasawaRing)) := by
    rw [hd, badConeDet, cycCone,
      ← LinearMap.det_toMatrix (Algebra.TensorProduct.basis cycIwasawaRing b)]
    congr 1
    have h1 := map_sub (LinearMap.toMatrix (Algebra.TensorProduct.basis cycIwasawaRing b)
        (Algebra.TensorProduct.basis cycIwasawaRing b))
      (1 : Module.End cycIwasawaRing (TensorProduct ℤ_[2] cycIwasawaRing (badFree W)))
      ((↑(cycGroupUnit g hg)⁻¹ : cycIwasawaRing) •
        LinearMap.baseChange cycIwasawaRing (badFreeFr W Fr))
    rw [map_smul, LinearMap.toMatrix_one, LinearMap.toMatrix_baseChange] at h1
    exact h1
  have hR : LinearMap.det (LinearMap.id - badFreeFr W Fr) = Matrix.det (1 - A) := by
    rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_id]
  rw [hR]
  refine (PadicInt.ext_of_toZModPow).mp fun n => ?_
  rcases n with _ | k
  · have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (by norm_num)
    exact Subsingleton.elim _ _
  · rw [← ZInQ.Manuscript.RC.Even.AppE.cycAugTow_iwasawaLevelMap,
      ← ZInQ.Manuscript.RC.K16Shapiro.iwasawaHom_apply_coe]
    have h1 : ZInQ.Manuscript.RC.K16Shapiro.iwasawaHom
        (ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.symm d) = d :=
      ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.apply_symm_apply d
    rw [h1]
    show augLevel k d = _
    rw [hdet, RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_mul, augLevel_unit_inv, augLevel_algebraMap, one_mul,
      Matrix.one_apply, map_one]

end Aug

/-! ## Two-by-two matrices -/

section TwoByTwo

variable {R : Type*} [CommRing R]

/-- The volume form on `R²`. -/
def vol (v w : Fin 2 → R) : R := v 0 * w 1 - v 1 * w 0

/-- The volume form is multiplied by the determinant (PROVED). -/
theorem vol_mulVec (M : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
    vol (M *ᵥ v) (M *ᵥ w) = M.det * vol v w := by
  simp only [vol, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Cramer's identity in dimension two (PROVED). -/
theorem vol_smul_eq (t w z : Fin 2 → R) : vol t w • z = vol z w • t + vol t z • w := by
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> simp only [vol, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;> ring

/-- The volume form is antisymmetric (PROVED). -/
theorem vol_swap (v w : Fin 2 → R) : vol v w = -vol w v := by
  simp only [vol]
  ring

/-- Cayley–Hamilton in dimension two (PROVED). -/
theorem mul_self_eq_trace_sub_det (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- The characteristic polynomial in dimension two (PROVED). -/
theorem det_sub_smul_one (M : Matrix (Fin 2) (Fin 2) R) (x : R) :
    (M - x • (1 : Matrix (Fin 2) (Fin 2) R)).det = x ^ 2 - M.trace * x + M.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- Two vectors of zero volume, the second nonzero, are proportional (PROVED). -/
theorem exists_smul_eq_of_vol_eq_zero [IsDomain R] {v w : Fin 2 → R} (h : vol v w = 0)
    (hw : w ≠ 0) : ∃ i, w i ≠ 0 ∧ w i • v = v i • w := by
  simp only [vol] at h
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro h1
      apply hw
      rw [funext_iff, Fin.forall_fin_two]
      exact ⟨h0, h1⟩
    refine ⟨1, h1, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · linear_combination h
    · ring
  · refine ⟨0, h0, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · ring
    · linear_combination -h

/-- Binomial formula for a square-zero perturbation of the identity (PROVED). -/
theorem one_add_pow_of_mul_self_eq_zero {A : Matrix (Fin 2) (Fin 2) R} (hA : A * A = 0) (m : ℕ) :
    (1 + A) ^ m = 1 + (m : R) • A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hA, smul_zero, add_zero,
      Nat.cast_succ, add_smul, one_smul]
    abel

end TwoByTwo

/-! ## Odd powers in `(ℤ/2^k)ˣ` and the odd-order argument -/

section OddOrder

/-- In `ZMod (2 ^ k)`, an element with an odd power equal to one is one (PROVED). -/
theorem eq_one_of_pow_odd {k m : ℕ} (u : ZMod (2 ^ k)) (hm : Odd m) (hu : u ^ m = 1) :
    u = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (by norm_num)
    exact Subsingleton.elim _ _
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (Nat.not_odd_zero hm)
  have hmul : u * u ^ (m - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0), hu]
  let w : (ZMod (2 ^ k))ˣ := ⟨u, u ^ (m - 1), hmul, by rw [mul_comm]; exact hmul⟩
  have hw : (w : ZMod (2 ^ k)) = u := rfl
  have h1 : w ^ m = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hw, hu, Units.val_one])
  have h2 : w ^ (2 ^ k).totient = 1 := ZMod.pow_totient w
  rw [Nat.totient_prime_pow Nat.prime_two hk] at h2
  have h22 : 2 ^ (k - 1) * (2 - 1) = 2 ^ (k - 1) := by norm_num
  rw [h22] at h2
  have hcop : Nat.Coprime m (2 ^ (k - 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hm)
  have hord : orderOf w ∣ 1 := by
    have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    rwa [Nat.Coprime.gcd_eq_one hcop] at this
  rw [Nat.dvd_one, orderOf_eq_one_iff] at hord
  rw [← hw, hord, Units.val_one]

/-- A two-by-two matrix over `ℤ_[2]` with a nonzero fixed vector, some odd power of which is
congruent to `1` modulo every power of `2`, is the identity (PROVED). -/
theorem matrix_eq_one_of_fix_of_pow_odd (X : Matrix (Fin 2) (Fin 2) ℤ_[2]) {l : Fin 2 → ℤ_[2]}
    (hl0 : l ≠ 0) (hl : X *ᵥ l = l)
    (hX : ∀ k, ∃ m, Odd m ∧ (X ^ m).map (PadicInt.toZModPow k) = 1) : X = 1 := by
  have hdet : X.det = 1 := by
    refine (PadicInt.ext_of_toZModPow).mp fun k => ?_
    obtain ⟨m, hm, hXm⟩ := hX k
    have h := congrArg Matrix.det hXm
    rw [Matrix.det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_pow,
      map_pow] at h
    rw [map_one]
    exact eq_one_of_pow_odd _ hm h
  have hdet1 : (X - (1 : ℤ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨l, hl0, ?_⟩
    rw [one_smul, Matrix.sub_mulVec, hl, Matrix.one_mulVec, sub_self]
  rw [det_sub_smul_one, hdet] at hdet1
  have htr : X.trace = 2 := by linear_combination -hdet1
  have hA : (X - 1) * (X - 1) = 0 := by
    have h := mul_self_eq_trace_sub_det X
    rw [htr, hdet, one_smul] at h
    rw [sub_mul, mul_sub, mul_sub, h, mul_one, one_mul, one_mul, two_smul]
    abel
  have hX1 : X = 1 + (X - 1) := by abel
  have hentry : ∀ i j, (X - 1) i j = 0 := by
    intro i j
    refine (PadicInt.ext_of_toZModPow).mp fun k => ?_
    obtain ⟨m, hm, hXm⟩ := hX k
    rw [hX1, one_add_pow_of_mul_self_eq_zero hA] at hXm
    have h := congrFun (congrFun hXm i) j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul, map_natCast] at h
    have hunit : IsUnit ((m : ℕ) : ZMod (2 ^ k)) :=
      (ZMod.isUnit_iff_coprime m (2 ^ k)).mpr
        (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hm))
    have h' : (m : ZMod (2 ^ k)) * PadicInt.toZModPow k ((X - 1) i j) = 0 := by
      have h1 : PadicInt.toZModPow k ((1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ k))) i j := by
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [h1] at h
      exact add_eq_left.mp h
    rw [map_zero]
    exact (hunit.mul_right_eq_zero).mp h'
  exact sub_eq_zero.mp (Matrix.ext fun i j => (hentry i j).trans (Matrix.zero_apply i j).symm)

end OddOrder

/-! ## The unipotent and unramified cases -/

section MainCase

/-- **The matrix case analysis** (PROVED). Let `f` (an inertia generator) and `φ` (a Frobenius)
act on `ℤ_[2]²` with `det f = 1`, `det φ = q`, `f ^ q φ = φ f`, and suppose `φ` has no nonzero
fixed vector when `f = 1`. Then no class `t` that is not torsion modulo `(f - 1)` satisfies
`c (q t - φ t) ∈ (f - 1)` for some `c ≠ 0`. -/
theorem main_matrix (f φ : Matrix (Fin 2) (Fin 2) ℤ_[2]) (q : ℕ) (hq1 : q ≠ 1) (hqodd : Odd q)
    (hdetf : f.det = 1) (hdetφ : φ.det = q) (htame : f ^ q * φ = φ * f)
    (hfix : f = 1 → ∀ s, φ *ᵥ s = s → s = 0)
    (t : Fin 2 → ℤ_[2]) (c : ℤ_[2]) (hc : c ≠ 0) (y : Fin 2 → ℤ_[2])
    (hA : c • ((q : ℤ_[2]) • t - φ *ᵥ t) = f *ᵥ y - y)
    (hB : ∀ c' : ℤ_[2], c' ≠ 0 → ∀ y', c' • t ≠ f *ᵥ y' - y') : False := by
  have hfy : ∀ y', f *ᵥ y' - y' = (f - 1) *ᵥ y' := by
    intro y'
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hq0 : (q : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact Nat.not_odd_zero hqodd)
  by_cases hf1 : f = 1
  · have hy0 : f *ᵥ y - y = 0 := by rw [hf1, Matrix.one_mulVec, sub_self]
    rw [hy0, smul_eq_zero] at hA
    have hqt : φ *ᵥ t = (q : ℤ_[2]) • t := (sub_eq_zero.mp (hA.resolve_left hc)).symm
    have ht0 : t ≠ 0 := by
      intro ht
      exact hB 1 one_ne_zero 0 (by rw [ht, smul_zero, Matrix.mulVec_zero, sub_zero])
    have hdq : (φ - (q : ℤ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨t, ht0, ?_⟩
      rw [Matrix.sub_mulVec, hqt, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    rw [det_sub_smul_one, hdetφ] at hdq
    have htr : φ.trace = (q : ℤ_[2]) + 1 := by
      have h : (q : ℤ_[2]) * ((q : ℤ_[2]) + 1 - φ.trace) = 0 := by linear_combination hdq
      have h' := (mul_eq_zero.mp h).resolve_left hq0
      linear_combination -h'
    have hd1 : (φ - (1 : ℤ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])).det = 0 := by
      rw [det_sub_smul_one, hdetφ, htr]
      ring
    obtain ⟨s, hs0, hs⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd1
    have hφs : φ *ᵥ s = s := by
      rw [one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hs
      exact hs
    exact hs0 (hfix hf1 s hφs)
  · set Nn := f - 1 with hNn
    by_cases hdN : Nn.det = 0
    · have htrf : f.trace = 2 := by
        have h := det_sub_smul_one f 1
        rw [one_smul, ← hNn, hdN, hdetf] at h
        linear_combination h
      have hN2 : Nn * Nn = 0 := by
        have h := mul_self_eq_trace_sub_det f
        rw [htrf, hdetf, one_smul] at h
        rw [hNn, sub_mul, mul_sub, mul_sub, h, mul_one, one_mul, one_mul, two_smul]
        abel
      have hf : f = 1 + Nn := by rw [hNn]; abel
      have hrel : (q : ℤ_[2]) • (Nn * φ) = φ * Nn := by
        rw [hf, one_add_pow_of_mul_self_eq_zero hN2, add_mul, one_mul, mul_add, mul_one,
          smul_mul_assoc] at htame
        exact add_left_cancel htame
      have hA' : c • ((q : ℤ_[2]) • (Nn *ᵥ t) - Nn *ᵥ (φ *ᵥ t)) = 0 := by
        have h : Nn *ᵥ (c • ((q : ℤ_[2]) • t - φ *ᵥ t)) = Nn *ᵥ (f *ᵥ y - y) := by rw [hA]
        rw [hfy, Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_sub, Matrix.mulVec_smul] at h
        exact h
      have hstar : Nn *ᵥ (φ *ᵥ t) = (q : ℤ_[2]) • (Nn *ᵥ t) :=
        (sub_eq_zero.mp ((smul_eq_zero.mp hA').resolve_left hc)).symm
      have hN0 : Nn ≠ 0 := fun h => hf1 (sub_eq_zero.mp h)
      have hker : ∀ a b : Fin 2 → ℤ_[2], Nn *ᵥ a = 0 → Nn *ᵥ b = 0 → vol a b = 0 := by
        intro a b ha hb
        by_contra hab
        apply hN0
        have hz : ∀ z, Nn *ᵥ z = 0 := by
          intro z
          have h2 : vol a b • (Nn *ᵥ z) = 0 := by
            rw [← Matrix.mulVec_smul, vol_smul_eq a b z, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_smul, ha, hb, smul_zero, smul_zero, add_zero]
          exact (smul_eq_zero.mp h2).resolve_left hab
        refine Matrix.ext fun i j => ?_
        have h := congrFun (hz (Pi.single j 1)) i
        rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at h
        rw [h, Matrix.zero_apply]
      set y' := Nn *ᵥ t with hy'
      have hNy' : Nn *ᵥ y' = 0 := by rw [hy', Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
      have hy'0 : y' ≠ 0 := by
        intro hy'0
        obtain ⟨u, hu⟩ : ∃ u, Nn *ᵥ u ≠ 0 := by
          by_contra hcon
          simp only [not_exists, not_not] at hcon
          apply hN0
          refine Matrix.ext fun i j => ?_
          have h := congrFun (hcon (Pi.single j 1)) i
          rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at h
          rw [h, Matrix.zero_apply]
        have hNw : Nn *ᵥ (Nn *ᵥ u) = 0 := by rw [Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
        have hvol : vol t (Nn *ᵥ u) = 0 := hker t _ hy'0 hNw
        obtain ⟨i, hwi, hwi'⟩ := exists_smul_eq_of_vol_eq_zero hvol hu
        exact hB _ hwi (t i • u) (by rw [hwi', hfy, Matrix.mulVec_smul])
      have hφy' : φ *ᵥ y' = ((q : ℤ_[2]) ^ 2) • y' := by
        have h1 : φ *ᵥ y' = (q : ℤ_[2]) • (Nn *ᵥ (φ *ᵥ t)) := by
          rw [hy', Matrix.mulVec_mulVec, ← hrel, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
        rw [h1, hstar, smul_smul, sq]
      set kk := φ *ᵥ t - (q : ℤ_[2]) • t with hkk
      have hNk : Nn *ᵥ kk = 0 := by
        rw [hkk, Matrix.mulVec_sub, Matrix.mulVec_smul, hstar, sub_self]
      have hvolyk : vol y' kk = 0 := hker y' kk hNy' hNk
      have hvolyt : vol y' t ≠ 0 := by
        intro h
        have h' : vol t y' = 0 := by rw [vol_swap, h, neg_zero]
        obtain ⟨i, hyi, hyi'⟩ := exists_smul_eq_of_vol_eq_zero h' hy'0
        have h2 := congrArg (fun z => Nn *ᵥ z) hyi'
        simp only [Matrix.mulVec_smul, hNy', smul_zero] at h2
        exact hy'0 ((smul_eq_zero.mp h2).resolve_left hyi)
      have hφt : φ *ᵥ t = (q : ℤ_[2]) • t + kk := by rw [hkk]; abel
      have hv := vol_mulVec φ y' t
      rw [hφy', hφt, hdetφ] at hv
      have hv' : vol (((q : ℤ_[2]) ^ 2) • y') ((q : ℤ_[2]) • t + kk) =
          (q : ℤ_[2]) ^ 3 * vol y' t := by
        simp only [vol, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hvolyk ⊢
        linear_combination ((q : ℤ_[2]) ^ 2) * hvolyk
      rw [hv'] at hv
      have hq3 : (q : ℤ_[2]) ^ 3 = q := mul_right_cancel₀ hvolyt hv
      have hq2 : ((q : ℤ_[2]) - 1) * ((q : ℤ_[2]) + 1) = 0 := by
        have h : (q : ℤ_[2]) * (((q : ℤ_[2]) - 1) * ((q : ℤ_[2]) + 1)) = 0 := by
          linear_combination hq3
        exact (mul_eq_zero.mp h).resolve_left hq0
      rcases mul_eq_zero.mp hq2 with h | h
      · exact hq1 (by exact_mod_cast sub_eq_zero.mp h)
      · have h' : ((q + 1 : ℕ) : ℤ_[2]) = 0 := by push_cast; exact h
        exact Nat.succ_ne_zero q (by exact_mod_cast h')
    · apply hB Nn.det hdN (Nn.adjugate *ᵥ t)
      rw [hfy, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

end MainCase

end ZInQ.Manuscript.RC.Even.ConeBad
