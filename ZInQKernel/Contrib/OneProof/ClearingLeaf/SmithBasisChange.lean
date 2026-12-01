import Mathlib

/-!
# Central Smith form of a four-term complex over the 2-adic integers

Let `0 → R^{m0} → R^{m0+1+m1} → R^{m1+1+m2} → R^{m2} → 0` be a complex of finite free
modules over a principal ideal domain `R`, given by matrices `d0, d1, d2`, and assume the
ranks of `d0, d1, d2` are `m0, m1, m2`. By rank–nullity the cohomology then has rank
`0, 1, 1, 0`, and there are bases of the four terms in which every differential is a
diagonal matrix with nonzero entries, placed from the "exact" block of one term to the
"boundary" block of the next term.

Method. In each degree the kernel of the outgoing differential contains the image of the
incoming one; the Smith normal form for a pair of nested submodules of a finite free
module over a principal ideal domain gives a basis `k` of the kernel and nonzero scalars
`a` such that the vectors `a j • k j` (for the first `rank` indices) form a basis of the
image. Since the image of each differential is free, the differential splits, and a basis
of the source is assembled from the kernel basis together with chosen preimages of the
Smith basis of the image. The change-of-basis matrices are the required invertible
matrices.

The main statement is first proved over an arbitrary principal ideal domain and then
specialized to `ℤ_[2]`, with a conjugation form and a base-change corollary.
-/

open Module
open scoped Matrix

namespace ZInQ.Contrib.OneProof.ClearingLeaf

variable {R : Type*} [CommRing R]

/-- If `d` has matrix `S` in bases `b`, `c`, then `C * d = S * B`, where `B`, `C` are the
coordinate matrices of the standard bases in `b`, `c`. -/
theorem toMatrix_mul_eq {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    (d : Matrix κ ι R) (b : Basis ι' R (ι → R)) (c : Basis κ' R (κ → R)) (S : Matrix κ' ι' R)
    (h : LinearMap.toMatrix b c d.mulVecLin = S) :
    c.toMatrix (Pi.basisFun R κ) * d = S * b.toMatrix (Pi.basisFun R ι) := by
  rw [← h, linearMap_toMatrix_mul_basis_toMatrix,
    ← basis_toMatrix_mul_linearMap_toMatrix (Pi.basisFun R ι) c (Pi.basisFun R κ)]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- The coordinate matrix of the standard basis in another basis is invertible. -/
theorem isUnit_det_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R (ι → R)) : IsUnit (b.toMatrix (Pi.basisFun R ι)).det :=
  Matrix.isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip (Pi.basisFun R ι))

/-- A linear map whose image is free splits: a basis of the kernel and a basis of the
image combine into a basis of the source, the second part consisting of preimages. -/
theorem exists_basis_sum_of_ker_range {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) {ι κ : Type*}
    (k : Basis ι R (LinearMap.ker f)) (c : Basis κ R (LinearMap.range f)) :
    ∃ b : Basis (ι ⊕ κ) R V, (∀ i, b (Sum.inl i) = k i) ∧ ∀ j, f (b (Sum.inr j)) = c j := by
  have hv : ∀ j, ∃ v, f v = c j := fun j => (c j).2
  choose v hv using hv
  let s : LinearMap.range f →ₗ[R] V := c.constr R v
  have hs : ∀ y, f (s y) = y := by
    have : f ∘ₗ s = (LinearMap.range f).subtype := c.ext fun j => by simp [s, hv]
    intro y; exact LinearMap.congr_fun this y
  let φ : (LinearMap.ker f × LinearMap.range f) →ₗ[R] V := (LinearMap.ker f).subtype.coprod s
  let ψ : V →ₗ[R] (LinearMap.ker f × LinearMap.range f) :=
    (LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s ∘ₗ f.rangeRestrict)
      (fun x => by simp [hs])).prod f.rangeRestrict
  let e : (LinearMap.ker f × LinearMap.range f) ≃ₗ[R] V := LinearEquiv.ofLinearMap φ ψ
    (LinearMap.ext fun x => by simp [φ, ψ])
    (LinearMap.ext fun x => by
      obtain ⟨⟨a, ha⟩, y⟩ := x
      rw [LinearMap.mem_ker] at ha
      have h1 : f.rangeRestrict a = 0 := Subtype.ext (by simpa using ha)
      have h2 : f.rangeRestrict (s y) = y := Subtype.ext (by simp [hs])
      ext
      · simp [φ, ψ, h1, h2]
      · simp [φ, ψ, h1, h2])
  refine ⟨(k.prod c).map e, fun i => ?_, fun j => ?_⟩
  · simp [e, φ]
  · simp [e, φ, hs]

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Smith normal form for nested submodules `N ≤ O` of a finite free module over a
principal ideal domain, with prescribed ranks. -/
theorem smith_step {ι : Type*} [Fintype ι] {n o : ℕ} (N O : Submodule R (ι → R)) (hNO : N ≤ O)
    (hN : finrank R N = n) (hO : finrank R O = o) :
    ∃ (hno : n ≤ o) (bO : Basis (Fin o) R O) (bN : Basis (Fin n) R N) (a : Fin n → R),
      (∀ i, a i ≠ 0) ∧ ∀ i, (bN i : ι → R) = a i • (bO (Fin.castLE hno i) : ι → R) := by
  obtain ⟨n', o', hno, bO, bN, a, ha⟩ :=
    Submodule.exists_smith_normal_form_of_le (Pi.basisFun R ι) N O hNO
  have h1 : n' = n := by rw [← hN, finrank_eq_card_basis bN, Fintype.card_fin]
  have h2 : o' = o := by rw [← hO, finrank_eq_card_basis bO, Fintype.card_fin]
  subst h1 h2
  refine ⟨hno, bO, bN, a, fun i hi => bN.ne_zero i ?_, ha⟩
  apply Subtype.ext
  simp [ha, hi]

/-- Smith normal form for nested submodules whose ranks differ by one, with the kernel
basis indexed by `Fin n ⊕ Unit`. -/
theorem smith_step_succ {ι : Type*} [Fintype ι] {n : ℕ} (N O : Submodule R (ι → R)) (hNO : N ≤ O)
    (hN : finrank R N = n) (hO : finrank R O = n + 1) :
    ∃ (bO : Basis (Fin n ⊕ Unit) R O) (bN : Basis (Fin n) R N) (a : Fin n → R),
      (∀ i, a i ≠ 0) ∧ ∀ i, (bN i : ι → R) = a i • (bO (Sum.inl i) : ι → R) := by
  obtain ⟨hno, bO, bN, a, ha0, ha⟩ := smith_step N O hNO hN hO
  let e : Fin (n + 1) ≃ Fin n ⊕ Unit :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv)
  refine ⟨bO.reindex e, bN, a, ha0, fun i => ?_⟩
  have : (bO.reindex e) (Sum.inl i) = bO (Fin.castLE hno i) := by
    rw [Module.Basis.reindex_apply]; congr 1
  rw [ha i, this]

/-- Smith normal form for a full-rank submodule of a finite free module. -/
theorem smith_step_top {ι : Type*} [Fintype ι] {n : ℕ} (N : Submodule R (ι → R))
    (hN : finrank R N = n) (hO : Fintype.card ι = n) :
    ∃ (bO : Basis (Fin n) R (ι → R)) (bN : Basis (Fin n) R N) (a : Fin n → R),
      (∀ i, a i ≠ 0) ∧ ∀ i, (bN i : ι → R) = a i • bO i := by
  obtain ⟨hno, bO, bN, a, ha0, ha⟩ := smith_step N ⊤ le_top hN
    (by rw [finrank_top, Module.finrank_fintype_fun_eq_card, hO])
  refine ⟨bO.map (Submodule.topEquiv), bN, a, ha0, fun i => ?_⟩
  rw [ha i]
  simp

/-- Basis-level form of the central Smith form of the complex. -/
theorem exists_smith_bases {m0 m1 m2 : ℕ}
    (d0 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0) R)
    (d1 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) R)
    (d2 : Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) R)
    (h10 : d1 * d0 = 0) (h21 : d2 * d1 = 0)
    (r0 : d0.rank = m0) (r1 : d1.rank = m1) (r2 : d2.rank = m2) :
    ∃ (b0 : Basis (Fin m0) R (Fin m0 → R))
      (b1 : Basis (Fin m0 ⊕ Unit ⊕ Fin m1) R (Fin m0 ⊕ Unit ⊕ Fin m1 → R))
      (b2 : Basis (Fin m1 ⊕ Unit ⊕ Fin m2) R (Fin m1 ⊕ Unit ⊕ Fin m2 → R))
      (b3 : Basis (Fin m2) R (Fin m2 → R))
      (s0 : Fin m0 → R) (s1 : Fin m1 → R) (s2 : Fin m2 → R),
      (∀ j, s0 j ≠ 0) ∧ (∀ j, s1 j ≠ 0) ∧ (∀ j, s2 j ≠ 0) ∧
      (∀ j, d0 *ᵥ b0 j = s0 j • b1 (Sum.inl j)) ∧
      (∀ j, d1 *ᵥ b1 (Sum.inl j) = 0) ∧ (∀ u, d1 *ᵥ b1 (Sum.inr (Sum.inl u)) = 0) ∧
      (∀ j, d1 *ᵥ b1 (Sum.inr (Sum.inr j)) = s1 j • b2 (Sum.inl j)) ∧
      (∀ j, d2 *ᵥ b2 (Sum.inl j) = 0) ∧ (∀ u, d2 *ᵥ b2 (Sum.inr (Sum.inl u)) = 0) ∧
      (∀ j, d2 *ᵥ b2 (Sum.inr (Sum.inr j)) = s2 j • b3 j) := by
  set f0 := d0.mulVecLin
  set f1 := d1.mulVecLin
  set f2 := d2.mulVecLin
  have rf0 : finrank R (LinearMap.range f0) = m0 := r0
  have rf1 : finrank R (LinearMap.range f1) = m1 := r1
  have rf2 : finrank R (LinearMap.range f2) = m2 := r2
  have n0 := LinearMap.finrank_range_add_finrank_ker f0
  have n1 := LinearMap.finrank_range_add_finrank_ker f1
  have n2 := LinearMap.finrank_range_add_finrank_ker f2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit] at n0 n1 n2
  have k0 : LinearMap.ker f0 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have k1 : finrank R (LinearMap.ker f1) = m0 + 1 := by omega
  have k2 : finrank R (LinearMap.ker f2) = m1 + 1 := by omega
  have le1 : LinearMap.range f0 ≤ LinearMap.ker f1 := by
    rintro _ ⟨v, rfl⟩
    simp [f0, f1, Matrix.mulVec_mulVec, h10]
  have le2 : LinearMap.range f1 ≤ LinearMap.ker f2 := by
    rintro _ ⟨v, rfl⟩
    simp [f1, f2, Matrix.mulVec_mulVec, h21]
  obtain ⟨bO1, bN1, a1, ha1, h1⟩ := smith_step_succ _ _ le1 rf0 k1
  obtain ⟨bO2, bN2, a2, ha2, h2⟩ := smith_step_succ _ _ le2 rf1 k2
  obtain ⟨b3, bN3, a3, ha3, h3⟩ := smith_step_top (LinearMap.range f2) rf2 (by simp)
  obtain ⟨b1', hb1k, hb1f⟩ := exists_basis_sum_of_ker_range f1 bO1 bN2
  obtain ⟨b2', hb2k, hb2f⟩ := exists_basis_sum_of_ker_range f2 bO2 bN3
  have inj0 : Function.Injective f0 := LinearMap.ker_eq_bot.mp k0
  let e0 := LinearEquiv.ofInjective f0 inj0
  refine ⟨bN1.map e0.symm, b1'.reindex (Equiv.sumAssoc _ _ _),
    b2'.reindex (Equiv.sumAssoc _ _ _), b3, a1, a2, a3, ha1, ha2, ha3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have : f0 (e0.symm (bN1 j)) = bN1 j := by
      rw [← LinearEquiv.ofInjective_apply (h := inj0), LinearEquiv.apply_symm_apply]
    simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.sumAssoc_symm_apply_inl]
    rw [← Matrix.mulVecLin_apply, this, h1, hb1k]
  · intro j
    simp only [Module.Basis.reindex_apply, Equiv.sumAssoc_symm_apply_inl]
    rw [← Matrix.mulVecLin_apply, hb1k]
    exact (bO1 _).2
  · intro u
    simp only [Module.Basis.reindex_apply, Equiv.sumAssoc_symm_apply_inr_inl]
    rw [← Matrix.mulVecLin_apply, hb1k]
    exact (bO1 _).2
  · intro j
    simp only [Module.Basis.reindex_apply, Equiv.sumAssoc_symm_apply_inr_inr,
      Equiv.sumAssoc_symm_apply_inl]
    rw [← Matrix.mulVecLin_apply, hb1f, h2, hb2k]
  · intro j
    simp only [Module.Basis.reindex_apply, Equiv.sumAssoc_symm_apply_inl]
    rw [← Matrix.mulVecLin_apply, hb2k]
    exact (bO2 _).2
  · intro u
    simp only [Module.Basis.reindex_apply, Equiv.sumAssoc_symm_apply_inr_inl]
    rw [← Matrix.mulVecLin_apply, hb2k]
    exact (bO2 _).2
  · intro j
    simp only [Module.Basis.reindex_apply, Equiv.sumAssoc_symm_apply_inr_inr]
    rw [← Matrix.mulVecLin_apply, hb2f, h3]

/-- Central Smith form over an arbitrary principal ideal domain. -/
theorem exists_smith_basis_change_of_pid {m0 m1 m2 : ℕ}
    (d0 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0) R)
    (d1 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) R)
    (d2 : Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) R)
    (h10 : d1 * d0 = 0) (h21 : d2 * d1 = 0)
    (r0 : d0.rank = m0) (r1 : d1.rank = m1) (r2 : d2.rank = m2) :
    ∃ (g0 : Matrix (Fin m0) (Fin m0) R)
      (g1 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0 ⊕ Unit ⊕ Fin m1) R)
      (g2 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) R)
      (g3 : Matrix (Fin m2) (Fin m2) R)
      (s0 : Fin m0 → R) (s1 : Fin m1 → R) (s2 : Fin m2 → R),
      IsUnit g0.det ∧ IsUnit g1.det ∧ IsUnit g2.det ∧ IsUnit g3.det ∧
      (∀ j, s0 j ≠ 0) ∧ (∀ j, s1 j ≠ 0) ∧ (∀ j, s2 j ≠ 0) ∧
      g1 * d0 = (Matrix.fromRows (Matrix.diagonal s0) 0 :
        Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0) R) * g0 ∧
      g2 * d1 = (Matrix.fromBlocks 0 (Matrix.fromCols 0 (Matrix.diagonal s1)) 0 0 :
        Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) R) * g1 ∧
      g3 * d2 = (Matrix.fromCols 0 (Matrix.fromCols 0 (Matrix.diagonal s2)) :
        Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) R) * g2 := by
  obtain ⟨b0, b1, b2, b3, s0, s1, s2, hs0, hs1, hs2, e0, e1B, e1H, e1E, e2B, e2H, e2E⟩ :=
    exists_smith_bases d0 d1 d2 h10 h21 r0 r1 r2
  refine ⟨_, _, _, _, s0, s1, s2, isUnit_det_toMatrix b0, isUnit_det_toMatrix b1,
    isUnit_det_toMatrix b2, isUnit_det_toMatrix b3, hs0, hs1, hs2, ?_, ?_, ?_⟩
  · apply toMatrix_mul_eq
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, e0]
    rcases i with i | i | i
    · simp [Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
      split_ifs with h <;> simp [h]
    · simp
    · simp
  · apply toMatrix_mul_eq
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
    rcases j with j | j | j
    · rw [e1B]; rcases i with i | i | i <;> simp
    · rw [e1H]; rcases i with i | i | i <;> simp
    · rw [e1E]
      rcases i with i | i | i
      · simp [Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
        split_ifs with h <;> simp [h]
      · simp
      · simp
  · apply toMatrix_mul_eq
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
    rcases j with j | j | j
    · rw [e2B]; simp
    · rw [e2H]; simp
    · rw [e2E]
      simp [Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
      split_ifs with h <;> simp [h]

/-- Central Smith form of a four-term complex over `ℤ_[2]` with cohomology ranks
`0, 1, 1, 0`, expressed without inverses: `g (i+1) * d i = smith i * g i`. -/
theorem exists_smith_basis_change {m0 m1 m2 : ℕ}
    (d0 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0) ℤ_[2])
    (d1 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2])
    (d2 : Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2])
    (h10 : d1 * d0 = 0) (h21 : d2 * d1 = 0)
    (r0 : d0.rank = m0) (r1 : d1.rank = m1) (r2 : d2.rank = m2) :
    ∃ (g0 : Matrix (Fin m0) (Fin m0) ℤ_[2])
      (g1 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2])
      (g2 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2])
      (g3 : Matrix (Fin m2) (Fin m2) ℤ_[2])
      (s0 : Fin m0 → ℤ_[2]) (s1 : Fin m1 → ℤ_[2]) (s2 : Fin m2 → ℤ_[2]),
      IsUnit g0.det ∧ IsUnit g1.det ∧ IsUnit g2.det ∧ IsUnit g3.det ∧
      (∀ j, s0 j ≠ 0) ∧ (∀ j, s1 j ≠ 0) ∧ (∀ j, s2 j ≠ 0) ∧
      g1 * d0 = (Matrix.fromRows (Matrix.diagonal s0) 0 :
        Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0) ℤ_[2]) * g0 ∧
      g2 * d1 = (Matrix.fromBlocks 0 (Matrix.fromCols 0 (Matrix.diagonal s1)) 0 0 :
        Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2]) * g1 ∧
      g3 * d2 = (Matrix.fromCols 0 (Matrix.fromCols 0 (Matrix.diagonal s2)) :
        Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2]) * g2 :=
  exists_smith_basis_change_of_pid d0 d1 d2 h10 h21 r0 r1 r2

/-- The same statement in conjugation form: `g (i+1) * d i * (g i)⁻¹ = smith i`. -/
theorem exists_smith_basis_change_inv {m0 m1 m2 : ℕ}
    (d0 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0) ℤ_[2])
    (d1 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2])
    (d2 : Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2])
    (h10 : d1 * d0 = 0) (h21 : d2 * d1 = 0)
    (r0 : d0.rank = m0) (r1 : d1.rank = m1) (r2 : d2.rank = m2) :
    ∃ (g0 : Matrix (Fin m0) (Fin m0) ℤ_[2])
      (g1 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2])
      (g2 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2])
      (g3 : Matrix (Fin m2) (Fin m2) ℤ_[2])
      (s0 : Fin m0 → ℤ_[2]) (s1 : Fin m1 → ℤ_[2]) (s2 : Fin m2 → ℤ_[2]),
      IsUnit g0.det ∧ IsUnit g1.det ∧ IsUnit g2.det ∧ IsUnit g3.det ∧
      (∀ j, s0 j ≠ 0) ∧ (∀ j, s1 j ≠ 0) ∧ (∀ j, s2 j ≠ 0) ∧
      g1 * d0 * g0⁻¹ = Matrix.fromRows (Matrix.diagonal s0) 0 ∧
      g2 * d1 * g1⁻¹ = Matrix.fromBlocks 0 (Matrix.fromCols 0 (Matrix.diagonal s1)) 0 0 ∧
      g3 * d2 * g2⁻¹ = Matrix.fromCols 0 (Matrix.fromCols 0 (Matrix.diagonal s2)) := by
  obtain ⟨g0, g1, g2, g3, s0, s1, s2, u0, u1, u2, u3, hs0, hs1, hs2, e0, e1, e2⟩ :=
    exists_smith_basis_change d0 d1 d2 h10 h21 r0 r1 r2
  refine ⟨g0, g1, g2, g3, s0, s1, s2, u0, u1, u2, u3, hs0, hs1, hs2, ?_, ?_, ?_⟩
  · rw [e0, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u0, Matrix.mul_one]
  · rw [e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u1, Matrix.mul_one]
  · rw [e2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u2, Matrix.mul_one]

/-- Base change: along any ring homomorphism `ι : ℤ_[2] →+* A` the mapped change-of-basis
matrices are invertible and carry the mapped complex to the mapped Smith form. -/
theorem exists_smith_basis_change_map {m0 m1 m2 : ℕ} {A : Type*} [CommRing A]
    (ι : ℤ_[2] →+* A)
    (d0 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0) ℤ_[2])
    (d1 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2])
    (d2 : Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2])
    (h10 : d1 * d0 = 0) (h21 : d2 * d1 = 0)
    (r0 : d0.rank = m0) (r1 : d1.rank = m1) (r2 : d2.rank = m2) :
    ∃ (g0 : Matrix (Fin m0) (Fin m0) ℤ_[2])
      (g1 : Matrix (Fin m0 ⊕ Unit ⊕ Fin m1) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2])
      (g2 : Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2])
      (g3 : Matrix (Fin m2) (Fin m2) ℤ_[2])
      (s0 : Fin m0 → ℤ_[2]) (s1 : Fin m1 → ℤ_[2]) (s2 : Fin m2 → ℤ_[2]),
      (∀ j, s0 j ≠ 0) ∧ (∀ j, s1 j ≠ 0) ∧ (∀ j, s2 j ≠ 0) ∧
      IsUnit (g0.map ι).det ∧ IsUnit (g1.map ι).det ∧ IsUnit (g2.map ι).det ∧
      IsUnit (g3.map ι).det ∧
      g1.map ι * d0.map ι = (Matrix.fromRows (Matrix.diagonal s0) 0).map ι * g0.map ι ∧
      g2.map ι * d1.map ι =
        (Matrix.fromBlocks 0 (Matrix.fromCols 0 (Matrix.diagonal s1)) 0 0 :
          Matrix (Fin m1 ⊕ Unit ⊕ Fin m2) (Fin m0 ⊕ Unit ⊕ Fin m1) ℤ_[2]).map ι * g1.map ι ∧
      g3.map ι * d2.map ι =
        (Matrix.fromCols 0 (Matrix.fromCols 0 (Matrix.diagonal s2)) :
          Matrix (Fin m2) (Fin m1 ⊕ Unit ⊕ Fin m2) ℤ_[2]).map ι * g2.map ι := by
  obtain ⟨g0, g1, g2, g3, s0, s1, s2, u0, u1, u2, u3, hs0, hs1, hs2, e0, e1, e2⟩ :=
    exists_smith_basis_change d0 d1 d2 h10 h21 r0 r1 r2
  have hu : ∀ {n : Type} [Fintype n] [DecidableEq n] (g : Matrix n n ℤ_[2]),
      IsUnit g.det → IsUnit (g.map ι).det := fun g h => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.map ι
  refine ⟨g0, g1, g2, g3, s0, s1, s2, hs0, hs1, hs2, hu g0 u0, hu g1 u1, hu g2 u2, hu g3 u3,
    ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, e0, Matrix.map_mul]
  · rw [← Matrix.map_mul, e1, Matrix.map_mul]
  · rw [← Matrix.map_mul, e2, Matrix.map_mul]

end ZInQ.Contrib.OneProof.ClearingLeaf
