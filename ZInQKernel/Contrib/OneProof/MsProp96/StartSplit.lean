import ZInQKernel.Contrib.OneProof.MsProp96.StartAlgebra

/-!
# The integral cancellation over a principal ideal domain

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity" (tex 4976–4993): over `R = Λ_𝔭`, a discrete valuation ring, cancel the
degree-zero and degree-three disks of the four-term complex.

Over a principal ideal domain `R`, let `C⁰ --d⁰--> C¹ --d¹--> C² --d²--> C³` be a complex of
finite free modules with `d⁰` injective and `d²` generically surjective (`(d²)ᵀ` injective). The
saturation of `im d⁰` is a direct summand (Smith normal form), and so is `ker d²`; in adapted
bases of `C¹` and `C²`

  `d⁰ = [A₀; 0]`, `d¹ = [[0, 0], [0, D]]`, `d² = [A₃, 0]`, with `det A₀ ≠ 0`, `det A₃ ≠ 0`.

The disks `A₀` and `A₃` are the degree-zero and degree-three disks of the text; when the residual
`H⁰` and `H³` of the fibre vanish they are unit disks, and in general their determinants are the
orders of the torsion of `H¹` coming from `C⁰` and of `H³`.

* `exists_split_injective` (PROVED): for an injective `d : R^{ι₀} → R^{ι₁}` there is a basis of
  `R^{ι₁}` in which `d = [A; 0]`, `det A ≠ 0` (Smith normal form of `im d`).
* `CancelData C n` (data): the adapted bases and blocks; `nonempty_cancelData` (PROVED).
* `CancelData.map`, `CancelData.hDz`, `CancelData.hwD`: transport along a ring map, and the
  surviving cycle and functional.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open Matrix ZInQ.Contrib.CloudB3RC53.Torsion

section Split

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {ι0 ι1 : Type*} [Fintype ι0] [Fintype ι1] [DecidableEq ι0] [DecidableEq ι1]

/-- **The saturation of the image of an injective map is a direct summand** (Smith normal form):
for an injective `d : R^{ι₀} → R^{ι₁}` with `#ι₁ = #ι₀ + n` there are mutually inverse `T, T⁻¹`
and a relabelling `ι₁ ≃ ι₀ ⊕ Fin n` with `T d = [A; 0]`, `det A ≠ 0`. Kind: PROVED. -/
theorem exists_split_injective (d : Matrix ι1 ι0 R) (hd : Function.Injective d.mulVec) (n : ℕ)
    (hn : Fintype.card ι1 = Fintype.card ι0 + n) :
    ∃ (T Ti : Matrix ι1 ι1 R) (e : ι1 ≃ ι0 ⊕ Fin n) (A : Matrix ι0 ι0 R),
      T * Ti = 1 ∧ (T * d).submatrix e.symm id = fromRows A 0 ∧ A.det ≠ 0 := by
  classical
  set N := LinearMap.range (Matrix.mulVecLin d) with hN
  obtain ⟨m, snf⟩ := N.smithNormalForm (Pi.basisFun R ι1)
  have hm : m = Fintype.card ι0 := by
    have h1 : Module.finrank R N = m := by simpa using Module.finrank_eq_card_basis snf.bN
    have h2 : Module.finrank R N = Fintype.card ι0 := by
      rw [hN, LinearMap.finrank_range_of_inj (f := Matrix.mulVecLin d) hd]; simp
    omega
  let s : Set ι1 := Set.range snf.f
  have hcs : Fintype.card s = m := by
    simp [s, Set.card_range_of_injective snf.f.injective]
  have hcc : Fintype.card {x // x ∉ s} = n := by
    rw [Fintype.card_subtype_compl, hcs]; omega
  let g : s ≃ ι0 := (Equiv.ofInjective snf.f snf.f.injective).symm.trans
    (Fintype.equivFinOfCardEq hm.symm).symm
  let gc : {x // x ∉ s} ≃ Fin n := Fintype.equivFinOfCardEq hcc
  let e : ι1 ≃ ι0 ⊕ Fin n := (Equiv.sumCompl (· ∈ s)).symm.trans (Equiv.sumCongr g gc)
  set T : Matrix ι1 ι1 R := LinearMap.toMatrix' snf.bM.equivFun.toLinearMap with hT
  set Ti : Matrix ι1 ι1 R := LinearMap.toMatrix' snf.bM.equivFun.symm.toLinearMap with hTi
  have hTTi : T * Ti = 1 := by
    rw [hT, hTi, ← LinearMap.toMatrix'_comp]; simp
  have hTiT : Ti * T = 1 := mul_eq_one_comm.mp hTTi
  have hTv : ∀ v, T *ᵥ v = snf.bM.equivFun v := fun v => by
    rw [hT, LinearMap.toMatrix'_mulVec]; rfl
  -- the rows outside the image of `f` vanish
  have hzero : ∀ k : Fin n, ∀ j : ι0, (T * d) (e.symm (Sum.inr k)) j = 0 := by
    intro k j
    have hcol : (T * d) (e.symm (Sum.inr k)) j = (T *ᵥ (d *ᵥ Pi.single j 1)) (e.symm (Sum.inr k)) := by
      rw [mulVec_mulVec, mulVec_single_one]; rfl
    have hmem : d *ᵥ Pi.single j 1 ∈ N := ⟨Pi.single j 1, rfl⟩
    have hnot : e.symm (Sum.inr k) ∉ Set.range snf.f := by
      have : e.symm (Sum.inr k) = (gc.symm k : ι1) := rfl
      rw [this]; exact (gc.symm k).2
    rw [hcol, hTv, Module.Basis.equivFun_apply]
    exact snf.repr_eq_zero_of_notMem_range ⟨_, hmem⟩ hnot
  set A : Matrix ι0 ι0 R := ((T * d).submatrix e.symm id).toRows₁ with hA
  have hblock : (T * d).submatrix e.symm id = fromRows A 0 := by
    ext (i | k) j
    · simp [hA, toRows₁]
    · simpa using hzero k j
  refine ⟨T, Ti, e, A, hTTi, hblock, ?_⟩
  intro hdet
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hy0
  have h1 : ((T * d).submatrix e.symm id) *ᵥ y = 0 := by
    rw [hblock, fromRows_mulVec, hy]; ext (i | i) <;> simp
  have h2 : (T * d) *ᵥ y = 0 := by
    have : ((T * d).submatrix e.symm (Equiv.refl ι0)) *ᵥ (y ∘ Equiv.refl ι0) =
        ((T * d) *ᵥ y) ∘ e.symm := submatrix_mulVec_equiv _ _ _ _
    ext x
    have hx := congrFun this (e x)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hx
    rw [← hx]
    exact congrFun h1 (e x)
  have h3 : d *ᵥ y = 0 := by
    calc d *ᵥ y = (Ti * T) *ᵥ (d *ᵥ y) := by rw [hTiT, one_mulVec]
      _ = 0 := by
        rw [← mulVec_mulVec, show T *ᵥ (d *ᵥ y) = 0 by rw [mulVec_mulVec]; exact h2, mulVec_zero]
  exact hd (h3.trans (mulVec_zero d).symm)

end Split

/-! ### The cancellation data -/

section Data

variable {R : Type*} [CommRing R] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- **The cancellation of the degree-zero and degree-three disks**, as data (tex 4983–4986):
adapted bases of `C¹`, `C²` in which `d⁰ = [A₀; 0]`, `d¹ = [[0, 0], [0, D]]`, `d² = [A₃, 0]`.
Kind: definition (data). -/
structure CancelData (C : FourCx R ι0 ι1 ι2 ι3) (n : ℕ) where
  /-- the new basis of `C¹` (coordinates) -/
  T1 : Matrix ι1 ι1 R
  /-- its inverse -/
  T1i : Matrix ι1 ι1 R
  /-- the new basis of `C²` (coordinates) -/
  T2 : Matrix ι2 ι2 R
  /-- its inverse -/
  T2i : Matrix ι2 ι2 R
  h1 : T1 * T1i = 1
  h2 : T2 * T2i = 1
  /-- `C¹ = (saturation of im d⁰) ⊕ (surviving part)` -/
  e1 : ι1 ≃ ι0 ⊕ Fin n
  /-- `C² = (complement of ker d²) ⊕ ker d²` -/
  e2 : ι2 ≃ ι3 ⊕ Fin n
  /-- the degree-zero disk -/
  A0 : Matrix ι0 ι0 R
  /-- the degree-three disk -/
  A3 : Matrix ι3 ι3 R
  /-- the surviving square block -/
  D : Matrix (Fin n) (Fin n) R
  hb0 : (T1 * C.d0).submatrix e1.symm id = fromRows A0 0
  hb1 : (T2 * C.d1 * T1i).submatrix e2.symm e1.symm = fromBlocks 0 0 0 D
  hb2 : (C.d2 * T2i).submatrix id e2.symm = fromCols A3 0
  hA0 : A0.det ≠ 0
  hA3 : A3.det ≠ 0

/-- **The cancellation exists over a principal ideal domain** when `d⁰` is injective and `d²` is
generically surjective (tex 4983–4986). Kind: PROVED. -/
theorem nonempty_cancelData [IsDomain R] [IsPrincipalIdealRing R] (C : FourCx R ι0 ι1 ι2 ι3)
    (hd0 : Function.Injective C.d0.mulVec) (hd2 : Function.Injective C.d2ᵀ.mulVec) (n : ℕ)
    (hn1 : Fintype.card ι1 = Fintype.card ι0 + n) (hn2 : Fintype.card ι2 = Fintype.card ι3 + n) :
    Nonempty (CancelData C n) := by
  obtain ⟨T1, T1i, e1, A0, h1, hb0, hA0⟩ := exists_split_injective C.d0 hd0 n hn1
  obtain ⟨T', T'i, e2, A', h', hb', hA'⟩ := exists_split_injective C.d2ᵀ hd2 n hn2
  have h2 : T'iᵀ * T'ᵀ = 1 := by rw [← transpose_mul, h', transpose_one]
  have hb2 : (C.d2 * T'ᵀ).submatrix id e2.symm = fromCols A'ᵀ 0 := by
    have := congrArg Matrix.transpose hb'
    rw [transpose_submatrix, transpose_mul, transpose_transpose, transpose_fromRows,
      transpose_zero] at this
    exact this
  have hA3 : A'ᵀ.det ≠ 0 := by rwa [det_transpose]
  set Y := (T'iᵀ * C.d1 * T1i).submatrix e2.symm e1.symm with hY
  have hT1 : T1i * T1 = 1 := mul_eq_one_comm.mp h1
  have hT2 : T'ᵀ * T'iᵀ = 1 := mul_eq_one_comm.mp h2
  have hY1 : ∀ i a, Y i (Sum.inl a) = 0 := by
    have e : Y * ((T1 * C.d0).submatrix e1.symm id) = 0 := by
      rw [hY, submatrix_mul_equiv]
      rw [show T'iᵀ * C.d1 * T1i * (T1 * C.d0) = T'iᵀ * (C.d1 * (T1i * T1) * C.d0) by
        simp only [Matrix.mul_assoc], hT1, Matrix.mul_one, C.d10, Matrix.mul_zero]
      rfl
    rw [hb0] at e
    have e' : Y.submatrix id Sum.inl * A0 = 0 := by
      ext i a; have := congrFun (congrFun e i) a
      simpa [mul_apply, Fintype.sum_sum_type] using this
    have e'' : A0.det • Y.submatrix id Sum.inl = 0 := by
      calc A0.det • Y.submatrix id Sum.inl = Y.submatrix id Sum.inl * (A0 * A0.adjugate) := by
            rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
        _ = 0 := by rw [← Matrix.mul_assoc, e', Matrix.zero_mul]
    intro i a
    have := congrFun (congrFun e'' i) a
    simp only [Matrix.smul_apply, smul_eq_mul, submatrix_apply, id, Matrix.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hA0
  have hY2 : ∀ b j, Y (Sum.inl b) j = 0 := by
    have e : ((C.d2 * T'ᵀ).submatrix id e2.symm) * Y = 0 := by
      rw [hY, submatrix_mul_equiv]
      rw [show C.d2 * T'ᵀ * (T'iᵀ * C.d1 * T1i) = C.d2 * (T'ᵀ * T'iᵀ) * C.d1 * T1i by
        simp only [Matrix.mul_assoc], hT2, Matrix.mul_one, C.d21, Matrix.zero_mul]
      rfl
    rw [hb2] at e
    have e' : A'ᵀ * Y.submatrix Sum.inl id = 0 := by
      ext b j; have := congrFun (congrFun e b) j
      simpa [mul_apply, Fintype.sum_sum_type] using this
    have e'' : A'ᵀ.det • Y.submatrix Sum.inl id = 0 := by
      calc A'ᵀ.det • Y.submatrix Sum.inl id = (A'ᵀ.adjugate * A'ᵀ) * Y.submatrix Sum.inl id := by
            rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = 0 := by rw [Matrix.mul_assoc, e', Matrix.mul_zero]
    intro b j
    have := congrFun (congrFun e'' b) j
    simp only [Matrix.smul_apply, smul_eq_mul, submatrix_apply, id, Matrix.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hA3
  refine ⟨⟨T1, T1i, T'iᵀ, T'ᵀ, h1, h2, e1, e2, A0, A'ᵀ, Y.submatrix Sum.inr Sum.inr, hb0, ?_,
    hb2, hA0, hA3⟩⟩
  rw [← hY]
  ext (i | i) (j | j)
  · simpa using hY1 (Sum.inl i) j
  · simpa using hY2 i (Sum.inr j)
  · simpa using hY1 (Sum.inr i) j
  · rfl

namespace CancelData

variable {C : FourCx R ι0 ι1 ι2 ι3} {n : ℕ} (cd : CancelData C n)

/-- The surviving class: the surviving coordinates of `z` (definition). -/
def zS (z : ι1 → R) : Fin n → R := fun k => (cd.T1 *ᵥ z) (cd.e1.symm (Sum.inr k))

/-- The surviving coordinates of the functional `λ` (definition). -/
def wS (lam : ι2 → R) : Fin n → R := fun k => (lam ᵥ* cd.T2i) (cd.e2.symm (Sum.inr k))

/-- The torsion factor of the cancellation (definition): the determinants of the basis changes and
of the two cancelled disks, with the orientation sign. -/
def factor (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) : R :=
  cd.T1i.det * cd.T2.det *
    (((orientSign (cancelOrient cd.e1 cd.e2 σ) : ℤ) : R) * cd.A0.det * cd.A3.det)

/-- **The surviving class is a cycle of `D`**. Kind: PROVED. -/
theorem hDz {z : ι1 → R} (hz : C.d1 *ᵥ z = 0) : cd.D *ᵥ cd.zS z = 0 := by
  have e : ((cd.T2 * C.d1 * cd.T1i).submatrix cd.e2.symm cd.e1.symm) *ᵥ
      ((cd.T1 *ᵥ z) ∘ cd.e1.symm) = ((cd.T2 * C.d1 * cd.T1i) *ᵥ (cd.T1 *ᵥ z)) ∘ cd.e2.symm := by
    rw [submatrix_mulVec_equiv]
    congr 2; ext; simp
  have e2 : (cd.T2 * C.d1 * cd.T1i) *ᵥ (cd.T1 *ᵥ z) = 0 := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp cd.h1,
      Matrix.mul_one, ← mulVec_mulVec, hz, mulVec_zero]
  rw [e2, cd.hb1] at e
  ext k
  have := congrFun e (Sum.inr k)
  simpa [mulVec, dotProduct, Fintype.sum_sum_type, zS] using this

/-- **The surviving functional is closed for `D`**. Kind: PROVED. -/
theorem hwD {lam : ι2 → R} (hlam : lam ᵥ* C.d1 = 0) : cd.wS lam ᵥ* cd.D = 0 := by
  have e : ((lam ᵥ* cd.T2i) ∘ cd.e2.symm) ᵥ*
      ((cd.T2 * C.d1 * cd.T1i).submatrix cd.e2.symm cd.e1.symm) =
      ((lam ᵥ* cd.T2i) ᵥ* (cd.T2 * C.d1 * cd.T1i)) ∘ cd.e1.symm := by
    rw [submatrix_vecMul_equiv]
    congr 2; ext; simp
  have e2 : (lam ᵥ* cd.T2i) ᵥ* (cd.T2 * C.d1 * cd.T1i) = 0 := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.mp cd.h2,
      Matrix.one_mul, ← vecMul_vecMul, hlam, zero_vecMul]
  rw [e2, cd.hb1] at e
  ext k
  have := congrFun e (Sum.inr k)
  simpa [vecMul, dotProduct, Fintype.sum_sum_type, wS] using this

end CancelData

/-- The image of a four-term complex under a ring map (definition). -/
def fcMap {S : Type*} [CommRing S] (C : FourCx R ι0 ι1 ι2 ι3) (φ : R →+* S) :
    FourCx S ι0 ι1 ι2 ι3 where
  d0 := C.d0.map φ
  d1 := C.d1.map φ
  d2 := C.d2.map φ
  d10 := by rw [← Matrix.map_mul, C.d10]; exact Matrix.map_zero _ φ.map_zero
  d21 := by rw [← Matrix.map_mul, C.d21]; exact Matrix.map_zero _ φ.map_zero

/-- **The cancellation transported along an injective ring map to a domain** (definition). -/
def CancelData.map {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S) (hφ : Function.Injective φ)
    {C : FourCx R ι0 ι1 ι2 ι3} {n : ℕ} (cd : CancelData C n) : CancelData (fcMap C φ) n where
  T1 := cd.T1.map φ
  T1i := cd.T1i.map φ
  T2 := cd.T2.map φ
  T2i := cd.T2i.map φ
  h1 := by rw [← Matrix.map_mul, cd.h1]; exact Matrix.map_one _ φ.map_zero φ.map_one
  h2 := by rw [← Matrix.map_mul, cd.h2]; exact Matrix.map_one _ φ.map_zero φ.map_one
  e1 := cd.e1
  e2 := cd.e2
  A0 := cd.A0.map φ
  A3 := cd.A3.map φ
  D := cd.D.map φ
  hb0 := by
    change (cd.T1.map φ * C.d0.map φ).submatrix cd.e1.symm id = _
    rw [← Matrix.map_mul, Matrix.submatrix_map, cd.hb0]
    ext (i | i) j <;> simp
  hb1 := by
    change (cd.T2.map φ * C.d1.map φ * cd.T1i.map φ).submatrix cd.e2.symm cd.e1.symm = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.submatrix_map, cd.hb1]
    ext (i | i) (j | j) <;> simp
  hb2 := by
    change (C.d2.map φ * cd.T2i.map φ).submatrix id cd.e2.symm = _
    rw [← Matrix.map_mul, Matrix.submatrix_map, cd.hb2]
    ext i (j | j) <;> simp
  hA0 := by
    rw [show (cd.A0.map φ).det = φ cd.A0.det from (RingHom.map_det φ cd.A0).symm]
    exact (map_ne_zero_iff φ hφ).mpr cd.hA0
  hA3 := by
    rw [show (cd.A3.map φ).det = φ cd.A3.det from (RingHom.map_det φ cd.A3).symm]
    exact (map_ne_zero_iff φ hφ).mpr cd.hA3

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
  [DecidableEq ι3] in
theorem fcMap_hz {S : Type*} [CommRing S] (C : FourCx R ι0 ι1 ι2 ι3) (φ : R →+* S) {z : ι1 → R}
    (hz : C.d1 *ᵥ z = 0) : (fcMap C φ).d1 *ᵥ (φ ∘ z) = 0 := by
  ext i
  have := RingHom.map_mulVec φ C.d1 z i
  rw [hz] at this
  simpa [fcMap] using this.symm

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
  [DecidableEq ι3] in
theorem fcMap_hlam {S : Type*} [CommRing S] (C : FourCx R ι0 ι1 ι2 ι3) (φ : R →+* S)
    {lam : ι2 → R} (hlam : lam ᵥ* C.d1 = 0) : (φ ∘ lam) ᵥ* (fcMap C φ).d1 = 0 := by
  ext i
  have := RingHom.map_vecMul φ C.d1 lam i
  rw [hlam] at this
  simpa [fcMap] using this.symm

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- `d⁰` is injective when its image under an injective ring map is. Kind: PROVED. -/
theorem injective_d0_of_map {S : Type*} [CommRing S] (C : FourCx R ι0 ι1 ι2 ι3) (φ : R →+* S)
    (hφ : Function.Injective φ) (h : Function.Injective (fcMap C φ).d0.mulVec) :
    Function.Injective C.d0.mulVec := by
  intro v v' hv
  have e : (fcMap C φ).d0 *ᵥ (φ ∘ v) = (fcMap C φ).d0 *ᵥ (φ ∘ v') := by
    ext i
    have h1 := RingHom.map_mulVec φ C.d0 v i
    have h2 := RingHom.map_mulVec φ C.d0 v' i
    simp only [fcMap] at h1 h2 ⊢
    rw [← h1, ← h2, hv]
  ext a
  exact hφ (congrFun (h e) a)

omit [Fintype ι0] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- `(d²)ᵀ` is injective when its image under an injective ring map is. Kind: PROVED. -/
theorem injective_d2T_of_map {S : Type*} [CommRing S] (C : FourCx R ι0 ι1 ι2 ι3) (φ : R →+* S)
    (hφ : Function.Injective φ) (h : Function.Injective (fcMap C φ).d2ᵀ.mulVec) :
    Function.Injective C.d2ᵀ.mulVec := by
  intro v v' hv
  have e : (fcMap C φ).d2ᵀ *ᵥ (φ ∘ v) = (fcMap C φ).d2ᵀ *ᵥ (φ ∘ v') := by
    ext i
    have h1 := RingHom.map_mulVec φ C.d2ᵀ v i
    have h2 := RingHom.map_mulVec φ C.d2ᵀ v' i
    simp only [fcMap, transpose_map] at h1 h2 ⊢
    rw [← h1, ← h2, hv]
  ext a
  exact hφ (congrFun (h e) a)

theorem CancelData.map_zS {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S)
    (hφ : Function.Injective φ) {C : FourCx R ι0 ι1 ι2 ι3} {n : ℕ} (cd : CancelData C n)
    (z : ι1 → R) : (cd.map φ hφ).zS (φ ∘ z) = φ ∘ cd.zS z := by
  ext k; simp [CancelData.zS, CancelData.map, RingHom.map_mulVec]

theorem CancelData.map_factor_wS {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S)
    (hφ : Function.Injective φ) {C : FourCx R ι0 ι1 ι2 ι3} {n : ℕ} (cd : CancelData C n)
    (lam : ι2 → R) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) :
    (cd.map φ hφ).factor σ • (cd.map φ hφ).wS (φ ∘ lam) = φ ∘ (cd.factor σ • cd.wS lam) := by
  ext k
  simp [CancelData.factor, CancelData.wS, CancelData.map, RingHom.map_vecMul, RingHom.map_det]

/-- **The class-functional coordinate of the integral cancelled model** (tex 4958–4963,
4983–4986): for an injective ring map `φ : R → K` to a field, if the augmented image complex is
contractible, then `φ D`, the image of the surviving class and the image of the surviving
functional times the torsion factor have class-functional coordinate the Knudsen–Mumford
coordinate of the image complex. Kind: PROVED. -/
theorem CancelData.coord {K : Type*} [Field K] (φ : R →+* K) (hφ : Function.Injective φ)
    {C : FourCx R ι0 ι1 ι2 ι3} {n : ℕ} (cd : CancelData C n) (z : ι1 → R) (lam : ι2 → R)
    (hzK : (fcMap C φ).d1 *ᵥ (φ ∘ z) = 0) (hlamK : (φ ∘ lam) ᵥ* (fcMap C φ).d1 = 0)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit))
    (h : Contraction ((fcMap C φ).aug (φ ∘ z) (φ ∘ lam) hzK hlamK).toBased) :
    ZInQ.Manuscript.RC.Central.IsClassFunctionalCoord (cd.D.map φ) (φ ∘ cd.zS z)
      (φ ∘ (cd.factor σ • cd.wS lam)) (kmCoord (fcMap C φ) (φ ∘ z) (φ ∘ lam) hzK hlamK σ) := by
  set cK := cd.map φ hφ
  have key := kmCoord_cancel (fcMap C φ) (φ ∘ z) (φ ∘ lam) hzK hlamK σ h cK.T1 cK.T1i cK.T2
    cK.T2i cK.h1 cK.h2 cK.e1 cK.e2 cK.A0 cK.A3 cK.D cK.hb0 cK.hb1 cK.hb2 cK.hA3
  have key' : ZInQ.Manuscript.RC.Central.IsClassFunctionalCoord (cd.D.map φ)
      ((cd.map φ hφ).zS (φ ∘ z)) ((cd.map φ hφ).factor σ • (cd.map φ hφ).wS (φ ∘ lam))
      (kmCoord (fcMap C φ) (φ ∘ z) (φ ∘ lam) hzK hlamK σ) := key
  rw [cd.map_zS φ hφ z, cd.map_factor_wS φ hφ lam σ] at key'
  exact key'

/-- **The generic kernel of the integral cancelled model** (tex 4928–4934, 4987–4991): if the
augmented image complex is contractible, the image of the surviving class is nonzero and spans the
kernel of `φ D` over `K`, and `n > 0`. Kind: PROVED. -/
theorem CancelData.kernel {K : Type*} [Field K] (φ : R →+* K) (hφ : Function.Injective φ)
    {C : FourCx R ι0 ι1 ι2 ι3} {n : ℕ} (cd : CancelData C n) (z : ι1 → R) (lam : ι2 → R)
    (hzK : (fcMap C φ).d1 *ᵥ (φ ∘ z) = 0) (hlamK : (φ ∘ lam) ᵥ* (fcMap C φ).d1 = 0)
    (h : Contraction ((fcMap C φ).aug (φ ∘ z) (φ ∘ lam) hzK hlamK).toBased) :
    φ ∘ cd.zS z ≠ 0 ∧ (∀ x, (cd.D.map φ) *ᵥ x = 0 → ∃ a : K, x = a • (φ ∘ cd.zS z)) ∧
      0 < n := by
  set cK := cd.map φ hφ
  have key := kernel_cancel (fcMap C φ) (φ ∘ z) (φ ∘ lam) hzK hlamK h cK.T1 cK.T1i cK.T2
    cK.T2i cK.h1 cK.h2 cK.e1 cK.e2 cK.A0 cK.A3 cK.D cK.hb0 cK.hb1 cK.hb2 cK.hA3
  have key' : (cd.map φ hφ).zS (φ ∘ z) ≠ 0 ∧
      (∀ x, (cd.D.map φ) *ᵥ x = 0 → ∃ a : K, x = a • (cd.map φ hφ).zS (φ ∘ z)) ∧ 0 < n := key
  rw [cd.map_zS φ hφ z] at key'
  exact key'

end Data

/-! ### Generic exactness from a nonzero coordinate -/

section Exact

variable {K : Type*} [Field K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- **A nonzero Knudsen–Mumford coordinate forces a contractible augmented complex** (the torsion
of a non-contractible complex is `0` by definition). Kind: PROVED. -/
theorem nonempty_contraction_of_kmCoord_ne_zero (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K)
    (lam : ι2 → K) (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) (hu : kmCoord C z lam hz hlam σ ≠ 0) :
    Nonempty (Contraction (C.aug z lam hz hlam).toBased) := by
  by_contra hne
  apply hu
  unfold kmCoord torsion
  simp [hne]

/-- **`H⁰ = 0` generically**: a contraction of the augmented complex gives a left inverse of
`d⁰`. Kind: PROVED. -/
theorem injective_d0_of_contraction (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K) (lam : ι2 → K)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (h : Contraction (C.aug z lam hz hlam).toBased) :
    Function.Injective C.d0.mulVec := by
  set L : Matrix ι0 ι1 K := of fun a i => h.hEO (Sum.inl (Sum.inl a)) (Sum.inl i) with hL
  have hE12 : ∀ i j, h.hEO (Sum.inl i) (Sum.inr j) = 0 := fun i j =>
    contraction_hEO_eq_zero h _ _ (by simp [FourCx.toBased_degE, FourCx.toBased_degO])
  have hLd : L * C.d0 = 1 := by
    ext a a'
    have e := congrFun (congrFun h.htpy_E (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inl a'))
    simp [FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply, Fintype.sum_sum_type,
      hE12, one_apply] at e
    simpa [hL, mul_apply, one_apply] using e
  intro v v' hv
  calc v = (L * C.d0) *ᵥ v := by rw [hLd, one_mulVec]
    _ = (L * C.d0) *ᵥ v' := by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg _ hv
    _ = v' := by rw [hLd, one_mulVec]

/-- **`H³ = 0` generically**: a contraction of the augmented complex gives a right inverse of
`d²`. Kind: PROVED. -/
theorem injective_d2T_of_contraction (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K) (lam : ι2 → K)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (h : Contraction (C.aug z lam hz hlam).toBased) :
    Function.Injective C.d2ᵀ.mulVec := by
  set Rm : Matrix ι2 ι3 K := of fun j b => h.hEO (Sum.inr j) (Sum.inr (Sum.inl b)) with hRm
  have hO21 : ∀ i j, h.hOE (Sum.inr i) (Sum.inl j) = 0 := fun i j =>
    contraction_hOE_eq_zero h _ _ (by simp [FourCx.toBased_degE, FourCx.toBased_degO])
  have hO22 : ∀ i j, h.hOE (Sum.inr i) (Sum.inr j) = 0 := fun i j =>
    contraction_hOE_eq_zero h _ _ (by simp [FourCx.toBased_degE, FourCx.toBased_degO])
  have hdR : C.d2 * Rm = 1 := by
    ext b b'
    have e := congrFun (congrFun h.htpy_O (Sum.inr (Sum.inl b))) (Sum.inr (Sum.inl b'))
    simp [FourCx.toBased_dOE, FourCx.toBased_dEO, FourCx.aug, mul_apply, Fintype.sum_sum_type,
      hO21, hO22, one_apply] at e
    simpa [hRm, mul_apply, one_apply] using e
  have hRd : Rmᵀ * C.d2ᵀ = 1 := by rw [← transpose_mul, hdR, transpose_one]
  intro v v' hv
  calc v = (Rmᵀ * C.d2ᵀ) *ᵥ v := by rw [hRd, one_mulVec]
    _ = (Rmᵀ * C.d2ᵀ) *ᵥ v' := by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg _ hv
    _ = v' := by rw [hRd, one_mulVec]

end Exact

end ZInQ.Contrib.OneProof.MsProp96
