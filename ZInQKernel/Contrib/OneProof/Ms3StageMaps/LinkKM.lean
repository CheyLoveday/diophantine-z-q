import ZInQKernel.Contrib.CloudB3RC53.Torsion.KnudsenMumford

/-!
# Lane T5-A: invariance of the Knudsen–Mumford coordinate under homotopy equivalences

Manuscript `diophantine_zq.tex`: Definition `ex:arith-coordinate` (tex 3877–3892), Lemma
`ex:arith-central-specialization` (tex 3895–3986), Proposition `ex:arith-central-calibration`
(tex 3987–4141, esp. 4050–4064).

The tree's Knudsen–Mumford coordinate `kmCoord C z λ` of a class `z` and a closed functional `λ` of
a based four-term complex `C` is minus the torsion of the augmented complex `C.aug z λ`. This file
proves its behaviour under a chain map `f : C → C'` carrying the class to the class and pulling the
functional back to the functional, when `f` is a homotopy equivalence in the based sense: its
mapping cone `Cone f` is contractible. Then

  `kmCoord C' (f z) λ' = ± τ(Cone f) · kmCoord C z (λ' ∘ f)`,

with `τ(Cone f)` the torsion of the cone in the given bases (`kmCoord_eq_of_cone`). In particular
the coordinate changes by a unit, and by a unit of `ℤ₂` at the centre exactly when the torsion of
the cone is one there (the condition `λ = 1` of the comparison).

Contents (all PROVED):

* `tau_orient`: changing the orientation multiplies the torsion by a sign.
* `GlueData`, `glueCx`, `glueContr`, `tau_glue`: a based complex whose differential
  is block lower triangular for a quotient `A` and a subcomplex `B` is contractible when `A` and `B`
  are, with `τ = τ(A) τ(B)`.
* `shiftCx`, `shiftContr`, `tau_shift_mul`: the shift `C[1]` has torsion `± τ(C)⁻¹`.
* `BasedHom`, `BasedHom.cone`: chain maps of based complexes and their mapping cones.
* `FourHom`, `FourHom.toBased`, `FourHom.aug`: chain maps of four-term complexes and the induced
  maps of augmented complexes.
* **`kmCoord_eq_of_cone`**: the invariance.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageMaps

open Matrix ZInQ.Contrib.CloudB3RC53.Torsion

variable {R : Type*} [CommRing R]

/-! ### Orientations -/

section Orient

variable {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe] [DecidableEq κo]

/-- **Changing the orientation multiplies the torsion by a sign.** PROVED. -/
theorem tau_orient (C : BasedCx R κe κo) (h : Contraction C) (σ σ' : κe ≃ κo) :
    tau C h σ' = ((Equiv.Perm.sign (σ'.trans σ.symm) : ℤ) : R) * tau C h σ := by
  unfold tau
  have : (C.dOE + h.hOE).submatrix σ' id =
      ((C.dOE + h.hOE).submatrix σ id).submatrix (σ'.trans σ.symm) id := by
    ext i j
    simp
  rw [this, det_permute]

/-- A sign of a permutation is `1` or `-1` in any ring. PROVED. -/
theorem sign_cast_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (π : Equiv.Perm κ) :
    ((Equiv.Perm.sign π : ℤ) : R) = 1 ∨ ((Equiv.Perm.sign π : ℤ) : R) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

end Orient

/-! ### Block lower triangular complexes -/

section Glue

variable {αe αo βe βo : Type*} [Fintype αe] [Fintype αo] [Fintype βe] [Fintype βo]
  [DecidableEq αe] [DecidableEq αo] [DecidableEq βe] [DecidableEq βo]

/-- Degrees of a full block matrix. PROVED. -/
theorem hasDeg_fromBlocks₄ {m n m' n' : Type*} {A : Matrix m n R} {B : Matrix m n' R}
    {C : Matrix m' n R} {D : Matrix m' n' R} {bm : m → ℤ} {bn : n → ℤ} {bm' : m' → ℤ}
    {bn' : n' → ℤ} {a : ℤ} (hA : HasDeg A bm bn a) (hB : HasDeg B bm bn' a)
    (hC : HasDeg C bm' bn a) (hD : HasDeg D bm' bn' a) :
    HasDeg (fromBlocks A B C D) (Sum.elim bm bm') (Sum.elim bn bn') a := by
  rintro (i | i) (j | j) hij
  · exact hA i j hij
  · exact hB i j hij
  · exact hC i j hij
  · exact hD i j hij

/-- The connecting blocks of a block lower triangular differential: from the quotient `A` to the
subcomplex `B`, of degree one, with the cross term of `d² = 0`. -/
structure GlueData (A : BasedCx R αe αo) (B : BasedCx R βe βo) where
  /-- from the even part of `A` to the odd part of `B` -/
  gOE : Matrix βo αe R
  /-- from the odd part of `A` to the even part of `B` -/
  gEO : Matrix βe αo R
  hgE : gEO * A.dOE + B.dEO * gOE = 0
  hgO : gOE * A.dEO + B.dOE * gEO = 0
  deg_gOE : HasDeg gOE B.degO A.degE 1
  deg_gEO : HasDeg gEO B.degE A.degO 1

/-- **The block lower triangular complex** with quotient `A`, subcomplex `B` and connecting
blocks `g`. Kind: definition. -/
def glueCx (A : BasedCx R αe αo) (B : BasedCx R βe βo) (g : GlueData A B) :
    BasedCx R (αe ⊕ βe) (αo ⊕ βo) where
  degE := Sum.elim A.degE B.degE
  degO := Sum.elim A.degO B.degO
  even_degE := by rintro (i | i); exacts [A.even_degE i, B.even_degE i]
  odd_degO := by rintro (i | i); exacts [A.odd_degO i, B.odd_degO i]
  dOE := fromBlocks A.dOE 0 g.gOE B.dOE
  dEO := fromBlocks A.dEO 0 g.gEO B.dEO
  dd_E := by rw [fromBlocks_multiply]; simp [A.dd_E, B.dd_E, g.hgE]
  dd_O := by rw [fromBlocks_multiply]; simp [A.dd_O, B.dd_O, g.hgO]
  deg_dOE := hasDeg_fromBlocks₄ A.deg_dOE (hasDeg_zero _ _ _) g.deg_gOE B.deg_dOE
  deg_dEO := hasDeg_fromBlocks₄ A.deg_dEO (hasDeg_zero _ _ _) g.deg_gEO B.deg_dEO

/-- **The contraction of a block lower triangular complex** from contractions of the quotient and
the subcomplex: `h = [[h_A, 0], [−h_B g h_A, h_B]]`. Kind: definition (PROVED identities). -/
def glueContr {A : BasedCx R αe αo} {B : BasedCx R βe βo} {g : GlueData A B}
    (hA : Contraction A) (hB : Contraction B) : Contraction (glueCx A B g) where
  hOE := fromBlocks hA.hOE 0 (-(hB.hOE * g.gEO * hA.hOE)) hB.hOE
  hEO := fromBlocks hA.hEO 0 (-(hB.hEO * g.gOE * hA.hEO)) hB.hEO
  deg_hOE := hasDeg_fromBlocks₄ hA.deg_hOE (hasDeg_zero _ _ _)
    (((hB.deg_hOE.mul g.deg_gEO).mul hA.deg_hOE).neg.of_eq (by ring)) hB.deg_hOE
  deg_hEO := hasDeg_fromBlocks₄ hA.deg_hEO (hasDeg_zero _ _ _)
    (((hB.deg_hEO.mul g.deg_gOE).mul hA.deg_hEO).neg.of_eq (by ring)) hB.deg_hEO
  htpy_E := by
    change fromBlocks A.dEO 0 g.gEO B.dEO * fromBlocks hA.hOE 0 (-(hB.hOE * g.gEO * hA.hOE))
        hB.hOE + fromBlocks hA.hEO 0 (-(hB.hEO * g.gOE * hA.hEO)) hB.hEO *
        fromBlocks A.dOE 0 g.gOE B.dOE = 1
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one]
    have hA1 := hA.htpy_E
    have hB1 := hB.htpy_E
    have hgO := g.hgO
    congr 1
    · simpa using hA1
    · simp
    · -- the cross term vanishes by `d² = 0`
      have e1 : B.dEO * hB.hOE = 1 - hB.hEO * B.dOE := by rw [← hB1]; abel
      have e2 : hA.hEO * A.dOE = 1 - A.dEO * hA.hOE := by rw [← hA1]; abel
      have e3 : g.gOE * A.dEO = -(B.dOE * g.gEO) := by rw [← sub_eq_zero, sub_neg_eq_add, hgO]
      simp only [Matrix.mul_neg, Matrix.neg_mul]
      calc g.gEO * hA.hOE + -(B.dEO * (hB.hOE * g.gEO * hA.hOE)) +
            (-(hB.hEO * g.gOE * hA.hEO * A.dOE) + hB.hEO * g.gOE)
          = g.gEO * hA.hOE - (B.dEO * hB.hOE) * g.gEO * hA.hOE -
              hB.hEO * g.gOE * (hA.hEO * A.dOE) + hB.hEO * g.gOE := by
            simp only [Matrix.mul_assoc]; abel
        _ = hB.hEO * (g.gOE * A.dEO) * hA.hOE + hB.hEO * B.dOE * g.gEO * hA.hOE := by
            rw [e1, e2]
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel
        _ = 0 := by
            rw [e3]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            abel
    · simpa using hB1
  htpy_O := by
    change fromBlocks A.dOE 0 g.gOE B.dOE * fromBlocks hA.hEO 0 (-(hB.hEO * g.gOE * hA.hEO))
        hB.hEO + fromBlocks hA.hOE 0 (-(hB.hOE * g.gEO * hA.hOE)) hB.hOE *
        fromBlocks A.dEO 0 g.gEO B.dEO = 1
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one]
    have hA1 := hA.htpy_O
    have hB1 := hB.htpy_O
    have hgE := g.hgE
    congr 1
    · simpa using hA1
    · simp
    · have e1 : B.dOE * hB.hEO = 1 - hB.hOE * B.dEO := by rw [← hB1]; abel
      have e2 : hA.hOE * A.dEO = 1 - A.dOE * hA.hEO := by rw [← hA1]; abel
      have e3 : g.gEO * A.dOE = -(B.dEO * g.gOE) := by rw [← sub_eq_zero, sub_neg_eq_add, hgE]
      simp only [Matrix.mul_neg, Matrix.neg_mul]
      calc g.gOE * hA.hEO + -(B.dOE * (hB.hEO * g.gOE * hA.hEO)) +
            (-(hB.hOE * g.gEO * hA.hOE * A.dEO) + hB.hOE * g.gEO)
          = g.gOE * hA.hEO - (B.dOE * hB.hEO) * g.gOE * hA.hEO -
              hB.hOE * g.gEO * (hA.hOE * A.dEO) + hB.hOE * g.gEO := by
            simp only [Matrix.mul_assoc]; abel
        _ = hB.hOE * (g.gEO * A.dOE) * hA.hEO + hB.hOE * B.dEO * g.gOE * hA.hEO := by
            rw [e1, e2]
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel
        _ = 0 := by
            rw [e3]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            abel
    · simpa using hB1

/-- **Multiplicativity for block lower triangular complexes**: `τ = τ(A) τ(B)`. PROVED. -/
theorem tau_glue (A : BasedCx R αe αo) (B : BasedCx R βe βo) (g : GlueData A B)
    (hA : Contraction A) (hB : Contraction B) (σA : αe ≃ αo) (σB : βe ≃ βo) :
    tau (glueCx A B g) (glueContr hA hB) (σA.sumCongr σB) = tau A hA σA * tau B hB σB := by
  unfold tau
  have : ((glueCx A B g).dOE + (glueContr (g := g) hA hB).hOE).submatrix (σA.sumCongr σB) id =
      fromBlocks ((A.dOE + hA.hOE).submatrix σA id) 0
        ((g.gOE + -(hB.hOE * g.gEO * hA.hOE)).submatrix σB id)
        ((B.dOE + hB.hOE).submatrix σB id) := by
    ext (i | i) (j | j) <;> simp [glueCx, glueContr]
  rw [this, det_fromBlocks_zero₁₂]

/-- Torsion form of `tau_glue`. PROVED. -/
theorem torsion_glue [IsDomain R] (A : BasedCx R αe αo) (B : BasedCx R βe βo) (g : GlueData A B)
    (hA : Contraction A) (hB : Contraction B) (σA : αe ≃ αo) (σB : βe ≃ βo) :
    torsion (glueCx A B g) (σA.sumCongr σB) = torsion A σA * torsion B σB := by
  rw [← tau_eq_torsion _ (glueContr hA hB), ← tau_eq_torsion _ hA, ← tau_eq_torsion _ hB, tau_glue]

end Glue

/-! ### The shift -/

section Shift

variable {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe] [DecidableEq κo]

/-- **The shift `C[1]`**: degrees lowered by one, even and odd parts exchanged, differential
negated. Kind: definition. -/
def shiftCx (C : BasedCx R κe κo) : BasedCx R κo κe where
  degE i := C.degO i - 1
  degO i := C.degE i - 1
  even_degE i := by
    obtain ⟨k, hk⟩ := C.odd_degO i
    exact ⟨k, by omega⟩
  odd_degO i := by
    obtain ⟨k, hk⟩ := C.even_degE i
    exact ⟨k - 1, by omega⟩
  dOE := -C.dEO
  dEO := -C.dOE
  dd_E := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, C.dd_O]
  dd_O := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, C.dd_E]
  deg_dOE i j h := by
    have := C.deg_dEO i j (by simpa using h)
    change C.degE i - 1 = C.degO j - 1 + 1
    omega
  deg_dEO i j h := by
    have := C.deg_dOE i j (by simpa using h)
    change C.degO i - 1 = C.degE j - 1 + 1
    omega

/-- The shifted contraction. Kind: definition (PROVED identities). -/
def shiftContr {C : BasedCx R κe κo} (h : Contraction C) : Contraction (shiftCx C) where
  hOE := -h.hEO
  hEO := -h.hOE
  deg_hOE i j hh := by
    have := h.deg_hEO i j (by simpa using hh)
    change C.degE i - 1 = C.degO j - 1 + -1
    omega
  deg_hEO i j hh := by
    have := h.deg_hOE i j (by simpa using hh)
    change C.degO i - 1 = C.degE j - 1 + -1
    omega
  htpy_E := by
    change -C.dOE * -h.hEO + -h.hOE * -C.dEO = 1
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, h.htpy_O]
  htpy_O := by
    change -C.dEO * -h.hOE + -h.hEO * -C.dOE = 1
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, h.htpy_E]

/-- **The shift inverts the torsion up to sign**: `τ(C[1]) τ(C) = (−1)^{#κo}`. PROVED. -/
theorem tau_shift_mul [IsDomain R] (C : BasedCx R κe κo) (h : Contraction C) (σ : κe ≃ κo) :
    tau (shiftCx C) (shiftContr h) σ.symm * tau C h σ = (-1) ^ Fintype.card κo := by
  have e1 : tau (shiftCx C) (shiftContr h) σ.symm = (-1) ^ Fintype.card κo * tauOdd C h σ := by
    unfold tau tauOdd
    have : ((shiftCx C).dOE + (shiftContr h).hOE).submatrix σ.symm id =
        -(((C.dEO + h.hEO).submatrix id σ).submatrix σ.symm σ.symm) := by
      ext i j
      simp [shiftCx, shiftContr, add_comm]
    rw [this, det_neg, det_submatrix_equiv_self]
  rw [e1, mul_assoc, mul_comm (tauOdd C h σ), tau_mul_tauOdd C h h σ, mul_one]

end Shift

/-! ### Chain maps and mapping cones -/

section Cone

variable {αe αo βe βo : Type*} [Fintype αe] [Fintype αo] [Fintype βe] [Fintype βo]
  [DecidableEq αe] [DecidableEq αo] [DecidableEq βe] [DecidableEq βo]

/-- A chain map of based complexes, of degree zero. -/
structure BasedHom (X : BasedCx R αe αo) (Y : BasedCx R βe βo) where
  /-- the even components -/
  FE : Matrix βe αe R
  /-- the odd components -/
  FO : Matrix βo αo R
  comm_E : Y.dOE * FE = FO * X.dOE
  comm_O : Y.dEO * FO = FE * X.dEO
  deg_FE : HasDeg FE Y.degE X.degE 0
  deg_FO : HasDeg FO Y.degO X.degO 0

/-- The connecting blocks of the mapping cone: the chain map itself, from the shift of the
source to the target. Kind: definition (PROVED identities). -/
def BasedHom.coneData {X : BasedCx R αe αo} {Y : BasedCx R βe βo} (f : BasedHom X Y) :
    GlueData (shiftCx X) Y where
  gOE := f.FO
  gEO := f.FE
  hgE := by
    change f.FE * -X.dEO + Y.dEO * f.FO = 0
    rw [Matrix.mul_neg, f.comm_O, neg_add_cancel]
  hgO := by
    change f.FO * -X.dOE + Y.dOE * f.FE = 0
    rw [Matrix.mul_neg, f.comm_E, neg_add_cancel]
  deg_gOE i j h := by
    have := f.deg_FO i j h
    change Y.degO i = X.degO j - 1 + 1
    omega
  deg_gEO i j h := by
    have := f.deg_FE i j h
    change Y.degE i = X.degE j - 1 + 1
    omega

/-- **The mapping cone** `Cone f = Y ⊕ X[1]`, with differential `(y, x) ↦ (d y + f x, −d x)`, in
the bases of `X` and `Y`. Kind: definition. -/
def coneCx {X : BasedCx R αe αo} {Y : BasedCx R βe βo} (f : BasedHom X Y) :
    BasedCx R (αo ⊕ βe) (αe ⊕ βo) :=
  glueCx (shiftCx X) Y f.coneData

/-- Changing the orientation multiplies the torsion by `±1`. PROVED. -/
theorem torsion_orient [IsDomain R] {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe]
    [DecidableEq κo] (C : BasedCx R κe κo) (h : Contraction C) (σ σ' : κe ≃ κo) :
    ∃ s : R, (s = 1 ∨ s = -1) ∧ torsion C σ' = s * torsion C σ :=
  ⟨_, sign_cast_eq _, by rw [← tau_eq_torsion _ h, ← tau_eq_torsion _ h, tau_orient C h σ σ']⟩

end Cone

/-! ### Chain maps of four-term complexes and augmentations -/

section Four

variable {ι0 ι1 ι2 ι3 ι0' ι1' ι2' ι3' : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [Fintype ι0'] [Fintype ι1'] [Fintype ι2'] [Fintype ι3']
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3']

/-- A chain map of four-term complexes. -/
structure FourHom (C : FourCx R ι0 ι1 ι2 ι3) (C' : FourCx R ι0' ι1' ι2' ι3') where
  f0 : Matrix ι0' ι0 R
  f1 : Matrix ι1' ι1 R
  f2 : Matrix ι2' ι2 R
  f3 : Matrix ι3' ι3 R
  c0 : C'.d0 * f0 = f1 * C.d0
  c1 : C'.d1 * f1 = f2 * C.d1
  c2 : C'.d2 * f2 = f3 * C.d2

variable {C : FourCx R ι0 ι1 ι2 ι3} {C' : FourCx R ι0' ι1' ι2' ι3'}

/-- The chain map of the based complexes. Kind: definition (PROVED identities). -/
def FourHom.toBased (f : FourHom C C') : BasedHom C.toBased C'.toBased where
  FE := fromBlocks f.f0 0 0 f.f2
  FO := fromBlocks f.f1 0 0 f.f3
  comm_E := by
    rw [FourCx.toBased_dOE, FourCx.toBased_dOE, fromBlocks_multiply, fromBlocks_multiply]
    simp [f.c0, f.c2]
  comm_O := by
    rw [FourCx.toBased_dEO, FourCx.toBased_dEO, fromBlocks_multiply, fromBlocks_multiply]
    simp [f.c1]
  deg_FE := by
    rintro (i | i) (j | j) h <;> simp_all [FourCx.toBased_degE]
  deg_FO := by
    rintro (i | i) (j | j) h <;> simp_all [FourCx.toBased_degO]

omit [Fintype ι0] [Fintype ι3'] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3'] in
/-- The image of a cycle is a cycle. PROVED. -/
theorem FourHom.hz (f : FourHom C C') {z : ι1 → R} (hz : C.d1 *ᵥ z = 0) :
    C'.d1 *ᵥ (f.f1 *ᵥ z) = 0 := by
  rw [mulVec_mulVec, f.c1, ← mulVec_mulVec, hz, mulVec_zero]

omit [Fintype ι0] [Fintype ι3'] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3'] in
/-- The pull-back of a closed functional is closed. PROVED. -/
theorem FourHom.hlam (f : FourHom C C') {lam : ι2' → R} (hlam : lam ᵥ* C'.d1 = 0) :
    (lam ᵥ* f.f2) ᵥ* C.d1 = 0 := by
  rw [vecMul_vecMul, ← f.c1, ← vecMul_vecMul, hlam, zero_vecMul]

/-- **The induced map of augmented complexes**: identity on the two augmentation lines. Kind:
definition (PROVED identities). -/
def FourHom.aug (f : FourHom C C') (z : ι1 → R) (lam : ι2' → R) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C'.d1 = 0) :
    FourHom (C.aug z (lam ᵥ* f.f2) hz (f.hlam hlam)) (C'.aug (f.f1 *ᵥ z) lam (f.hz hz) hlam) where
  f0 := fromBlocks f.f0 0 0 1
  f1 := f.f1
  f2 := f.f2
  f3 := fromBlocks f.f3 0 0 1
  c0 := by
    ext i (j | j)
    · have := congrFun (congrFun f.c0 i) j
      simpa [FourCx.aug, mul_apply, Fintype.sum_sum_type] using this
    · simp [FourCx.aug, mul_apply, Fintype.sum_sum_type, mulVec, dotProduct]
  c1 := f.c1
  c2 := by
    ext (i | i) j
    · have := congrFun (congrFun f.c2 i) j
      simpa [FourCx.aug, mul_apply, Fintype.sum_sum_type] using this
    · simp [FourCx.aug, mul_apply, Fintype.sum_sum_type, vecMul, dotProduct]

end Four

/-! ### The two pairs of augmentation lines -/

section Lines

/-- The bottom pair of augmentation lines of the augmented cone: `R --1--> R` from degree `−1`
to degree `0`. Kind: definition. -/
def botCx : BasedCx R Unit Unit where
  degE _ := 0
  degO _ := 0 - 1
  even_degE _ := ⟨0, by norm_num⟩
  odd_degO _ := ⟨-1, by norm_num⟩
  dOE := 0
  dEO := 1
  dd_E := by simp
  dd_O := by simp
  deg_dOE := hasDeg_zero _ _ _
  deg_dEO _ _ _ := by norm_num

/-- Its contraction. Kind: definition (PROVED identities). -/
def botContr : Contraction (botCx (R := R)) where
  hOE := 1
  hEO := 0
  deg_hOE _ _ _ := by norm_num [botCx]
  deg_hEO := hasDeg_zero _ _ _
  htpy_E := by simp [botCx]
  htpy_O := by simp [botCx]

/-- Its torsion is one. PROVED. -/
theorem tau_bot : tau (botCx (R := R)) botContr (Equiv.refl Unit) = 1 := by
  simp [tau, botCx, botContr]

/-- The top pair of augmentation lines of the augmented cone: `R --1--> R` from degree `2` to
degree `3`. Kind: definition. -/
def topCx : BasedCx R Unit Unit where
  degE _ := 3 - 1
  degO _ := 3
  even_degE _ := ⟨1, by norm_num⟩
  odd_degO _ := ⟨1, by norm_num⟩
  dOE := 1
  dEO := 0
  dd_E := by simp
  dd_O := by simp
  deg_dOE _ _ _ := by norm_num
  deg_dEO := hasDeg_zero _ _ _

/-- Its contraction. Kind: definition (PROVED identities). -/
def topContr : Contraction (topCx (R := R)) where
  hOE := 0
  hEO := 1
  deg_hOE := hasDeg_zero _ _ _
  deg_hEO _ _ _ := by norm_num [topCx]
  htpy_E := by simp [topCx]
  htpy_O := by simp [topCx]

/-- Its torsion is one. PROVED. -/
theorem tau_top : tau (topCx (R := R)) topContr (Equiv.refl Unit) = 1 := by
  simp [tau, topCx, topContr]

end Lines

/-! ### The augmented cone, filtered by the augmentation lines -/

section AugCone

variable {ι0 ι1 ι2 ι3 ι0' ι1' ι2' ι3' : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [Fintype ι0'] [Fintype ι1'] [Fintype ι2'] [Fintype ι3']
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3']
  {C : FourCx R ι0 ι1 ι2 ι3} {C' : FourCx R ι0' ι1' ι2' ι3'}

/-- The connecting blocks from the cone of `f` to the top lines: the functional `λ'` on `C'²` and
`−λ' f₂` on the shifted `C²`. Kind: definition (PROVED identities). -/
def topGlue (f : FourHom C C') (lam : ι2' → R) (hlam : lam ᵥ* C'.d1 = 0) :
    GlueData (coneCx f.toBased) (topCx (R := R)) where
  gOE := fromCols 0 (fromCols 0 (replicateRow Unit lam))
  gEO := fromCols (fromCols 0 (-replicateRow Unit (lam ᵥ* f.f2))) 0
  hgE := by
    have h := f.hlam hlam
    ext u ((a | a) | (a | a))
    · have := congrFun h a
      simp only [vecMul, dotProduct, Pi.zero_apply] at this
      simp [coneCx, glueCx, shiftCx, BasedHom.coneData, FourHom.toBased, FourCx.toBased_dOE,
        FourCx.toBased_dEO, topCx, mul_apply, Fintype.sum_sum_type, vecMul, dotProduct, this]
    all_goals simp [coneCx, glueCx, shiftCx, BasedHom.coneData, FourHom.toBased,
        FourCx.toBased_dOE, FourCx.toBased_dEO, topCx, mul_apply, Fintype.sum_sum_type]
  hgO := by
    ext u ((a | a) | (a | a))
    all_goals simp [coneCx, glueCx, shiftCx, BasedHom.coneData, FourHom.toBased,
        FourCx.toBased_dOE, FourCx.toBased_dEO, topCx, mul_apply, Fintype.sum_sum_type,
        vecMul, dotProduct]
    have := congrFun hlam a
    simpa [vecMul, dotProduct] using this
  deg_gOE := by
    rintro u ((a | a) | (a | a)) h <;>
      simp_all [coneCx, glueCx, FourCx.toBased_degE, topCx]
  deg_gEO := by
    rintro u ((a | a) | (a | a)) h <;>
      simp_all [coneCx, glueCx, shiftCx, FourCx.toBased_degO, FourCx.toBased_degE, topCx]

/-- The cone of `f` with the top lines. Kind: definition. -/
abbrev coneTopCx (f : FourHom C C') (lam : ι2' → R) (hlam : lam ᵥ* C'.d1 = 0) :=
  glueCx (coneCx f.toBased) (topCx (R := R)) (topGlue f lam hlam)

/-- The connecting blocks from the bottom lines: the class `f₁ z` in `C'¹` and `−z` in the
shifted `C¹`. Kind: definition (PROVED identities). -/
def botGlue (f : FourHom C C') (z : ι1 → R) (lam : ι2' → R) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C'.d1 = 0) : GlueData (botCx (R := R)) (coneTopCx f lam hlam) where
  gOE := fromRows (fromRows 0 (fromRows (replicateCol Unit (f.f1 *ᵥ z)) 0)) 0
  gEO := fromRows (fromRows (fromRows (-replicateCol Unit z) 0) 0) 0
  hgE := by
    have h := f.hz hz
    ext (((a | a) | (a | a)) | a) u
    all_goals simp [coneCx, glueCx, shiftCx, BasedHom.coneData, FourHom.toBased,
        FourCx.toBased_dOE, FourCx.toBased_dEO, topCx, botCx, topGlue, mul_apply,
        Fintype.sum_sum_type, mulVec, dotProduct]
    have := congrFun h a
    simpa [mulVec, dotProduct] using this
  hgO := by
    ext (((a | a) | (a | a)) | a) u
    all_goals simp [coneCx, glueCx, shiftCx, BasedHom.coneData, FourHom.toBased,
        FourCx.toBased_dOE, FourCx.toBased_dEO, topCx, botCx, topGlue, mul_apply,
        Fintype.sum_sum_type, mulVec, dotProduct]
    have := congrFun hz a
    simpa [mulVec, dotProduct] using this
  deg_gOE := by
    rintro (((a | a) | (a | a)) | a) u h <;>
      simp_all [coneCx, glueCx, shiftCx, FourCx.toBased_degO, FourCx.toBased_degE, botCx]
  deg_gEO := by
    rintro (((a | a) | (a | a)) | a) u h <;>
      simp_all [coneCx, glueCx, shiftCx, FourCx.toBased_degO, FourCx.toBased_degE, botCx]

/-- **The augmented cone filtered by the augmentation lines**: bottom lines, the cone of `f`, top
lines. Kind: definition. -/
abbrev filtCx (f : FourHom C C') (z : ι1 → R) (lam : ι2' → R) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C'.d1 = 0) :=
  glueCx (botCx (R := R)) (coneTopCx f lam hlam) (botGlue f z lam hz hlam)

omit [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [Fintype ι0'] [Fintype ι1'] [Fintype ι2']
  [Fintype ι3'] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3'] in
variable (ι0 ι1 ι2 ι3 ι0' ι1' ι2' ι3') in
/-- The relabelling of the even basis of the augmented cone. Kind: definition. -/
def augConeEquivE :
    (ι1 ⊕ (ι3 ⊕ Unit)) ⊕ ((ι0' ⊕ Unit) ⊕ ι2') ≃ Unit ⊕ (((ι1 ⊕ ι3) ⊕ (ι0' ⊕ ι2')) ⊕ Unit) where
  toFun
    | .inl (.inl a) => .inr (.inl (.inl (.inl a)))
    | .inl (.inr (.inl a)) => .inr (.inl (.inl (.inr a)))
    | .inl (.inr (.inr u)) => .inr (.inr u)
    | .inr (.inl (.inl a)) => .inr (.inl (.inr (.inl a)))
    | .inr (.inl (.inr u)) => .inl u
    | .inr (.inr a) => .inr (.inl (.inr (.inr a)))
  invFun
    | .inr (.inl (.inl (.inl a))) => .inl (.inl a)
    | .inr (.inl (.inl (.inr a))) => .inl (.inr (.inl a))
    | .inr (.inr u) => .inl (.inr (.inr u))
    | .inr (.inl (.inr (.inl a))) => .inr (.inl (.inl a))
    | .inl u => .inr (.inl (.inr u))
    | .inr (.inl (.inr (.inr a))) => .inr (.inr a)
  left_inv := by rintro ((a | (a | a)) | ((a | a) | a)) <;> rfl
  right_inv := by rintro (a | (((a | a) | (a | a)) | a)) <;> rfl

omit [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [Fintype ι0'] [Fintype ι1'] [Fintype ι2']
  [Fintype ι3'] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3'] in
variable (ι0 ι1 ι2 ι3 ι0' ι1' ι2' ι3') in
/-- The relabelling of the odd basis of the augmented cone. Kind: definition. -/
def augConeEquivO :
    ((ι0 ⊕ Unit) ⊕ ι2) ⊕ (ι1' ⊕ (ι3' ⊕ Unit)) ≃ Unit ⊕ (((ι0 ⊕ ι2) ⊕ (ι1' ⊕ ι3')) ⊕ Unit) where
  toFun
    | .inl (.inl (.inl a)) => .inr (.inl (.inl (.inl a)))
    | .inl (.inl (.inr u)) => .inl u
    | .inl (.inr a) => .inr (.inl (.inl (.inr a)))
    | .inr (.inl a) => .inr (.inl (.inr (.inl a)))
    | .inr (.inr (.inl a)) => .inr (.inl (.inr (.inr a)))
    | .inr (.inr (.inr u)) => .inr (.inr u)
  invFun
    | .inr (.inl (.inl (.inl a))) => .inl (.inl (.inl a))
    | .inl u => .inl (.inl (.inr u))
    | .inr (.inl (.inl (.inr a))) => .inl (.inr a)
    | .inr (.inl (.inr (.inl a))) => .inr (.inl a)
    | .inr (.inl (.inr (.inr a))) => .inr (.inr (.inl a))
    | .inr (.inr u) => .inr (.inr (.inr u))
  left_inv := by rintro (((a | a) | a) | (a | (a | a))) <;> rfl
  right_inv := by rintro (a | (((a | a) | (a | a)) | a)) <;> rfl

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3'] in
/-- Equality of based complexes from equality of the data. PROVED. -/
theorem basedCx_ext {κe κo : Type*} [Fintype κe] [Fintype κo] {X Y : BasedCx R κe κo}
    (h1 : X.degE = Y.degE) (h2 : X.degO = Y.degO) (h3 : X.dOE = Y.dOE) (h4 : X.dEO = Y.dEO) :
    X = Y := by
  cases X; cases Y; cases h1; cases h2; cases h3; cases h4; rfl

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3'] in
/-- **The augmented cone is the filtered complex**: relabelled, the mapping cone of the induced
map of augmented complexes is the complex built from the bottom lines, the cone of `f` and the
top lines. PROVED. -/
theorem augCone_reindex (f : FourHom C C') (z : ι1 → R) (lam : ι2' → R) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C'.d1 = 0) :
    (coneCx (f.aug z lam hz hlam).toBased).reindex (augConeEquivE ι1 ι3 ι0' ι2')
        (augConeEquivO ι0 ι2 ι1' ι3') = filtCx f z lam hz hlam := by
  apply basedCx_ext
  · funext i
    rcases i with a | (((a | a) | (a | a)) | a) <;> rfl
  · funext i
    rcases i with a | (((a | a) | (a | a)) | a) <;> rfl
  · ext i j
    rcases i with a | (((a | a) | (a | a)) | a) <;> rcases j with b | (((b | b) | (b | b)) | b)
    all_goals first
      | rfl
      | exact neg_zero
  · ext i j
    rcases i with a | (((a | a) | (a | a)) | a) <;> rcases j with b | (((b | b) | (b | b)) | b)
    all_goals first
      | rfl
      | exact neg_zero

/-- **The torsion of the filtered complex is the torsion of the cone of `f`.** PROVED. -/
theorem torsion_filtCx [IsDomain R] (f : FourHom C C') (z : ι1 → R) (lam : ι2' → R)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C'.d1 = 0) (hc : Contraction (coneCx f.toBased))
    (σc : (ι1 ⊕ ι3) ⊕ (ι0' ⊕ ι2') ≃ (ι0 ⊕ ι2) ⊕ (ι1' ⊕ ι3')) :
    torsion (filtCx f z lam hz hlam)
        ((Equiv.refl Unit).sumCongr (σc.sumCongr (Equiv.refl Unit))) =
      torsion (coneCx f.toBased) σc := by
  rw [torsion_glue _ _ _ botContr (glueContr hc topContr),
    torsion_glue _ _ _ hc topContr, ← tau_eq_torsion _ botContr, ← tau_eq_torsion _ topContr,
    tau_bot, tau_top, one_mul, mul_one]

/-- **Invariance of the Knudsen–Mumford coordinate under homotopy equivalences** (Definition
`ex:arith-coordinate`, tex 3877–3892; the comparison of Lemma `ex:arith-central-specialization`,
tex 3940–3975): for a chain map `f : C → C'` of based four-term complexes whose mapping cone is
contractible (a homotopy equivalence of based complexes), a cycle `z` of `C` and a closed functional
`λ` of `C'`, with both augmented complexes acyclic,

  `kmCoord C' (f z) λ = ± τ(Cone f) · kmCoord C z (λ ∘ f)`

for any orientations. PROVED. -/
theorem kmCoord_eq_of_cone [IsDomain R] (f : FourHom C C') (z : ι1 → R) (lam : ι2' → R)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C'.d1 = 0) (hc : Contraction (coneCx f.toBased))
    (hA : Contraction (C.aug z (lam ᵥ* f.f2) hz (f.hlam hlam)).toBased)
    (hB : Contraction (C'.aug (f.f1 *ᵥ z) lam (f.hz hz) hlam).toBased)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) (σ' : (ι0' ⊕ Unit) ⊕ ι2' ≃ ι1' ⊕ (ι3' ⊕ Unit))
    (σc : (ι1 ⊕ ι3) ⊕ (ι0' ⊕ ι2') ≃ (ι0 ⊕ ι2) ⊕ (ι1' ⊕ ι3')) :
    ∃ s : R, (s = 1 ∨ s = -1) ∧
      kmCoord C' (f.f1 *ᵥ z) lam (f.hz hz) hlam σ' =
        s * torsion (coneCx f.toBased) σc * kmCoord C z (lam ᵥ* f.f2) hz (f.hlam hlam) σ := by
  set X := (C.aug z (lam ᵥ* f.f2) hz (f.hlam hlam)).toBased with hX
  set Y := (C'.aug (f.f1 *ᵥ z) lam (f.hz hz) hlam).toBased with hY
  set K := coneCx (f.aug z lam hz hlam).toBased with hK
  have hKc : Contraction K := glueContr (shiftContr hA) hB
  -- the cone of the augmented map as an extension of `X[1]` by `Y`
  have e1 : torsion K (σ.symm.sumCongr σ') = torsion (shiftCx X) σ.symm * torsion Y σ' :=
    torsion_glue _ _ _ (shiftContr hA) hB σ.symm σ'
  have e2 : torsion (shiftCx X) σ.symm * torsion X σ = (-1) ^ Fintype.card (ι1 ⊕ (ι3 ⊕ Unit)) := by
    rw [← tau_eq_torsion _ (shiftContr hA), ← tau_eq_torsion _ hA]
    exact tau_shift_mul X hA σ
  -- the same complex, relabelled, filtered by the augmentation lines
  set eE := augConeEquivE ι1 ι3 ι0' ι2'
  set eO := augConeEquivO ι0 ι2 ι1' ι3'
  set σW := (Equiv.refl Unit).sumCongr (σc.sumCongr (Equiv.refl Unit))
  have e3 : torsion K (eE.trans (σW.trans eO.symm)) = torsion (coneCx f.toBased) σc := by
    rw [← torsion_filtCx f z lam hz hlam hc σc, ← augCone_reindex f z lam hz hlam,
      ← torsion_reindex K hKc (eE.trans (σW.trans eO.symm)) eE eO]
    congr 1
    ext x
    simp [σW]
  obtain ⟨s1, hs1, e4⟩ := torsion_orient K hKc (σ.symm.sumCongr σ') (eE.trans (σW.trans eO.symm))
  have hsq1 : s1 * s1 = 1 := by rcases hs1 with h | h <;> rw [h] <;> ring
  set k := Fintype.card (ι1 ⊕ (ι3 ⊕ Unit))
  have hsq2 : ((-1 : R) ^ k) * (-1) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  refine ⟨s1 * (-1) ^ k, ?_, ?_⟩
  · rcases hs1 with h | h <;> rcases neg_one_pow_eq_or R k with h' | h' <;> rw [h, h'] <;> simp
  · change -torsion Y σ' = s1 * (-1) ^ k * torsion (coneCx f.toBased) σc * -torsion X σ
    rw [← e3, e4, e1]
    calc -torsion Y σ'
        = -(s1 * s1 * ((-1) ^ k * (-1) ^ k) * torsion Y σ') := by rw [hsq1, hsq2]; ring
      _ = s1 * (-1) ^ k * (s1 * (torsion (shiftCx X) σ.symm * torsion Y σ')) * -torsion X σ := by
          rw [← e2]; ring

omit [DecidableEq ι0'] [DecidableEq ι1'] [DecidableEq ι2'] [DecidableEq ι3'] [Fintype ι0']
  [Fintype ι1'] [Fintype ι2'] [Fintype ι3'] in
/-- The coordinate depends on the class only through its value. PROVED. -/
theorem kmCoord_congr {z z' : ι1 → R} {lam lam' : ι2 → R} (hzz : z = z') (hll : lam = lam')
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (hz' : C.d1 *ᵥ z' = 0)
    (hlam' : lam' ᵥ* C.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) :
    kmCoord C z lam hz hlam σ = kmCoord C z' lam' hz' hlam' σ := by
  subst hzz hll
  rfl

/-- **The invariance with the class and functional named**: if `f z = z'` and `λ' ∘ f = λ`, then
`kmCoord C' z' λ' = ± τ(Cone f) · kmCoord C z λ`. PROVED. -/
theorem kmCoord_eq_of_cone' [IsDomain R] (f : FourHom C C') {z : ι1 → R} {lam : ι2 → R}
    {z' : ι1' → R} {lam' : ι2' → R} (hzz : f.f1 *ᵥ z = z') (hll : lam' ᵥ* f.f2 = lam)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (hz' : C'.d1 *ᵥ z' = 0)
    (hlam' : lam' ᵥ* C'.d1 = 0) (hc : Contraction (coneCx f.toBased))
    (hA : Contraction (C.aug z lam hz hlam).toBased)
    (hB : Contraction (C'.aug z' lam' hz' hlam').toBased)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) (σ' : (ι0' ⊕ Unit) ⊕ ι2' ≃ ι1' ⊕ (ι3' ⊕ Unit))
    (σc : (ι1 ⊕ ι3) ⊕ (ι0' ⊕ ι2') ≃ (ι0 ⊕ ι2) ⊕ (ι1' ⊕ ι3')) :
    ∃ s : R, (s = 1 ∨ s = -1) ∧
      kmCoord C' z' lam' hz' hlam' σ' = s * torsion (coneCx f.toBased) σc * kmCoord C z lam hz hlam σ := by
  subst hzz hll
  exact kmCoord_eq_of_cone f z lam' hz hlam' hc hA hB σ σ' σc

end AugCone

/-! ### Change of coefficients -/

section Map

variable {S : Type*} [CommRing S] {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe]
  [DecidableEq κo]

/-- A based complex with coefficients changed along a ring homomorphism. Kind: definition. -/
def mapCx (φ : R →+* S) (C : BasedCx R κe κo) : BasedCx S κe κo where
  degE := C.degE
  degO := C.degO
  even_degE := C.even_degE
  odd_degO := C.odd_degO
  dOE := C.dOE.map φ
  dEO := C.dEO.map φ
  dd_E := by rw [← Matrix.map_mul, C.dd_E, Matrix.map_zero _ (map_zero φ)]
  dd_O := by rw [← Matrix.map_mul, C.dd_O, Matrix.map_zero _ (map_zero φ)]
  deg_dOE i j h := C.deg_dOE i j (fun h0 => h (by simp [h0]))
  deg_dEO i j h := C.deg_dEO i j (fun h0 => h (by simp [h0]))

/-- The changed contraction. Kind: definition (PROVED identities). -/
def mapContr (φ : R →+* S) {C : BasedCx R κe κo} (h : Contraction C) :
    Contraction (mapCx φ C) where
  hOE := h.hOE.map φ
  hEO := h.hEO.map φ
  deg_hOE i j hh := h.deg_hOE i j (fun h0 => hh (by simp [h0]))
  deg_hEO i j hh := h.deg_hEO i j (fun h0 => hh (by simp [h0]))
  htpy_E := by
    change C.dEO.map φ * h.hOE.map φ + h.hEO.map φ * C.dOE.map φ = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), h.htpy_E, Matrix.map_one _ (map_zero φ)
      (map_one φ)]
  htpy_O := by
    change C.dOE.map φ * h.hEO.map φ + h.hOE.map φ * C.dEO.map φ = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), h.htpy_O, Matrix.map_one _ (map_zero φ)
      (map_one φ)]

/-- **The torsion commutes with change of coefficients.** PROVED. -/
theorem tau_mapCx (φ : R →+* S) (C : BasedCx R κe κo) (h : Contraction C) (σ : κe ≃ κo) :
    tau (mapCx φ C) (mapContr φ h) σ = φ (tau C h σ) := by
  unfold tau
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [mapCx, mapContr]

/-- **A contractible complex with coefficients changed from a domain has the image of a unit as
torsion**: the torsion of an integral contractible complex is an integral unit. PROVED. -/
theorem torsion_mapCx_isUnit [IsDomain R] [IsDomain S] (φ : R →+* S) (C : BasedCx R κe κo)
    (h : Contraction C) (σ : κe ≃ κo) :
    ∃ u : Rˣ, torsion (mapCx φ C) σ = φ u :=
  ⟨(isUnit_tau C h σ).unit, by
    rw [← tau_eq_torsion _ (mapContr φ h), tau_mapCx, IsUnit.unit_spec]⟩

end Map

end ZInQ.Contrib.OneProof.Ms3StageMaps
