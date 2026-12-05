import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate14Field

/-!
# The class-level chain: derived step functionals over a field

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194, in particular
the relaxed functional `λ_R` with `λ_R ∘ i = e_q λ_P`, tex 4160–4168, and the iterated cone bases,
tex 4185–4193).

The identities `ChainMat.Holds` of a chain of relaxations split into a class part (the models, the
new blocks, the classes and the norm identities) and a functional part (closed functionals and the
functional relation). The text gives no stagewise functional along the chain: the relaxed
functional of each step is determined by the start functional, uniquely up to a coboundary
(tex 4160–4168). Here:

* `ClassHolds` (definition, `Prop`): the class part; `ClassHolds.of_holds` (PROVED);
* `FunZero`, `zeroFun` (definitions), `holds_of_classHolds_funZero` (PROVED): the class part with
  zero functional entries is all of `Holds`, so a chain of stage matrices needs no stagewise
  functional (no retention);
* over a field: `lstep`, `lamD`, **`withFun`** (definitions): the step functionals derived from a
  start functional `v`, `l_i = (e_i λP_i, −e_i λP_i Q_i B_i⁻¹)`, `ν_i = 0`;
  **`holds_withFun`** (PROVED): the class part, a closed start functional and invertible new
  blocks give all of `Holds ⊥`;
* **`fun_unique`** (PROVED): two closed step functionals whose old parts differ by a coboundary
  differ by a coboundary of the cone model (the uniqueness of `λ_R`, tex 4160–4168).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Matrix
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (twoPlaceBlock)
open ZInQ.Manuscript.RC.Central (pointFactor)

/-! ### The class part of the identities -/

section Ring

variable {R : Type} [CommRing R] {m0 m1 m2 : ℕ}

/-- **The class part of the identities of the first `n` steps modulo `J`** (tex 4142–4194,
4444–4448): the fields of `ChainMat.Holds` that do not mention a functional. Definition. -/
structure ClassHolds (c : ChainMat R m0 m1 m2) (J : Ideal R) (f : FrobSeq R) (n : ℕ) : Prop where
  /-- `d¹ d⁰ = 0` for the model of `C_∅` -/
  h10 : ∀ a b, (c.d1 * c.d0) a b ∈ J
  /-- `d² d¹ = 0` for the model of `C_∅` -/
  h21 : ∀ a b, (c.d2 * c.d1) a b ∈ J
  /-- the cone models are complexes -/
  hQVB : ∀ i < n, ∀ a b, (c.blk2 i * c.Q i + c.V i * c.B i) a b ∈ J
  /-- the new block is the two-place block of the step -/
  hB : ∀ i < n, ∀ a b,
    c.B i a b - twoPlaceBlock (f.Fr i) (f.q i) (f.z i) (f.zi i) a b ∈ J
  /-- the primitive class of `C_∅` is a cycle -/
  hzP0 : ∀ a, (c.d1 *ᵥ c.zP0) a ∈ J
  /-- the relaxed classes are cycles -/
  hz : ∀ i < n, ∀ a, (c.cone1 i *ᵥ c.z i) a ∈ J
  /-- the norm identity with its retained boundary, old part -/
  hnorm : ∀ i < n, ∀ a, c.z i (Sum.inl a) -
    (pointFactor (f.a i) (f.z i) (f.zi i) * c.zP i a + (c.blk0 i *ᵥ c.w i) a) ∈ J
  /-- the norm identity, new part -/
  hnormN : ∀ i < n, ∀ a, c.z i (Sum.inr a) ∈ J

/-- The identities contain their class part. PROVED. -/
theorem ClassHolds.of_holds {c : ChainMat R m0 m1 m2} {J : Ideal R} {f : FrobSeq R} {n : ℕ}
    (h : c.Holds J f n) : ClassHolds c J f n :=
  ⟨h.h10, h.h21, h.hQVB, h.hB, h.hzP0, h.hz, h.hnorm, h.hnormN⟩

/-- **The functional entries are zero** (the start functional, the step functionals and the
coboundaries of the functional relation). Definition. -/
def FunZero (c : ChainMat R m0 m1 m2) : Prop :=
  c.lP0 = 0 ∧ (∀ i, c.l i = 0) ∧ ∀ i, c.ν i = 0

/-- **The matrix data with their functional entries replaced by zero.** Definition. -/
def zeroFun (c : ChainMat R m0 m1 m2) : ChainMat R m0 m1 m2 :=
  { c with lP0 := 0, l := fun _ => 0, ν := fun _ => 0 }

/-- `zeroFun` has zero functional entries. PROVED. -/
theorem funZero_zeroFun (c : ChainMat R m0 m1 m2) : FunZero (zeroFun c) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- With zero functional entries every primitive functional is zero. PROVED. -/
theorem lP_of_funZero {c : ChainMat R m0 m1 m2} (h : FunZero c) : ∀ i, c.lP i = 0
  | 0 => h.1
  | i + 1 => by
    change c.l i ∘ (chE2 m1 m2 i).symm = 0
    rw [h.2.1 i]
    rfl

/-- `zeroFun` keeps the models in degrees `0 → 1`. PROVED. -/
theorem zeroFun_blk0 (c : ChainMat R m0 m1 m2) : ∀ i, (zeroFun c).blk0 i = c.blk0 i
  | 0 => rfl
  | i + 1 => by
    change (fromRows ((zeroFun c).blk0 i) (0 : Matrix NS (Fin m0) R)).submatrix _ id = _
    rw [zeroFun_blk0 c i]
    rfl

/-- `zeroFun` keeps the models in degrees `1 → 2`. PROVED. -/
theorem zeroFun_blk1 (c : ChainMat R m0 m1 m2) : ∀ i, (zeroFun c).blk1 i = c.blk1 i
  | 0 => rfl
  | i + 1 => by
    change (fromBlocks ((zeroFun c).blk1 i) (c.Q i) 0 (c.B i)).submatrix _ _ = _
    rw [zeroFun_blk1 c i]
    rfl

/-- `zeroFun` keeps the models in degrees `2 → 3`. PROVED. -/
theorem zeroFun_blk2 (c : ChainMat R m0 m1 m2) : ∀ i, (zeroFun c).blk2 i = c.blk2 i
  | 0 => rfl
  | i + 1 => by
    change (fromCols ((zeroFun c).blk2 i) (c.V i)).submatrix id _ = _
    rw [zeroFun_blk2 c i]
    rfl

/-- `zeroFun` keeps the primitive classes. PROVED. -/
theorem zeroFun_zP (c : ChainMat R m0 m1 m2) (i : ℕ) : (zeroFun c).zP i = c.zP i := by
  cases i <;> rfl

/-- `zeroFun` keeps the class part. PROVED. -/
theorem classHolds_zeroFun {c : ChainMat R m0 m1 m2} {J : Ideal R} {f : FrobSeq R} {n : ℕ}
    (h : ClassHolds c J f n) : ClassHolds (zeroFun c) J f n where
  h10 := h.h10
  h21 := h.h21
  hQVB := fun i hi a b => by
    rw [zeroFun_blk2]
    exact h.hQVB i hi a b
  hB := h.hB
  hzP0 := h.hzP0
  hz := fun i hi a => by
    change (fromBlocks ((zeroFun c).blk1 i) (c.Q i) 0 (c.B i) *ᵥ c.z i) a ∈ J
    rw [zeroFun_blk1]
    exact h.hz i hi a
  hnorm := fun i hi a => by
    rw [zeroFun_zP, zeroFun_blk0]
    exact h.hnorm i hi a
  hnormN := h.hnormN

/-- **The class part with zero functional entries is all of `Holds`** (the functional part holds
trivially): a chain of stage matrices needs no stagewise functional. PROVED. -/
theorem holds_of_classHolds_funZero {c : ChainMat R m0 m1 m2} {J : Ideal R} {f : FrobSeq R}
    {n : ℕ} (hc : ClassHolds c J f n) (h0 : FunZero c) : c.Holds J f n where
  h10 := hc.h10
  h21 := hc.h21
  hQVB := hc.hQVB
  hB := hc.hB
  hzP0 := hc.hzP0
  hlP0 := fun a => by
    rw [h0.1, zero_vecMul]
    exact J.zero_mem
  hz := hc.hz
  hl := fun i _ a => by
    rw [h0.2.1 i, zero_vecMul]
    exact J.zero_mem
  hnorm := hc.hnorm
  hnormN := hc.hnormN
  hfun := fun i _ a => by
    rw [h0.2.1 i, lP_of_funZero h0 i, h0.2.2 i, zero_vecMul]
    simp

/-- **The identities of `zeroFun`**, from the identities of any matrix data. PROVED. -/
theorem holds_zeroFun {c : ChainMat R m0 m1 m2} {J : Ideal R} {f : FrobSeq R} {n : ℕ}
    (h : c.Holds J f n) : (zeroFun c).Holds J f n :=
  holds_of_classHolds_funZero (classHolds_zeroFun (ClassHolds.of_holds h)) (funZero_zeroFun c)

end Ring

/-! ### The derived step functionals over a field -/

section Field

variable {F : Type} [Field F] {m0 m1 m2 : ℕ} (c : ChainMat F m0 m1 m2) (f : FrobSeq F)

/-- **The derived relaxed functional of step `i`** from a primitive functional `lam` of `T_i`
(tex 4160–4168): `(e_i lam, −e_i lam Q_i B_i⁻¹)`; its restriction to the old summands is
`e_i lam`. Definition. -/
def lstep (i : ℕ) (lam : cD2 m1 m2 i → F) : cD2 m1 m2 i ⊕ NS → F :=
  Sum.elim (pointFactor (f.a i) (f.z i) (f.zi i) • lam)
    (-((pointFactor (f.a i) (f.z i) (f.zi i) • lam) ᵥ* c.Q i ᵥ* (c.B i)⁻¹))

/-- **The derived primitive functionals** from a start functional `v` of `C_∅`
(tex 4160–4168, 4185–4193): `λP_0 = v`, `λP_{i+1}` the re-indexed derived relaxed functional of
step `i`. Definition. -/
def lamD (v : cD2 m1 m2 0 → F) : ∀ i, cD2 m1 m2 i → F
  | 0 => v
  | i + 1 => lstep c f i (lamD v i) ∘ (chE2 m1 m2 i).symm

/-- **The matrix data with the derived functionals** (tex 4160–4168): the class data of `c`, the
start functional `v`, the derived relaxed functionals and zero coboundaries. Definition. -/
def withFun (v : cD2 m1 m2 0 → F) : ChainMat F m0 m1 m2 :=
  { c with lP0 := v, l := fun i => lstep c f i (lamD c f v i), ν := fun _ => 0 }

variable (v : cD2 m1 m2 0 → F)

/-- `withFun` keeps the models in degrees `0 → 1`. PROVED. -/
theorem withFun_blk0 : ∀ i, (withFun c f v).blk0 i = c.blk0 i
  | 0 => rfl
  | i + 1 => by
    change (fromRows ((withFun c f v).blk0 i) (0 : Matrix NS (Fin m0) F)).submatrix _ id = _
    rw [withFun_blk0 i]
    rfl

/-- `withFun` keeps the models in degrees `1 → 2`. PROVED. -/
theorem withFun_blk1 : ∀ i, (withFun c f v).blk1 i = c.blk1 i
  | 0 => rfl
  | i + 1 => by
    change (fromBlocks ((withFun c f v).blk1 i) (c.Q i) 0 (c.B i)).submatrix _ _ = _
    rw [withFun_blk1 i]
    rfl

/-- `withFun` keeps the models in degrees `2 → 3`. PROVED. -/
theorem withFun_blk2 : ∀ i, (withFun c f v).blk2 i = c.blk2 i
  | 0 => rfl
  | i + 1 => by
    change (fromCols ((withFun c f v).blk2 i) (c.V i)).submatrix id _ = _
    rw [withFun_blk2 i]
    rfl

/-- `withFun` keeps the primitive classes. PROVED. -/
theorem withFun_zP (i : ℕ) : (withFun c f v).zP i = c.zP i := by
  cases i <;> rfl

/-- The primitive functionals of `withFun` are the derived ones. PROVED. -/
theorem withFun_lP (i : ℕ) : (withFun c f v).lP i = lamD c f v i := by
  cases i <;> rfl

/-- `withFun` keeps the cone differentials. PROVED. -/
theorem withFun_cone1 (i : ℕ) : (withFun c f v).cone1 i = c.cone1 i := by
  change fromBlocks ((withFun c f v).blk1 i) (c.Q i) 0 (c.B i) = _
  rw [withFun_blk1]

/-- **The derived relaxed functional is closed on the cone model** when the primitive functional
is closed on the model of `T_i` and the new block is invertible. PROVED. -/
theorem lstep_closed (i : ℕ) (hB : IsUnit (c.B i).det) {lam : cD2 m1 m2 i → F}
    (hl : lam ᵥ* c.blk1 i = 0) : lstep c f i lam ᵥ* c.cone1 i = 0 := by
  unfold lstep
  rw [vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_vecMul, hl, smul_zero,
    vecMul_zero, add_zero, neg_vecMul, vecMul_vecMul, nonsing_inv_mul _ hB, vecMul_one,
    add_neg_cancel, Sum.elim_zero_zero]

/-- **The derived primitive functionals are closed** on the models of the supports `T_i`
(`i ≤ n`), from a closed start functional and invertible new blocks. PROVED. -/
theorem lamD_closed (n : ℕ) (hv : v ᵥ* c.d1 = 0) (hB : ∀ i < n, IsUnit (c.B i).det) :
    ∀ i ≤ n, lamD c f v i ᵥ* c.blk1 i = 0
  | 0, _ => hv
  | i + 1, hi => by
    have hl : lstep c f i (lamD c f v i) ᵥ* fromBlocks (c.blk1 i) (c.Q i) 0 (c.B i) = 0 :=
      lstep_closed c f i (hB i hi) (lamD_closed n hv hB i (Nat.le_of_succ_le hi))
    funext j
    change ∑ x, lstep c f i (lamD c f v i) ((chE2 m1 m2 i).symm x) *
      fromBlocks (c.blk1 i) (c.Q i) 0 (c.B i) ((chE2 m1 m2 i).symm x) ((chE1 m0 m1 i).symm j) = 0
    rw [Equiv.sum_comp (chE2 m1 m2 i).symm (fun x => lstep c f i (lamD c f v i) x *
      fromBlocks (c.blk1 i) (c.Q i) 0 (c.B i) x ((chE1 m0 m1 i).symm j))]
    exact congrFun hl _

/-- Over `⊥`, the class part pins the new block to the two-place block. PROVED. -/
theorem classHolds_B_eq {n : ℕ} (hc : ClassHolds c ⊥ f n) (i : ℕ) (hi : i < n) :
    c.B i = twoPlaceBlock (f.Fr i) (f.q i) (f.z i) (f.zi i) :=
  Matrix.ext fun a b => sub_eq_zero.mp (Ideal.mem_bot.mp (hc.hB i hi a b))

/-- **The identities of the matrix data with the derived functionals** (tex 4157–4194,
4160–4168): the class part over `⊥`, a closed start functional and invertible two-place blocks
give all of `Holds ⊥`. PROVED. -/
theorem holds_withFun {n : ℕ} (hc : ClassHolds c ⊥ f n) (hv : v ᵥ* c.d1 = 0)
    (hU : ∀ i < n, IsUnit (twoPlaceBlock (f.Fr i) (f.q i) (f.z i) (f.zi i)).det) :
    (withFun c f v).Holds ⊥ f n := by
  have hB : ∀ i < n, IsUnit (c.B i).det := fun i hi => by
    rw [classHolds_B_eq c f hc i hi]
    exact hU i hi
  exact {
    h10 := hc.h10
    h21 := hc.h21
    hQVB := fun i hi a b => by
      rw [withFun_blk2]
      exact hc.hQVB i hi a b
    hB := hc.hB
    hzP0 := hc.hzP0
    hlP0 := fun a => Ideal.mem_bot.mpr (congrFun hv a)
    hz := fun i hi a => by
      rw [withFun_cone1]
      exact hc.hz i hi a
    hl := fun i hi a => by
      rw [withFun_cone1]
      exact Ideal.mem_bot.mpr
        (congrFun (lstep_closed c f i (hB i hi) (lamD_closed c f v n hv hB i hi.le)) a)
    hnorm := fun i hi a => by
      rw [withFun_zP, withFun_blk0]
      exact hc.hnorm i hi a
    hnormN := hc.hnormN
    hfun := fun i hi a => by
      rw [withFun_lP, withFun_blk2, Ideal.mem_bot]
      change lstep c f i (lamD c f v i) (Sum.inl a) -
        (pointFactor (f.a i) (f.z i) (f.zi i) * lamD c f v i a +
          ((0 : Fin m2 → F) ᵥ* c.blk2 i) a) = 0
      rw [zero_vecMul]
      simp [lstep] }

/-! ### Uniqueness up to a coboundary -/

/-- The coboundary of the cone model, restricted to the old summands. PROVED. -/
theorem vecMul_fromCols_inl {ι : Type} [Fintype ι] (ν : Fin m2 → F) (A : Matrix (Fin m2) ι F)
    (B : Matrix (Fin m2) NS F) : (ν ᵥ* fromCols A B) ∘ Sum.inl = ν ᵥ* A := by
  funext j
  simp [vecMul, dotProduct, fromCols]

/-- **The relaxed functional is unique up to a coboundary** (tex 4160–4168): two functionals
closed on the cone model of step `i`, whose old parts differ by the coboundary `ν d²`, differ by
the coboundary `ν (d² V)` of the cone model, when the cone model is a complex and the new block
is invertible. PROVED. -/
theorem fun_unique (i : ℕ) (h21 : c.blk2 i * c.blk1 i = 0)
    (hQVB : c.blk2 i * c.Q i + c.V i * c.B i = 0) (hB : IsUnit (c.B i).det)
    {l l' : cD2 m1 m2 i ⊕ NS → F} (hl : l ᵥ* c.cone1 i = 0) (hl' : l' ᵥ* c.cone1 i = 0)
    (ν : Fin m2 → F) (hold : l ∘ Sum.inl = l' ∘ Sum.inl + ν ᵥ* c.blk2 i) :
    l = l' + ν ᵥ* fromCols (c.blk2 i) (c.V i) := by
  set δ := l - l' - ν ᵥ* fromCols (c.blk2 i) (c.V i) with hδ
  have hcob : (ν ᵥ* fromCols (c.blk2 i) (c.V i)) ᵥ* c.cone1 i = 0 := by
    rw [vecMul_vecMul]
    change ν ᵥ* (fromCols (c.blk2 i) (c.V i) * fromBlocks (c.blk1 i) (c.Q i) 0 (c.B i)) = 0
    rw [fromCols_mul_fromBlocks, h21, Matrix.mul_zero, add_zero, hQVB, fromCols_zero,
      vecMul_zero]
  have hcl : δ ᵥ* c.cone1 i = 0 := by
    rw [hδ, sub_vecMul, sub_vecMul, hl, hl', hcob, sub_zero, sub_zero]
  have hinl : δ ∘ Sum.inl = 0 := by
    funext a
    have h1 := congrFun hold a
    have h2 := congrFun (vecMul_fromCols_inl ν (c.blk2 i) (c.V i)) a
    simp only [Function.comp_apply, Pi.add_apply] at h1 h2
    simp only [hδ, Function.comp_apply, Pi.sub_apply, Pi.zero_apply]
    rw [h1, h2]
    ring
  have hinr : δ ∘ Sum.inr = 0 := by
    have h := congrArg (fun w => w ∘ Sum.inr) hcl
    change (δ ᵥ* fromBlocks (c.blk1 i) (c.Q i) 0 (c.B i)) ∘ Sum.inr =
      (0 : cD1 m0 m1 i ⊕ NS → F) ∘ Sum.inr at h
    rw [vecMul_fromBlocks, Sum.elim_comp_inr, hinl, zero_vecMul, zero_add] at h
    have h' : (δ ∘ Sum.inr) ᵥ* c.B i ᵥ* (c.B i)⁻¹ = 0 := by
      rw [h]
      exact zero_vecMul _
    rwa [vecMul_vecMul, mul_nonsing_inv _ hB, vecMul_one] at h'
  have h0 : δ = 0 := by
    funext x
    rcases x with a | a
    · exact congrFun hinl a
    · exact congrFun hinr a
  rw [hδ] at h0
  rw [← sub_eq_zero, ← sub_sub, h0]

/-- The coboundary of the cone model, re-indexed, is the coboundary of the model of `T_{i+1}`.
PROVED (`rfl`). -/
theorem vecMul_blk2_succ (i : ℕ) (ν : Fin m2 → F) :
    (ν ᵥ* fromCols (c.blk2 i) (c.V i)) ∘ (chE2 m1 m2 i).symm = ν ᵥ* c.blk2 (i + 1) :=
  rfl

end Field

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
