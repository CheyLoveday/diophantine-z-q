import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Homology
import ZInQKernel.Contrib.OneProof.Ms7E3.Construction

/-!
# Clearing construction, B3: the Smith form complex is the tree's central Smith complex

The central Smith form `smithForm m0 m1 m2 s0 s1 s2` (tex 5522–5532) is a four-term complex of
free `ℤ₂`-modules with index types `Fin m0`, `Fin m0 ⊕ Unit ⊕ Fin m1`, `Fin m1 ⊕ Unit ⊕ Fin m2`,
`Fin m2`. The tree's central Smith complex `SmithCx.Cx ℤ₂ fr₀ d` (free ranks `fr₀ = (0,1,1,0)`)
stores degree `k` as `ℤ₂^{f_k} × ℤ₂^{d_{k-1}} × ℤ₂^{d_k}`. With padded disk counts `dpad` and
entries `spad`, the coordinates are re-indexed (`r0`–`r4`), the differentials commute with the
re-indexing (`sq01`–`sq34`), and the homology in degrees `1, 2, 3` is identified (`smithH1` –
`smithH3`). `hEquivCongr` moves between equal disk counts.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Matrix
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Contrib.CloudB3RC53.RankCounts.SmithCx

section Pad

variable {Z : Type} [CommRing Z]

/-- Disk counts `(m0, m1, m2, 0, 0, …)`. -/
def dpad (m0 m1 m2 : ℕ) : ℕ → ℕ
  | 0 => m0
  | 1 => m1
  | 2 => m2
  | _ + 3 => 0

/-- Smith entries `(s0, s1, s2)`, padded. -/
def spad {m0 m1 m2 : ℕ} (s0 : Fin m0 → Z) (s1 : Fin m1 → Z) (s2 : Fin m2 → Z) :
    (i : ℕ) → Fin (dpad m0 m1 m2 i) → Z
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | _ + 3 => fun j => j.elim0

theorem fr₀_zero : fr₀ 0 = 0 := by decide
theorem fr₀_one : fr₀ 1 = 1 := by decide
theorem fr₀_two : fr₀ 2 = 1 := by decide
theorem fr₀_three : fr₀ 3 = 0 := by decide
theorem fr₀_four : fr₀ 4 = 0 := by decide

/-- Homology of the Smith complex depends only on the disk counts and entries. -/
def hEquivCongr {f d d' : ℕ → ℕ} (hd : d = d') {σ : (i : ℕ) → Fin (d i) → Z}
    {σ' : (i : ℕ) → Fin (d' i) → Z} (hσ : ∀ i j, σ i j = σ' i (Fin.cast (congrFun hd i) j))
    (k : ℕ) : H (f := f) σ k ≃ₗ[Z] H (f := f) σ' k := by
  subst hd
  have h : σ = σ' := funext fun i => funext fun j => hσ i j
  subst h
  exact LinearEquiv.refl Z _

variable (m0 m1 m2 : ℕ)

/-- Degree `0`: `ℤ^{m0} ≅ 0 × 0 × ℤ^{m0}`. -/
def r0 : (Fin m0 → Z) ≃ₗ[Z] Cx Z fr₀ (dpad m0 m1 m2) 0 where
  toFun v := (0, 0, v)
  map_add' v w := Prod.ext (by simp) (Prod.ext (by simp) rfl)
  map_smul' a v := Prod.ext (by simp) (Prod.ext (by simp) rfl)
  invFun c := c.2.2
  left_inv v := rfl
  right_inv c := by
    obtain ⟨c1, c2, c3⟩ := c
    have h1 : c1 = 0 := funext fun x => (Fin.cast fr₀_zero x).elim0
    have h2 : c2 = 0 := funext fun x => x.elim0
    rw [h1, h2]

/-- Degree `1`: `ℤ^{m0 ⊕ 1 ⊕ m1} ≅ ℤ^1 × ℤ^{m0} × ℤ^{m1}`. -/
def r1 : (Fin m0 ⊕ (Unit ⊕ Fin m1) → Z) ≃ₗ[Z] Cx Z fr₀ (dpad m0 m1 m2) 1 where
  toFun v := (fun _ => v (Sum.inr (Sum.inl ())), fun j => v (Sum.inl j),
    fun j => v (Sum.inr (Sum.inr j)))
  map_add' v w := rfl
  map_smul' a v := rfl
  invFun c := Sum.elim c.2.1 (Sum.elim (fun _ => c.1 (Fin.cast fr₀_one.symm 0)) c.2.2)
  left_inv v := by
    funext x
    rcases x with j | ⟨⟩ | j <;> rfl
  right_inv c := by
    obtain ⟨c1, c2, c3⟩ := c
    refine Prod.ext ?_ rfl
    funext x
    change c1 (Fin.cast fr₀_one.symm 0) = c1 x
    congr 1
    apply Fin.ext
    have hx : x.val < 1 := lt_of_lt_of_eq x.2 fr₀_one
    simp only [Fin.val_cast, Fin.val_zero]
    omega

/-- Degree `2`: `ℤ^{m1 ⊕ 1 ⊕ m2} ≅ ℤ^1 × ℤ^{m1} × ℤ^{m2}`. -/
def r2 : (Fin m1 ⊕ (Unit ⊕ Fin m2) → Z) ≃ₗ[Z] Cx Z fr₀ (dpad m0 m1 m2) 2 where
  toFun v := (fun _ => v (Sum.inr (Sum.inl ())), fun j => v (Sum.inl j),
    fun j => v (Sum.inr (Sum.inr j)))
  map_add' v w := rfl
  map_smul' a v := rfl
  invFun c := Sum.elim c.2.1 (Sum.elim (fun _ => c.1 (Fin.cast fr₀_two.symm 0)) c.2.2)
  left_inv v := by
    funext x
    rcases x with j | ⟨⟩ | j <;> rfl
  right_inv c := by
    obtain ⟨c1, c2, c3⟩ := c
    refine Prod.ext ?_ rfl
    funext x
    change c1 (Fin.cast fr₀_two.symm 0) = c1 x
    congr 1
    apply Fin.ext
    have hx : x.val < 1 := lt_of_lt_of_eq x.2 fr₀_two
    simp only [Fin.val_cast, Fin.val_zero]
    omega

/-- Degree `3`: `ℤ^{m2} ≅ 0 × ℤ^{m2} × 0`. -/
def r3 : (Fin m2 → Z) ≃ₗ[Z] Cx Z fr₀ (dpad m0 m1 m2) 3 where
  toFun v := (0, v, 0)
  map_add' v w := Prod.ext (by simp) (Prod.ext rfl (by simp))
  map_smul' a v := Prod.ext (by simp) (Prod.ext rfl (by simp))
  invFun c := c.2.1
  left_inv v := rfl
  right_inv c := by
    obtain ⟨c1, c2, c3⟩ := c
    have h1 : c1 = 0 := funext fun x => (Fin.cast fr₀_three x).elim0
    have h3 : c3 = 0 := funext fun x => x.elim0
    rw [h1, h3]

/-- Degree `4`: both sides are zero. -/
def r4 : (Fin 0 → Z) ≃ₗ[Z] Cx Z fr₀ (dpad m0 m1 m2) 4 where
  toFun _ := 0
  map_add' v w := by simp
  map_smul' a v := by simp
  invFun _ := 0
  left_inv v := funext fun x => x.elim0
  right_inv c := by
    obtain ⟨c1, c2, c3⟩ := c
    have h1 : c1 = 0 := funext fun x => (Fin.cast fr₀_four x).elim0
    have h2 : c2 = 0 := funext fun x => x.elim0
    have h3 : c3 = 0 := funext fun x => x.elim0
    rw [h1, h2, h3]
    rfl

end Pad

section Squares

variable {m0 m1 m2 : ℕ} (s0 : Fin m0 → ℤ_[2]) (s1 : Fin m1 → ℤ_[2]) (s2 : Fin m2 → ℤ_[2])

theorem sq01 (x : Fin m0 → ℤ_[2]) :
    dif (f := fr₀) (spad s0 s1 s2) 0 (r0 m0 m1 m2 x) =
      r1 m0 m1 m2 (Matrix.toLin' (smithForm m0 m1 m2 s0 s1 s2).d0 x) := by
  show ((0 : Fin (fr₀ 1) → ℤ_[2]), (Matrix.diagonal s0).mulVec x, (0 : Fin m1 → ℤ_[2])) =
    r1 m0 m1 m2 ((Matrix.fromRows (Matrix.diagonal s0) 0).mulVec x)
  rw [Matrix.fromRows_mulVec, Matrix.zero_mulVec]
  rfl

theorem sq12 (x : Fin m0 ⊕ (Unit ⊕ Fin m1) → ℤ_[2]) :
    dif (f := fr₀) (spad s0 s1 s2) 1 (r1 m0 m1 m2 x) =
      r2 m0 m1 m2 (Matrix.toLin' (smithForm m0 m1 m2 s0 s1 s2).d1 x) := by
  show ((0 : Fin (fr₀ 2) → ℤ_[2]),
      (Matrix.diagonal s1).mulVec (fun j => x (Sum.inr (Sum.inr j))), (0 : Fin m2 → ℤ_[2])) =
    r2 m0 m1 m2 ((Matrix.fromBlocks 0 (Matrix.fromCols 0 (Matrix.diagonal s1)) 0 0).mulVec x)
  rw [Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec]
  simp only [Matrix.zero_mulVec, zero_add, add_zero]
  rfl

theorem sq23 (x : Fin m1 ⊕ (Unit ⊕ Fin m2) → ℤ_[2]) :
    dif (f := fr₀) (spad s0 s1 s2) 2 (r2 m0 m1 m2 x) =
      r3 m0 m1 m2 (Matrix.toLin' (smithForm m0 m1 m2 s0 s1 s2).d2 x) := by
  show ((0 : Fin (fr₀ 3) → ℤ_[2]),
      (Matrix.diagonal s2).mulVec (fun j => x (Sum.inr (Sum.inr j))), (0 : Fin 0 → ℤ_[2])) =
    r3 m0 m1 m2 ((Matrix.fromCols 0 (Matrix.fromCols 0 (Matrix.diagonal s2))).mulVec x)
  rw [Matrix.fromCols_mulVec, Matrix.fromCols_mulVec]
  simp only [Matrix.zero_mulVec, zero_add]
  rfl

theorem sq34 (x : Fin m2 → ℤ_[2]) :
    dif (f := fr₀) (spad s0 s1 s2) 3 (r3 m0 m1 m2 x) =
      r4 m0 m1 m2 ((0 : (Fin m2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])) x) := by
  obtain ⟨c1, c2, c3⟩ := dif (f := fr₀) (spad s0 s1 s2) 3 (r3 m0 m1 m2 x)
  obtain ⟨e1, e2, e3⟩ := r4 m0 m1 m2 ((0 : (Fin m2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])) x)
  have h1 : c1 = e1 := funext fun y => (Fin.cast fr₀_four y).elim0
  have h2 : c2 = e2 := funext fun y => y.elim0
  have h3 : c3 = e3 := funext fun y => y.elim0
  rw [h1, h2, h3]

/-- **`H¹` of the Smith form is `H¹` of the central Smith complex.** -/
def smithH1 : HomAt (Matrix.toLin' (smithForm m0 m1 m2 s0 s1 s2).d0)
      (Matrix.toLin' (smithForm m0 m1 m2 s0 s1 s2).d1) ≃ₗ[ℤ_[2]]
    H (f := fr₀) (spad s0 s1 s2) 1 :=
  homAtEquiv (r0 m0 m1 m2) (r1 m0 m1 m2) (r2 m0 m1 m2) (sq01 s0 s1 s2) (sq12 s0 s1 s2)

/-- **`H²` of the Smith form is `H²` of the central Smith complex.** -/
def smithH2 : HomAt (Matrix.toLin' (smithForm m0 m1 m2 s0 s1 s2).d1)
      (Matrix.toLin' (smithForm m0 m1 m2 s0 s1 s2).d2) ≃ₗ[ℤ_[2]]
    H (f := fr₀) (spad s0 s1 s2) 2 :=
  homAtEquiv (r1 m0 m1 m2) (r2 m0 m1 m2) (r3 m0 m1 m2) (sq12 s0 s1 s2) (sq23 s0 s1 s2)

/-- **`H³` of the Smith form is `H³` of the central Smith complex.** -/
def smithH3 : HomAt (Matrix.toLin' (smithForm m0 m1 m2 s0 s1 s2).d2)
      (0 : (Fin m2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])) ≃ₗ[ℤ_[2]]
    H (f := fr₀) (spad s0 s1 s2) 3 :=
  homAtEquiv (r2 m0 m1 m2) (r3 m0 m1 m2) (r4 m0 m1 m2) (sq23 s0 s1 s2) (sq34 s0 s1 s2)

end Squares

end ZInQ.Contrib.OneProof.Ms7Mx.E3
