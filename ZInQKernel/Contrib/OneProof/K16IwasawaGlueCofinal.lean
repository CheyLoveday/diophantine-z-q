import ZInQKernel.Contrib.OneProof.IwasawaLimitExact

/-! # Cofinality of the diagonal for `ℕ × ℕ`-indexed inverse systems

Let `𝒜 : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat R` be an inverse system indexed by `ℕ × ℕ` with the product
order (in the K16 application: `(n, b) ↦ H^q(K_n, T/2^b)`, the first index moving along the
tower by corestriction and the second by coefficient reduction). Write

* `dblInner 𝒜 n = lim_b 𝒜(n, b)` (the `seqLim` of the system `b ↦ 𝒜(n, b)`);
* `dblOuter 𝒜 = lim_n lim_b 𝒜(n, b)` (the `seqLim` of the induced system `n ↦ dblInner 𝒜 n`);
* `dblDiag 𝒜 = lim_k 𝒜(k, k)` (the `seqLim` of the diagonal system, whose transition maps are
  `𝒜(k + 1, k + 1) → 𝒜(k + 1, k) → 𝒜(k, k)`, see `dblDiagStep_eq`).

Main result: `dblOuterEquivDiag 𝒜 : dblOuter 𝒜 ≃ₗ[R] dblDiag 𝒜`, `x ↦ (x_{k,k})_k`
(`dblOuterEquivDiag_apply`). The inverse sends a diagonal family `y` to
`x_{n,b} = 𝒜((n,b) ≤ (n+b, n+b)) (y_{n+b})`.

`seqLimEquivOfEquiv` transports `seqLim` along levelwise linear equivalences commuting with the
transition maps; with it, a diagonal tower whose levels are identified with `𝒜(k, k)` has limit
`lim_n lim_b`. -/

open CategoryTheory Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u v

variable {R : Type u} [Ring R] (𝒜 : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{v} R)

/-- The morphism `a ⟶ b` of the product category `ℕ × ℕ` attached to `a ≤ b`. -/
def dblHom {a b : ℕ × ℕ} (h : a ≤ b) : a ⟶ b :=
  (homOfLE (Prod.le_def.mp h).1, homOfLE (Prod.le_def.mp h).2)

theorem dblHom_ext {a b : ℕ × ℕ} (f g : a ⟶ b) : f = g :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The transition map `𝒜(b) → 𝒜(a)` for `a ≤ b`. -/
def dblMap {a b : ℕ × ℕ} (h : a ≤ b) : 𝒜.obj (op b) →ₗ[R] 𝒜.obj (op a) :=
  (𝒜.map (dblHom h).op).hom

theorem dblMap_comp {a b c : ℕ × ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) (x : 𝒜.obj (op c)) :
    dblMap 𝒜 h₁ (dblMap 𝒜 h₂ x) = dblMap 𝒜 (h₁.trans h₂) x := by
  have e : (dblHom h₂).op ≫ (dblHom h₁).op = (dblHom (h₁.trans h₂)).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (dblHom_ext _ _)
  have := congrArg (fun φ => (𝒜.map φ).hom x) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

theorem dblMap_refl {a : ℕ × ℕ} (h : a ≤ a) (x : 𝒜.obj (op a)) : dblMap 𝒜 h x = x := by
  have e : (dblHom h).op = 𝟙 (op a) := congrArg Quiver.Hom.op (dblHom_ext _ _)
  simp only [dblMap, e, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply]

theorem dblMap_congr {a b : ℕ × ℕ} (h h' : a ≤ b) (x : 𝒜.obj (op b)) :
    dblMap 𝒜 h x = dblMap 𝒜 h' x := rfl

theorem dbl_le_succ_snd (n b : ℕ) : ((n, b) : ℕ × ℕ) ≤ (n, b + 1) :=
  Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ b⟩

theorem dbl_le_succ_fst (n b : ℕ) : ((n, b) : ℕ × ℕ) ≤ (n + 1, b) :=
  Prod.mk_le_mk.mpr ⟨Nat.le_succ n, le_rfl⟩

theorem dbl_le_succ_diag (k : ℕ) : ((k, k) : ℕ × ℕ) ≤ (k + 1, k + 1) :=
  Prod.mk_le_mk.mpr ⟨Nat.le_succ k, Nat.le_succ k⟩

/-- The inner system `b ↦ 𝒜(n, b)` (coefficient direction). -/
def dblInnerStep (n b : ℕ) : 𝒜.obj (op (n, b + 1)) →ₗ[R] 𝒜.obj (op (n, b)) :=
  dblMap 𝒜 (dbl_le_succ_snd n b)

/-- `lim_b 𝒜(n, b)`. -/
abbrev dblInner (n : ℕ) : Submodule R (∀ b, 𝒜.obj (op (n, b))) :=
  seqLim (A := fun b => 𝒜.obj (op (n, b))) (dblInnerStep 𝒜 n)

/-- The maps `𝒜(n + 1, b) → 𝒜(n, b)` (tower direction). -/
def dblFstStep (n b : ℕ) : 𝒜.obj (op (n + 1, b)) →ₗ[R] 𝒜.obj (op (n, b)) :=
  dblMap 𝒜 (dbl_le_succ_fst n b)

theorem dblFstStep_isSeqHom (n : ℕ) :
    IsSeqHom (A := fun b => 𝒜.obj (op (n + 1, b))) (B := fun b => 𝒜.obj (op (n, b)))
      (dblInnerStep 𝒜 (n + 1)) (dblInnerStep 𝒜 n) (dblFstStep 𝒜 n) := by
  intro b x
  simp only [dblFstStep, dblInnerStep, dblMap_comp]

/-- The induced transition map `lim_b 𝒜(n + 1, b) → lim_b 𝒜(n, b)`. -/
def dblOuterStep (n : ℕ) : dblInner 𝒜 (n + 1) →ₗ[R] dblInner 𝒜 n :=
  seqLimMap (A := fun b => 𝒜.obj (op (n + 1, b))) (B := fun b => 𝒜.obj (op (n, b)))
    (dblInnerStep 𝒜 (n + 1)) (dblInnerStep 𝒜 n) (dblFstStep 𝒜 n) (dblFstStep_isSeqHom 𝒜 n)

/-- `lim_n lim_b 𝒜(n, b)`. -/
abbrev dblOuter : Submodule R (∀ n, dblInner 𝒜 n) :=
  seqLim (A := fun n => dblInner 𝒜 n) (dblOuterStep 𝒜)

/-- The diagonal system `k ↦ 𝒜(k, k)`. -/
def dblDiagStep (k : ℕ) : 𝒜.obj (op (k + 1, k + 1)) →ₗ[R] 𝒜.obj (op (k, k)) :=
  dblMap 𝒜 (dbl_le_succ_diag k)

/-- The diagonal transition is the coefficient step followed by the tower step. -/
theorem dblDiagStep_eq (k : ℕ) (x : 𝒜.obj (op (k + 1, k + 1))) :
    dblDiagStep 𝒜 k x = dblFstStep 𝒜 k k (dblInnerStep 𝒜 (k + 1) k x) := by
  simp only [dblDiagStep, dblFstStep, dblInnerStep, dblMap_comp]

/-- `lim_k 𝒜(k, k)`. -/
abbrev dblDiag : Submodule R (∀ k, 𝒜.obj (op (k, k))) :=
  seqLim (A := fun k => 𝒜.obj (op (k, k))) (dblDiagStep 𝒜)

theorem dblDiag_tr {y : ∀ k, 𝒜.obj (op (k, k))} (hy : y ∈ dblDiag 𝒜) (k : ℕ) :
    ∀ (d : ℕ) (h : ((k, k) : ℕ × ℕ) ≤ (k + d, k + d)), dblMap 𝒜 h (y (k + d)) = y k := by
  rw [mem_seqLim] at hy
  intro d
  induction d with
  | zero => intro h; exact dblMap_refl 𝒜 h _
  | succ d ih =>
    intro h
    have h₁ : ((k, k) : ℕ × ℕ) ≤ (k + d, k + d) :=
      Prod.mk_le_mk.mpr ⟨Nat.le_add_right k d, Nat.le_add_right k d⟩
    rw [← ih h₁, ← hy (k + d)]
    simp only [dblDiagStep, dblMap_comp]
    rfl

theorem dblDiag_tr_eq {y : ∀ k, 𝒜.obj (op (k, k))} (hy : y ∈ dblDiag 𝒜) {a : ℕ × ℕ}
    {m m' : ℕ} (h : a ≤ (m, m)) (h' : a ≤ (m', m')) :
    dblMap 𝒜 h (y m) = dblMap 𝒜 h' (y m') := by
  rcases le_total m m' with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hd : ((m, m) : ℕ × ℕ) ≤ (m + d, m + d) :=
      Prod.mk_le_mk.mpr ⟨Nat.le_add_right m d, Nat.le_add_right m d⟩
    rw [← dblDiag_tr 𝒜 hy m d hd, dblMap_comp]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hd : ((m', m') : ℕ × ℕ) ≤ (m' + d, m' + d) :=
      Prod.mk_le_mk.mpr ⟨Nat.le_add_right m' d, Nat.le_add_right m' d⟩
    rw [← dblDiag_tr 𝒜 hy m' d hd, dblMap_comp]

theorem dbl_le_diag (n b : ℕ) : ((n, b) : ℕ × ℕ) ≤ (n + b, n + b) :=
  Prod.mk_le_mk.mpr ⟨Nat.le_add_right n b, Nat.le_add_left b n⟩

/-- The candidate element of `lim_b 𝒜(n, b)` attached to a diagonal family. -/
def dblOfDiagInner (y : ∀ k, 𝒜.obj (op (k, k))) (n : ℕ) : ∀ b, 𝒜.obj (op (n, b)) :=
  fun b => dblMap 𝒜 (dbl_le_diag n b) (y (n + b))

theorem dblOfDiagInner_mem {y : ∀ k, 𝒜.obj (op (k, k))} (hy : y ∈ dblDiag 𝒜) (n : ℕ) :
    dblOfDiagInner 𝒜 y n ∈ dblInner 𝒜 n := by
  rw [mem_seqLim]
  intro b
  simp only [dblOfDiagInner, dblInnerStep, dblMap_comp]
  exact dblDiag_tr_eq 𝒜 hy _ _

/-- The candidate element of `lim_n lim_b 𝒜(n, b)` attached to a diagonal family. -/
def dblOfDiag {y : ∀ k, 𝒜.obj (op (k, k))} (hy : y ∈ dblDiag 𝒜) : ∀ n, dblInner 𝒜 n :=
  fun n => ⟨dblOfDiagInner 𝒜 y n, dblOfDiagInner_mem 𝒜 hy n⟩

theorem dblOfDiag_mem {y : ∀ k, 𝒜.obj (op (k, k))} (hy : y ∈ dblDiag 𝒜) :
    dblOfDiag 𝒜 hy ∈ dblOuter 𝒜 := by
  rw [mem_seqLim]
  intro n
  apply Subtype.ext
  funext b
  simp only [dblOuterStep, seqLimMap_apply_coe, dblOfDiag, dblOfDiagInner, dblFstStep,
    dblMap_comp]
  exact dblDiag_tr_eq 𝒜 hy _ _

/-- Iterated inner compatibility. -/
theorem dblInner_tr {n : ℕ} {z : ∀ b, 𝒜.obj (op (n, b))} (hz : z ∈ dblInner 𝒜 n) (b : ℕ) :
    ∀ (d : ℕ) (h : ((n, b) : ℕ × ℕ) ≤ (n, b + d)), dblMap 𝒜 h (z (b + d)) = z b := by
  rw [mem_seqLim] at hz
  intro d
  induction d with
  | zero => intro h; exact dblMap_refl 𝒜 h _
  | succ d ih =>
    intro h
    have h₁ : ((n, b) : ℕ × ℕ) ≤ (n, b + d) :=
      Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_add_right b d⟩
    rw [← ih h₁, ← hz (b + d)]
    simp only [dblInnerStep, dblMap_comp]
    rfl

/-- Iterated outer compatibility. -/
theorem dblOuter_tr {x : ∀ n, dblInner 𝒜 n} (hx : x ∈ dblOuter 𝒜) (n b : ℕ) :
    ∀ (d : ℕ) (h : ((n, b) : ℕ × ℕ) ≤ (n + d, b)),
      dblMap 𝒜 h ((x (n + d)).1 b) = (x n).1 b := by
  rw [mem_seqLim] at hx
  intro d
  induction d with
  | zero => intro h; exact dblMap_refl 𝒜 h _
  | succ d ih =>
    intro h
    have h₁ : ((n, b) : ℕ × ℕ) ≤ (n + d, b) :=
      Prod.mk_le_mk.mpr ⟨Nat.le_add_right n d, le_rfl⟩
    rw [← ih h₁, ← hx (n + d)]
    simp only [dblOuterStep, seqLimMap_apply_coe, dblFstStep, dblMap_comp]
    rfl

theorem dblOuter_tr_le {x : ∀ n, dblInner 𝒜 n} (hx : x ∈ dblOuter 𝒜) {n b n' b' : ℕ}
    (h : ((n, b) : ℕ × ℕ) ≤ (n', b')) : dblMap 𝒜 h ((x n').1 b') = (x n).1 b := by
  obtain ⟨hn, hb⟩ := Prod.mk_le_mk.mp h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h₁ : ((n, b) : ℕ × ℕ) ≤ (n + d, b) := Prod.mk_le_mk.mpr ⟨hn, le_rfl⟩
  have h₂ : ((n + d, b) : ℕ × ℕ) ≤ (n + d, b + e) := Prod.mk_le_mk.mpr ⟨le_rfl, hb⟩
  rw [← dblMap_comp 𝒜 h₁ h₂, dblInner_tr 𝒜 (x (n + d)).2 b e h₂, dblOuter_tr 𝒜 hx n b d h₁]

/-- The diagonal family of an element of `lim_n lim_b`. -/
def dblToDiagFun (x : ∀ n, dblInner 𝒜 n) : ∀ k, 𝒜.obj (op (k, k)) := fun k => (x k).1 k

theorem dblToDiagFun_mem {x : ∀ n, dblInner 𝒜 n} (hx : x ∈ dblOuter 𝒜) :
    dblToDiagFun 𝒜 x ∈ dblDiag 𝒜 := by
  rw [mem_seqLim]
  intro k
  exact dblOuter_tr_le 𝒜 hx (dbl_le_succ_diag k)

/-- **Cofinality of the diagonal.** `lim_n lim_b 𝒜(n, b) ≃ lim_k 𝒜(k, k)`, `x ↦ (x_{k,k})_k`. -/
def dblOuterEquivDiag : dblOuter 𝒜 ≃ₗ[R] dblDiag 𝒜 where
  toFun x := ⟨dblToDiagFun 𝒜 x.1, dblToDiagFun_mem 𝒜 x.2⟩
  map_add' x y := rfl
  map_smul' r x := rfl
  invFun y := ⟨dblOfDiag 𝒜 y.2, dblOfDiag_mem 𝒜 y.2⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext b
    exact dblOuter_tr_le 𝒜 x.2 (dbl_le_diag n b)
  right_inv y := by
    apply Subtype.ext
    funext k
    exact (dblDiag_tr_eq 𝒜 y.2 (dbl_le_diag k k) (le_refl ((k, k) : ℕ × ℕ))).trans
      (dblMap_refl 𝒜 _ _)

@[simp]
theorem dblOuterEquivDiag_apply (x : dblOuter 𝒜) (k : ℕ) :
    (dblOuterEquivDiag 𝒜 x).1 k = (x.1 k).1 k := rfl

section Transport

variable {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
  (pA : ∀ n, A (n + 1) →ₗ[R] A n) (pB : ∀ n, B (n + 1) →ₗ[R] B n)

/-- `seqLim` is invariant under levelwise linear equivalences commuting with the transition
maps. -/
def seqLimEquivOfEquiv (e : ∀ n, A n ≃ₗ[R] B n)
    (he : ∀ n x, e n (pA n x) = pB n (e (n + 1) x)) : seqLim pA ≃ₗ[R] seqLim pB where
  toFun := seqLimMap pA pB (fun n => (e n).toLinearMap) he
  invFun := seqLimMap pB pA (fun n => (e n).symm.toLinearMap) (by
    intro n x
    apply (e n).injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [he, LinearEquiv.apply_symm_apply])
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    apply Subtype.ext
    funext n
    exact (e n).symm_apply_apply (x.1 n)
  right_inv x := by
    apply Subtype.ext
    funext n
    exact (e n).apply_symm_apply (x.1 n)

@[simp]
theorem seqLimEquivOfEquiv_apply (e : ∀ n, A n ≃ₗ[R] B n)
    (he : ∀ n x, e n (pA n x) = pB n (e (n + 1) x)) (x : seqLim pA) (n : ℕ) :
    (seqLimEquivOfEquiv pA pB e he x).1 n = e n (x.1 n) := rfl

end Transport

/-- **Diagonal tower limit = double limit.** If a diagonal tower `k ↦ A k` (transition maps
`p`) is identified levelwise with `𝒜(k, k)`, compatibly with the transition maps, then its limit
is `lim_n lim_b 𝒜(n, b)`. -/
def seqLimEquivDblOuter {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    (p : ∀ n, A (n + 1) →ₗ[R] A n) (e : ∀ k, A k ≃ₗ[R] 𝒜.obj (op (k, k)))
    (he : ∀ k x, e k (p k x) = dblDiagStep 𝒜 k (e (k + 1) x)) :
    seqLim p ≃ₗ[R] dblOuter 𝒜 :=
  (seqLimEquivOfEquiv p (A := A) (B := fun k => 𝒜.obj (op (k, k))) (dblDiagStep 𝒜) e he).trans
    (dblOuterEquivDiag 𝒜).symm

end ZInQ.Manuscript.RC.IwasawaLimit
