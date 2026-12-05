import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Selmer

/-!
# Local contractions of the continuous cochain complex at tame places

Manuscript `diophantine_zq.tex`, tex 3729–3735 (active places) and 3756–3779 (moving places).

For a topological group `G` acting on a discrete module `M` over a commutative ring `k`, let
`C = natCx (contCochains k G M)` be the complex of continuous inhomogeneous cochains. A *local
contraction* with constant `δ` is a `k`-linear map `h¹ : C¹ → C⁰` with `h¹ ∘ d⁰ = δ` and
`δ • f = d⁰ (h¹ f)` for every `1`-cocycle `f`. It shows that `δ` kills `H⁰` and `H¹` in a
controlled way.

* a basic crossed-homomorphism API for `1`-cocycles over a commutative ring;
* `frobContraction`: at an active place (`σ` acts by `-1`, `q` odd) with an adjugate `B'` of
  `φ − 1`, a contraction with constant `β ²`;
* `inertiaContraction`: at a moving place (`σ` acts by a scalar `c`, `c ^ q − 1 = (c − 1) w`
  with `w` a unit), a contraction with constant `(c − 1) ²`.

Kinds: all declarations are genuine definitions or PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {k : Type} [CommRing k] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
  [ContinuousSMul G M]

namespace A3i

variable (k) in
/-- The complex `C^•_cont(G, M)` of continuous inhomogeneous cochains, extended by zero. -/
abbrev cx : GCx k := natCx (contCochains k G M)

end A3i

open A3i

/-- **A local contraction** with constant `δ` (tex 3729–3735, 3756–3779): `h¹ : C¹ → C⁰` with
`h¹ (d⁰ m) = δ • m` and `δ • f = d⁰ (h¹ f)` for every `1`-cocycle `f`. -/
structure LocalContraction (δ : k) where
  /-- The contraction `h¹ : C¹ → C⁰`. -/
  h1 : (cx k G M).X 1 →ₗ[k] (cx k G M).X (1 - 1)
  /-- `h¹ ∘ d⁰ = δ`. -/
  hd0 : ∀ m : (cx k G M).X 0, h1 ((cx k G M).d 0 1 rfl m) = δ • m
  /-- `δ • f = d⁰ (h¹ f)` on `1`-cocycles. -/
  hd1 : ∀ f : (cx k G M).X 1, (cx k G M).d 1 2 rfl f = 0 →
    δ • f = (cx k G M).d (1 - 1) (2 - 1) rfl (h1 f)

variable {G M}

/-- Scaling a local contraction by `a` multiplies its constant by `a`. -/
def LocalContraction.smul {δ : k} (a : k) (L : LocalContraction G M δ) :
    LocalContraction G M (a * δ) where
  h1 := a • L.h1
  hd0 m := by
    change a • L.h1 ((cx k G M).d 0 1 rfl m) = (a * δ) • m
    rw [L.hd0, mul_smul]
  hd1 f hf := by
    change (a * δ) • f = (cx k G M).d (1 - 1) (2 - 1) rfl (a • L.h1 f)
    rw [mul_smul, L.hd1 f hf, map_smul]

/-! ### Evaluation of cochains

Lane-local helpers, in the sub-namespace `A3i` (they are generic names). -/

namespace A3i

/-- The value at `![]` of a `0`-cochain. -/
def ev0 (m : (cx k G M).X 0) : M :=
  asFun k G M (n := 0) ((contSubCx k G M).el (show (contCochains k G M).X 0 from m) :
    contCochain k G M 0) Fin.elim0

/-- The value `f (g)` of a `1`-cochain. -/
def ev1 (f : (cx k G M).X 1) (g : G) : M :=
  asFun k G M (n := 1) ((contSubCx k G M).el (show (contCochains k G M).X 1 from f) :
    contCochain k G M 1) (fun _ => g)

/-- The value `x (g, h)` of a `2`-cochain. -/
def ev2 (x : (cx k G M).X 2) (g h : G) : M :=
  asFun k G M (n := 2) ((contSubCx k G M).el (show (contCochains k G M).X 2 from x) :
    contCochain k G M 2) ![g, h]

theorem ev0_spec (m : (contCochains k G M).X 0) (x : Fin 0 → G) :
    asFun k G M ((contSubCx k G M).el m : contCochain k G M 0) x = ev0 (G := G) (M := M) m :=
  congrArg _ (Subsingleton.elim _ _)

theorem ev1_spec (f : (contCochains k G M).X 1) (x : Fin 1 → G) :
    asFun k G M ((contSubCx k G M).el f : contCochain k G M 1) x = ev1 (G := G) (M := M) f (x 0) :=
  congrArg _ (funext fun i => congrArg x (Subsingleton.elim i 0))

/-- Evaluation at `g` as a `k`-linear map `C¹ → M`. -/
def evL (g : G) : (cx k G M).X 1 →ₗ[k] M where
  toFun f := ev1 f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev1_add (f f' : (cx k G M).X 1) (g : G) : ev1 (f + f') g = ev1 f g + ev1 f' g := rfl

theorem ev1_sub (f f' : (cx k G M).X 1) (g : G) : ev1 (f - f') g = ev1 f g - ev1 f' g := rfl

theorem ev1_smul (a : k) (f : (cx k G M).X 1) (g : G) : ev1 (a • f) g = a • ev1 f g := rfl

theorem ev1_zero (g : G) : ev1 (0 : (cx k G M).X 1) g = 0 := rfl

theorem ev2_zero (g h : G) : ev2 (0 : (cx k G M).X 2) g h = 0 := rfl

/-- A `1`-cochain is determined by its values. -/
theorem ext1 {f f' : (cx k G M).X 1} (h : ∀ g, ev1 f g = ev1 f' g) : f = f' := by
  apply Subtype.ext
  funext x
  have e := ev1_spec (G := G) (M := M) f x
  have e' := ev1_spec (G := G) (M := M) f' x
  exact e.trans ((h (x 0)).trans e'.symm)

/-- The constant `0`-cochain with value `b`. -/
def c0 : M →ₗ[k] (cx k G M).X 0 where
  toFun b := (⟨show (groupCohomology.inhomogeneousCochains (rep k G M)).X 0 from fun _ => b,
    mem_contCochain.2 continuous_const⟩ : contCochain k G M 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev0_c0 (b : M) : ev0 (c0 (k := k) (G := G) b) = b := rfl

theorem c0_ev0 (m : (cx k G M).X 0) : c0 (ev0 m) = m := by
  apply Subtype.ext
  funext x
  exact (ev0_spec (G := G) (M := M) m x).symm

/-- **`d⁰ m` evaluates to `g • m − m`.** -/
theorem ev1_d0 (m : (cx k G M).X 0) (g : G) :
    ev1 ((cx k G M).d 0 1 rfl m) g = g • ev0 m - ev0 m := by
  have h := contCochains_d_apply (k := k) (G := G) (M := M) 0
    (show (contCochains k G M).X 0 from m) (fun _ => g)
  rw [Fin.sum_univ_one, ev0_spec, ev0_spec] at h
  refine h.trans ?_
  simp [sub_eq_add_neg]

/-- The inhomogeneous differential in degree one: `(d¹ f)(g, h) = g • f h − f (g h) + f g`. -/
theorem ev2_d1 (f : (cx k G M).X 1) (g h : G) :
    ev2 ((cx k G M).d 1 2 rfl f) g h = g • ev1 f h - ev1 f (g * h) + ev1 f g := by
  have h0 := contCochains_d_apply (k := k) (G := G) (M := M) 1
    (show (contCochains k G M).X 1 from f) ![g, h]
  rw [Fin.sum_univ_two, ev1_spec, ev1_spec, ev1_spec] at h0
  refine h0.trans ?_
  simp [Fin.contractNth, sub_eq_add_neg, add_assoc]

/-! ### Crossed-homomorphism API for `1`-cocycles -/

section Cocycle

variable (f : (cx k G M).X 1) (hf : (cx k G M).d 1 2 rfl f = 0)
include hf

/-- **The cocycle rule** `f (g h) = f g + g • f h`. -/
theorem ev1_mul (g h : G) : ev1 f (g * h) = ev1 f g + g • ev1 f h := by
  have e := ev2_d1 f g h
  rw [hf, ev2_zero] at e
  rw [eq_comm, ← sub_eq_zero]
  rw [eq_comm] at e
  rw [← e]
  abel

/-- `f 1 = 0`. -/
theorem ev1_one : ev1 f 1 = 0 := by
  have e := ev1_mul f hf 1 1
  rw [one_mul, one_smul] at e
  simpa using e

/-- `f g⁻¹ = −(g⁻¹ • f g)`. -/
theorem ev1_inv (g : G) : ev1 f g⁻¹ = -(g⁻¹ • ev1 f g) := by
  have e := ev1_mul f hf g g⁻¹
  rw [mul_inv_cancel, ev1_one f hf] at e
  have e2 : g • ev1 f g⁻¹ = -ev1 f g := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e.symm
  calc ev1 f g⁻¹ = g⁻¹ • g • ev1 f g⁻¹ := (inv_smul_smul g _).symm
    _ = -(g⁻¹ • ev1 f g) := by rw [e2, smul_neg]

/-- **The zero set `{g | f g = 0}` of a `1`-cocycle**, a subgroup. -/
def cocycleZeroSubgroup : Subgroup G where
  carrier := {g | ev1 f g = 0}
  one_mem' := ev1_one f hf
  mul_mem' {a b} ha hb := by
    change ev1 f (a * b) = 0
    rw [ev1_mul f hf, show ev1 f a = 0 from ha, show ev1 f b = 0 from hb, smul_zero, add_zero]
  inv_mem' {a} ha := by
    change ev1 f a⁻¹ = 0
    rw [ev1_inv f hf, show ev1 f a = 0 from ha, smul_zero, neg_zero]

variable [DiscreteTopology M]

/-- The zero set of a `1`-cocycle is closed (`f` is continuous and `M` discrete). -/
theorem isClosed_cocycleZeroSubgroup : IsClosed (cocycleZeroSubgroup f hf : Set G) := by
  have hc : Continuous (fun g : G => ev1 f g) :=
    ((show contCochain k G M 1 from f).2 : Continuous _).comp
      (continuous_pi fun _ => continuous_id)
  exact (isClosed_discrete ({0} : Set M)).preimage hc

/-- A `1`-cocycle vanishing at `φ`, at `σ` and on `P` vanishes, when `⟨φ, I⟩` is dense and
`I ⊆ closure ⟨P, σ⟩`. -/
theorem eq_zero_of_gen {φ σ : G} {I P : Subgroup G}
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure)
    (hφ : ev1 f φ = 0) (hσ : ev1 f σ = 0) (hP : ∀ g ∈ P, ev1 f g = 0) : f = 0 := by
  have hZ := isClosed_cocycleZeroSubgroup f hf
  have hφZ : Subgroup.zpowers φ ≤ cocycleZeroSubgroup f hf := Subgroup.zpowers_le.2 hφ
  have hσZ : Subgroup.zpowers σ ≤ cocycleZeroSubgroup f hf := Subgroup.zpowers_le.2 hσ
  have hIZ : I ≤ cocycleZeroSubgroup f hf :=
    hI.trans (Subgroup.topologicalClosure_minimal _ (sup_le (fun g hg => hP g hg) hσZ) hZ)
  have hT : (⊤ : Subgroup G) ≤ cocycleZeroSubgroup f hf :=
    hgen ▸ Subgroup.topologicalClosure_minimal _ (sup_le hφZ hIZ) hZ
  exact ext1 fun g => (hT (Subgroup.mem_top g)).trans (ev1_zero g).symm

end Cocycle

/-- `d¹ (a • f − d⁰ m) = a • d¹ f`. -/
theorem d1_smul_sub_d0 (a : k) (f : (cx k G M).X 1) (m : (cx k G M).X 0) :
    (cx k G M).d 1 2 rfl (a • f - (cx k G M).d 0 1 rfl m) = a • (cx k G M).d 1 2 rfl f := by
  rw [map_sub, map_smul, (cx k G M).d_d 0 1 2 rfl rfl m, sub_zero]

/-- `d^{1-1} = d⁰`. -/
theorem d_one_sub (x : (cx k G M).X (1 - 1)) :
    (cx k G M).d (1 - 1) (2 - 1) rfl x = (cx k G M).d 0 1 rfl x :=
  rfl

end A3i

variable [DiscreteTopology M]

/-! ### Active places -/

/-- **The contraction at an active place** (tex 3729–3735): if `G` is topologically generated by
`φ` and `I`, `P ≤ I ≤ closure ⟨P, σ⟩`, `φ σ φ⁻¹ = σ ^ q` with `q` odd, `σ` acts by `−1`, every
`1`-cocycle vanishes on `P`, and `B'` is an adjugate of `φ − 1` with constant `β`, then
`h¹ f = β • B' (f φ)` is a local contraction with constant `β ²`. -/
def frobContraction (φ σ : G) (I P : Subgroup G) (q : ℕ) (hq : Odd q)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤) (hPI : P ≤ I)
    (hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure) (hrel : φ * σ * φ⁻¹ = σ ^ q)
    (hσ : ∀ m : M, σ • m = -m)
    (hP : ∀ f : (cx k G M).X 1, (cx k G M).d 1 2 rfl f = 0 → ∀ g ∈ P, ev1 f g = 0)
    (B' : M →ₗ[k] M) (β : k) (hB1 : ∀ m, B' (φ • m - m) = β • m)
    (hB2 : ∀ m, φ • B' m - B' m = β • m) : LocalContraction G M (β ^ 2) where
  h1 := β • (c0 ∘ₗ B' ∘ₗ evL φ)
  hd0 m := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change β • c0 (B' (ev1 ((cx k G M).d 0 1 rfl m) φ)) = β ^ 2 • m
    rw [ev1_d0, hB1, map_smul, smul_smul, c0_ev0, sq]
  hd1 f hf := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, d_one_sub]
    change β ^ 2 • f = (cx k G M).d 0 1 rfl (β • c0 (B' (ev1 f φ)))
    -- `P ≤ I` is part of the setting but not needed for the argument.
    have _hPI := hPI
    set b := B' (ev1 f φ)
    set f' := β • f - (cx k G M).d 0 1 rfl (c0 b) with hf'def
    have hf' : (cx k G M).d 1 2 rfl f' = 0 := by rw [d1_smul_sub_d0, hf, smul_zero]
    have ev' : ∀ g, ev1 f' g = β • ev1 f g - (g • b - b) := fun g => by
      rw [hf'def, ev1_sub, ev1_smul, ev1_d0, ev0_c0]
    have hφ' : ev1 f' φ = 0 := by rw [ev', hB2, sub_self]
    -- `f' (σ ^ (2 n + 1)) = f' σ`, since `σ` acts by `−1`.
    have hodd : ∀ n : ℕ, ev1 f' (σ ^ (2 * n + 1)) = ev1 f' σ := by
      intro n
      induction n with
      | zero => rw [mul_zero, zero_add, pow_one]
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, pow_succ', pow_succ',
          ev1_mul f' hf', ev1_mul f' hf', hσ, hσ, ih]
        abel
    have hσq : ev1 f' (φ * σ * φ⁻¹) = φ • ev1 f' σ := by
      rw [ev1_mul f' hf', ev1_mul f' hf', ev1_inv f' hf', hφ', smul_zero, neg_zero, smul_zero,
        add_zero, zero_add]
    obtain ⟨n, rfl⟩ := hq
    rw [hrel, hodd] at hσq
    have hβσ : β • ev1 f' σ = 0 := by
      rw [← hB1, ← hσq, sub_self, map_zero]
    have hf'' : β • f' = 0 := by
      refine eq_zero_of_gen (β • f') (by rw [map_smul, hf', smul_zero]) hgen hI ?_ ?_ ?_
      · rw [ev1_smul, hφ', smul_zero]
      · rw [ev1_smul, hβσ]
      · intro g hg
        rw [ev1_smul, hP f' hf' g hg, smul_zero]
    rw [hf'def, smul_sub, sub_eq_zero, smul_smul, ← sq] at hf''
    rw [hf'', map_smul]

/-! ### Moving places -/

/-- **The contraction at a moving place** (tex 3756–3779): with `φ, σ, I, P, q` as in
`frobContraction`, if `σ` acts by a scalar `c` and `c ^ q − 1 = (c − 1) w` with `w` a unit, then
`h¹ f = (c − 1) • f σ` is a local contraction with constant `(c − 1) ²`. -/
def inertiaContraction (φ σ : G) (I P : Subgroup G) (q : ℕ)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤) (hPI : P ≤ I)
    (hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure) (hrel : φ * σ * φ⁻¹ = σ ^ q)
    (hP : ∀ f : (cx k G M).X 1, (cx k G M).d 1 2 rfl f = 0 → ∀ g ∈ P, ev1 f g = 0)
    (c : k) (hc : ∀ m : M, σ • m = c • m) (w : k) (hw : IsUnit w)
    (hcq : c ^ q - 1 = (c - 1) * w) : LocalContraction G M ((c - 1) ^ 2) where
  h1 := (c - 1) • (c0 ∘ₗ evL σ)
  hd0 m := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply]
    change (c - 1) • c0 (ev1 ((cx k G M).d 0 1 rfl m) σ) = (c - 1) ^ 2 • m
    rw [ev1_d0, hc, show c • ev0 m - ev0 m = (c - 1) • ev0 m by rw [sub_smul, one_smul],
      map_smul, smul_smul, c0_ev0, sq]
  hd1 f hf := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, d_one_sub]
    change (c - 1) ^ 2 • f = (cx k G M).d 0 1 rfl ((c - 1) • c0 (ev1 f σ))
    -- `P ≤ I` is part of the setting but not needed for the argument.
    have _hPI := hPI
    set f' := (c - 1) • f - (cx k G M).d 0 1 rfl (c0 (ev1 f σ)) with hf'def
    have hf' : (cx k G M).d 1 2 rfl f' = 0 := by rw [d1_smul_sub_d0, hf, smul_zero]
    have ev' : ∀ g, ev1 f' g = (c - 1) • ev1 f g - (g • ev1 f σ - ev1 f σ) := fun g => by
      rw [hf'def, ev1_sub, ev1_smul, ev1_d0, ev0_c0]
    have hσ' : ev1 f' σ = 0 := by rw [ev', hc, sub_smul, one_smul, sub_self]
    have hpow : ∀ (n : ℕ) (m : M), σ ^ n • m = c ^ n • m := by
      intro n m
      induction n with
      | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
      | succ n ih => rw [pow_succ, pow_succ', mul_smul, hc, smul_comm, ih, mul_smul]
    have hσq : ev1 f' (σ ^ q) = 0 := (cocycleZeroSubgroup f' hf').pow_mem hσ' q
    have hconj : ev1 f' (φ * σ * φ⁻¹) = ev1 f' φ - (φ * σ * φ⁻¹) • ev1 f' φ := by
      rw [ev1_mul f' hf', ev1_mul f' hf', ev1_inv f' hf', hσ', smul_zero, add_zero, smul_neg,
        ← mul_smul, sub_eq_add_neg]
    rw [hrel, hσq, hpow, eq_comm, sub_eq_zero] at hconj
    have hw' : w • ((c - 1) • ev1 f' φ) = 0 := by
      rw [smul_smul, mul_comm, ← hcq, sub_smul, one_smul, ← hconj, sub_self]
    have hcφ : (c - 1) • ev1 f' φ = 0 := by
      rw [← hw.smul_left_cancel (β := M), hw', smul_zero]
    have hf'' : (c - 1) • f' = 0 := by
      refine eq_zero_of_gen ((c - 1) • f') (by rw [map_smul, hf', smul_zero]) hgen hI ?_ ?_ ?_
      · rw [ev1_smul, hcφ]
      · rw [ev1_smul, hσ', smul_zero]
      · intro g hg
        rw [ev1_smul, hP f' hf' g hg, smul_zero]
    rw [hf'def, smul_sub, sub_eq_zero, smul_smul, ← sq] at hf''
    rw [hf'', map_smul]

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
