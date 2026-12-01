import Mathlib

/-!
# Descent of a two-dimensional representation to a subfield: the linear algebra

Let `e : L →+* F` be a field embedding which is a topological inducing map, `G` a topological
group and `σ : G →* GL₂(F)` continuous, with every trace in `e(L)`, and `c ∈ G` with `c² = 1` and
`det σ(c) = −1` (in characteristic different from two). This is the classical situation of an
`ℓ`-adic Galois representation whose Frobenius traces lie in a subfield, `c` a complex conjugation
(e.g. Ribet, *Galois representations attached to eigenforms with Nebentypus*, LNM 601, proof of
Prop. 3.1, or the standard "trace field" argument).

* `exists_conj_diag_one_neg_one`: `σ(c)` is conjugate to `diag(1, −1)`.
* `exists_descent`: in such a basis the diagonal entries `a, d` of `σ` are `L`-rational
  (`a + d = tr σ(g)`, `a − d = tr σ(cg)`), and so are the products `b(g) c(h)`
  (`a(gh) = a(g) a(h) + b(g) c(h)`). If some `b(g₀)` and some `c(h₀)` are nonzero, rescaling
  the second basis vector by `b(g₀)` makes every entry `L`-rational: `σ` is conjugate over `F`
  to `e ∘ ρ` for a continuous `ρ : G →* GL₂(L)`. Otherwise `σ` is triangular in that basis, `a`
  and `d` are characters, and `ρ = diag(a, d)` (the semisimplification) has the same traces and
  determinants.
* `RL`, `rl_conj`, `rl_descend_full`, `rl_descend_diag`: an abstract form of the ramified-line
  clause (a basis diagonalizing the restriction to a subgroup `D`, the first character trivial on
  `I ⊆ D` and equal to `a` on `Fr ⊆ D`) and its descent to `L` in both cases. In the first case
  this needs one `g₀ ∈ I` with `det ρ(g₀) ≠ 1`: the eigenlines of `ρ(g₀)` (eigenvalues `1` and
  `det ρ(g₀)`, both in `L`) are `L`-rational, and the rows of the diagonalizing matrix can be
  rescaled into `L` (`row_descent`). In the second case the first character of the hypothesis is
  `e ∘ a` or `e ∘ d` on `D` (`eq_or_eq_of_symm`, a two-character independence argument).

Everything here is proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E15

open Matrix Topology

/-! ### Two-character independence -/

theorem eq_or_eq_of_sum_prod {F : Type*} [Field F] {m₁ m₂ a d : F} (h1 : m₁ + m₂ = a + d)
    (h2 : m₁ * m₂ = a * d) : m₁ = a ∨ m₁ = d := by
  have h : (m₁ - a) * (m₁ - d) = 0 := by linear_combination m₁ * h1 - h2
  rcases mul_eq_zero.1 h with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- If a multiplicative `μ` agrees pointwise with one of two multiplicative nowhere-zero
functions `α, δ`, it agrees with one of them everywhere. -/
theorem eq_or_eq_of_symm {H F : Type*} [Monoid H] [Field F] (μ α δ : H → F)
    (hμ : ∀ s t, μ (s * t) = μ s * μ t) (hα : ∀ s t, α (s * t) = α s * α t)
    (hδ : ∀ s t, δ (s * t) = δ s * δ t) (hα0 : ∀ s, α s ≠ 0) (hδ0 : ∀ s, δ s ≠ 0)
    (hpt : ∀ s, μ s = α s ∨ μ s = δ s) : (∀ s, μ s = α s) ∨ (∀ s, μ s = δ s) := by
  by_contra h
  push Not at h
  obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := h
  have hg' : μ g = δ g := (hpt g).resolve_left hg
  have hk' : μ k = α k := (hpt k).resolve_right hk
  rcases hpt (g * k) with h1 | h1
  · rw [hμ, hα, hg', hk'] at h1
    exact hg (hg'.trans (mul_right_cancel₀ (hα0 k) h1))
  · rw [hμ, hδ, hg', hk'] at h1
    exact hk (hk'.trans (mul_left_cancel₀ (hδ0 g) h1))

/-! ### Conjugation invariants -/

section Conj

variable {K : Type*} [Field K]

theorem det_conj' (b g : GL (Fin 2) K) :
    (↑(b * g * b⁻¹) : Matrix (Fin 2) (Fin 2) K).det = (↑g : Matrix (Fin 2) (Fin 2) K).det := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, one_mul]

theorem trace_conj' (b g : GL (Fin 2) K) :
    (↑(b * g * b⁻¹) : Matrix (Fin 2) (Fin 2) K).trace =
      (↑g : Matrix (Fin 2) (Fin 2) K).trace := by
  rw [Units.val_mul, Units.val_mul, trace_mul_comm, ← mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mul]

theorem map_val {L F : Type*} [Field L] [Field F] (e : L →+* F) (x : GL (Fin 2) L) :
    (↑(GeneralLinearGroup.map e x) : Matrix (Fin 2) (Fin 2) F) =
      (↑x : Matrix (Fin 2) (Fin 2) L).map e := rfl

end Conj

/-! ### The eigenbasis of an involution of determinant `−1` -/

theorem exists_conj_diag_one_neg_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) F) (hM : M * M = 1) (hdet : M.det = -1) :
    ∃ P : GL (Fin 2) F,
      (↑P : Matrix (Fin 2) (Fin 2) F) * M * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        !![1, 0; 0, -1] := by
  rw [Matrix.eta_fin_two M] at hM hdet ⊢
  set m00 := M 0 0
  set m01 := M 0 1
  set m10 := M 1 0
  set m11 := M 1 1
  have e00 : m00 * m00 + m01 * m10 = 1 := by
    have := congrFun (congrFun hM 0) 0
    simpa [Matrix.mul_fin_two] using this
  have e11 : m10 * m01 + m11 * m11 = 1 := by
    have := congrFun (congrFun hM 1) 1
    simpa [Matrix.mul_fin_two] using this
  have hd : m00 * m11 - m01 * m10 = -1 := by simpa [Matrix.det_fin_two_of] using hdet
  have htr : m11 = -m00 := by
    have h0 : (m00 + m11) * (m00 + m11) = 0 := by linear_combination e00 + e11 + 2 * hd
    have := mul_self_eq_zero.1 h0
    linear_combination this
  -- an invertible `Q` with `M Q = Q diag(1, −1)`
  have key : ∃ Q : Matrix (Fin 2) (Fin 2) F, Q.det ≠ 0 ∧
      !![m00, m01; m10, m11] * Q = Q * !![1, 0; 0, -1] := by
    by_cases h10 : m10 = 0
    · have hsq : m00 * m00 = 1 := by rw [h10, mul_zero, add_zero] at e00; exact e00
      have : (m00 - 1) * (m00 + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · have h1 : m00 = 1 := by linear_combination h
        refine ⟨!![1, -m01; 0, 2], ?_, ?_⟩
        · rw [Matrix.det_fin_two_of]; simpa using h2
        · rw [htr, h1, h10]
          ext i j; fin_cases i <;> fin_cases j <;> simp; ring
      · have h1 : m00 = -1 := by linear_combination h
        refine ⟨!![m01, 1; 2, 0], ?_, ?_⟩
        · rw [Matrix.det_fin_two_of]; simpa using h2
        · rw [htr, h1, h10]
          ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    · refine ⟨!![m00 + 1, m00 - 1; m10, m10], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        have : (m00 + 1) * m10 - (m00 - 1) * m10 = 2 * m10 := by ring
        rw [this]; exact mul_ne_zero h2 h10
      · rw [htr]
        ext i j; fin_cases i <;> fin_cases j <;> simp
        · linear_combination e00
        · linear_combination e00
        · ring
        · ring
  obtain ⟨Q, hQ, hMQ⟩ := key
  let Qu : GL (Fin 2) F := (Matrix.isUnit_iff_isUnit_det Q).2 (Ne.isUnit hQ) |>.unit
  have hQu : (↑Qu : Matrix (Fin 2) (Fin 2) F) = Q := rfl
  refine ⟨Qu⁻¹, ?_⟩
  rw [inv_inv, hQu, Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc]
  have : (↑Qu⁻¹ : Matrix (Fin 2) (Fin 2) F) * Q = 1 := by
    rw [← hQu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [this, Matrix.one_mul]

/-! ### Descent from entrywise rationality -/

section Entries

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L F : Type*} [Field L] [Field F] [TopologicalSpace L] [TopologicalSpace F]

omit [TopologicalSpace L] [TopologicalSpace F] in
theorem invFun_spec (e : L →+* F) {x : F} (hx : x ∈ Set.range e) :
    e (Function.invFun e x) = x :=
  Function.invFun_eq hx

omit [TopologicalSpace L] [TopologicalSpace F] in
theorem invFun_apply_self (e : L →+* F) (y : L) : Function.invFun e (e y) = y :=
  Function.leftInverse_invFun e.injective y

/-- A continuous representation all of whose matrix entries lie in `e(L)` comes from a
continuous representation over `L`. -/
theorem descend_of_entries (e : L →+* F) (he : IsInducing e) (τ : G →* GL (Fin 2) F)
    (hτ : Continuous τ)
    (hS : ∀ g i j, (↑(τ g) : Matrix (Fin 2) (Fin 2) F) i j ∈ Set.range e) :
    ∃ ρ : G →* GL (Fin 2) L, Continuous ρ ∧ ∀ g, GeneralLinearGroup.map e (ρ g) = τ g := by
  let m : G → Matrix (Fin 2) (Fin 2) L := fun g =>
    (↑(τ g) : Matrix (Fin 2) (Fin 2) F).map (Function.invFun e)
  have hm : ∀ g, (m g).map e = (↑(τ g) : Matrix (Fin 2) (Fin 2) F) := by
    intro g; ext i j; exact invFun_spec e (hS g i j)
  have hinj : Function.Injective (fun X : Matrix (Fin 2) (Fin 2) L => X.map e) :=
    Matrix.map_injective e.injective
  let ρm : G →* Matrix (Fin 2) (Fin 2) L :=
    { toFun := m
      map_one' := by
        apply hinj
        change (m 1).map e = (1 : Matrix (Fin 2) (Fin 2) L).map e
        rw [hm, map_one, Units.val_one, Matrix.map_one e (map_zero e) (map_one e)]
      map_mul' := fun g h => by
        apply hinj
        change (m (g * h)).map e = (m g * m h).map e
        rw [Matrix.map_mul, hm, hm, hm, map_mul, Units.val_mul] }
  refine ⟨ρm.toHomUnits, ?_, fun g => ?_⟩
  · have hcm : Continuous m := by
      apply continuous_matrix
      intro i j
      rw [he.continuous_iff]
      have : (e ∘ fun a => m a i j) = fun a => (↑(τ a) : Matrix (Fin 2) (Fin 2) F) i j := by
        funext a; exact invFun_spec e (hS a i j)
      rw [this]
      exact (Units.continuous_val.comp hτ).matrix_elem i j
    rw [Units.continuous_iff]
    refine ⟨hcm, ?_⟩
    have : (fun g => (↑(ρm.toHomUnits g)⁻¹ : Matrix (Fin 2) (Fin 2) L)) = fun g => m g⁻¹ := by
      funext g; rw [← map_inv]; rfl
    rw [this]
    exact hcm.comp continuous_inv
  · apply Units.ext
    rw [map_val]
    exact hm g

end Entries

/-! ### The descent -/

section Descent

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L F : Type*} [Field L] [Field F] [TopologicalSpace L] [TopologicalSpace F] [IsTopologicalRing F]

/-- **The trace-field descent** (PROVED). -/
theorem exists_descent (e : L →+* F) (he : IsInducing e) (h2 : (2 : F) ≠ 0)
    (σ : G →* GL (Fin 2) F) (hσ : Continuous σ)
    (htr : ∀ g, (↑(σ g) : Matrix (Fin 2) (Fin 2) F).trace ∈ Set.range e)
    (c : G) (hc : c * c = 1) (hcd : (↑(σ c) : Matrix (Fin 2) (Fin 2) F).det = -1) :
    ∃ ρ : G →* GL (Fin 2) L, Continuous ρ ∧
      (∀ g, e (↑(ρ g) : Matrix (Fin 2) (Fin 2) L).trace =
        (↑(σ g) : Matrix (Fin 2) (Fin 2) F).trace) ∧
      (∀ g, e (↑(ρ g) : Matrix (Fin 2) (Fin 2) L).det =
        (↑(σ g) : Matrix (Fin 2) (Fin 2) F).det) ∧
      (∀ g, σ g = 1 → ρ g = 1) ∧
      ((∃ R : GL (Fin 2) F, ∀ g, GeneralLinearGroup.map e (ρ g) = R * σ g * R⁻¹) ∨
        ∃ α δ : G → L, ∀ g, (↑(ρ g) : Matrix (Fin 2) (Fin 2) L) = !![α g, 0; 0, δ g]) := by
  set S : Subfield F := e.fieldRange
  have hSr : ∀ x, x ∈ S ↔ x ∈ Set.range e := fun x => Iff.rfl
  -- the eigenbasis of `σ(c)`
  have hcc : (↑(σ c) : Matrix (Fin 2) (Fin 2) F) * (↑(σ c) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Units.val_mul, ← map_mul, hc, map_one, Units.val_one]
  obtain ⟨P, hP⟩ := exists_conj_diag_one_neg_one h2 _ hcc hcd
  let σ' : G →* GL (Fin 2) F := (MulAut.conj P).toMonoidHom.comp σ
  have hσ'v : ∀ g, (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) =
      (↑P : Matrix (Fin 2) (Fin 2) F) * (↑(σ g) : Matrix (Fin 2) (Fin 2) F) *
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
    intro g; rfl
  have hσ'c : (↑(σ' c) : Matrix (Fin 2) (Fin 2) F) = !![1, 0; 0, -1] := by rw [hσ'v, hP]
  set A : G → F := fun g => (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) 0 0 with hAdef
  set B : G → F := fun g => (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) 0 1 with hBdef
  set C : G → F := fun g => (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) 1 0 with hCdef
  set D : G → F := fun g => (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) 1 1 with hDdef
  have heta : ∀ g, (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) = !![A g, B g; C g, D g] :=
    fun g => Matrix.eta_fin_two _
  have hmul : ∀ g h, !![A (g * h), B (g * h); C (g * h), D (g * h)] =
      !![A g * A h + B g * C h, A g * B h + B g * D h;
        C g * A h + D g * C h, C g * B h + D g * D h] := by
    intro g h
    rw [← heta, map_mul, Units.val_mul, heta, heta, Matrix.mul_fin_two]
  have hA_mul : ∀ g h, A (g * h) = A g * A h + B g * C h := fun g h => by
    simpa using congrFun (congrFun (hmul g h) 0) 0
  have hD_mul : ∀ g h, D (g * h) = C g * B h + D g * D h := fun g h => by
    simpa using congrFun (congrFun (hmul g h) 1) 1
  have hB_mul : ∀ g h, B (g * h) = A g * B h + B g * D h := fun g h => by
    simpa using congrFun (congrFun (hmul g h) 0) 1
  have hC_mul : ∀ g h, C (g * h) = C g * A h + D g * C h := fun g h => by
    simpa using congrFun (congrFun (hmul g h) 1) 0
  have hcA : A c = 1 := by
    show (↑(σ' c) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1
    rw [hσ'c]; simp
  have hcB : B c = 0 := by
    show (↑(σ' c) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0
    rw [hσ'c]; simp
  have hcC : C c = 0 := by
    show (↑(σ' c) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [hσ'c]; simp
  have hcD : D c = -1 := by
    show (↑(σ' c) : Matrix (Fin 2) (Fin 2) F) 1 1 = -1
    rw [hσ'c]; simp
  have htr' : ∀ g, A g + D g = (↑(σ g) : Matrix (Fin 2) (Fin 2) F).trace := by
    intro g
    have := trace_conj' P (σ g)
    rw [← this]
    change _ = (↑(σ' g) : Matrix (Fin 2) (Fin 2) F).trace
    rw [heta, Matrix.trace_fin_two_of]
  have hdet' : ∀ g, A g * D g - B g * C g = (↑(σ g) : Matrix (Fin 2) (Fin 2) F).det := by
    intro g
    have := det_conj' P (σ g)
    rw [← this]
    change _ = (↑(σ' g) : Matrix (Fin 2) (Fin 2) F).det
    rw [heta, Matrix.det_fin_two_of]
  have hS2 : (2 : F)⁻¹ ∈ S := S.inv_mem (by
    have : (2 : F) = e 2 := by rw [map_ofNat]
    rw [this]; exact ⟨2, rfl⟩)
  have hAS : ∀ g, A g ∈ S := by
    intro g
    have h1 := htr' g
    have h2' := htr' (c * g)
    rw [hA_mul, hD_mul, hcA, hcB, hcC, hcD] at h2'
    have : A g = (2 : F)⁻¹ * ((↑(σ g) : Matrix (Fin 2) (Fin 2) F).trace +
        (↑(σ (c * g)) : Matrix (Fin 2) (Fin 2) F).trace) := by
      rw [← h1, ← h2']; field_simp; ring
    rw [this]
    exact S.mul_mem hS2 (S.add_mem (htr g) (htr (c * g)))
  have hDS : ∀ g, D g ∈ S := by
    intro g
    have : D g = (↑(σ g) : Matrix (Fin 2) (Fin 2) F).trace - A g := by rw [← htr']; ring
    rw [this]; exact S.sub_mem (htr g) (hAS g)
  have hBCS : ∀ g h, B g * C h ∈ S := by
    intro g h
    have : B g * C h = A (g * h) - A g * A h := by rw [hA_mul]; ring
    rw [this]; exact S.sub_mem (hAS _) (S.mul_mem (hAS g) (hAS h))
  have hσ'cont : Continuous σ' := by
    rw [Units.continuous_iff]
    constructor
    · have : (fun g => (↑(σ' g) : Matrix (Fin 2) (Fin 2) F)) =
          fun g => (↑P : Matrix (Fin 2) (Fin 2) F) * (↑(σ g) : Matrix (Fin 2) (Fin 2) F) *
            (↑P⁻¹ : Matrix (Fin 2) (Fin 2) F) := funext hσ'v
      change Continuous fun g => (↑(σ' g) : Matrix (Fin 2) (Fin 2) F)
      rw [this]
      exact (continuous_const.matrix_mul (Units.continuous_val.comp hσ)).matrix_mul
        continuous_const
    · have : (fun g => (↑(σ' g)⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
          fun g => (↑P : Matrix (Fin 2) (Fin 2) F) * (↑(σ g⁻¹) : Matrix (Fin 2) (Fin 2) F) *
            (↑P⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
        funext g; rw [← map_inv]; exact hσ'v g⁻¹
      rw [this]
      exact (continuous_const.matrix_mul
        (Units.continuous_val.comp (hσ.comp continuous_inv))).matrix_mul continuous_const
  by_cases hcase : ∃ g₀ h₀, B g₀ ≠ 0 ∧ C h₀ ≠ 0
  · -- the generic case: rescale the second basis vector
    obtain ⟨g₀, h₀, hb, hc0⟩ := hcase
    set t := B g₀
    let Q : GL (Fin 2) F := ⟨!![1, 0; 0, t], !![1, 0; 0, t⁻¹], by
        simp [hb, Matrix.one_fin_two], by
        simp [hb, Matrix.one_fin_two]⟩
    let τ : G →* GL (Fin 2) F := (MulAut.conj Q).toMonoidHom.comp σ'
    have hτv : ∀ g, (↑(τ g) : Matrix (Fin 2) (Fin 2) F) = !![A g, B g * t⁻¹; t * C g, D g] := by
      intro g
      change (↑Q : Matrix (Fin 2) (Fin 2) F) * (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) *
        (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) F) = _
      have hQi : (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) F) = !![1, 0; 0, t⁻¹] := rfl
      rw [hQi, heta]
      change !![1, 0; 0, t] * !![A g, B g; C g, D g] * !![1, 0; 0, t⁻¹] = _
      simp only [Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp
    have hτcont : Continuous τ := by
      rw [Units.continuous_iff]
      constructor
      · have : (fun g => (↑(τ g) : Matrix (Fin 2) (Fin 2) F)) =
            fun g => (↑Q : Matrix (Fin 2) (Fin 2) F) * (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) *
              (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) F) := by funext g; rfl
        change Continuous fun g => (↑(τ g) : Matrix (Fin 2) (Fin 2) F)
        rw [this]
        exact (continuous_const.matrix_mul (Units.continuous_val.comp hσ'cont)).matrix_mul
          continuous_const
      · have : (fun g => (↑(τ g)⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
            fun g => (↑Q : Matrix (Fin 2) (Fin 2) F) * (↑(σ' g⁻¹) : Matrix (Fin 2) (Fin 2) F) *
              (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
          funext g; rw [← map_inv]; rfl
        rw [this]
        exact (continuous_const.matrix_mul
          (Units.continuous_val.comp (hσ'cont.comp continuous_inv))).matrix_mul continuous_const
    have hent : ∀ g i j, (↑(τ g) : Matrix (Fin 2) (Fin 2) F) i j ∈ Set.range e := by
      intro g i j
      rw [← hSr, hτv]
      fin_cases i <;> fin_cases j
      · simpa using hAS g
      · have : B g * t⁻¹ = (B g * C h₀) / (t * C h₀) := by field_simp
        simpa [this] using S.div_mem (hBCS g h₀) (hBCS g₀ h₀)
      · simpa using hBCS g₀ g
      · simpa using hDS g
    obtain ⟨ρ, hρc, hρ⟩ := descend_of_entries e he τ hτcont hent
    have hR : ∀ g, GeneralLinearGroup.map e (ρ g) = (Q * P) * σ g * (Q * P)⁻¹ := by
      intro g; rw [hρ]; change Q * (P * σ g * P⁻¹) * Q⁻¹ = _; group
    refine ⟨ρ, hρc, fun g => ?_, fun g => ?_, fun g hg => ?_, Or.inl ⟨Q * P, hR⟩⟩
    · have h := congrArg (fun x : GL (Fin 2) F => (↑x : Matrix (Fin 2) (Fin 2) F).trace) (hR g)
      rw [trace_conj', map_val] at h
      rw [← h, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add, Matrix.map_apply,
        Matrix.map_apply]
    · have h := congrArg (fun x : GL (Fin 2) F => (↑x : Matrix (Fin 2) (Fin 2) F).det) (hR g)
      rw [det_conj', map_val] at h
      rw [← h, RingHom.map_det]
      rfl
    · have h1 : GeneralLinearGroup.map e (ρ g) = GeneralLinearGroup.map e 1 := by
        rw [hR, hg, map_one]; group
      apply Units.ext
      have h3 := congrArg (fun x : GL (Fin 2) F => (↑x : Matrix (Fin 2) (Fin 2) F)) h1
      simp only [map_val] at h3
      exact Matrix.map_injective e.injective h3
  · -- the triangular case: semisimplify
    push Not at hcase
    have hBC0 : ∀ g h, B g * C h = 0 := by
      intro g h
      by_cases hb : B g = 0
      · rw [hb, zero_mul]
      · rw [hcase g h hb, mul_zero]
    have hAm : ∀ g h, A (g * h) = A g * A h := fun g h => by rw [hA_mul, hBC0, add_zero]
    have hDm : ∀ g h, D (g * h) = D g * D h := fun g h => by
      rw [hD_mul, mul_comm (C g), hBC0, zero_add]
    have hA1 : A 1 = 1 := by
      show (↑(σ' 1) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1
      rw [map_one, Units.val_one]; simp
    have hD1 : D 1 = 1 := by
      show (↑(σ' 1) : Matrix (Fin 2) (Fin 2) F) 1 1 = 1
      rw [map_one, Units.val_one]; simp
    let α : G → L := fun g => Function.invFun e (A g)
    let δ : G → L := fun g => Function.invFun e (D g)
    have heα : ∀ g, e (α g) = A g := fun g => invFun_spec e ((hSr _).1 (hAS g))
    have heδ : ∀ g, e (δ g) = D g := fun g => invFun_spec e ((hSr _).1 (hDS g))
    have hαm : ∀ g h, α (g * h) = α g * α h := fun g h =>
      e.injective (by rw [map_mul, heα, heα, heα, hAm])
    have hδm : ∀ g h, δ (g * h) = δ g * δ h := fun g h =>
      e.injective (by rw [map_mul, heδ, heδ, heδ, hDm])
    have hα1 : α 1 = 1 := e.injective (by rw [heα, hA1, map_one])
    have hδ1 : δ 1 = 1 := e.injective (by rw [heδ, hD1, map_one])
    let ρm : G →* Matrix (Fin 2) (Fin 2) L :=
      { toFun := fun g => !![α g, 0; 0, δ g]
        map_one' := by
          simp only [hα1, hδ1]
          exact (Matrix.one_fin_two).symm
        map_mul' := fun g h => by
          simp only [hαm, hδm, Matrix.mul_fin_two]
          simp }
    refine ⟨ρm.toHomUnits, ?_, fun g => ?_, fun g => ?_, fun g hg => ?_,
      Or.inr ⟨α, δ, fun g => rfl⟩⟩
    · have hαc : Continuous α := by
        rw [he.continuous_iff]
        have : (e ∘ α) = A := funext heα
        rw [this]
        exact (Units.continuous_val.comp hσ'cont).matrix_elem 0 0
      have hδc : Continuous δ := by
        rw [he.continuous_iff]
        have : (e ∘ δ) = D := funext heδ
        rw [this]
        exact (Units.continuous_val.comp hσ'cont).matrix_elem 1 1
      have hcm : Continuous fun g => (!![α g, 0; 0, δ g] : Matrix (Fin 2) (Fin 2) L) := by
        apply continuous_matrix
        intro i j
        fin_cases i <;> fin_cases j
        · simpa using hαc
        · simpa using continuous_const
        · simpa using continuous_const
        · simpa using hδc
      rw [Units.continuous_iff]
      refine ⟨hcm, ?_⟩
      have : (fun g => (↑(ρm.toHomUnits g)⁻¹ : Matrix (Fin 2) (Fin 2) L)) =
          fun g => !![α g⁻¹, 0; 0, δ g⁻¹] := by
        funext g; rw [← map_inv]; rfl
      rw [this]
      exact hcm.comp continuous_inv
    · change e (!![α g, 0; 0, δ g] : Matrix (Fin 2) (Fin 2) L).trace = _
      rw [Matrix.trace_fin_two_of, map_add, heα, heδ, htr']
    · change e (!![α g, 0; 0, δ g] : Matrix (Fin 2) (Fin 2) L).det = _
      rw [Matrix.det_fin_two_of, ← hdet' g, hBC0, sub_zero, mul_zero, sub_zero, map_mul,
        heα, heδ]
    · have hσ'1 : σ' g = 1 := by
        change P * σ g * P⁻¹ = 1
        rw [hg]; group
      have hA : A g = 1 := by
        show (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) 0 0 = 1
        rw [hσ'1, Units.val_one]; simp
      have hD : D g = 1 := by
        show (↑(σ' g) : Matrix (Fin 2) (Fin 2) F) 1 1 = 1
        rw [hσ'1, Units.val_one]; simp
      have ha : α g = 1 := e.injective (by rw [heα, hA, map_one])
      have hd : δ g = 1 := e.injective (by rw [heδ, hD, map_one])
      apply Units.ext
      change (!![α g, 0; 0, δ g] : Matrix (Fin 2) (Fin 2) L) = 1
      rw [ha, hd]
      exact (Matrix.one_fin_two).symm

end Descent

end ZInQ.Contrib.OneProof.Ms7E15
