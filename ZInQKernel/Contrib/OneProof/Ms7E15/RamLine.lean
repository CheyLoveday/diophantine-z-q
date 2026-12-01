import ZInQKernel.Contrib.OneProof.Ms7E15.LinAlg

/-!
# The ramified-line clause and its descent to a subfield

`RL ρ D I Fr a`: there is a basis in which `ρ` is diagonal on the subgroup `D`, with first
character trivial on `I` and equal to `a` on `Fr` (the shape of the place-level ramified-line
clause, with `D` a decomposition group, `I` its inertia group, `Fr` the arithmetic Frobenius
elements).

* `rl_conj`: invariance under conjugation.
* `rl_descend_full`: for `ρ` over `L` and `e : L →+* F`, the clause for `e ∘ ρ` with value `e a`
  gives the clause for `ρ` with value `a`, provided some `g₀ ∈ I` has `det ρ(g₀) ≠ 1`: the rows
  of the diagonalizing matrix are left eigenvectors of `ρ(g₀)` for the eigenvalues `1` and
  `det ρ(g₀)`, both in `L` and distinct, and are rescaled into `L` (`row_descent`).
* `rl_descend_diag`: for a diagonal `ρ = diag(α, δ)` over `L` with the traces and determinants of
  a `σ` over `F`, the clause for `σ` with value `e a` gives the clause for `ρ` with value `a`
  (the first character of `σ` on `D` is `e ∘ α` or `e ∘ δ`, `eq_or_eq_of_symm`).

Everything here is proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E15

open Matrix

theorem diagonal_two {K : Type*} [Field K] (x y : K) :
    (diagonal ![x, y] : Matrix (Fin 2) (Fin 2) K) = !![x, 0; 0, y] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem det_map' {L F : Type*} [Field L] [Field F] (e : L →+* F)
    (X : Matrix (Fin 2) (Fin 2) L) : (X.map e).det = e X.det :=
  (RingHom.map_det e X).symm

section RL

variable {G : Type*} [Group G]

/-- The ramified-line shape: a basis diagonalizing `ρ` on `D`, first character trivial on `I`
and equal to `a` on `Fr`. -/
def RL {K : Type*} [Field K] (ρ : G →* GL (Fin 2) K) (D : Subgroup G) (I Fr : Set G) (a : K) :
    Prop :=
  ∃ (b : GL (Fin 2) K) (μ₁ μ₂ : G → K),
    (∀ s ∈ D, (↑(b * ρ s * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![μ₁ s, μ₂ s]) ∧
    (∀ s ∈ I, μ₁ s = 1) ∧ ∀ s ∈ Fr, μ₁ s = a

theorem rl_conj {K : Type*} [Field K] (ρ ρ' : G →* GL (Fin 2) K) (R : GL (Fin 2) K)
    (hR : ∀ g, ρ' g = R * ρ g * R⁻¹) {D : Subgroup G} {I Fr : Set G} {a : K}
    (h : RL ρ D I Fr a) : RL ρ' D I Fr a := by
  obtain ⟨b, μ₁, μ₂, hd, hi, hf⟩ := h
  refine ⟨b * R⁻¹, μ₁, μ₂, fun s hs => ?_, hi, hf⟩
  have e : b * R⁻¹ * ρ' s * (b * R⁻¹)⁻¹ = b * ρ s * b⁻¹ := by rw [hR]; group
  rw [e]
  exact hd s hs

variable {L F : Type*} [Field L] [Field F]

/-- A nonzero row vector killed by `e(A)`, `A ≠ 0` a `2 × 2` matrix over `L`, is a multiple
of an `L`-rational vector. -/
theorem row_descent (e : L →+* F) (r : Fin 2 → F) (A : Matrix (Fin 2) (Fin 2) L) (hA : A ≠ 0)
    (hr : r ≠ 0) (h : ∀ j, r 0 * e (A 0 j) + r 1 * e (A 1 j) = 0) :
    ∃ (u : Fin 2 → L) (s : F), s ≠ 0 ∧ ∀ i, r i = s * e (u i) := by
  have hcol : ∃ j, A 0 j ≠ 0 ∨ A 1 j ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hA
    ext i j
    fin_cases i
    · exact (hc j).1
    · exact (hc j).2
  have hr' : ¬ (r 0 = 0 ∧ r 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hr
    funext i
    fin_cases i
    · exact h0
    · exact h1
  obtain ⟨j, hj⟩ := hcol
  have hjj := h j
  by_cases hy : A 1 j = 0
  · have hx : A 0 j ≠ 0 := hj.resolve_right (not_not.2 hy)
    have hex : e (A 0 j) ≠ 0 := (map_ne_zero e).2 hx
    rw [hy, map_zero, mul_zero, add_zero] at hjj
    have h0 : r 0 = 0 := (mul_eq_zero.1 hjj).resolve_right hex
    have h1 : r 1 ≠ 0 := fun h1 => hr' ⟨h0, h1⟩
    refine ⟨![0, -A 0 j], -r 1 / e (A 0 j), ?_, ?_⟩
    · exact div_ne_zero (neg_ne_zero.2 h1) hex
    · intro i
      fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_neg]
        field_simp
  · have hey : e (A 1 j) ≠ 0 := (map_ne_zero e).2 hy
    have h0 : r 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hjj
      exact hr' ⟨h0, (mul_eq_zero.1 hjj).resolve_right hey⟩
    refine ⟨![A 1 j, -A 0 j], r 0 / e (A 1 j), div_ne_zero h0 hey, ?_⟩
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_neg]
      field_simp
      linear_combination hjj

/-- **Descent of the ramified line, the generic case** (PROVED). -/
theorem rl_descend_full (e : L →+* F) (ρ : G →* GL (Fin 2) L) {D : Subgroup G} {I Fr : Set G}
    (hI : I ⊆ D) {a : L} (h : RL ((GeneralLinearGroup.map e).comp ρ) D I Fr (e a))
    (g₀ : G) (hg₀ : g₀ ∈ I) (hdet : (↑(ρ g₀) : Matrix (Fin 2) (Fin 2) L).det ≠ 1) :
    RL ρ D I Fr a := by
  obtain ⟨b, μ₁, μ₂, hd, hi, hf⟩ := h
  set X : Matrix (Fin 2) (Fin 2) L := ↑(ρ g₀) with hXdef
  set δ := X.det with hδ
  have hX : (↑b : Matrix (Fin 2) (Fin 2) F) * X.map e * (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) =
      !![1, 0; 0, μ₂ g₀] := by
    have := hd g₀ (hI hg₀)
    rw [hi g₀ hg₀, diagonal_two, Units.val_mul, Units.val_mul] at this
    exact this
  have hμ₂ : μ₂ g₀ = e δ := by
    have := congrArg Matrix.det hX
    rw [Matrix.det_fin_two_of, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, one_mul, det_map'] at this
    linear_combination -this
  have hbX : (↑b : Matrix (Fin 2) (Fin 2) F) * X.map e =
      !![1, 0; 0, e δ] * (↑b : Matrix (Fin 2) (Fin 2) F) := by
    rw [← hμ₂, ← hX, Matrix.mul_assoc _ _ (↑b : Matrix (Fin 2) (Fin 2) F), ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.mul_one]
  have hent : ∀ i j, (↑b : Matrix (Fin 2) (Fin 2) F) i 0 * e (X 0 j) +
      (↑b : Matrix (Fin 2) (Fin 2) F) i 1 * e (X 1 j) =
        (![1, e δ] i) * (↑b : Matrix (Fin 2) (Fin 2) F) i j := by
    intro i j
    have := congrFun (congrFun hbX i) j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at this
    fin_cases i <;> simpa using this
  have hdb : (↑b : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
  have hrow : ∀ i, (fun j => (↑b : Matrix (Fin 2) (Fin 2) F) i j) ≠ 0 := by
    intro i hz
    apply hdb
    have h0 : (↑b : Matrix (Fin 2) (Fin 2) F) i 0 = 0 := congrFun hz 0
    have h1 : (↑b : Matrix (Fin 2) (Fin 2) F) i 1 = 0 := congrFun hz 1
    rw [Matrix.det_fin_two]
    revert h0 h1
    fin_cases i
    · intro h0 h1; simp only [Fin.zero_eta] at h0 h1; rw [h0, h1]; ring
    · intro h0 h1; simp only [Fin.mk_one] at h0 h1; rw [h0, h1]; ring
  -- the two eigenvalue equations over `L`
  have hA0 : X - 1 ≠ 0 := by
    intro h0
    apply hdet
    rw [hδ, sub_eq_zero.1 h0, det_one]
  have hA1 : X - δ • (1 : Matrix (Fin 2) (Fin 2) L) ≠ 0 := by
    intro h0
    apply hdet
    have hXs : X = δ • (1 : Matrix (Fin 2) (Fin 2) L) := sub_eq_zero.1 h0
    have h00 := congrFun (congrFun hX 0) 0
    rw [hXs] at h00
    have hm : (δ • (1 : Matrix (Fin 2) (Fin 2) L)).map e =
        e δ • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one] at h00
    have : e δ = e 1 := by simpa using h00
    exact e.injective this
  obtain ⟨u₀, s₀, hs₀, hu₀⟩ := row_descent e (fun j => (↑b : Matrix (Fin 2) (Fin 2) F) 0 j)
    (X - 1) hA0 (hrow 0) (by
      intro j
      have := hent 0 j
      fin_cases j <;> simp at this ⊢ <;> linear_combination this)
  obtain ⟨u₁, s₁, hs₁, hu₁⟩ := row_descent e (fun j => (↑b : Matrix (Fin 2) (Fin 2) F) 1 j)
    (X - δ • 1) hA1 (hrow 1) (by
      intro j
      have := hent 1 j
      fin_cases j <;> simp at this ⊢ <;> linear_combination this)
  set B' : Matrix (Fin 2) (Fin 2) L := !![u₀ 0, u₀ 1; u₁ 0, u₁ 1] with hB'
  have hB'e : B'.map e = !![s₀⁻¹, 0; 0, s₁⁻¹] * (↑b : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [hB', Matrix.mul_apply, hu₀ 0]; field_simp
    · simp [hB', Matrix.mul_apply, hu₀ 1]; field_simp
    · simp [hB', Matrix.mul_apply, hu₁ 0]; field_simp
    · simp [hB', Matrix.mul_apply, hu₁ 1]; field_simp
  have hdB' : B'.det ≠ 0 := by
    intro h0
    have h1 : (B'.map e).det = 0 := by rw [det_map', h0, map_zero]
    rw [hB'e, det_mul, Matrix.det_fin_two_of] at h1
    simp only [mul_zero, sub_zero] at h1
    exact (mul_ne_zero (mul_ne_zero (inv_ne_zero hs₀) (inv_ne_zero hs₁)) hdb) h1
  let b' : GL (Fin 2) L := ((Matrix.isUnit_iff_isUnit_det B').2 (Ne.isUnit hdB')).unit
  have hb'v : (↑b' : Matrix (Fin 2) (Fin 2) L) = B' := rfl
  let Dg : GL (Fin 2) F := ⟨!![s₀⁻¹, 0; 0, s₁⁻¹], !![s₀, 0; 0, s₁], by
    simp [Matrix.one_fin_two, hs₀, hs₁], by simp [Matrix.one_fin_two, hs₀, hs₁]⟩
  have hmapb' : GeneralLinearGroup.map e b' = Dg * b := by
    apply Units.ext
    rw [map_val, hb'v, hB'e, Units.val_mul]
  refine ⟨b', fun g => Function.invFun e (μ₁ g), fun g => Function.invFun e (μ₂ g),
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · show (↑(b' * ρ s * b'⁻¹) : Matrix (Fin 2) (Fin 2) L) =
      diagonal ![Function.invFun e (μ₁ s), Function.invFun e (μ₂ s)]
    set Y := b' * ρ s * b'⁻¹ with hY
    have hYe : GeneralLinearGroup.map e Y =
        Dg * (b * GeneralLinearGroup.map e (ρ s) * b⁻¹) * Dg⁻¹ := by
      rw [hY, map_mul, map_mul, map_inv, hmapb']; group
    have hYm : (↑Y : Matrix (Fin 2) (Fin 2) L).map e = !![μ₁ s, 0; 0, μ₂ s] := by
      rw [← map_val, hYe, Units.val_mul, Units.val_mul]
      have := hd s hs
      rw [diagonal_two] at this
      change !![s₀⁻¹, 0; 0, s₁⁻¹] * (↑(b * (GeneralLinearGroup.map e).comp ρ s * b⁻¹) :
        Matrix (Fin 2) (Fin 2) F) * !![s₀, 0; 0, s₁] = _
      rw [this]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
    have e00 : e ((↑Y : Matrix (Fin 2) (Fin 2) L) 0 0) = μ₁ s := by
      simpa using congrFun (congrFun hYm 0) 0
    have e01 : e ((↑Y : Matrix (Fin 2) (Fin 2) L) 0 1) = e 0 := by
      simpa using congrFun (congrFun hYm 0) 1
    have e10 : e ((↑Y : Matrix (Fin 2) (Fin 2) L) 1 0) = e 0 := by
      simpa using congrFun (congrFun hYm 1) 0
    have e11 : e ((↑Y : Matrix (Fin 2) (Fin 2) L) 1 1) = μ₂ s := by
      simpa using congrFun (congrFun hYm 1) 1
    rw [diagonal_two, ← e00, ← e11, invFun_apply_self, invFun_apply_self]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact e.injective e01
    · exact e.injective e10
    · rfl
  · change Function.invFun e (μ₁ s) = 1
    rw [hi s hs, ← map_one e, invFun_apply_self]
  · change Function.invFun e (μ₁ s) = a
    rw [hf s hs, invFun_apply_self]

/-- **Descent of the ramified line, the semisimplified case** (PROVED). -/
theorem rl_descend_diag (e : L →+* F) (σ : G →* GL (Fin 2) F) (ρ : G →* GL (Fin 2) L)
    (α δ : G → L) (hρ : ∀ g, (↑(ρ g) : Matrix (Fin 2) (Fin 2) L) = !![α g, 0; 0, δ g])
    (htr : ∀ g, e (↑(ρ g) : Matrix (Fin 2) (Fin 2) L).trace =
      (↑(σ g) : Matrix (Fin 2) (Fin 2) F).trace)
    (hdet : ∀ g, e (↑(ρ g) : Matrix (Fin 2) (Fin 2) L).det =
      (↑(σ g) : Matrix (Fin 2) (Fin 2) F).det)
    {D : Subgroup G} {I Fr : Set G} (hI : I ⊆ D) (hFr : Fr ⊆ D) {a : L}
    (h : RL σ D I Fr (e a)) : RL ρ D I Fr a := by
  obtain ⟨b, μ₁, μ₂, hd, hi, hf⟩ := h
  have hmulρ : ∀ g k, !![α (g * k), 0; 0, δ (g * k)] =
      !![α g, 0; 0, δ g] * !![α k, 0; 0, δ k] := by
    intro g k; rw [← hρ, ← hρ, ← hρ, map_mul, Units.val_mul]
  have hαm : ∀ g k, α (g * k) = α g * α k := fun g k => by
    simpa [Matrix.mul_fin_two] using congrFun (congrFun (hmulρ g k) 0) 0
  have hδm : ∀ g k, δ (g * k) = δ g * δ k := fun g k => by
    simpa [Matrix.mul_fin_two] using congrFun (congrFun (hmulρ g k) 1) 1
  have hu : ∀ g, α g * δ g ≠ 0 := by
    intro g
    have := ((Matrix.isUnit_iff_isUnit_det _).1 (ρ g).isUnit).ne_zero
    rwa [hρ, Matrix.det_fin_two_of, mul_zero, sub_zero] at this
  have hsym : ∀ s ∈ D, μ₁ s + μ₂ s = e (α s) + e (δ s) ∧ μ₁ s * μ₂ s = e (α s) * e (δ s) := by
    intro s hs
    have h1 := hd s hs
    rw [diagonal_two] at h1
    constructor
    · have := congrArg Matrix.trace h1
      rw [trace_conj', Matrix.trace_fin_two_of, ← htr, hρ, Matrix.trace_fin_two_of,
        map_add] at this
      exact this.symm
    · have := congrArg Matrix.det h1
      rw [det_conj', Matrix.det_fin_two_of, ← hdet, hρ, Matrix.det_fin_two_of] at this
      simpa using this.symm
  have hμm : ∀ s ∈ D, ∀ t ∈ D, μ₁ (s * t) = μ₁ s * μ₁ t := by
    intro s hs t ht
    have h1 := hd (s * t) (D.mul_mem hs ht)
    have e1 : b * σ (s * t) * b⁻¹ = (b * σ s * b⁻¹) * (b * σ t * b⁻¹) := by
      rw [map_mul]; group
    rw [e1, Units.val_mul, hd s hs, hd t ht, diagonal_two, diagonal_two, diagonal_two] at h1
    simpa [Matrix.mul_fin_two] using (congrFun (congrFun h1 0) 0).symm
  have key := eq_or_eq_of_symm (H := D) (fun s => μ₁ s) (fun s => e (α s)) (fun s => e (δ s))
    (fun s t => hμm s s.2 t t.2) (fun s t => by simp [hαm]) (fun s t => by simp [hδm])
    (fun s => (map_ne_zero e).2 (left_ne_zero_of_mul (hu s)))
    (fun s => (map_ne_zero e).2 (right_ne_zero_of_mul (hu s)))
    (fun s => eq_or_eq_of_sum_prod (hsym s s.2).1 (hsym s s.2).2)
  rcases key with hk | hk
  · refine ⟨1, α, δ, fun s _ => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · rw [inv_one, mul_one, one_mul, diagonal_two, hρ]
    · apply e.injective
      rw [map_one, ← hi s hs]
      exact (hk ⟨s, hI hs⟩).symm
    · apply e.injective
      rw [← hf s hs]
      exact (hk ⟨s, hFr hs⟩).symm
  · let w : GL (Fin 2) L := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by
      simp [Matrix.one_fin_two], by
      simp [Matrix.one_fin_two]⟩
    refine ⟨w, δ, α, fun s _ => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · have hwi : (↑w⁻¹ : Matrix (Fin 2) (Fin 2) L) = !![0, 1; 1, 0] := rfl
      rw [Units.val_mul, Units.val_mul, hwi, hρ, diagonal_two]
      change !![0, 1; 1, 0] * !![α s, 0; 0, δ s] * !![0, 1; 1, 0] = _
      simp
    · apply e.injective
      rw [map_one, ← hi s hs]
      exact (hk ⟨s, hI hs⟩).symm
    · apply e.injective
      rw [← hf s hs]
      exact (hk ⟨s, hFr hs⟩).symm

end RL

end ZInQ.Contrib.OneProof.Ms7E15
