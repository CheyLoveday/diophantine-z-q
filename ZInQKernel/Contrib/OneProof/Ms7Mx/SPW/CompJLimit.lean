import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CompJMatrix

/-!
# Ultralimits of stage identities on a retained set; the `H¹` matrix lemmas

Manuscript `diophantine_zq.tex`, tex 3837–3858. `stageRing_injective` (from the PROVED
`SelmerDuality.acoef_selfInjective` through `stageEquiv`); `ulimOn_mul`, `ulimOn_add`,
`ulimOn_smul_one`; and `inj_of_htpy`, `surj_of_htpy`: a δ-inverse up to homotopy with δ a unit
induces an injection and a surjection on `H¹`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter Matrix ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open scoped PowerSeries.WithPiTopology Classical

/-- **The stage rings are self-injective** (from the PROVED `acoef_selfInjective` through
`stageEquiv`). PROVED. -/
theorem stageRing_injective (s : ℕ) : Module.Injective (StageRing s) (StageRing s) := by
  let e : StageRing s ≃+* ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s := stageEquiv s
  have hA := ZInQ.Contrib.CloudB3RC53.SelmerDuality.acoef_selfInjective s
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  let _ : Module (ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) X :=
    Module.compHom X e.symm.toRingHom
  let _ : Module (ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) Y :=
    Module.compHom Y e.symm.toRingHom
  let f' : X →ₗ[ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s] Y :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun c x => f.map_smul (e.symm c) x }
  let g' : X →ₗ[ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s] ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s :=
    { toFun := fun x => e (g x), map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        change e (g (e.symm c • x)) = c * e (g x)
        rw [g.map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] }
  obtain ⟨h', hh'⟩ := hA.out f' hf g'
  refine ⟨{ toFun := fun y => e.symm (h' y), map_add' := fun x y => by rw [map_add, map_add]
            map_smul' := fun c y => ?_ }, fun x => ?_⟩
  · have : c • y = (e c) • y := by
      change c • y = e.symm (e c) • y
      rw [RingEquiv.symm_apply_apply]
    change e.symm (h' (c • y)) = c * e.symm (h' y)
    rw [this, h'.map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]
  · change e.symm (h' (f' x)) = g x
    rw [hh']
    exact e.symm_apply_apply (g x)

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (G : Set ℕ)

theorem liftMat_mk {m n : Type} (s : ℕ) (M : Matrix m n (StageRing s)) (a : m) (b : n) :
    Ideal.Quotient.mk (stageIdeal s) (liftMat s M a b) = M a b :=
  Quotient.out_eq _

include hU in
/-- Ultralimits of products of stage matrices. PROVED. -/
theorem ulimOn_mul {m k n : Type} [Fintype k] (M : ∀ s ∈ G, Matrix m k (StageRing s))
    (N : ∀ s ∈ G, Matrix k n (StageRing s)) :
    ulimOn U G (fun s h => M s h * N s h) = ulimOn U G M * ulimOn U G N := by
  unfold ulimOn
  rw [← ulimMat_mul]
  refine ulimMat_eq_of_sub_mem stageIdeal_tendsToZero hU (Eventually.of_forall fun s a b => ?_)
  by_cases h : s ∈ G
  · simp only [h, dite_true]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, liftMat_mk, Matrix.mul_apply, Matrix.mul_apply,
      map_sum]
    simp only [map_mul, liftMat_mk, sub_self]
  · simp [h]

include hU in
/-- Ultralimits of sums of stage matrices. PROVED. -/
theorem ulimOn_add {m n : Type} (M N : ∀ s ∈ G, Matrix m n (StageRing s)) :
    ulimOn U G (fun s h => M s h + N s h) = ulimOn U G M + ulimOn U G N := by
  unfold ulimOn
  rw [← ulimMat_add]
  refine ulimMat_eq_of_sub_mem stageIdeal_tendsToZero hU (Eventually.of_forall fun s a b => ?_)
  by_cases h : s ∈ G
  · simp only [h, dite_true]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, liftMat_mk, Matrix.add_apply, map_add, sub_self]
  · simp [h]

/-- The ultralimit of stage scalars on the retained set. -/
def ulimS (δ : ∀ s ∈ G, StageRing s) : Lambda :=
  ulim U fun s => if h : s ∈ G then liftS s (δ s h) else 0

include hU in
/-- Ultralimits of stage scalars times the identity. PROVED. -/
theorem ulimOn_smul_one {n : Type} [DecidableEq n] (δ : ∀ s ∈ G, StageRing s) :
    ulimOn U G (fun s h => δ s h • (1 : Matrix n n (StageRing s))) =
      ulimS U G δ • (1 : Matrix n n Lambda) := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold ulimOn ulimS
  rw [ulimMat_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq, mul_one]
    congr 1
    funext s
    by_cases h : s ∈ G
    · simp only [h, dite_true, liftMat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
    · simp [h]
  · rw [Matrix.one_apply_ne hab, mul_zero]
    refine ulim_eq_zero_of_mem stageIdeal_tendsToZero hU (Eventually.of_forall fun s => ?_)
    by_cases h : s ∈ G
    · simp only [h, dite_true, liftMat, Matrix.map_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hab, smul_zero]
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact Quotient.out_eq _
    · simp [h]

section Alg

variable {S : Type} [CommRing S]
variable {a0 a1 a2 b0 b1 b2 : Type} [Fintype a0] [Fintype a1] [Fintype a2]
  [Fintype b0] [Fintype b1] [Fintype b2] [DecidableEq a1] [DecidableEq b1]

omit [Fintype b2] [DecidableEq b1] in
/-- **Surjectivity on `H¹` from a δ-inverse up to homotopy**, δ invertible. PROVED. -/
theorem surj_of_htpy (Yd1 : Matrix b2 b1 S) (Zd0 : Matrix a1 a0 S) (Zd1 : Matrix a2 a1 S)
    (j1 : Matrix a1 b1 S) (K1 : Matrix b1 a1 S) (K2 : Matrix b2 a2 S) (H1 : Matrix a0 a1 S)
    (H2 : Matrix a1 a2 S) (δ : S) (hδ : IsUnit δ)
    (hK : Yd1 * K1 = K2 * Zd1) (hH : j1 * K1 = δ • (1 : Matrix a1 a1 S) + Zd0 * H1 + H2 * Zd1)
    (z : a1 → S) (hz : Zd1 *ᵥ z = 0) :
    Yd1 *ᵥ (((hδ.unit⁻¹ : Sˣ) : S) • (K1 *ᵥ z)) = 0 ∧
      j1 *ᵥ (((hδ.unit⁻¹ : Sˣ) : S) • (K1 *ᵥ z)) =
        z + Zd0 *ᵥ (((hδ.unit⁻¹ : Sˣ) : S) • (H1 *ᵥ z)) := by
  have hu : ((hδ.unit⁻¹ : Sˣ) : S) * δ = 1 := hδ.val_inv_mul
  refine ⟨?_, ?_⟩
  · rw [mulVec_smul, mulVec_mulVec, hK, ← mulVec_mulVec, hz, mulVec_zero, smul_zero]
  · rw [mulVec_smul, mulVec_mulVec, hH]
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, add_zero, smul_mulVec,
      one_mulVec, smul_add, smul_smul, hu, one_smul, mulVec_smul]

omit [DecidableEq a1] in
/-- **Injectivity on `H¹` from a δ-inverse up to homotopy**, δ invertible. PROVED. -/
theorem inj_of_htpy (Yd0 : Matrix b1 b0 S) (Yd1 : Matrix b2 b1 S) (Zd0 : Matrix a1 a0 S)
    (j1 : Matrix a1 b1 S) (K0 : Matrix b0 a0 S) (K1 : Matrix b1 a1 S) (E1 : Matrix b0 b1 S)
    (E2 : Matrix b1 b2 S) (δ : S) (hδ : IsUnit δ)
    (hK : K1 * Zd0 = Yd0 * K0) (hE : K1 * j1 = δ • (1 : Matrix b1 b1 S) + Yd0 * E1 + E2 * Yd1)
    (y : b1 → S) (hy : Yd1 *ᵥ y = 0) (hb : ∃ w : a0 → S, j1 *ᵥ y = Zd0 *ᵥ w) :
    ∃ u : b0 → S, y = Yd0 *ᵥ u := by
  obtain ⟨w, hw⟩ := hb
  obtain ⟨v, rfl⟩ := hδ
  refine ⟨(↑v⁻¹ : S) • (K0 *ᵥ w - E1 *ᵥ y), ?_⟩
  have h1 : K1 *ᵥ (j1 *ᵥ y) = (v : S) • y + Yd0 *ᵥ (E1 *ᵥ y) := by
    rw [mulVec_mulVec, hE]
    simp only [add_mulVec, ← mulVec_mulVec, hy, mulVec_zero, add_zero, smul_mulVec, one_mulVec]
  rw [hw, mulVec_mulVec, hK, ← mulVec_mulVec] at h1
  rw [mulVec_smul, mulVec_sub, h1]
  rw [add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]

end Alg

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
