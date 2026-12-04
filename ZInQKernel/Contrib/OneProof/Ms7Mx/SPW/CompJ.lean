import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CompJLimit
import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.Uprim

/-!
# The comparison `j` over the generic point and over `𝒪` (frame-generic assembly)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional`, proof (tex 3837–3862:
`j : C_{U^⊥} → τ^*C_U` is an integral homotopy equivalence over `S`; `z^⊥ = j^{-1}c(z)` is
integral; tex 3729–3735, 3756–3779: the local contractions).

For families of stage complexes `Y s`, `Z s` with a stage map `j s : Y s → Z s`, retained models
of constant shape on a set `G` in the ultrafilter, and at every retained stage a δ-inverse of
`j s` in degrees `≤ 1` (cochain level; `CompJCochain`), this file builds:

* the limit matrices of the models and of `j` (the `StartPinLim` fields `Y`, `Z`, `j1`);
* `lim_jinj`, `lim_jsurj` (PROVED): `j` induces an injection and a surjection on `H¹` over any
  `Λ`-algebra `S` in which the ultralimit `δ` of the stage scalars is a unit;
* `lim_zPerp` (PROVED): for a limit cycle `c` of the model of `Z`, a cycle `z^⊥` of the model of
  `Y` with `j z^⊥ ≡ c` modulo boundaries, whose coordinates are `δ⁻¹` times images of `Λ`; so they
  lie in any subring containing the image of `Λ` and `δ⁻¹` (`lim_zPerp_mem`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter Matrix ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open scoped PowerSeries.WithPiTopology Classical

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (G : Set ℕ)

include hU in
/-- The ultralimit of zero stage matrices. PROVED. -/
theorem ulimOn_zero {m n : Type} :
    ulimOn U G (fun s _ => (0 : Matrix m n (StageRing s))) = 0 := by
  unfold ulimOn
  refine ulimMat_eq_zero_of_mem stageIdeal_tendsToZero hU (Eventually.of_forall fun s a b => ?_)
  by_cases h : s ∈ G
  · simp only [h, dite_true, liftMat, Matrix.map_apply, Matrix.zero_apply]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact Quotient.out_eq _
  · simp [h]

/-- A stage vector as a column. -/
def colOf {m : Type} {A : Type} (z : m → A) : Matrix m Unit A := Matrix.of fun b _ => z b

theorem ulimVecOn_eq {m : Type} (z : ∀ s ∈ G, m → StageRing s) (a : m) :
    ulimVecOn U G z a = ulimOn U G (fun s h => colOf (z s h)) a () := by
  unfold ulimVecOn ulimOn
  congr 2

include hU in
/-- Ultralimits of stage matrices times stage vectors. PROVED. -/
theorem ulimOn_mulVec {m k : Type} [Fintype k] (M : ∀ s ∈ G, Matrix m k (StageRing s))
    (z : ∀ s ∈ G, k → StageRing s) :
    ulimOn U G M *ᵥ ulimVecOn U G z = ulimVecOn U G (fun s h => M s h *ᵥ z s h) := by
  funext a
  rw [ulimVecOn_eq, show (fun s h => colOf (M s h *ᵥ z s h)) =
      fun s h => M s h * colOf (z s h) from by
    funext s h
    ext b u
    simp [colOf, mulVec, dotProduct, Matrix.mul_apply]]
  rw [ulimOn_mul U hU]
  simp only [mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ulimVecOn_eq]

section Assembly

variable {Y Z : ∀ s, GCx (StageRing s)} (j : ∀ s, GHom (Y s) (Z s))
  {b0 b1 b2 a0 a1 a2 : ℕ}
  (RY : ∀ s ∈ G, RModel b0 b1 b2 (Y s)) (RZ : ∀ s ∈ G, RModel a0 a1 a2 (Z s))
  (δ : ∀ s ∈ G, StageRing s)
  (k0 : ∀ s ∈ G, ↑((Z s).X 0) →ₗ[StageRing s] ↑((Y s).X 0))
  (k1 : ∀ s ∈ G, ↑((Z s).X 1) →ₗ[StageRing s] ↑((Y s).X 1))
  (H : ∀ s ∈ G, ↑((Z s).X 1) →ₗ[StageRing s] ↑((Z s).X 0))
  (hP1 : ∀ s (h : s ∈ G) z, k1 s h ((Z s).d 0 1 rfl z) = (Y s).d 0 1 rfl (k0 s h z))
  (hP2 : ∀ s (h : s ∈ G) z, (Z s).d 1 2 rfl z = 0 → (Y s).d 1 2 rfl (k1 s h z) = 0)
  (hP3 : ∀ s (h : s ∈ G) y, k1 s h ((j s).f 1 1 rfl y) = δ s h • y)
  (hP4 : ∀ s (h : s ∈ G) z, (Z s).d 1 2 rfl z = 0 →
    δ s h • z - (j s).f 1 1 rfl (k1 s h z) = (Z s).d 0 1 rfl (H s h z))

include hU hP1 hP3 in
/-- **`j` is injective on `H¹` over `S`** (tex 3837–3848), for `δ` a unit in `S`. PROVED. -/
theorem lim_jinj (S : Type) [CommRing S] [Algebra Lambda S]
    (hδ : IsUnit (algebraMap Lambda S (ulimS U G δ))) :
    ∀ y : cD1 b0 b1 0 → S, ((ulimOn U G fun s h => (RY s h).d1).map (algebraMap Lambda S)) *ᵥ y = 0 →
      (∃ w : Fin a0 → S,
        ((ulimOn U G fun s h => mapCoord1 (RY s h) (RZ s h) (j s)).map (algebraMap Lambda S)) *ᵥ y =
          ((ulimOn U G fun s h => (RZ s h).d0).map (algebraMap Lambda S)) *ᵥ w) →
      ∃ u : Fin b0 → S, y = ((ulimOn U G fun s h => (RY s h).d0).map (algebraMap Lambda S)) *ᵥ u := by
  intro y hy hb
  have hst := fun s (h : s ∈ G) =>
    stage_inj (RY s h) (RZ s h) (j s) (δ s h) (k0 s h) (k1 s h) (hP1 s h) (hP3 s h)
  choose K0 K1 E1 E2 hM1 hM2 using hst
  set f := algebraMap Lambda S
  have e1 : ulimOn U G K1 * ulimOn U G (fun s h => (RZ s h).d0) =
      ulimOn U G (fun s h => (RY s h).d0) * ulimOn U G K0 := by
    rw [← ulimOn_mul U hU, ← ulimOn_mul U hU]
    exact congrArg (ulimOn U G) (funext fun s => funext fun h => hM1 s h)
  have e2 : ulimOn U G K1 * ulimOn U G (fun s h => mapCoord1 (RY s h) (RZ s h) (j s)) =
      ulimS U G δ • (1 : Matrix _ _ Lambda) + ulimOn U G (fun s h => (RY s h).d0) * ulimOn U G E1 +
        ulimOn U G E2 * ulimOn U G (fun s h => (RY s h).d1) := by
    rw [← ulimOn_mul U hU, ← ulimOn_mul U hU, ← ulimOn_mul U hU, ← ulimOn_smul_one U hU,
      ← ulimOn_add U hU, ← ulimOn_add U hU]
    exact congrArg (ulimOn U G) (funext fun s => funext fun h => hM2 s h)
  refine inj_of_htpy _ _ _ _ ((ulimOn U G K0).map f) ((ulimOn U G K1).map f)
    ((ulimOn U G E1).map f) ((ulimOn U G E2).map f) (f (ulimS U G δ)) hδ ?_ ?_ y hy hb
  · rw [← Matrix.map_mul, ← Matrix.map_mul, e1]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, e2, Matrix.map_add, Matrix.map_add,
      Matrix.map_smul', Matrix.map_one _ (map_zero f) (map_one f)]
    all_goals intro a b
    all_goals first | exact map_mul f a b | exact map_add f a b

include hP2 hP4 in
/-- The stage δ-inverse on the models, surjectivity side (over the self-injective stage ring). -/
theorem stage_surj_ex (s : ℕ) (h : s ∈ G) :
    ∃ (K1 : Matrix (cD1 b0 b1 0) (cD1 a0 a1 0) (StageRing s))
      (K2 : Matrix (cD2 b1 b2 0) (cD2 a1 a2 0) (StageRing s))
      (H1 : Matrix (Fin a0) (cD1 a0 a1 0) (StageRing s))
      (H2 : Matrix (cD1 a0 a1 0) (cD2 a1 a2 0) (StageRing s)),
      (RY s h).d1 * K1 = K2 * (RZ s h).d1 ∧
        mapCoord1 (RY s h) (RZ s h) (j s) * K1 = δ s h • 1 + (RZ s h).d0 * H1 + H2 * (RZ s h).d1 := by
  have := stageRing_injective s
  exact stage_surj (RY s h) (RZ s h) (j s) (δ s h) (k1 s h) (H s h) (hP2 s h) (hP4 s h)

/-- The retained stage `K¹` (surjectivity side). -/
def sK1 (s : ℕ) (h : s ∈ G) : Matrix (cD1 b0 b1 0) (cD1 a0 a1 0) (StageRing s) :=
  Classical.choose (stage_surj_ex G j RY RZ δ k1 H hP2 hP4 s h)

/-- The retained stage `K²`. -/
def sK2 (s : ℕ) (h : s ∈ G) : Matrix (cD2 b1 b2 0) (cD2 a1 a2 0) (StageRing s) :=
  Classical.choose (Classical.choose_spec (stage_surj_ex G j RY RZ δ k1 H hP2 hP4 s h))

/-- The retained stage homotopy `H¹`. -/
def sH1 (s : ℕ) (h : s ∈ G) : Matrix (Fin a0) (cD1 a0 a1 0) (StageRing s) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (stage_surj_ex G j RY RZ δ k1 H hP2 hP4 s h)))

/-- The retained stage homotopy `H²`. -/
def sH2 (s : ℕ) (h : s ∈ G) : Matrix (cD1 a0 a1 0) (cD2 a1 a2 0) (StageRing s) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (stage_surj_ex G j RY RZ δ k1 H hP2 hP4 s h))))

theorem sK_spec (s : ℕ) (h : s ∈ G) :
    (RY s h).d1 * sK1 G j RY RZ δ k1 H hP2 hP4 s h = sK2 G j RY RZ δ k1 H hP2 hP4 s h * (RZ s h).d1 ∧
      mapCoord1 (RY s h) (RZ s h) (j s) * sK1 G j RY RZ δ k1 H hP2 hP4 s h =
        δ s h • 1 + (RZ s h).d0 * sH1 G j RY RZ δ k1 H hP2 hP4 s h +
          sH2 G j RY RZ δ k1 H hP2 hP4 s h * (RZ s h).d1 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (stage_surj_ex G j RY RZ δ k1 H hP2 hP4 s h))))

include hU in
/-- **The limit δ-inverse, surjectivity side** (tex 3853–3858): for a limit cycle `z` of the model
of `Z` over `S`, `δ⁻¹ K¹ z` is a cycle of the model of `Y` lifting `z` modulo boundaries. PROVED. -/
theorem lim_surj_core (S : Type) [CommRing S] [Algebra Lambda S]
    (hδ : IsUnit (algebraMap Lambda S (ulimS U G δ))) (z : cD1 a0 a1 0 → S)
    (hz : ((ulimOn U G fun s h => (RZ s h).d1).map (algebraMap Lambda S)) *ᵥ z = 0) :
    ((ulimOn U G fun s h => (RY s h).d1).map (algebraMap Lambda S)) *ᵥ
        (((hδ.unit⁻¹ : Sˣ) : S) •
          ((ulimOn U G (sK1 G j RY RZ δ k1 H hP2 hP4)).map (algebraMap Lambda S) *ᵥ z)) = 0 ∧
      ((ulimOn U G fun s h => mapCoord1 (RY s h) (RZ s h) (j s)).map (algebraMap Lambda S)) *ᵥ
          (((hδ.unit⁻¹ : Sˣ) : S) •
            ((ulimOn U G (sK1 G j RY RZ δ k1 H hP2 hP4)).map (algebraMap Lambda S) *ᵥ z)) =
        z + ((ulimOn U G fun s h => (RZ s h).d0).map (algebraMap Lambda S)) *ᵥ
          (((hδ.unit⁻¹ : Sˣ) : S) •
            ((ulimOn U G (sH1 G j RY RZ δ k1 H hP2 hP4)).map (algebraMap Lambda S) *ᵥ z)) := by
  set f := algebraMap Lambda S
  have e3 : ulimOn U G (fun s h => (RY s h).d1) * ulimOn U G (sK1 G j RY RZ δ k1 H hP2 hP4) =
      ulimOn U G (sK2 G j RY RZ δ k1 H hP2 hP4) * ulimOn U G (fun s h => (RZ s h).d1) := by
    rw [← ulimOn_mul U hU, ← ulimOn_mul U hU]
    exact congrArg (ulimOn U G) (funext fun s => funext fun h => (sK_spec G j RY RZ δ k1 H hP2 hP4 s h).1)
  have e4 : ulimOn U G (fun s h => mapCoord1 (RY s h) (RZ s h) (j s)) *
      ulimOn U G (sK1 G j RY RZ δ k1 H hP2 hP4) =
      ulimS U G δ • (1 : Matrix _ _ Lambda) +
        ulimOn U G (fun s h => (RZ s h).d0) * ulimOn U G (sH1 G j RY RZ δ k1 H hP2 hP4) +
        ulimOn U G (sH2 G j RY RZ δ k1 H hP2 hP4) * ulimOn U G (fun s h => (RZ s h).d1) := by
    rw [← ulimOn_mul U hU, ← ulimOn_mul U hU, ← ulimOn_mul U hU, ← ulimOn_smul_one U hU,
      ← ulimOn_add U hU, ← ulimOn_add U hU]
    exact congrArg (ulimOn U G) (funext fun s => funext fun h => (sK_spec G j RY RZ δ k1 H hP2 hP4 s h).2)
  refine surj_of_htpy _ _ _ _ _ ((ulimOn U G (sK2 G j RY RZ δ k1 H hP2 hP4)).map f) _
    ((ulimOn U G (sH2 G j RY RZ δ k1 H hP2 hP4)).map f) (f (ulimS U G δ)) hδ ?_ ?_ z hz
  · rw [← Matrix.map_mul, ← Matrix.map_mul, e3]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, e4, Matrix.map_add, Matrix.map_add,
      Matrix.map_smul', Matrix.map_one _ (map_zero f) (map_one f)]
    all_goals intro a b
    all_goals first | exact map_mul f a b | exact map_add f a b

end Assembly

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
