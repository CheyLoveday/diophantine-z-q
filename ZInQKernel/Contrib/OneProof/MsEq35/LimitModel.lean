import ZInQKernel.Contrib.OneProof.RC.Limits.Ultralimit

/-!
# The inner limit of four-term retained models over `Λ`

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4385–4451): "Fix one
nonprincipal ultrafilter on coefficient stages. Bounded ranks can be fixed on a set in that
ultrafilter. Each finite tuple of matrix entries then has a compatible limit at every coefficient
precision, giving matrices over `Λ`. Every polynomial identity between the matrices survives"
(tex 4444–4448).

At a ring instance the primitive complex of each finite stage `A_s = Λ/(2^s, t^s)` has a retained
finite free model in degrees `0, …, 3` (tex 4391–4406). This file records such a model as
matrices (`FourModel`): the three differentials, a degree-one class and a degree-two functional,
with the complex identities, the cycle condition and the closedness condition either exactly
(`FourModel.Holds`) or modulo an ideal (`FourModel.HoldsMod`).

* `FourModel.map`: push-forward along a ring homomorphism; `Holds.map`.
* `limitModel c U`: the entrywise ultralimit over `Λ` of stage lifts `c s`;
  **`limitModel_holds`**: if the identities hold modulo the stage ideals `(2^s, t^s)` for
  `U`-many stages, they hold exactly over `Λ` ("every polynomial identity survives");
  **`limitModel_spec`**: at every precision the limit specializes to the stage data for `U`-many
  stages ("a compatible limit at every coefficient precision").

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsEq35

open Matrix Filter
open scoped PowerSeries.WithPiTopology
open ZInQ.Manuscript.RC.Limits (ulim ulimMat ulimVec ulimHom ulimMat_mul ulim_eq_zero_of_mem
  stageIdeal stageIdeal_tendsToZero stageIdeal_isOpen eventually_sub_ulim_mem ulimMat_apply
  ulimVec_apply)

/-- **A four-term finite free model with a class and a functional, as matrices**
(tex 4391–4406, 3864–3869): `R^{a 0} --d0--> R^{a 1} --d1--> R^{a 2} --d2--> R^{a 3}`, a class
`z` in degree one and a functional `lam` on degree two. Kind: definition (data). -/
structure FourModel (R : Type) [CommRing R] (a : Fin 4 → ℕ) where
  /-- the differential in degrees `0 → 1` -/
  d0 : Matrix (Fin (a 1)) (Fin (a 0)) R
  /-- the differential in degrees `1 → 2` -/
  d1 : Matrix (Fin (a 2)) (Fin (a 1)) R
  /-- the differential in degrees `2 → 3` -/
  d2 : Matrix (Fin (a 3)) (Fin (a 2)) R
  /-- the class in degree one -/
  z : Fin (a 1) → R
  /-- the functional on degree two -/
  lam : Fin (a 2) → R

namespace FourModel

variable {R : Type} [CommRing R] {a : Fin 4 → ℕ} (c : FourModel R a)

/-- **The identities modulo an ideal**: `d1 d0 ≡ 0`, `d2 d1 ≡ 0`, `d1 z ≡ 0`, `lam d1 ≡ 0`.
Kind: definition. -/
structure HoldsMod (J : Ideal R) : Prop where
  h10 : ∀ i j, (c.d1 * c.d0) i j ∈ J
  h21 : ∀ i j, (c.d2 * c.d1) i j ∈ J
  hz : ∀ i, (c.d1 *ᵥ c.z) i ∈ J
  hlam : ∀ j, (c.lam ᵥ* c.d1) j ∈ J

/-- **The exact identities**: a complex, a cycle and a closed functional. Kind: definition. -/
structure Holds : Prop where
  h10 : c.d1 * c.d0 = 0
  h21 : c.d2 * c.d1 = 0
  hz : c.d1 *ᵥ c.z = 0
  hlam : c.lam ᵥ* c.d1 = 0

/-- The identities modulo the zero ideal are the exact identities. Kind: PROVED. -/
theorem holds_of_holdsMod_bot (h : c.HoldsMod ⊥) : c.Holds where
  h10 := Matrix.ext fun i j => (Ideal.mem_bot).1 (h.h10 i j)
  h21 := Matrix.ext fun i j => (Ideal.mem_bot).1 (h.h21 i j)
  hz := funext fun i => (Ideal.mem_bot).1 (h.hz i)
  hlam := funext fun j => (Ideal.mem_bot).1 (h.hlam j)

variable {S : Type} [CommRing S]

/-- **Push-forward along a ring homomorphism** (tex 4444–4448). Kind: definition. -/
def map (φ : R →+* S) : FourModel S a where
  d0 := c.d0.map φ
  d1 := c.d1.map φ
  d2 := c.d2.map φ
  z := φ ∘ c.z
  lam := φ ∘ c.lam

/-- **The exact identities pass along ring homomorphisms.** Kind: PROVED. -/
theorem Holds.map {c : FourModel R a} (h : c.Holds) (φ : R →+* S) : (c.map φ).Holds where
  h10 := by
    change c.d1.map φ * c.d0.map φ = 0
    rw [← Matrix.map_mul, h.h10, Matrix.map_zero _ (map_zero φ)]
  h21 := by
    change c.d2.map φ * c.d1.map φ = 0
    rw [← Matrix.map_mul, h.h21, Matrix.map_zero _ (map_zero φ)]
  hz := by
    change c.d1.map φ *ᵥ (φ ∘ c.z) = 0
    funext i
    have := congrFun h.hz i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.zero_apply] at this ⊢
    rw [← map_mul_sum φ, this, map_zero]
  hlam := by
    change (φ ∘ c.lam) ᵥ* c.d1.map φ = 0
    funext j
    have := congrFun h.hlam j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.zero_apply] at this ⊢
    rw [← map_mul_sum φ, this, map_zero]
where
  map_mul_sum (φ : R →+* S) {ι : Type} [Fintype ι] (f g : ι → R) :
      φ (∑ i, f i * g i) = ∑ i, φ (f i) * φ (g i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul φ _ _

end FourModel

/-! ### The inner limit over `Λ` -/

/-- `Λ = ℤ₂[[t]]`. -/
abbrev LamL : Type := ZInQ.Manuscript.RC.Limits.Lambda

/-- **The inner limit of stage lifts** (tex 4444–4448: "giving matrices over `Λ`"): the
entrywise ultralimits. Kind: definition. -/
def limitModel {a : Fin 4 → ℕ} (c : ℕ → FourModel LamL a) (U : Ultrafilter ℕ) :
    FourModel LamL a where
  d0 := ulimMat U fun s => (c s).d0
  d1 := ulimMat U fun s => (c s).d1
  d2 := ulimMat U fun s => (c s).d2
  z := ulimVec U fun s => (c s).z
  lam := ulimVec U fun s => (c s).lam

section Limit

variable {a : Fin 4 → ℕ} (c : ℕ → FourModel LamL a) (U : Ultrafilter ℕ)

/-- The ultralimit of a matrix-vector product. Kind: PROVED. -/
theorem ulimVec_mulVec {m n : Type} [Fintype n] (M : ℕ → Matrix m n LamL) (v : ℕ → n → LamL) :
    (ulimVec U fun s => M s *ᵥ v s) = ulimMat U M *ᵥ ulimVec U v := by
  funext i
  rw [ulimVec_apply]
  simp only [Matrix.mulVec, dotProduct, ulimMat_apply, ulimVec_apply]
  change ulimHom U (fun s => ∑ j, M s i j * v s j) = ∑ j, ulimHom U (fun s => M s i j) *
    ulimHom U (fun s => v s j)
  have e : (fun s => ∑ j, M s i j * v s j) = ∑ j, (fun s => M s i j) * (fun s => v s j) := by
    funext s
    simp [Finset.sum_apply]
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_mul _ _ _

/-- The ultralimit of a vector-matrix product. Kind: PROVED. -/
theorem ulimVec_vecMul {m n : Type} [Fintype m] (v : ℕ → m → LamL) (M : ℕ → Matrix m n LamL) :
    (ulimVec U fun s => v s ᵥ* M s) = ulimVec U v ᵥ* ulimMat U M := by
  funext j
  rw [ulimVec_apply]
  simp only [Matrix.vecMul, dotProduct, ulimMat_apply, ulimVec_apply]
  change ulimHom U (fun s => ∑ i, v s i * M s i j) = ∑ i, ulimHom U (fun s => v s i) *
    ulimHom U (fun s => M s i j)
  have e : (fun s => ∑ i, v s i * M s i j) = ∑ i, (fun s => v s i) * (fun s => M s i j) := by
    funext s
    simp [Finset.sum_apply]
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_mul _ _ _

/-- **The identities hold exactly for the limit model** (tex 4447–4448: "Every polynomial identity
between the matrices survives"), if they hold modulo the stage ideals at `U`-many stages, along a
nonprincipal ultrafilter. Kind: PROVED. -/
theorem limitModel_holds (hU : (U : Filter ℕ) ≤ cofinite)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).HoldsMod (stageIdeal s)) :
    (limitModel c U).Holds where
  h10 := by
    change ulimMat U (fun s => (c s).d1) * ulimMat U (fun s => (c s).d0) = 0
    rw [← ulimMat_mul]
    refine Matrix.ext fun i j => ?_
    rw [ulimMat_apply]
    exact ulim_eq_zero_of_mem stageIdeal_tendsToZero hU (hs.mono fun s h => h.h10 i j)
  h21 := by
    change ulimMat U (fun s => (c s).d2) * ulimMat U (fun s => (c s).d1) = 0
    rw [← ulimMat_mul]
    refine Matrix.ext fun i j => ?_
    rw [ulimMat_apply]
    exact ulim_eq_zero_of_mem stageIdeal_tendsToZero hU (hs.mono fun s h => h.h21 i j)
  hz := by
    change ulimMat U (fun s => (c s).d1) *ᵥ ulimVec U (fun s => (c s).z) = 0
    rw [← ulimVec_mulVec]
    funext i
    rw [ulimVec_apply]
    exact ulim_eq_zero_of_mem stageIdeal_tendsToZero hU (hs.mono fun s h => h.hz i)
  hlam := by
    change ulimVec U (fun s => (c s).lam) ᵥ* ulimMat U (fun s => (c s).d1) = 0
    rw [← ulimVec_vecMul]
    funext j
    rw [ulimVec_apply]
    exact ulim_eq_zero_of_mem stageIdeal_tendsToZero hU (hs.mono fun s h => h.hlam j)

/-- **The limit specializes to the stage data at every precision** (tex 4446: "a compatible
limit at every coefficient precision"): for every precision `k`, for `U`-many stages `s`, every
entry of the stage lift is congruent to the limit entry modulo `(2^k, t^k)`. Kind: PROVED. -/
theorem limitModel_spec (k : ℕ) :
    ∀ᶠ s in (U : Filter ℕ),
      (∀ i j, (c s).d0 i j - (limitModel c U).d0 i j ∈ stageIdeal k) ∧
      (∀ i j, (c s).d1 i j - (limitModel c U).d1 i j ∈ stageIdeal k) ∧
      (∀ i j, (c s).d2 i j - (limitModel c U).d2 i j ∈ stageIdeal k) ∧
      (∀ i, (c s).z i - (limitModel c U).z i ∈ stageIdeal k) ∧
      (∀ j, (c s).lam j - (limitModel c U).lam j ∈ stageIdeal k) := by
  refine ((((eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_sub_ulim_mem (stageIdeal_isOpen k) U (fun s => (c s).d0 i j)).and
    (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_sub_ulim_mem (stageIdeal_isOpen k) U (fun s => (c s).d1 i j))).and
    (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_sub_ulim_mem (stageIdeal_isOpen k) U (fun s => (c s).d2 i j))).and
    ((eventually_all.2 fun i =>
    eventually_sub_ulim_mem (stageIdeal_isOpen k) U (fun s => (c s).z i)).and
    (eventually_all.2 fun j =>
    eventually_sub_ulim_mem (stageIdeal_isOpen k) U (fun s => (c s).lam j)))).mono ?_
  rintro s ⟨⟨⟨h0, h1⟩, h2⟩, hz, hl⟩
  exact ⟨h0, h1, h2, hz, hl⟩

end Limit

end ZInQ.Manuscript.MsEq35
