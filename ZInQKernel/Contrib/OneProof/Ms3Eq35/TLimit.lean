import ZInQKernel.Contrib.OneProof.RC.Limits.Ultralimit

/-!
# Splittings up to `t` survive the inner limit, and become splittings once `t` is inverted

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-inner-limit` (tex 4444–4448: "Every polynomial
identity between the matrices survives") and Lemma `ex:limits-kernel-detection`
(tex 4767–4772: "To eliminate residual invariants, use moving-prime inertia: its scalar
difference is `t`, invertible in `𝔽₂((t))`").

If at `U`-many stages the lifted stage differentials have a left (right) inverse up to `t`
modulo the stage ideal, `B_s d0_s ≡ t·1`, then the ultralimit satisfies `B d0 = t·1` exactly over
`Λ` (**`ulim_leftInvUpToT`**, **`ulim_rightInvUpToT`**), so `d0` has an exact left inverse
`t⁻¹ B` over every `Λ`-algebra in which `t` is a unit (**`leftInv_of_upToT`**,
**`rightInv_of_upToT`**), e.g. `Λ_{(2)}`, whose residue field is `𝔽₂((t))`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open Matrix Filter PowerSeries
open scoped PowerSeries.WithPiTopology
open ZInQ.Manuscript.RC.Limits (Lambda ulimMat ulimMat_mul ulimMat_const ulimMat_sub
  ulim_eq_zero_of_mem ulimMat_apply stageIdeal stageIdeal_tendsToZero)

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m]

omit [Fintype n] [DecidableEq m] in
/-- **A left inverse up to `t` survives the ultralimit** (tex 4444–4448). Kind: PROVED. -/
theorem ulim_leftInvUpToT (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (d : ℕ → Matrix m n Lambda) (B : ℕ → Matrix n m Lambda)
    (h : ∀ᶠ s in (U : Filter ℕ), ∀ i j,
      (B s * d s - (X : Lambda) • (1 : Matrix n n Lambda)) i j ∈ stageIdeal s) :
    ulimMat U B * ulimMat U d = (X : Lambda) • (1 : Matrix n n Lambda) := by
  rw [← ulimMat_mul]
  have e : ulimMat U (fun s => B s * d s) - ulimMat U (fun _ => (X : Lambda) • (1 : Matrix n n
      Lambda)) = 0 := by
    rw [← ulimMat_sub]
    refine Matrix.ext fun i j => ?_
    rw [ulimMat_apply]
    exact ulim_eq_zero_of_mem stageIdeal_tendsToZero hU (h.mono fun s hs => hs i j)
  rw [ulimMat_const] at e
  exact sub_eq_zero.1 e

omit [Fintype m] [DecidableEq n] in
/-- **A right inverse up to `t` survives the ultralimit** (tex 4444–4448). Kind: PROVED. -/
theorem ulim_rightInvUpToT (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (d : ℕ → Matrix m n Lambda) (F : ℕ → Matrix n m Lambda)
    (h : ∀ᶠ s in (U : Filter ℕ), ∀ i j,
      (d s * F s - (X : Lambda) • (1 : Matrix m m Lambda)) i j ∈ stageIdeal s) :
    ulimMat U d * ulimMat U F = (X : Lambda) • (1 : Matrix m m Lambda) := by
  rw [← ulimMat_mul]
  have e : ulimMat U (fun s => d s * F s) - ulimMat U (fun _ => (X : Lambda) • (1 : Matrix m m
      Lambda)) = 0 := by
    rw [← ulimMat_sub]
    refine Matrix.ext fun i j => ?_
    rw [ulimMat_apply]
    exact ulim_eq_zero_of_mem stageIdeal_tendsToZero hU (h.mono fun s hs => hs i j)
  rw [ulimMat_const] at e
  exact sub_eq_zero.1 e

variable {R : Type*} [CommRing R] (φ : Lambda →+* R)

omit [Fintype m] [Fintype n] [DecidableEq m] in
/-- The image of `c • 1`. Kind: PROVED. -/
theorem map_smul_one (c : Lambda) :
    ((c • (1 : Matrix n n Lambda)).map φ) = φ c • (1 : Matrix n n R) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

omit [Fintype n] [DecidableEq m] in
/-- **Inverting `t`**: a left inverse up to `t` over `Λ` is an exact left inverse over any ring
in which `t` is a unit. Kind: PROVED. -/
theorem leftInv_of_upToT (hX : IsUnit (φ X)) {d : Matrix m n Lambda} {B : Matrix n m Lambda}
    (hB : B * d = (X : Lambda) • (1 : Matrix n n Lambda)) :
    ∃ L : Matrix n m R, L * d.map φ = 1 := by
  obtain ⟨u, hu⟩ := hX
  refine ⟨(↑u⁻¹ : R) • B.map φ, ?_⟩
  rw [Matrix.smul_mul, ← Matrix.map_mul, hB, map_smul_one, smul_smul, ← hu, Units.inv_mul,
    one_smul]

omit [Fintype m] [DecidableEq n] in
/-- **Inverting `t`**: a right inverse up to `t` over `Λ` is an exact right inverse over any ring
in which `t` is a unit. Kind: PROVED. -/
theorem rightInv_of_upToT (hX : IsUnit (φ X)) {d : Matrix m n Lambda} {F : Matrix n m Lambda}
    (hF : d * F = (X : Lambda) • (1 : Matrix m m Lambda)) :
    ∃ Rt : Matrix n m R, d.map φ * Rt = 1 := by
  obtain ⟨u, hu⟩ := hX
  refine ⟨(↑u⁻¹ : R) • F.map φ, ?_⟩
  rw [Matrix.mul_smul, ← Matrix.map_mul, hF, map_smul_one, smul_smul, ← hu, Units.inv_mul,
    one_smul]

end ZInQ.Contrib.OneProof.Ms3Eq35
