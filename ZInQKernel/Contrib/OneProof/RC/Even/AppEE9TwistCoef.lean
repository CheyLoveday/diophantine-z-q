import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerGal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCoeff

/-! # The coefficient identification: `T_k(χ_x) ≅ E^{(h_x)}[2^{k+1}]` as `G_S`-modules

For a binary family and a place set `S` through which every `χ_x` factors (`hfac`):
* `familySqrt_mem_KS`: `√h_x ∈ K_S` (Galois correspondence for `ℚ̄/ℚ`, `χ_x` trivial on `Gal(ℚ̄/K_S)`);
* `famSqrtKS`: the square root as an element of `K_S`; `quadChar_famSqrtKS`: its quadratic character on
  `G_S` is lane (c)'s `ellChi fam hfac x`;
* `sqrt_mem_KS`, `sqrtKS`, `quadChar_sqrtKS`: any root `s` of `h_x` lies in `K_S` and its quadratic character on `G_S` is
  `ellChi` (sign-invariance);
* **`twistTorsEquiv … s`**: `E_ℓ[2^n](K_S) ≃+ E_ℓ^{(h_x)}[2^n](K_S)` (the world's `qtwistTorsEquiv` at the GIVEN root `s`; the
  sign of `s` matters: `qtwist` at `−s` is `−1` times `qtwist` at `s`, so consumers pass the root used by the six-term
  comparison, e.g. the control map's Gauss-sum root), with
  **`twistTorsEquiv_smul`**: `e(χ_x(σ) · σP) = σ · e(P)` for `σ ∈ G_S` (the `χ_x`-twisted action goes to the
  natural action of the twist), and **`twistTorsEquiv_transition`**: it commutes with multiplication by `2`
  (the transitions `towerU` / `ellTau`).
-/

noncomputable section

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.Even.ExpStar

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance 2000] ksDecEq

variable {N : ℕ} (fam : BinaryFamily N) {S : Finset ℕ}
  (hfac : ∀ x, (resKS S).ker ≤ (familyChar Qbar fam x).ker) (x : Fin fam.b → ZMod 2)

/-- `σ ∈ G_ℚ` fixing `K_S` pointwise restricts to `1` on `K_S`. -/
theorem resKS_eq_one_of_fix (σ : Gal(Qbar/ℚ)) (hσ : σ ∈ (KS S).fixingSubgroup) : resKS S σ = 1 := by
  ext z
  rw [coe_resKS_apply, AlgEquiv.one_apply]
  exact hσ ⟨z, z.2⟩

include hfac in
/-- **`√h_x ∈ K_S`.** -/
theorem familySqrt_mem_KS : familySqrt Qbar fam x ∈ KS S := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (KS S), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hk := hfac x (MonoidHom.mem_ker.mpr (resKS_eq_one_of_fix σ hσ))
  rw [MonoidHom.mem_ker] at hk
  have h := quadChar_smul (familySqrt Qbar fam x) (familySqrt_sq Qbar fam x)
    (familySqrt_ne_zero Qbar fam x) σ
  change σ _ = ((familyChar Qbar fam x σ : ℤˣ) : ℤ) • _ at h
  rw [hk, Units.val_one, one_smul] at h
  exact h

/-- `√h_x` as an element of `K_S`. -/
def famSqrtKS : KS S := ⟨familySqrt Qbar fam x, familySqrt_mem_KS fam hfac x⟩

theorem famSqrtKS_sq : famSqrtKS fam hfac x ^ 2 = (((fam.h x : ℤ) : ℚ) : KS S) := by
  apply Subtype.ext
  change familySqrt Qbar fam x ^ 2 = _
  rw [familySqrt_sq]
  rfl

theorem famSqrtKS_ne_zero : famSqrtKS fam hfac x ≠ 0 := fun h =>
  familySqrt_ne_zero Qbar fam x (congrArg Subtype.val h)

/-- **The quadratic character of `√h_x` on `G_S` is `ellChi`.** -/
theorem quadChar_famSqrtKS :
    quadChar (famSqrtKS fam hfac x) (famSqrtKS_sq fam hfac x) (famSqrtKS_ne_zero fam hfac x) =
      ellChi fam hfac x := by
  ext1 σ
  obtain ⟨τ, rfl⟩ := surjective_resKS S σ
  rw [ellChi_resKS]
  have h := quadChar_smul (famSqrtKS fam hfac x) (famSqrtKS_sq fam hfac x)
    (famSqrtKS_ne_zero fam hfac x) (resKS S τ)
  have h' := congrArg Subtype.val h
  rw [coe_resKS_apply] at h'
  exact (quadChar_eq_of_smul (familySqrt Qbar fam x) (familySqrt_sq Qbar fam x)
    (familySqrt_ne_zero Qbar fam x) τ _ (by simpa [famSqrtKS] using h')).symm

variable (s : Qbar) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qbar)) (hs0 : s ≠ 0)

include hfac hs in
/-- **Any square root of `h_x` lies in `K_S`** (it is `±√h_x`). -/
theorem sqrt_mem_KS : s ∈ KS S := by
  have hf := familySqrt_mem_KS fam hfac x
  have h2 : (s - familySqrt Qbar fam x) * (s + familySqrt Qbar fam x) = 0 := by
    have := familySqrt_sq Qbar fam x
    linear_combination hs - this
  rcases mul_eq_zero.mp h2 with h | h
  · rw [sub_eq_zero.mp h]; exact hf
  · rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem hf

/-- The square root `s` as an element of `K_S`. -/
def sqrtKS : KS S := ⟨s, sqrt_mem_KS fam hfac x s hs⟩

theorem sqrtKS_sq : sqrtKS fam hfac x s hs ^ 2 = (((fam.h x : ℤ) : ℚ) : KS S) := by
  apply Subtype.ext
  change s ^ 2 = _
  rw [hs]
  rfl

include hs0 in
theorem sqrtKS_ne_zero : sqrtKS fam hfac x s hs ≠ 0 := fun h => hs0 (congrArg Subtype.val h)

/-- **The quadratic character of any root of `h_x` on `G_S` is `ellChi`** (sign-invariance). -/
theorem quadChar_sqrtKS :
    quadChar (sqrtKS fam hfac x s hs) (sqrtKS_sq fam hfac x s hs) (sqrtKS_ne_zero fam hfac x s hs hs0) =
      ellChi fam hfac x := by
  ext1 σ
  rw [← quadChar_famSqrtKS fam hfac x]
  refine quadChar_eq_of_sq_eq _ _ (famSqrtKS_sq fam hfac x) (famSqrtKS_ne_zero fam hfac x)
    (sqrtKS_sq fam hfac x s hs) (sqrtKS_ne_zero fam hfac x s hs hs0) ?_ σ
  rw [famSqrtKS_sq, sqrtKS_sq]

variable (ℓ : ℕ)

/-- **The twist on torsion at the root `s`**: `E_ℓ[2^n](K_S) ≃+ E_ℓ^{(h_x)}[2^n](K_S)`. -/
def twistTorsEquiv (n : ℕ) :
    ellTorsion (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (KS S) n ≃+ ellTorsion (ellE ℓ (fam.h x)) (KS S) n :=
  qtwistTorsEquiv (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ZInQ.Manuscript.PoleRC.curve_a₁
    ZInQ.Manuscript.PoleRC.curve_a₃ (sqrtKS fam hfac x s hs)
    (sqrtKS_sq fam hfac x s hs) (sqrtKS_ne_zero fam hfac x s hs hs0) n

/-- **Equivariance**: the `χ_x`-twisted action goes to the natural action of the twist. -/
theorem twistTorsEquiv_smul (n : ℕ) (σ : GS S) (P : ellTorsion (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (KS S) n) :
    twistTorsEquiv fam hfac x s hs hs0 ℓ n (((ellChi fam hfac x σ : ℤˣ) : ℤ) •
        ksGalTors S (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) n σ P) =
      ksGalTors S (ellE ℓ (fam.h x)) n σ (twistTorsEquiv fam hfac x s hs hs0 ℓ n P) := by
  apply Subtype.ext
  simp only [twistTorsEquiv, coe_qtwistTorsEquiv]
  rw [← quadChar_sqrtKS fam hfac x s hs hs0]
  exact (qtwistScale_smul (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ZInQ.Manuscript.PoleRC.curve_a₁
    ZInQ.Manuscript.PoleRC.curve_a₃ (sqrtKS fam hfac x s hs)
    (sqrtKS_sq fam hfac x s hs) (sqrtKS_ne_zero fam hfac x s hs hs0) σ (P : _)).symm

/-- **Compatibility with the transitions** (multiplication by `2`). -/
theorem twistTorsEquiv_transition (n : ℕ)
    (P : ellTorsion (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (KS S) (n + 1)) :
    twistTorsEquiv fam hfac x s hs hs0 ℓ n (ellTorsionTransition _ (KS S) n P) =
      ellTorsionTransition _ (KS S) n (twistTorsEquiv fam hfac x s hs hs0 ℓ (n + 1) P) := by
  apply Subtype.ext
  simp only [twistTorsEquiv, coe_qtwistTorsEquiv]
  exact map_nsmul _ 2 _

end ZInQ.Manuscript.RC.Even.AppE
