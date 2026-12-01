import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate5Universal
import ZInQKernel.Contrib.OneProof.ClearingLeaf.Actual

/-!
# The group-ring scalars `v_q` and the universal correction `η` of the clearing leaf

Manuscript `diophantine_zq.tex`, Lemma 8.10 (`ex:arith-common-coordinate`, tex 4196–4231, in
particular 4210–4224): over `R = 𝒪[G]`, `G = 𝔽₂^b`, the point factors `e_q` are units, the quotient
factors `l_q` satisfy `l_q / e_q² = 1 + 2 v_q` with `v_q ∈ R`, and the universal correction is
`η = ∏_{q ∈ Q} (1 + v_q (1 + g_q))`. (Not to be confused with the determinant unit `v_q` of
Lemma 9.7, tex 5428.)

The clearing leaf in its actual form (`ClearingLeaf.ActualAt`) carries a free family of scalars
`vq : ℕ → 𝒪[G]` and reads `η := etaOf F vq`. Here the scalars are the genuine ones:

* `vqG ℓ F q := vU ℓ F q 0` and `etaG ℓ F := etaU ℓ F (fun _ => 0)` (definitions; the universal
  objects of the common-coordinate lane, with the Frobenius lift of choice `0`);
* `inertiaElt_eq_inertiaGen` (PROVED): the clearing leaf's inertia element is the lane's `g_q`;
* `etaOf_vqG` (PROVED): the clearing leaf's correction at `vqG` is `etaG`;
* `lU_mul_eiU_sq_vqG` (PROVED): `l_q e_q⁻² = 1 + 2 v_q` in `𝒪[G]` (odd `q`);
* `evK_vqG` (PROVED): the value of `v_q` at the character `x` is the evaluated `v_q(x) = vF`
  (in `Frac 𝒪`, through `ι : Frac Λ → Frac 𝒪`; odd `q`);
* `evK_etaG` (PROVED): the value of `η` at `x` is `η_x = etaF`, the correction that the
  common-coordinate leaf's `hret` / `hnil` use;
* `etaG_lift_independent` (PROVED): `η` does not depend on the Frobenius lifts.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmer

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Determinant (OO SignGroup sgnChar signEval evK evK_apply)
open ZInQ.Contrib.OneProof.ClearingLeaf (inertiaElt etaOf)

/-- **The scalar `v_q = (l_q / e_q² − 1) / 2 ∈ 𝒪[G]`** of Lemma 8.10 (tex 4214–4220, 4310–4316),
with the Frobenius lift of choice `0`. Kind: definition. -/
def vqG (ℓ : ℕ) (F : Family) (q : ℕ) : MonoidAlgebra OO (SignGroup F.b) := vU ℓ F q 0

/-- **The universal correction `η = ∏_{q ∈ Q} (1 + v_q (1 + g_q)) ∈ 𝒪[G]`** of Lemma 8.10
(tex 4221–4224). Kind: definition. -/
def etaG (ℓ : ℕ) (F : Family) : MonoidAlgebra OO (SignGroup F.b) := etaU ℓ F fun _ => 0

/-- **The clearing leaf's inertia element is `g_q`** (tex 4283–4285). Kind: PROVED. -/
theorem inertiaElt_eq_inertiaGen (F : Family) (q : ℕ) : inertiaElt F q = inertiaGen F q := by
  unfold inertiaElt inertiaGen inertiaVec
  congr 1
  funext i
  congr 1
  funext j
  by_cases h : i = j
  · subst h; simp
  · simp [Ne.symm h, h]

/-- **The clearing leaf's correction at the genuine scalars is `η`** (tex 4221–4224).
Kind: PROVED. -/
theorem etaOf_vqG (ℓ : ℕ) (F : Family) : etaOf F (vqG ℓ F) = etaG ℓ F := by
  unfold etaOf etaG etaU vqG gU
  simp only [inertiaElt_eq_inertiaGen]

/-- **`l_q e_q⁻² = 1 + 2 v_q` in `𝒪[G]`** for odd `q` (tex 4214–4220). Kind: PROVED. -/
theorem lU_mul_eiU_sq_vqG (ℓ : ℕ) (F : Family) {q : ℕ} (hq : Odd q) :
    lU ℓ F q 0 * eiU ℓ F q 0 ^ 2 = 1 + 2 * vqG ℓ F q :=
  lU_mul_eiU_sq ℓ F hq 0

/-- **The value of `v_q` at the character `x` is `v_q(x)`** (tex 4219–4220): in `Frac 𝒪`,
`x(v_q) = ι(v_q(x))` for odd `q`. Kind: PROVED. -/
theorem evK_vqG (ℓ : ℕ) (F : Family) {q : ℕ} (hq : Odd q) (x : Addr F.b) :
    evK (sgnChar x) (vqG ℓ F q) = iotaO (vF ℓ F x q) := by
  set ψ : MonoidAlgebra OO (SignGroup F.b) →+* FractionRing OO := evK (sgnChar x) with hψ
  have he : ψ (eU ℓ F q 0) = iotaO (eF ℓ F x q) := by
    rw [hψ, evK_apply, signEval_eU, eF, iotaO_algebraMap]
  have hl : ψ (lU ℓ F q 0) = iotaO (lF ℓ F x q) := by
    rw [hψ, evK_apply, signEval_lU, lF, iotaO_algebraMap]
  have hei : ψ (eiU ℓ F q 0) = (iotaO (eF ℓ F x q))⁻¹ := by
    have h1 : ψ (eU ℓ F q 0) * ψ (eiU ℓ F q 0) = 1 := by
      rw [← map_mul, eiU, Ring.mul_inverse_cancel _ (isUnit_eU ℓ F q 0), map_one]
    rw [he] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have h := congrArg ψ (lU_mul_eiU_sq_vqG ℓ F hq)
  rw [map_mul, map_pow, map_add, map_one, map_mul, map_ofNat, hl, hei] at h
  have h' : iotaO (lF ℓ F x q) / iotaO (eF ℓ F x q) ^ 2 = 1 + 2 * ψ (vqG ℓ F q) := by
    rw [div_eq_mul_inv, ← inv_pow]; exact h
  rw [vF, map_div₀, map_sub, map_div₀, map_pow, map_one, map_ofNat, h']
  field_simp [two_ne_zero_fracO]
  ring

/-- **The value of `η` at the character `x` is `η_x`** (tex 4221–4231), for a family with odd
graph primes. Kind: PROVED (`eval_etaU`). -/
theorem evK_etaG (ℓ : ℕ) (F : Family) (hodd : ∀ q ∈ F.Q, Odd q) (x : Addr F.b) :
    evK (sgnChar x) (etaG ℓ F) = iotaO (etaF ℓ F x) := by
  rw [evK_apply]
  exact eval_etaU ℓ F hodd x

/-- **The clearing leaf's correction at the genuine scalars, evaluated at `x`, is `η_x`**
(tex 4221–4231). Kind: PROVED. -/
theorem evK_etaOf_vqG (ℓ : ℕ) (F : Family) (hodd : ∀ q ∈ F.Q, Odd q) (x : Addr F.b) :
    evK (sgnChar x) (etaOf F (vqG ℓ F)) = iotaO (etaF ℓ F x) := by
  rw [etaOf_vqG]
  exact evK_etaG ℓ F hodd x

/-- **`η` does not depend on the Frobenius lifts** (tex 4297–4306). Kind: PROVED. -/
theorem etaG_lift_independent (ℓ : ℕ) (F : Family) (hodd : ∀ q ∈ F.Q, Odd q)
    (c : ℕ → ZMod 2) : etaU ℓ F c = etaG ℓ F :=
  etaU_lift_independent ℓ F hodd c

end ZInQ.Contrib.OneProof.GenuineSelmer
