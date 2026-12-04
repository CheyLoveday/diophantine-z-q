import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainView

/-!
# The product step at a chain view: `η_x` times the end value is a `Λ`-unit times `u_prim`

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194, in particular
4147–4152 and 4185–4194).

As the hε edition's `AddrCore.exists_unit_uTildeLim`, on the class-level chain of a chain view:
(4.7) at every step (`ChainView.h47`, derived) gives the end value as the product formula
`(∏_{p ∈ U_x} c_p) v₀` (`chainCoord_unusedAt`), and `η_x ∏_{p ∈ U_x} c_p = ∏_{p ∈ U_x} p⁻⁴`, a
`Λ`-unit (the signs are one).

* `lamUnitF_prod_unusedAt_inv_pow'` (PROVED): `∏_{p ∈ U_x} p⁻⁴` is a `Λ`-unit;
* `ChainView.etaF_mul_prod_chainFactor` (PROVED);
* **`ChainView.exists_unit_end`** (PROVED): `η_x · v_n = ε · u_prim` with `ε ∈ Λ^×`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Central
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf

/-- **`∏_{p ∈ U_x} p⁻⁴` is a `Λ`-unit** when the graph primes are odd primes (tex 4193). PROVED. -/
theorem lamUnitF_prod_unusedAt_inv_pow' {F : Family} {x : Addr F.b}
    (hprime : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) :
    LamUnitF (∏ p ∈ unusedAt F x, (p : FracLam)⁻¹ ^ 4) :=
  Finset.prod_induction _ LamUnitF (fun _ _ ha hb => ha.mul hb) lamUnitF_one fun p hp => by
    obtain ⟨hpr, hp2⟩ := hprime p (mem_unusedAt.mp hp).1
    exact (lamUnitF_qInv (hpr.odd_of_ne_two hp2)).pow 4

namespace ChainData

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {F : Family}
  {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (V : ChainData C F x U hU)

/-- **`η_x` times the step factors of the chain is `∏ p⁻⁴`** (tex 4185–4194, 4221–4223). PROVED. -/
theorem etaF_mul_prod_chainFactor :
    etaF ℓ F x * ∏ p ∈ unusedAt F x,
        chainFactor C F x V.ps (chainSign V.m0 V.m1 V.m2) p =
      ∏ p ∈ unusedAt F x, (p : FracLam)⁻¹ ^ 4 := by
  have key : ∀ a b c : FracLam, a ≠ 0 → b ≠ 0 → a / b ^ 2 * (1 * b ^ 2 * c * a⁻¹) = c := by
    intro a b c ha hb
    calc a / b ^ 2 * (1 * b ^ 2 * c * a⁻¹) = (a * a⁻¹) * (b ^ 2 * (b ^ 2)⁻¹) * c := by ring
      _ = c := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ (pow_ne_zero 2 hb), one_mul, one_mul]
  rw [etaF_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpQ : p ∈ F.Q := (mem_unusedAt.mp hp).1
  obtain ⟨hpr, hp2⟩ := V.hprime p hpQ
  have hpo : Odd p := hpr.odd_of_ne_two hp2
  obtain ⟨ha, hd⟩ := leafFr_trace_det C hpr hp2 (V.hgood p hpQ)
  have hl : quotientFactor ((frobMat C p).map zTwoToF) (p : FracLam)⁻¹
      (lamToF (zAt F x p : Lambda)) (lamToF ((zAt F x p)⁻¹ : Lambdaˣ)) = lF ℓ F x p := by
    rw [quotientFactor_eq_quotPoly _ _ _ ha hd, ← lF_eq_quotPoly hpo]
  rw [chainFactor, chainSign_eq_one, Units.val_one, Int.cast_one, hl, ← eF_eq_pointFactor]
  exact key _ _ _ (lF_ne_zero ℓ F x hpo) (eF_ne_zero ℓ F x p)

/-- **The product step at a chain view** (tex 4147–4152, 4185–4194): `η_x · v_n = ε · u_prim`
with `ε = ∏_{p ∈ U_x} p⁻⁴ ∈ Λ^×`. PROVED. -/
theorem exists_unit_end :
    ∃ ε : Lambdaˣ, etaF ℓ F x * V.vals V.ps.length = lamToF (ε : Lambda) * V.uPrim := by
  obtain ⟨ε, hε⟩ := lamUnitF_prod_unusedAt_inv_pow' (x := x) V.hprime
  have hend := chainCoord_unusedAt C F x V.hprime V.hgood V.ps V.hnd V.hps V.vals
    (chainSign V.m0 V.m1 V.m2) V.h47
  refine ⟨ε, ?_⟩
  rw [← hend, chainCoord, ← mul_assoc, V.etaF_mul_prod_chainFactor, hε]
  rfl

end ChainData

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
