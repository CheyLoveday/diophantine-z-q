import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Core
import ZInQKernel.Contrib.CloudB3E1Torsion.KmLamUnit

/-!
# The unit identity of an address core

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194, in particular
4147–4152 and 4185–4194).

At an address with an unused prime the corrected limit coordinate of an address core is
`ũ_x = η_x u_rel`, with `u_rel` the end coordinate in the retained basis (`AddrCore.uTildeLim`,
`AddrCore.uRetLim`). This file proves `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×` for every core,
from the core's own data:

* the end coordinate in the retained basis is a `Λ`-unit times the end value of the limit chain
  (`retainedEndCoord_of_lamUnit`, with the change of model `kmCoordComparisonLamUnit`);
* (4.7) holds at every step of the limit chain at the leaf's values (`AddrCore.limV_h47`, from
  `ChainMat.chain_h47`), so the end value is the product formula `(∏_{p ∈ U_x} c_p) v₀`
  (`chainCoord_unusedAt`);
* `η_x ∏_{p ∈ U_x} c_p = ∏_{p ∈ U_x} p⁻⁴` (`AddrCore.etaF_mul_prod_chainFactor`, from `etaF_eq`;
  the signs are one, `chainSign_eq_one`), and `∏ p⁻⁴` is a `Λ`-unit
  (`lamUnitF_prod_unusedAt_inv_pow`);
* **`AddrCore.exists_unit_uTildeLim`**: hence `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×` when the
  chain is not empty.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open NumberField IsDedekindDomain IsLocalRing
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8 residualCohomologyAt)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective
  genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open scoped PowerSeries.WithPiTopology

/-- **`∏_{p ∈ U_x} p⁻⁴` is a `Λ`-unit** when the graph primes are odd primes (tex 4193:
"`q^{-4}` is one also"). Kind: PROVED. -/
theorem lamUnitF_prod_unusedAt_inv_pow {F : Family} {x : Addr F.b}
    (hprime : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) :
    LamUnitF (∏ p ∈ unusedAt F x, (p : FracLam)⁻¹ ^ 4) :=
  Finset.prod_induction _ LamUnitF (fun _ _ ha hb => ha.mul hb) lamUnitF_one fun p hp => by
    obtain ⟨hpr, hp2⟩ := hprime p (mem_unusedAt.mp hp).1
    exact (lamUnitF_qInv (hpr.odd_of_ne_two hp2)).pow 4

namespace AddrCore

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  (A : AddrCore C D F x Ψ U hU h28 hI)

/-- **(4.7) at every step of the limit chain of an address core** (tex 4157–4194, 4185–4193): at
the leaf's values, `l_{p_i} v_{i+1} = e_{p_i}² p_i⁻⁴ σ_i v_i` for the values `v = lim V` of the
core's chain and the signs `σ = chainSign` (`ChainMat.chain_h47`; as in
`CommonCoordinateLimitSTE.toChainValuesE`). Kind: PROVED. -/
theorem limV_h47 : ∀ i (hi : i < A.P.ps.length),
    quotientFactor ((frobMat C A.P.ps[i]).map zTwoToF) (A.P.ps[i] : FracLam)⁻¹
        (lamToF (zAt F x A.P.ps[i] : Lambda)) (lamToF ((zAt F x A.P.ps[i])⁻¹ : Lambdaˣ)) *
        A.pre.limV U hU A.hG (i + 1) =
      pointFactor (apE ℓ A.P.ps[i] : FracLam) (lamToF (zAt F x A.P.ps[i] : Lambda))
          (lamToF ((zAt F x A.P.ps[i])⁻¹ : Lambdaˣ)) ^ 2 *
        (A.P.ps[i] : FracLam)⁻¹ ^ 4 * ((chainSign A.pre.m0 A.pre.m1 A.pre.m2 i : ℤ) : FracLam) *
        A.pre.limV U hU A.hG i := fun i hi => by
  obtain ⟨hFr, hq, hqi, ha, hz, hzi⟩ := leafFrob_leafFrobΛ C F x A.P.hprime A.P.hps i hi
  have hmem : A.P.ps[i] ∈ unusedAt F x := by
    rw [← A.P.hps, List.mem_toFinset]
    exact List.getElem_mem hi
  have hpQ : A.P.ps[i] ∈ F.Q := (mem_unusedAt.mp hmem).1
  obtain ⟨hpr, hp2⟩ := A.P.hprime _ hpQ
  obtain ⟨hta, hde⟩ := leafFr_trace_det C hpr hp2 (A.hgood _ hpQ)
  have hp0 : (A.P.ps[i] : FracLam) ≠ 0 := natCast_ne_zero_F hpr.ne_zero
  have h := ChainMat.chain_h47 (fracChain A.pre.mats U)
    (fracChain_holds A.pre.mats hU _ _ (A.pre.mats_hs U A.hG)) i hi
    (by rw [hq, hqi]; exact mul_inv_cancel₀ hp0)
    (by rw [hFr, ha]; exact hta)
    (by rw [hFr, hq]; exact hde)
    (by
      rw [hFr, hq, hz, hzi]
      exact isUnit_iff_ne_zero.2 (leaf_det_twoPlaceBlock_ne_zero C F x hpr hp2 (A.hgood _ hpQ)))
  rw [hFr, hqi, hz, hzi, ha] at h
  exact h

/-- **`η_x` times the step factors of the chain is `∏ p⁻⁴`** (tex 4185–4194, 4221–4223): over the
unused primes, `(l_p/e_p²) · c_p = p⁻⁴` with `c_p = e_p² p⁻⁴ l_p⁻¹` (the signs are one).
Kind: PROVED. -/
theorem etaF_mul_prod_chainFactor :
    etaF ℓ F x * ∏ p ∈ unusedAt F x,
        chainFactor C F x A.P.ps (chainSign A.pre.m0 A.pre.m1 A.pre.m2) p =
      ∏ p ∈ unusedAt F x, (p : FracLam)⁻¹ ^ 4 := by
  have key : ∀ a b c : FracLam, a ≠ 0 → b ≠ 0 → a / b ^ 2 * (1 * b ^ 2 * c * a⁻¹) = c := by
    intro a b c ha hb
    calc a / b ^ 2 * (1 * b ^ 2 * c * a⁻¹) = (a * a⁻¹) * (b ^ 2 * (b ^ 2)⁻¹) * c := by ring
      _ = c := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ (pow_ne_zero 2 hb), one_mul, one_mul]
  rw [etaF_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpQ : p ∈ F.Q := (mem_unusedAt.mp hp).1
  obtain ⟨hpr, hp2⟩ := A.P.hprime p hpQ
  have hpo : Odd p := hpr.odd_of_ne_two hp2
  obtain ⟨ha, hd⟩ := leafFr_trace_det C hpr hp2 (A.hgood p hpQ)
  have hl : quotientFactor ((frobMat C p).map zTwoToF) (p : FracLam)⁻¹
      (lamToF (zAt F x p : Lambda)) (lamToF ((zAt F x p)⁻¹ : Lambdaˣ)) = lF ℓ F x p := by
    rw [quotientFactor_eq_quotPoly _ _ _ ha hd, ← lF_eq_quotPoly hpo]
  rw [chainFactor, chainSign_eq_one, Units.val_one, Int.cast_one, hl, ← eF_eq_pointFactor]
  exact key _ _ _ (lF_ne_zero ℓ F x hpo) (eF_ne_zero ℓ F x p)

/-- **The unit identity of an address core** (tex 4147–4152, 4185–4194): when the chain is not
empty, `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×`; here `ε_x` is the change-of-model unit of the
retained basis times `∏_{p ∈ U_x} p⁻⁴`. Kind: PROVED. -/
theorem exists_unit_uTildeLim (hne : A.P.ps ≠ []) :
    ∃ ε : Lambdaˣ, A.uTildeLim =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * A.uPrimLim := by
  obtain ⟨ε₁, h₁⟩ : ∃ ε : Lambdaˣ,
      retainedEndCoord (Cx := stagedCx A.P) (Ex := stagedSw A.P) A.Gs
          (fun s h => (A.pre.gs s h).toChainM h28 hI genuineCochainsInjective_proved) A.RM
          A.pre.bw A.pre.μ hU A.hG (leafFrobΛ C F x A.P.ps) (A.pre.mats_hs U A.hG) A.σB =
        lamToF (ε : Lambda) * A.pre.limV U hU A.hG A.P.ps.length :=
    retainedEndCoord_of_lamUnit _ _ A.RM _ _ hU A.hG _ _
      ZInQ.Contrib.CloudB3E1Torsion.kmCoordComparisonLamUnit A.σB
  obtain ⟨ε₂, h₂⟩ := lamUnitF_prod_unusedAt_inv_pow (x := x) A.P.hprime
  have hend := chainCoord_unusedAt C F x A.P.hprime A.hgood A.P.ps A.P.hnd A.P.hps
    (A.pre.limV U hU A.hG) (chainSign A.pre.m0 A.pre.m1 A.pre.m2) A.limV_h47
  have e : A.uTildeLim = A.uRetLim := by
    unfold uTildeLim
    split
    · exact absurd ‹_› hne
    · rfl
  have hRet : A.uRetLim =
      etaF ℓ F x * (lamToF (ε₁ : Lambda) * A.pre.limV U hU A.hG A.P.ps.length) := by
    rw [← h₁]
    rfl
  have hreassoc : ∀ a b c d : FracLam, a * (b * (c * d)) = b * ((a * c) * d) := fun a b c d => by
    ring
  refine ⟨ε₁ * ε₂, ?_⟩
  rw [e, hRet, ← hend, chainCoord, uPrimLim, hreassoc, A.etaF_mul_prod_chainFactor, h₂,
    Units.val_mul, map_mul]
  ring

end AddrCore

end ZInQ.Contrib.OneProof.Ms4Final
