import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature
import ZInQKernel.Contrib.OneProof.K16AppEUnusedAlgebra
import ZInQKernel.Contrib.OneProof.K16AppEUnusedTwist
import Mathlib

/-!
# K16 / App E central calibration, the (U)-core

At a prime `q ≠ 2` of good reduction of an integral Weierstrass model `W`, the `2`-primary part of
`E(ℚ_q)` (with `E = W ⊗ ℚ_q`) has length `v₂ #Ẽ(𝔽_q)`:
`Nat.log 2 #E(ℚ_q){2} = v₂(N_q)`, where `N_q = ellReductionCount W q`.

* `MilneEC2Cor42bLocal`: the literature node, as printed, for an elliptic curve `E` over
  `K = ℚ_q` with good reduction (Mathlib's `HasGoodReduction ℤ_[q]`, a minimal equation whose
  discriminant is a unit) and `m` prime to the residue characteristic: `E(K)_m ≃ Ẽ(k)_m`.
  `MilneEC2Cor42b W q` is that node for `E = W ⊗ ℚ_q`. Both are used only as hypotheses.
* Our own PROVED step (`hasGoodReduction_padic`, `reduction_padic_eq`,
  `milne_torsion_iso_of_good`): an integral model `W` with `q ∤ Δ` is integral and minimal over
  `ℤ_q` with `v_q(Δ) = 0`, so `W ⊗ ℚ_q` has good reduction; its reduction is `W mod q` (through the
  residue field isomorphism `ℤ_q/(q) ≃ 𝔽_q`), so the node gives `E(ℚ_q)[m] ≃ (W mod q)[m]`.
* `ellLocalTors_eq_of_good` (PROVED from the node, at `m = 2ⁿ`): the (U)-core.
  `ellLocalTors_eq_of_good_decEq` restates it for any `DecidableEq ℚ_[q]` instance.
* `unused_core`, `unused_core_twistZ`: the (U)-core for the twisted model.

The point groups over `ℚ_[q]` and over the residue field use the classical decidable equality
(`open Classical`, as in the consumer). No instances are declared.
-/

universe u

noncomputable section

open Classical

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Manuscript.RC.Even

/-! ## The literature node -/

/-- **Milne, *Elliptic Curves*, 2nd ed., World Scientific, Corollary 4.2(b), p. 64, with
Remark 4.3, p. 65** (read from the pages):

* p. 64: "COROLLARY 4.2 Let m be an integer prime to p. (a) The map P ↦ mP: E¹(ℚ_p) → E¹(ℚ_p) is a
  bijection. (b) If E has good reduction, then the reduction map E(ℚ_p) → Ē(𝔽_p) is an isomorphism
  on points killed by m, i.e., E(ℚ_p)_m ≃ Ē(𝔽_p)_m."
* p. 65: "REMARK 4.3 Implicitly, we have assumed that p ≠ 2, 3. By working with the full
  Weierstrass equation, it is possible to avoid that assumption. … In particular, if E has good
  reduction and m is prime to the residue characteristic, then E(K)_m ≃ Ẽ(k)_m."

"Good reduction" refers to a minimal equation (pp. 59–60); an integral model whose discriminant is
a `q`-unit is minimal at `q`. Here `K = ℚ_q`, `k` is the residue field of `ℤ_q`, good reduction is
Mathlib's `HasGoodReduction ℤ_[q]` (a minimal equation whose discriminant has valuation `1`), `Ẽ`
is its `reduction`, and `m` ranges over the natural numbers prime to `q` (the residue
characteristic). Only the existence of an additive isomorphism `E(K)_m ≃ Ẽ(k)_m` is recorded;
the printed statement says that the reduction map is one. -/
def MilneEC2Cor42bLocal (q : ℕ) [Fact q.Prime] (E : WeierstrassCurve ℚ_[q]) : Prop :=
  ∀ h : E.HasGoodReduction ℤ_[q], ∀ m : ℕ, m.Coprime q →
    Nonempty (Submodule.torsionBy ℤ E.toAffine.Point (m : ℤ) ≃+
      Submodule.torsionBy ℤ
        (haveI := h.toIsMinimal; E.reduction ℤ_[q]).toAffine.Point (m : ℤ))

/-- **The literature node at the integral model `W` and the prime `q`**: Milne's Corollary 4.2(b)
with Remark 4.3 (see `MilneEC2Cor42bLocal`, which carries the verbatim quotes) for
`E = W ⊗ ℚ_q`. -/
def MilneEC2Cor42b (W : WeierstrassCurve ℤ) (q : ℕ) : Prop :=
  ∀ [Fact q.Prime],
    MilneEC2Cor42bLocal q (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q])

/-! ## Good reduction of an integral model with unit discriminant (PROVED) -/

section Bridge

variable (W : WeierstrassCurve ℤ) (q : ℕ) [Fact q.Prime]

/-- `W ⊗ ℚ_q` is the base change of `W ⊗ ℤ_q`. -/
theorem baseChange_padic_eq :
    (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
        WeierstrassCurve ℚ_[q]) =
      (W.map (algebraMap ℤ ℤ_[q])).map (algebraMap ℤ_[q] ℚ_[q]) := by
  simp only [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_map]
  congr 1

/-- `W ⊗ ℚ_q` is integral over `ℤ_q`. -/
theorem isIntegral_padic :
    WeierstrassCurve.IsIntegral ℤ_[q]
      (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
        WeierstrassCurve ℚ_[q]) :=
  ⟨⟨_, baseChange_padic_eq W q⟩⟩

/-- The integral model of `W ⊗ ℚ_q` over `ℤ_q` is `W ⊗ ℤ_q`. -/
theorem integralModel_padic_eq
    [h : WeierstrassCurve.IsIntegral ℤ_[q]
      (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
        WeierstrassCurve ℚ_[q])] :
    WeierstrassCurve.integralModel ℤ_[q]
        (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
          WeierstrassCurve ℚ_[q]) =
      W.map (algebraMap ℤ ℤ_[q]) := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[q] ℚ_[q])
  exact (WeierstrassCurve.baseChange_integralModel_eq ℤ_[q] _).trans (baseChange_padic_eq W q)

/-- If `q ∤ Δ`, the discriminant of `W ⊗ ℚ_q` has `q`-adic valuation `1` (i.e. `v_q(Δ) = 0`). -/
theorem valuation_Δ_padic_eq_one (hgood : ¬ (q : ℤ) ∣ W.Δ) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[q]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[q])
        (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
          WeierstrassCurve ℚ_[q]).Δ = 1 := by
  rw [baseChange_padic_eq, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, algebraMap_int_eq,
    eq_intCast]
  refine le_antisymm (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _)
    (not_lt.1 fun hlt => hgood ?_)
  have hmem := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).1 hlt
  have hnu : ((W.Δ : ℤ) : ℤ_[q]) ∈ nonunits ℤ_[q] := hmem
  exact (PadicInt.norm_int_lt_one_iff_dvd _).1 (PadicInt.mem_nonunits.1 hnu)

/-- If `q ∤ Δ`, `W ⊗ ℚ_q` is a minimal equation over `ℤ_q`. -/
theorem isMinimal_padic (hgood : ¬ (q : ℤ) ∣ W.Δ) :
    WeierstrassCurve.IsMinimal ℤ_[q]
      (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
        WeierstrassCurve ℚ_[q]) := by
  have hI := isIntegral_padic W q
  refine ⟨⟨?_, ?_⟩⟩
  · simpa using hI
  · intro C _ _
    beta_reduce
    rw [← Subtype.coe_le_coe, one_smul,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[q]
        (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
          WeierstrassCurve ℚ_[q]),
      valuation_Δ_padic_eq_one W q hgood]
    exact (WeierstrassCurve.valuation_Δ_aux ℤ_[q] (C • _)).2

/-- **An integral model with `q ∤ Δ` has good reduction at `q`** (PROVED). -/
theorem hasGoodReduction_padic (hgood : ¬ (q : ℤ) ∣ W.Δ) :
    WeierstrassCurve.HasGoodReduction ℤ_[q]
      (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
        WeierstrassCurve ℚ_[q]) :=
  { toIsMinimal := isMinimal_padic W q hgood
    goodReduction := valuation_Δ_padic_eq_one W q hgood }

/-- **The reduction of `W ⊗ ℚ_q` is `W` reduced modulo the maximal ideal of `ℤ_q`** (PROVED). -/
theorem reduction_padic_eq
    [h : WeierstrassCurve.IsMinimal ℤ_[q]
      (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
        WeierstrassCurve ℚ_[q])] :
    WeierstrassCurve.reduction ℤ_[q]
        (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q] :
          WeierstrassCurve ℚ_[q]) =
      W.map ((IsLocalRing.residue ℤ_[q]).comp (algebraMap ℤ ℤ_[q])) := by
  unfold WeierstrassCurve.reduction
  rw [integralModel_padic_eq, WeierstrassCurve.map_map]

/-- **The points of `W` over the residue field of `ℤ_q` and over `𝔽_q` agree** (PROVED), through
the residue field isomorphism `PadicInt.residueField`. -/
theorem points_residue_equiv :
    Nonempty ((W.map ((IsLocalRing.residue ℤ_[q]).comp (algebraMap ℤ ℤ_[q]))).toAffine.Point ≃+
      (W.map (Int.castRingHom (ZMod q))).toAffine.Point) := by
  have h1 : W.map ((IsLocalRing.residue ℤ_[q]).comp (algebraMap ℤ ℤ_[q])) =
      WeierstrassCurve.Affine.baseChange W (IsLocalRing.ResidueField ℤ_[q]) := by
    simp only [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange]
    congr 1
  have h2 : W.map (Int.castRingHom (ZMod q)) = WeierstrassCurve.Affine.baseChange W (ZMod q) := by
    simp only [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange]
    congr 1
  rw [h1, h2]
  let f : IsLocalRing.ResidueField ℤ_[q] →ₐ[ℤ] ZMod q :=
    (PadicInt.residueField (p := q)).toRingHom.toIntAlgHom
  let g : ZMod q →ₐ[ℤ] IsLocalRing.ResidueField ℤ_[q] :=
    (PadicInt.residueField (p := q)).symm.toRingHom.toIntAlgHom
  have hgf : g.comp f = AlgHom.id ℤ _ :=
    AlgHom.ext fun x => (PadicInt.residueField (p := q)).symm_apply_apply x
  have hfg : f.comp g = AlgHom.id ℤ _ :=
    AlgHom.ext fun x => (PadicInt.residueField (p := q)).apply_symm_apply x
  refine ⟨AddMonoidHom.toAddEquiv (WeierstrassCurve.Affine.Point.map (W' := W) f)
    (WeierstrassCurve.Affine.Point.map (W' := W) g) ?_ ?_⟩
  · refine AddMonoidHom.ext fun P => ?_
    rw [AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hgf]
    cases P <;> rfl
  · refine AddMonoidHom.ext fun P => ?_
    rw [AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hfg]
    cases P <;> rfl

/-- **The node applied to an integral model with `q ∤ Δ`** (PROVED from `MilneEC2Cor42b`): for
`m` prime to `q`, `E(ℚ_q)[m] ≃ (W mod q)[m]`. -/
theorem milne_torsion_iso_of_good (hgood : ¬ (q : ℤ) ∣ W.Δ) (hM : MilneEC2Cor42b W q) (m : ℕ)
    (hm : m.Coprime q) :
    Nonempty (Submodule.torsionBy ℤ
        (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q]).Point (m : ℤ) ≃+
      Submodule.torsionBy ℤ (W.map (Int.castRingHom (ZMod q))).toAffine.Point (m : ℤ)) := by
  have hG := hasGoodReduction_padic W q hgood
  obtain ⟨e1⟩ := hM hG m hm
  obtain ⟨e2⟩ := points_residue_equiv W q
  have hred := reduction_padic_eq W q (h := hG.toIsMinimal)
  rw [hred] at e1
  exact ⟨e1.trans (torsionByAddEquiv e2 (m : ℤ))⟩

end Bridge

/-! ## The (U)-core (PROVED from the node) -/

/-- **The (U)-core** (PROVED from `MilneEC2Cor42b`): at a prime `q ≠ 2` with `q ∤ Δ`, the
`2`-primary component of `E(ℚ_q)` has `2 ^ v₂(N_q)` elements, so its length is `v₂(N_q)`. -/
theorem ellLocalTors_eq_of_good (W : WeierstrassCurve ℤ) (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
    (hgood : ¬ (q : ℤ) ∣ W.Δ) (hM : MilneEC2Cor42b W q) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q]).Point 2)) =
      padicValNat 2 (ellReductionCount W q) := by
  have hNZ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hFin : Finite (W.map (Int.castRingHom (ZMod q))).toAffine.Point :=
    finite_point_of_finite _
  have hcop : ∀ n : ℕ, (2 ^ n).Coprime q := fun n =>
    Nat.Coprime.pow_left n ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hq2))
  have h : ∀ n : ℕ, Nonempty
      ({x : (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q]).Point |
          2 ^ n • x = 0} ≃
        {y : (W.map (Int.castRingHom (ZMod q))).toAffine.Point | 2 ^ n • y = 0}) := by
    intro n
    obtain ⟨e⟩ := milne_torsion_iso_of_good W q hgood hM (2 ^ n) (hcop n)
    exact ⟨(torsionByNatEquiv _ (2 ^ n)).symm.trans (e.toEquiv.trans (torsionByNatEquiv _ _))⟩
  rw [card_primaryComponent_of_torsion_equiv 2 h, Nat.log_pow (by norm_num),
    Nat.factorization_def _ Nat.prime_two]
  rfl

/-- **The (U)-core for an arbitrary `DecidableEq ℚ_[q]` instance** (PROVED): decidable equality
is a subsingleton, so the statement does not depend on the instance. -/
theorem ellLocalTors_eq_of_good_decEq (W : WeierstrassCurve ℤ) (q : ℕ) [Fact q.Prime]
    [inst : DecidableEq ℚ_[q]] (hq2 : q ≠ 2) (hgood : ¬ (q : ℤ) ∣ W.Δ)
    (hM : MilneEC2Cor42b W q) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange (W.map (Int.castRingHom ℚ)) ℚ_[q]).Point 2)) =
      padicValNat 2 (ellReductionCount W q) := by
  have hinst : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hinst
  exact ellLocalTors_eq_of_good W q hq2 hgood hM

/-! ## The twisted model -/

/-- **The (U)-core for the twisted model** (PROVED from the node). -/
theorem unused_core (c : ℤ) (q : ℕ) [Fact q.Prime] (hq6 : ¬ q ∣ 6) (hc : ¬ (q : ℤ) ∣ c)
    (hM : MilneEC2Cor42b (ecurveTwistInt c) q) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange ((ecurveTwistInt c).map (Int.castRingHom ℚ))
        ℚ_[q]).Point 2)) =
      padicValNat 2 (ellReductionCount (ecurveTwistInt c) q) :=
  ellLocalTors_eq_of_good _ q (by rintro rfl; exact hq6 (by norm_num))
    (ecurveTwistInt_good Fact.out hq6 hc) hM

/-- **The (U)-core for the literal model `[0, 2ℓh, 0, −3ℓ²h², 0]`** (PROVED from the node). -/
theorem unused_core_twistZ (ℓ : ℕ) (h : ℤ) (q : ℕ) [Fact q.Prime] (hq6 : ¬ q ∣ 6)
    (hc : ¬ (q : ℤ) ∣ ℓ * h)
    (hM : MilneEC2Cor42b ⟨0, 2 * ℓ * h, 0, -3 * (ℓ : ℤ) ^ 2 * h ^ 2, 0⟩ q) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange
        ((⟨0, 2 * ℓ * h, 0, -3 * (ℓ : ℤ) ^ 2 * h ^ 2, 0⟩ : WeierstrassCurve ℤ).map
          (Int.castRingHom ℚ)) ℚ_[q]).Point 2)) =
      padicValNat 2 (ellReductionCount ⟨0, 2 * ℓ * h, 0, -3 * (ℓ : ℤ) ^ 2 * h ^ 2, 0⟩ q) := by
  rw [← ecurveTwistInt_eq] at hM ⊢
  exact unused_core _ q hq6 hc hM

end ZInQ.Contrib.K16LocalCone
