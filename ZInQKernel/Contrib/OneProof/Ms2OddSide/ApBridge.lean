import ZInQKernel.Contrib.OneProof.Ms2OddSide.Level
import ZInQKernel.Contrib.OneProof.MsThetaCM.ApModDischarge
import ZInQKernel.Contrib.OneProof.MsO6.Assembly

/-!
# The Hecke eigenvalue of the odd stage is `a_q(E_ℓ)`: the bridge of (O.6)

Manuscript `diophantine_zq.tex`, Proposition F.2 (the Hecke behaviour of `P_M`: the quotient
intertwines `T_p` with `[a_p(E)]`), the recurrence (O.6) (tex 9080–9098) and the congruence
`a_q ≡ q + 1 (mod 4)` of the full two-torsion family (tex 9585, 9593).

The eigenvalue of an odd stage is the eigenvalue of its Hecke packets. In the refined theta-side
leaves `MsThetaCM.ThetaLeavesE` the packets are stated at `a_q(E_ℓ)` (`aqE`), so the faithful
theta side built from them has `ap = aqE ℓ` by definition. The two fields of
`ThetaSideFaithful.ApBridge` are proved for every faithful theta side with that eigenvalue:

* `good_model` (a good prime of a stage does not divide `3ℓ`): every prime of `3ℓ` divides the
  level `N` (`Ms2OddSide.three_ell_dvd_level`), hence lies in the stage support (the primes of
  `2 m N ℓ₀`);
* `trace` (`a_q = q + 1 - #E_ℓ(𝔽_q)` at good `q`): at a prime `q ∤ 6ℓ` the model is good, the
  coefficient of `L(E_ℓ, s)` is `q + 1 - #Ẽ(𝔽_q)` (`MsThetaCM.aqE_of_goodAt`), and the reduction is
  the reduction of the integral model into `ℤ/q` (`MsThetaCM.reduction_Ecurve`,
  `MsThetaCM.card_point_map_eq`).

Results:
* `aqE_eq_frobTrace` (PROVED): `a_q(E_ℓ) = q + 1 - #E_ℓ(𝔽_q)` at every prime `q ∤ 6ℓ`;
* `good_not_dvd_three_ell` (PROVED): the field `good_model`;
* `apBridge_of_ap_eq` (PROVED): `ApBridge Φ` whenever `Φ.ap = aqE ℓ` (`ℓ` admissible,
  `ModularNewform`);
* `apBridge_thetaLeavesE` (PROVED): `ApBridge` at the theta side of the refined leaves;
* `ap_mod_thetaLeavesE` (PROVED): the field `ap_mod` of `O6Leaves` there.

Kinds: PROVED, from `ModularNewform` and `Adm ℓ`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ThetaBound MsThetaCM
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose AtkinPin

/-- **`a_q(E_ℓ) = q + 1 - #E_ℓ(𝔽_q)`** at a prime `q` at which the model `E_ℓ` is good
(PROVED). -/
theorem aqE_eq_frobTrace_of_goodAt {ℓ q : ℕ} (hq : q.Prime)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) q) : aqE ℓ q = MsO6.frobTrace ℓ q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, rfl⟩ := ZInQ.Literature.exists_natGenerator_eq q
  rw [aqE_of_goodAt ℓ v hgood]
  unfold MsO6.frobTrace
  congr 2
  have hcard := ZInQ.Literature.natCard_residueField v
  have := GlueSweep.Ana.hasGoodReduction_of_goodAt v hgood
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq.ne_zero)
  let : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := Fintype.ofFinite _
  have hcard' : Fintype.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      natGenerator v := by rw [Fintype.card_eq_nat_card, hcard]
  have : CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) (natGenerator v) :=
    charP_of_card_eq_prime hcard'
  unfold reducedCard
  rw [reduction_Ecurve, ← card_point_map_eq (ZMod.ringEquiv _ hcard')]

/-- At a prime `q ∤ 6ℓ` the model `E_ℓ` is good (PROVED). -/
theorem goodAt_of_not_dvd {ℓ q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : ¬ q ∣ 3 * ℓ) :
    Nonvanishing.GoodAt (Ecurve ℓ) q := by
  refine Nonvanishing.goodAt_curve hq fun hz => ?_
  have hd : q ∣ 6 * ℓ := by exact_mod_cast hz
  have hd' : q ∣ 2 * (3 * ℓ) := by rw [← mul_assoc]; exact hd
  rcases hq.dvd_mul.mp hd' with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 h

/-- **`a_q(E_ℓ) = q + 1 - #E_ℓ(𝔽_q)` at every prime `q` with `q ≠ 2`, `q ∤ 3ℓ`** (PROVED). -/
theorem aqE_eq_frobTrace {ℓ q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : ¬ q ∣ 3 * ℓ) :
    aqE ℓ q = MsO6.frobTrace ℓ q :=
  aqE_eq_frobTrace_of_goodAt hq (goodAt_of_not_dvd hq h2 h3)

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]

/-- **A good prime of an actual stage does not divide `3ℓ`** (PROVED, `ℓ` admissible, from
`ModularNewform`): the field `good_model` of `ApBridge`. -/
theorem good_not_dvd_three_ell (hMN : ModularNewform) (hadm : Adm ℓ)
    (Φ : ThetaSideFaithful I s) (θ q : ℕ) (hq : ThetaSideFaithful.Good Φ.o6Supp θ q) :
    ¬ q ∣ 3 * ℓ := by
  intro h3
  apply hq.2
  show q ∈ (Φ.stage θ).weights.support
  rw [MsOddModel.actualStages_mem_support I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr)
    (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations θ q hq.1]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (three_ell_dvd_level hMN hadm q hq.1 h3) _) _

/-- **`ApBridge` for every faithful theta side with the eigenvalue of `E_ℓ`** (PROVED, `ℓ`
admissible, from `ModularNewform`). -/
theorem apBridge_of_ap_eq (hMN : ModularNewform) (hadm : Adm ℓ) (Φ : ThetaSideFaithful I s)
    (hap : Φ.ap = aqE ℓ) : Φ.ApBridge where
  good_model := good_not_dvd_three_ell hMN hadm Φ
  trace := fun θ q hq => by
    rw [hap]
    exact aqE_eq_frobTrace hq.1 (fun h => hq.2 (h ▸ Φ.two_mem_o6Supp θ))
      (good_not_dvd_three_ell hMN hadm Φ θ q hq)

/-- **`ApBridge` at the theta side of the refined leaves** (PROVED): the packets of
`ThetaLeavesE` are stated at `a_q(E_ℓ)`. -/
theorem apBridge_thetaLeavesE {P : Prints} {hM : PrintsAnalytic.ModularNewform} {hℓ : 0 < ℓ}
    {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (hadm : Adm ℓ) (Λ : ThetaLeavesE P hM hℓ I s hr sel) :
    Λ.toThetaLeaves.toFaithful.ApBridge :=
  apBridge_of_ap_eq hM hadm _ Λ.toFaithful_ap

/-- **The field `ap_mod` of `O6Leaves` at the refined leaves** (PROVED): `a_q ≡ q + 1 (mod 4)`
at every good prime of every actual stage. -/
theorem ap_mod_thetaLeavesE {P : Prints} {hM : PrintsAnalytic.ModularNewform} {hℓ : 0 < ℓ}
    {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (hadm : Adm ℓ) (Λ : ThetaLeavesE P hM hℓ I s hr sel) (θ q : ℕ)
    (hq : ThetaSideFaithful.Good Λ.toThetaLeaves.toFaithful.o6Supp θ q) :
    Λ.toThetaLeaves.toFaithful.ap q ≡ q + 1 [ZMOD 4] :=
  Λ.toThetaLeaves.toFaithful.ap_mod_of_bridge (apBridge_thetaLeavesE hadm Λ) θ q hq

end ZInQ.Manuscript.RC.Ms2OddSide
