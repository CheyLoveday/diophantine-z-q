import ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Consumers
import ZInQKernel.Contrib.OneProof.Ms2Final.W2AppF

/-!
# (F.3) on the intrinsic odd filter with the partitionability of the fixed support

Manuscript `diophantine_zq.tex`, Proposition `ex:app-rough-companion` (tex 10055–10147): "Fix `E`
and the finitely many prepared even sources, local types and unit seeds used for (3.3). There are
constants `A, C_E`, fixed before `h` … Let `h` be positive squarefree in the prepared odd-sign
unit filter containing `1`, prime to its fixed support … There is a negative odd fundamental
discriminant `k'` … for which `hk'` is partitionable in the sense of
Definition `ex:sec7-seed-partition`, `L_*(hk') ≠ 0`, and `ω(k') ≤ A`,
`v₂L_*(hk') ≤ 2ω(h) + 2ω(k') + s(hk') + C_E`" (F.3). The fixed support is that of the prepared
even sources; the final companion `k` is chosen after the odd minimum (tex 2595–2603), so its
primes are not in it.

* `intrinsicCert W Su hS` (definition): the contraction certificate of the even source table
  `sourceTable` at the support `Su` (the manuscript's partitionability at the fixed support);
* `intrinsicDataE7 W Su hS` (definition): the intrinsic datum with this partition predicate;
* `supportSpec_intrinsic` (PROVED): the support conditions at `Su = avoidSet ℓ h`, `ℓ > 0`;
* `bridge_intrinsicE7` (PROVED, by definition): the partition bridge `pre2Gap_partition` holds at
  `intrinsicDataE7`;
* **`f3Target_intrinsicE7`** (PROVED): (F.3) on the intrinsic datum, from the prints, (3.2) at
  the fixed level for a normalization with the `L_*` of `W`, Carayol's joint leaf, Miyake 4.6.17
  and Casselman's oldspace statement: the source table of the fixed support gives the auxiliary
  factor and (3.3b) on the record itself (`w2f_sourceJoint_of_joint`,
  `pre2_auxEven_of_sourceJoint`), and lane RC13's rough companion (`f3Target_of`) gives (F.3).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E7

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.AuxInputs
open ZInQ.Manuscript.RC.MsSourceTable (sourceTable)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData)
open ZInQ.Manuscript.RC.Wiring.KernelFields

attribute [local instance] Nat.fact_prime_two

section Datum

variable {ℓ : ℕ}

/-- **The partitionability of the fixed support** (definition): the contraction certificate of
the even source table at the support `Su` of the intrinsic datum (Definition
`ex:sec7-seed-partition`, tex 2176–2184, with the sources of the fixed support, tex
10131–10139). -/
def intrinsicCert (W : WData ℓ) (Su : Finset ℕ) (hS : SupportSpec (intrinsicData W Su)) :
    ℤ → Prop :=
  partitionCertificate (intrinsicData W Su) hS (sourceTable (intrinsicData W Su) hS)

/-- **The intrinsic datum of (F.3)** (definition): `W` with support `Su`, prepared filter
`positivePrepared Su` and the partitionability of the fixed support. -/
def intrinsicDataE7 (W : WData ℓ) (Su : Finset ℕ) (hS : SupportSpec (intrinsicData W Su)) :
    WData ℓ :=
  intrinsicDataP W Su (intrinsicCert W Su hS)

/-- **The support conditions at `avoidSet ℓ h`** (PROVED): its elements are prime and it
contains `2`, `3` and the primes of `ℓ`. -/
theorem supportSpec_intrinsic (W : WData ℓ) (hℓ : 0 < ℓ) (h : ℤ) :
    SupportSpec (intrinsicData W (avoidSet ℓ h)) := by
  refine ⟨fun p hp => avoidSet_prime p hp, S0_subset_avoidSet ℓ h (by simp [S0]),
    S0_subset_avoidSet ℓ h (by simp [S0]), fun p hp hd => S0_subset_avoidSet ℓ h ?_⟩
  simp [S0, Nat.mem_primeFactors, hp, hd, hℓ.ne']

variable {W : WData ℓ} {Su : Finset ℕ}

/-- The support conditions pass to the datum with the certificate (PROVED, by definition). -/
theorem supportSpec_intrinsicE7 (hS : SupportSpec (intrinsicData W Su)) :
    SupportSpec (intrinsicDataE7 W Su hS) := hS

/-- **The partition bridge at the intrinsic datum** (PROVED, by definition): its partition
predicate is the certificate of its own source table. -/
theorem bridge_intrinsicE7 (hS : SupportSpec (intrinsicData W Su)) :
    pre2Gap_partition (intrinsicDataE7 W Su hS) (supportSpec_intrinsicE7 hS) := rfl

/-- The prepared filter of the intrinsic datum (PROVED): `positivePrepared Su` with `2 ∈ Su`
gives `h > 0`, squarefree, `h ≡ 1 (mod 8)`, prime to `Su`. -/
theorem preparedSpec_intrinsicE7 (hS : SupportSpec (intrinsicData W Su)) :
    PreparedSpec (intrinsicDataE7 W Su hS) :=
  fun _ hp => ⟨hp.1, hp.2.1, OddStagedLeaf.emod_eight_of_positivePrepared hS.2.1 hp,
    fun p hpS => (hp.2.2 p hpS).1⟩

end Datum

/-! ## (F.3) on the intrinsic datum -/

section F3

variable {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ}

/-- **(F.3) on the intrinsic filter with the partitionability of the fixed support** (PROVED):
the source table at the fixed support gives `SourceJoint` on the intrinsic datum
(`w2f_sourceJoint_of_joint`); with the bridge (by definition) the auxiliary factor and (3.3b)
hold on the datum itself (`pre2_auxEven_of_sourceJoint`, `auxFactor_of_inputs`,
`evenUpper33b_of_RC11Inputs`); lane RC13's rough companion gives (F.3) (`f3Target_of`). -/
theorem f3Target_intrinsicE7 (hS : SupportSpec (intrinsicData W Su))
    {C : CentralNormalization (Ecurve ℓ)} (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (P : Prints) (hM : PrintsAnalytic.ModularNewform)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (EvenUpperText.N₀ ℓ) C)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (hMiy : ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617)
    (hOld : ZInQ.Manuscript.RC.Ms2AppFLocal.CasselmanOldspacePS)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hRN : Nonvanishing.FromRC8.RootNumberExists) (I : GenusOddInstance W) :
    F3Target (intrinsicDataE7 W Su hS) := by
  have hJ := w2f_sourceJoint_of_joint (C := C) (supportSpec_intrinsicE7 hS) hCW hℓ P hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hWN hW hR hs hJoint hMiy hOld
  obtain ⟨haux, heven⟩ := pre2_auxEven_of_sourceJoint hJ (bridge_intrinsicE7 hS)
  have hL : LstarTarget W.toRCData := lstarTarget_of hℓ hRN (lstarNormalized_of_instance I)
  obtain ⟨A₀, hA⟩ := auxFactor_of_inputs (intrinsicDataE7 W Su hS) (supportSpec_intrinsicE7 hS) haux
  obtain ⟨C₁, h33b⟩ := evenUpper33b_of_RC11Inputs (intrinsicDataE7 W Su hS) P hℓ hL
    (lstarNormalized_of_instance I :) heven
  exact f3Target_of (intrinsicDataE7 W Su hS) P
    ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof hHL hTS hRN hℓ hL
    (supportSpec_intrinsicE7 hS) (preparedSpec_intrinsicE7 hS) hA h33b

end F3

/-! ## The constants and estimates before the odd minimum -/

/-- **(F.3) and (3.5) on the intrinsic filter with the partitionability of the fixed support,
before the odd minimum** (tex 10140–10145, 2441–2447, 10155–10158): constants `A`, `C_E`, `C_R`
and the two estimates on `intrinsicDataE7 W Su hS`. Kind: definition (data). -/
structure OddPreLeavesE7 {ℓ : ℕ} (W : WData ℓ) (Su : Finset ℕ)
    (hS : SupportSpec (intrinsicData W Su)) : Type where
  /-- the budget of the rough companion -/
  A : ℕ
  /-- the constant of (F.3) -/
  CE : ℤ
  /-- the constant of (3.5) -/
  CR : ℤ
  /-- (F.3) on the intrinsic odd filter (tex 10140–10145) -/
  h33 : F3At (intrinsicDataE7 W Su hS) A CE
  /-- (3.5) on the intrinsic odd filter (tex 2441–2447) -/
  h35 : Eq35At (intrinsicDataE7 W Su hS) A CR

/-- **The constants from the two targets** (definition): `A`, `C_E` from (F.3), then `C_R` from
(3.5) at that `A`. -/
def oddPreLeavesE7_of_targets {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ}
    {hS : SupportSpec (intrinsicData W Su)} (hF3 : F3Target (intrinsicDataE7 W Su hS))
    (h35 : Eq35Target (intrinsicDataE7 W Su hS)) : OddPreLeavesE7 W Su hS where
  A := Classical.choose hF3
  CE := Classical.choose (Classical.choose_spec hF3)
  CR := Classical.choose (h35 (Classical.choose hF3))
  h33 := Classical.choose_spec (Classical.choose_spec hF3)
  h35 := Classical.choose_spec (h35 (Classical.choose hF3))

end ZInQ.Contrib.OneProof.Ms7E7
