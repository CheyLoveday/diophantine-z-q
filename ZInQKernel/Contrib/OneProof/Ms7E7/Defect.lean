import ZInQKernel.Contrib.OneProof.Ms6Final.Final

/-!
# The MS6 field `oddPre`: (F.3) read with the partition predicate of the final datum

Manuscript `diophantine_zq.tex`, Proposition `ex:app-rough-companion` (tex 10055–10147) and the
order of choices of Theorem 5.3 (tex 2595–2603: the final companion `k` is fixed after the odd
minimum; "the intrinsic odd symbol continues to omit the primes of `k`").

The field `oddPre` of `Ms6Final.RCLeavesMS6` asks, at every guarded index, (F.3) on
`Ms3OddAppF.intrinsicData W (avoidSet ℓ h)`, where `W` is the guarded final datum. That datum
keeps the partition predicate of `W`, which is the contraction certificate of the even source
table on the FINAL support `supportOfK (kSelectionG C₀ T) ℓ h` (it is installed by
`Ms6Final.pre2BaseG`); the certificate requires coprimality to that support. A rough companion
in (F.3) carries this predicate at `h k'`. So:

* `partitionable_coprime` (PROVED): at a guarded index, a parameter satisfying the partition
  predicate of the final datum is prime to every prime of the final support;
* **`oddPre_forces_coprime`** (PROVED): an `OddPreLeaves3` at the guarded final datum forces
  every analytic-rank-one parameter of the intrinsic filter `positivePrepared (avoidSet ℓ h)` to
  be prime to every prime of the final support, in particular to the primes of the final
  companion `k`;
* **`oddPre_empty_of_witness`** (PROVED): if one analytic-rank-one parameter of the intrinsic
  filter is divisible by a prime of the final support, `OddPreLeaves3` at that index is EMPTY.

The intrinsic filter does not exclude the primes of `k` (`positivePrepared Su` constrains only
the primes of `Su`, and the primes of `k` lie outside `avoidSet ℓ h` by `KSpec.disjoint`; at every
guarded index `k` has such a prime); the manuscript's (F.3) is asserted for every `h` of that
filter with partitionability at the fixed support (tex 10060–10066), so the field asks more than
the manuscript. The emptiness is conditional: a witness needs a rank-one twist in the intrinsic
filter divisible by a prime of `k`, which the printed nonvanishing leaves of the tree do not
supply (they prescribe splitting at the given primes). The corrected reading is
`Ms7E7.intrinsicDataE7` (the certificate at the fixed support).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E7

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.AuxInputs
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin (OddPreLeaves3)
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final

section Defect

variable {Lv : ZInQ.Manuscript.RC.GenusData.GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ} {Θ : ThetaFamG Lv D₀ C₀ T}

/-- **The partition predicate of the guarded final datum forces coprimality to the final
support** (PROVED): it is the contraction certificate on `supportOfK (kSelectionG C₀ T) ℓ h`
(installed by `pre2BaseG` at `ℓ > 0`), whose third conjunct is that coprimality. -/
theorem partitionable_coprime {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h) {d : ℤ}
    (hd : ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Partitionable d) :
    ∀ p ∈ supportOfK (kSelectionG C₀ T) ℓ h, ¬ (p : ℤ) ∣ d := by
  have hℓ := hadm.1
  have e : ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Partitionable d =
      (if hℓ' : 0 < ℓ then
        partitionCertificate ((dataMG D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecG D₀ C₀ T hℓ' h)
          (MsSourceTable.sourceTable ((dataMG D₀ C₀ T ℓ h).withHstar h)
            (pre2_supportSpecG D₀ C₀ T hℓ' h)) d
      else (D₀ ℓ h).Partitionable d) := rfl
  rw [e] at hd
  simp only [hℓ, ↓reduceDIte] at hd
  exact hd.2.2.1

/-- **`OddPreLeaves3` at the guarded final datum forces coprimality of the rank-one parameters of
the intrinsic filter to the final support** (PROVED): (F.3) gives a rough companion `k'` of
`h`, whose partition conjunct is the partition predicate of the final datum at `h k'`. -/
theorem oddPre_forces_coprime {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
    (O : OddPreLeaves3 ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)) :
    ∀ d : ℤ, positivePrepared (avoidSet ℓ h) d → AnalyticRank (Etw ℓ d) 1 →
      ∀ p ∈ supportOfK (kSelectionG C₀ T) ℓ h, ¬ (p : ℤ) ∣ d := by
  intro d hd hz p hp hpd
  obtain ⟨k', hk, -, -, -⟩ := O.h33 d hd hz
  obtain ⟨-, -, -, -, -, hpart, -⟩ := hk
  exact partitionable_coprime (Lv := Lv) (Θ := Θ) hadm hSel hG hpart p hp
    (dvd_mul_of_dvd_left hpd k')

/-- **The MS6 field `oddPre` is empty at an index with one rank-one parameter of the intrinsic
filter divisible by a prime of the final support** (PROVED). -/
theorem oddPre_empty_of_witness {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
    (hw : ∃ d : ℤ, positivePrepared (avoidSet ℓ h) d ∧ AnalyticRank (Etw ℓ d) 1 ∧
      ∃ p ∈ supportOfK (kSelectionG C₀ T) ℓ h, (p : ℤ) ∣ d) :
    IsEmpty (OddPreLeaves3 ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)) := by
  refine ⟨fun O => ?_⟩
  obtain ⟨d, hd, hz, p, hp, hpd⟩ := hw
  exact oddPre_forces_coprime hadm hSel hG O d hd hz p hp hpd

end Defect

end ZInQ.Contrib.OneProof.Ms7E7
