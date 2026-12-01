import ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Prepared
import ZInQKernel.Contrib.OneProof.RC.AppE32Fixed.Fixed

/-!
# One adapter for the auxiliary factor and the even upper estimate

From one source family `P`, its scoped realizations and (3.2) for its
normalization at the fixed level, both leaves hold at the same record
`W' = withPartitionCertificate W hS (symbolFamily P hS)`, the same alphabet
`SqClass (conductor W.S)` and the same table `symbolFamily P hS`
(`jointAt_scoped`, hence `JointFaithful W'`, `AuxFactorInputs W'`,
`EvenUpperFaithful W'` and `EvenUpperRC11Inputs W'`). The same holds for the
narrowed table, with realizations only at prepared types
(`jointAt_prepared`).

Every remaining input is explicit: the scoped budget realizations, (3.2)
(`Even.EvenScalar32`, or Kato's leaf with the Appendix E construction
`Even.AppEFromKato`), and the printed leaves `ModularNewform`,
`HasseConvergence` (and `Prints`, `WaldspurgerNonvanishing`,
`WaldspurgerCor2`, `RamseyAlgebraicModel` for the existence of the family).

`sourceFamily_of_scalar32` gives a source family from (3.2): (E.9) by
`evenLowerBound_of_evenScalar32` with the forward rank-zero theorem and the
twist continuations, then `sourceFamily_of_prints`. The support condition on
the levels of the functional equation is derived from modularity and the
fixed support (`hcond_of_support`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenAuxFaithful

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary
open IsDedekindDomain NumberField

variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalization (Ecurve ℓ)}

/-! ## Target 6: a source family from (3.2) -/

/-- The levels of the functional equation of `E_ℓ` are supported on the
fixed support (from modularity and `SupportSpec`). -/
theorem hcond_of_support (hS : SupportSpec W) (hℓ : 0 < ℓ) (hM : ModularNewform) :
    ∀ (N : ℕ) (w : ℤ), RootNumberAt (Ecurve ℓ) N w → ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S := by
  intro N w hw p hp hpN
  let : (Ecurve ℓ).IsElliptic := PoleRC.curve_isElliptic (by exact_mod_cast hℓ.ne')
  have hbad := Nonvanishing.bad_curve_mem (m := (ℓ : ℤ)) hS.2.1 hS.2.2.1
    (fun p hp hd => hS.2.2.2 p hp (Int.natCast_dvd_natCast.mp hd))
  apply hbad p hp
  simpa only [Ecurve, Int.cast_natCast] using
    (GlueSweep.Ana.levelSupport_of_modularNewform hM _ inferInstance _ _ hw p hp hpN)

/-- **(E.9) from (3.2)**, with the forward rank-zero theorem and the twist
continuations from the printed leaves. -/
theorem evenLowerBound_of_scalar32 (hℓ : 0 < ℓ) (P : Prints) (hH : HasseConvergence) {N : ℕ}
    (hs : Even.EvenScalar32 (Ecurve ℓ) N C) : Even.EvenLowerBound (Ecurve ℓ) C := by
  let : (Ecurve ℓ).IsElliptic := PoleRC.curve_isElliptic (by exact_mod_cast hℓ.ne')
  exact Even.evenLowerBound_of_evenScalar32 hs (GlueSweep.Even.forwardRankZero_of_prints P _)
    (GlueSweep.Even.twistContinuation_of_bcdt P.bcdt hH _)

/-- **A source family from (3.2)**: `evenLowerBound_of_evenScalar32` with
forward rank zero and `twistContinuation_of_bcdt`, then
`sourceFamily_of_prints`. -/
theorem sourceFamily_of_scalar32 (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (P : Prints) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt (Ecurve ℓ) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S)
    {N : ℕ} (hs : Even.EvenScalar32 (Ecurve ℓ) N C) : Nonempty (SourceFamily W C) :=
  sourceFamily_of_prints hS hCW hℓ hWN hW hR P.bcdt hH hcond
    (evenLowerBound_of_scalar32 hℓ P hH hs)

/-- The same, with the support condition on the levels derived. -/
theorem sourceFamily_of_scalar32' (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (P : Prints) (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    {N : ℕ} (hs : Even.EvenScalar32 (Ecurve ℓ) N C) : Nonempty (SourceFamily W C) :=
  sourceFamily_of_scalar32 hS hCW hℓ P hH hWN hW hR (hcond_of_support hS hℓ hM) hs

/-- (3.2) at the fixed level from Kato's leaf and the Appendix E
construction. -/
theorem scalar32_of_kato (hK : PrintsArith.KatoZetaLeaf) (hcm : PrintsArith.CMjInteger)
    (hM : ModularNewform) (hℓ : 0 < ℓ) (hCW : C.Lstar = W.Lstar)
    (hE : @Even.AppEFromKato (Ecurve ℓ)
      (PoleRC.curve_isElliptic (by exact_mod_cast hℓ.ne')) (N₀ ℓ) C) :
    Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C :=
  (AppE32Fixed.evenScalar32_of_kato_fixed hK hcm (bcdtThmA_of_modularNewform hM) hℓ C hCW hE).1

/-! ## Target 5: the joint adapter -/

variable (hS : SupportSpec W) (P : SourceFamily W C)

/-- **Both leaves at one record, one alphabet and one table**, the full
source family with scoped realizations. -/
theorem jointAt_scoped (Z : ScopedSourceFamily P) (hReal : ScopedRealizations hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    JointAt (withPartitionCertificate W hS (symbolFamily P hS)) (evenTypes W.S hS.1)
      (symbolFamily P hS) :=
  ⟨auxFactorAt_scoped hS P Z
      (lstarTarget_of_normalization hCW hℓ (bcdtThmA_of_modularNewform hM) hH) hReal,
    sourceConsequences_scoped hS P Z hCW hReal hℓ hM hH hs⟩

theorem jointFaithful_scoped (Z : ScopedSourceFamily P) (hReal : ScopedRealizations hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    JointFaithful (withPartitionCertificate W hS (symbolFamily P hS)) := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact jointFaithful_of_jointAt (jointAt_scoped hS P Z hReal hCW hℓ hM hH hs)

/-- **The two existing leaves on `W'`, discharged together.** -/
theorem leaves_scoped (Z : ScopedSourceFamily P) (hReal : ScopedRealizations hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    AuxFactorInputs (withPartitionCertificate W hS (symbolFamily P hS)) ∧
      EvenUpperFaithful (withPartitionCertificate W hS (symbolFamily P hS)) ∧
      EvenUpperRC11Inputs (withPartitionCertificate W hS (symbolFamily P hS)) :=
  leaves_of_jointFaithful (jointFaithful_scoped hS P Z hReal hCW hℓ hM hH hs)

/-- The same at the record with a genus partner substituted afterwards. -/
theorem leaves_scoped_withHstar (Z : ScopedSourceFamily P) (hReal : ScopedRealizations hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) (h : ℤ) :
    AuxFactorInputs ((withPartitionCertificate W hS (symbolFamily P hS)).withHstar h) ∧
      EvenUpperRC11Inputs ((withPartitionCertificate W hS (symbolFamily P hS)).withHstar h) := by
  obtain ⟨ha, -, he⟩ := leaves_scoped hS P Z hReal hCW hℓ hM hH hs
  exact ⟨ha, he⟩

/-- The scoped adapter with (3.2) from Kato's leaf and the Appendix E
construction. -/
theorem leaves_scoped_kato (Z : ScopedSourceFamily P) (hReal : ScopedRealizations hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hK : PrintsArith.KatoZetaLeaf) (hcm : PrintsArith.CMjInteger)
    (hE : @Even.AppEFromKato (Ecurve ℓ)
      (PoleRC.curve_isElliptic (by exact_mod_cast hℓ.ne')) (N₀ ℓ) C) :
    JointFaithful (withPartitionCertificate W hS (symbolFamily P hS)) :=
  jointFaithful_scoped hS P Z hReal hCW hℓ hM hH (scalar32_of_kato hK hcm hM hℓ hCW hE)

/-- **Both leaves for the narrowed table**, realizations only at prepared
types. -/
theorem jointAt_prepared (Z : PreparedScopedFamily P hS) (hReal : PreparedScopedRealizations hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    JointAt (withPartitionCertificate W hS (symbolPrepared P hS)) (evenTypes W.S hS.1)
      (symbolPrepared P hS) :=
  ⟨auxFactorAt_prepared hS P Z
      (lstarTarget_of_normalization hCW hℓ (bcdtThmA_of_modularNewform hM) hH) hReal,
    sourceConsequences_prepared hS P Z hCW hReal hℓ hM hH hs⟩

theorem leaves_prepared (Z : PreparedScopedFamily P hS) (hReal : PreparedScopedRealizations hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    AuxFactorInputs (withPartitionCertificate W hS (symbolPrepared P hS)) ∧
      EvenUpperFaithful (withPartitionCertificate W hS (symbolPrepared P hS)) ∧
      EvenUpperRC11Inputs (withPartitionCertificate W hS (symbolPrepared P hS)) := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact leaves_of_jointFaithful
    (jointFaithful_of_jointAt (jointAt_prepared hS P Z hReal hCW hℓ hM hH hs))

/-- **End to end from the prints**: a source family exists, and for every
source family with scoped realizations both leaves hold on its installed
record. -/
theorem leaves_of_prints (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hP : Prints)
    (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    Nonempty (SourceFamily W C) ∧
      ∀ (P : SourceFamily W C) (Z : ScopedSourceFamily P), ScopedRealizations hS Z →
        JointFaithful (withPartitionCertificate W hS (symbolFamily P hS)) :=
  ⟨sourceFamily_of_scalar32' hS hCW hℓ hP hM hH hWN hW hR hs,
    fun P Z hReal => jointFaithful_scoped hS P Z hReal hCW hℓ hM hH hs⟩

end ZInQ.Manuscript.RC.EvenAuxFaithful
