import ZInQKernel.Contrib.OneProof.MsSourceTable.Coefficients
import ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Adapter
import ZInQKernel.Contrib.OneProof.AppFRealization.Assembly

/-!
# Both leaves at the source table

Manuscript `diophantine_zq.tex`: Definition 7.8 (unit seeds and
partitionable lists, tex 2176–2186), Lemma 7.11 (one symbol with a
stationary base, tex 2222–2238, proved in Proposition G.6), Proposition 7.13
(the partitionable even upper estimate, tex 2295–2341) and Proposition G.2
(tex 10056–10149).

`JointAt W T A` leaves its alphabet, type data and table free, and the
interface `SourceSlot` lets an entry of the table be zero at any type. Here
the table is fixed to `sourceTable W hS`, the table of the genuine
normalized symbols (`symbolFamily_eq_sourceTable`):

* `SourceJoint W hS`: `JointAt` on the record carrying the certificate of
  `sourceTable W hS`, at the type data `evenTypes W.S hS.1` and the table
  `sourceTable W hS`; nothing is quantified;
* `sourceTable_eq_zero_iff`: once the sources have fixed-set
  factorization, an entry is zero exactly at a type with no nonzero central
  value in its filter; at every other type it has a unit seed;
* `StrictSourceSlot`, `strictSlot_sourceTable`: every entry is the symbol of
  every actual source of its type and is nonzero, or its type has no
  reference and every central value of its filter vanishes; this implies
  `SourceSlot`;
* `sourceJoint_of_scoped`, `sourceJoint_of_components`,
  `sourceJoint_of_prints`: `SourceJoint W hS` from the inputs of the
  existing joint adapter and of the App F producer; the conclusion does not
  mention the source family used to prove it;
* `preparedTable`, `symbolPrepared_eq_preparedTable`,
  `preparedJoint_of_scoped`: the same for the narrowed table of tex 10139.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsSourceTable

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}

/-! ## The joint shape with the table fixed -/

/-- The record carrying the certificate of the source table. -/
abbrev sourceRecord (W : WData ℓ) (hS : SupportSpec W) : WData ℓ :=
  withPartitionCertificate W hS (sourceTable W hS)

/-- **Both leaves at the source table.** No alphabet, type data or table
is left free. -/
def SourceJoint (W : WData ℓ) (hS : SupportSpec W) : Prop :=
  JointAt (sourceRecord W hS) (evenTypes W.S hS.1) (sourceTable W hS)

/-- The fixed joint shape implies both existing leaves on its record. -/
theorem sourceJoint_leaves {hS : SupportSpec W} (h : SourceJoint W hS) :
    AuxFactorInputs (sourceRecord W hS) ∧ EvenUpperFaithful (sourceRecord W hS) ∧
      EvenUpperRC11Inputs (sourceRecord W hS) := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact leaves_of_jointFaithful (jointFaithful_of_jointAt h)

/-! ## No zero escape -/

/-- Every actual source carries a reference of its type. -/
theorem source_hasReference {τ : SqClass (conductor W.S)} (Q : EvenSource W C τ) :
    HasReference W τ :=
  ⟨Q.D₀, Q.reference, Q.nonzero⟩

/-- **There is no source at a type without a reference.** "Prepare these
sources for every total type" (tex 10131) is meant at the types with a
reference; at the other types the table is zero
(`sourceTable_of_noReference`) and no source exists to prepare. -/
theorem isEmpty_source_of_noReference {τ : SqClass (conductor W.S)}
    (h : ¬ HasReference W τ) : IsEmpty (EvenSource W C τ) :=
  ⟨fun Q => h (source_hasReference Q)⟩

/-- At a type with a reference the source table has a unit seed, once the
sources have fixed-set factorization. -/
theorem sourceTable_seed (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar) (P : SourceFamily W C)
    (hR : SourceRules hS P) {τ : SqClass (conductor W.S)} (h : HasReference W τ) :
    ∃ Γ, IsUnitSeed (evenSign W.S) (sourceTable W hS τ) Γ := by
  rw [← source_symbol_eq_sourceTable hCW (P τ h) hS]
  exact (P τ h).unitSeed hS (hR τ h).1

/-- **An entry of the source table is zero exactly at a type with no
reference.** -/
theorem sourceTable_eq_zero_iff (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar)
    (P : SourceFamily W C) (hR : SourceRules hS P) (τ : SqClass (conductor W.S)) :
    sourceTable W hS τ = 0 ↔ ¬ HasReference W τ := by
  constructor
  · intro h0 h
    obtain ⟨Γ, -, hΓ⟩ := sourceTable_seed hS hCW P hR h
    rw [h0, Pi.zero_apply] at hΓ
    exact zero_ne_one hΓ
  · exact sourceTable_of_noReference hS

/-- **A strict slot**: the entry is the symbol of every actual source of
its type, is nonzero, and some actual source of the type has the
fixed-set factorization and the coefficient rules; or the type has no
reference, the entry is zero and every central value of the filter
vanishes. -/
def StrictSourceSlot (hS : SupportSpec W) (C : CentralNormalization (Ecurve ℓ))
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2)
    (τ : SqClass (conductor W.S)) : Prop :=
  (HasReference W τ ∧ A τ ≠ 0 ∧ (∀ Q : EvenSource W C τ, A τ = Q.symbol hS) ∧
      ∃ Q : EvenSource W C τ, (∀ B, FixedUFactorization (evenTypes W.S hS.1) Q.reading B) ∧
        CoefficientRules (evenSign W.S) (Q.symbol hS)) ∨
    (¬ HasReference W τ ∧ A τ = 0 ∧ ∀ D, evenFilter W.S τ D → W.Lstar (-(D : ℤ)) = 0)

/-- The strict slot implies the slot of the existing interface. -/
theorem StrictSourceSlot.toSourceSlot {hS : SupportSpec W}
    {A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2}
    {τ : SqClass (conductor W.S)} (h : StrictSourceSlot hS C A τ) :
    SourceSlot (C := C) hS A τ := by
  rcases h with ⟨-, -, hall, Q, hf, hr⟩ | ⟨-, h0, -⟩
  · exact Or.inr ⟨Q, hall Q, hf, hr⟩
  · exact Or.inl h0

/-- **The source table fills every strict slot.** -/
theorem strictSlot_sourceTable (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar)
    (P : SourceFamily W C) (hR : SourceRules hS P) (τ : SqClass (conductor W.S)) :
    StrictSourceSlot hS C (sourceTable W hS) τ := by
  by_cases h : HasReference W τ
  · refine Or.inl ⟨h, fun h0 => (sourceTable_eq_zero_iff hS hCW P hR τ).mp h0 h,
      fun Q => (source_symbol_eq_sourceTable hCW Q hS).symm, P τ h, (hR τ h).1, (hR τ h).2⟩
  · exact Or.inr ⟨h, sourceTable_of_noReference hS h,
      fun D hD => lstar_zero_of_noReference h hD⟩

/-! ## The joint shape from the existing inputs -/

/-- **`SourceJoint` from scoped realizations** of one source family and
(3.2) at the fixed level. -/
theorem sourceJoint_of_scoped (hS : SupportSpec W) (P : SourceFamily W C)
    (Z : ScopedSourceFamily P) (hReal : ScopedRealizations hS Z) (hCW : C.Lstar = W.Lstar)
    (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) : SourceJoint W hS := by
  unfold SourceJoint sourceRecord
  rw [← symbolFamily_eq_sourceTable hCW P hS]
  exact jointAt_scoped hS P Z hReal hCW hℓ hM hH hs

/-- **`SourceJoint` from the App F producer**: Carayol's leaf and the local
inputs at every reference source of one family with character orders. -/
theorem sourceJoint_of_components (hS : SupportSpec W) (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ τ h, SourceLocalInputs hS (P τ h) (hO τ h) hCarayol) (hCW : C.Lstar = W.Lstar)
    (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) : SourceJoint W hS :=
  sourceJoint_of_scoped hS P _ (scopedRealizations_of_components hS P hO hCarayol I) hCW hℓ hM
    hH hs

/-- **`SourceJoint` from the prints**: a source family with character
orders exists from the App E prints; given the local inputs for the
families with character orders, the joint shape holds at the source
table. -/
theorem sourceJoint_of_prints (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (hP : Prints) (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData),
      ∀ τ h, SourceLocalInputs hS (P τ h) (hO τ h) hCarayol) : SourceJoint W hS := by
  obtain ⟨P, hO⟩ := exists_family_with_origin hS hCW hℓ hWN hW hR hP.bcdt hH
    (hcond_of_support hS hℓ hM) (evenLowerBound_of_scalar32 hℓ hP hH hs)
  exact sourceJoint_of_components hS P hO hCarayol (I P hO) hCW hℓ hM hH hs

/-! ## The narrowed table -/

/-- The source table at the prepared types, zero at every other type
(tex 10139). -/
def preparedTable (W : WData ℓ) (hS : SupportSpec W) (τ : SqClass (conductor W.S)) :
    Config (SqClass (conductor W.S)) → ZMod 2 := by
  classical
  exact if PreparedType W (evenTypes W.S hS.1) τ then sourceTable W hS τ else fun _ => 0

/-- **The narrowed table of every source family is `preparedTable`.** -/
theorem symbolPrepared_eq_preparedTable (hCW : C.Lstar = W.Lstar) (P : SourceFamily W C)
    (hS : SupportSpec W) : symbolPrepared P hS = preparedTable W hS := by
  classical
  funext τ
  by_cases hp : PreparedType W (evenTypes W.S hS.1) τ
  · by_cases h : HasReference W τ
    · rw [symbolPrepared_of_prepared P hS h hp, source_symbol_eq_sourceTable hCW (P τ h) hS,
        preparedTable, ite_eq_left hp]
    · rw [symbolPrepared, dite_eq_right (fun hh => h hh.1), preparedTable, ite_eq_left hp,
        sourceTable_of_noReference hS h]
      rfl
  · rw [symbolPrepared_zero P hS hp, preparedTable, ite_eq_right hp]
    rfl

/-- Both leaves at the narrowed table. -/
def PreparedJoint (W : WData ℓ) (hS : SupportSpec W) : Prop :=
  JointAt (withPartitionCertificate W hS (preparedTable W hS)) (evenTypes W.S hS.1)
    (preparedTable W hS)

/-- `PreparedJoint` from realizations at the prepared reference sources. -/
theorem preparedJoint_of_scoped (hS : SupportSpec W) (P : SourceFamily W C)
    (Z : PreparedScopedFamily P hS) (hReal : PreparedScopedRealizations hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) : PreparedJoint W hS := by
  unfold PreparedJoint
  rw [← symbolPrepared_eq_preparedTable hCW P hS]
  exact jointAt_prepared hS P Z hReal hCW hℓ hM hH hs

end ZInQ.Manuscript.RC.MsSourceTable
