import ZInQKernel.Contrib.OneProof.RC.EvenUpperCubes.Application
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves

/-!
# Faithful shapes for the auxiliary factor and the even upper estimate

The leaves `PreLeaves.aux_factor : AuxFactorInputs W` and
`PreLeaves.even_upper : EvenUpperRC11Inputs W` are existential in their
alphabet, their symbol table, the unit predicate and the family level, and
they may be discharged separately. This file adds stronger shapes, as new
definitions that imply the existing leaf types:

* `EvenUpperFaithful W`: some type data `T` and table `A` with
  `SourceConsequenceInputs W T A` (the fixed level `N₀ ℓ`, the original
  normalization, exact partitionability, (3.2), (3.3a) at the value-one units
  of `A`, and type-preserving cubes keeping the original primes). It implies
  `EvenUpperRC11Inputs W` (`rc11Inputs_of_evenUpperFaithful`). On its own the
  table `A` is still unrestricted.
* `AuxFactorAt W T A`: the five clauses of `AuxFactorInputs` at the given
  type data and table.
* `JointAt W T A`: both, at one `W`, one `T` and one `A`; `JointFaithful W`
  quantifies it over a finite alphabet. It implies both existing leaves at
  the same data (`leaves_of_jointFaithful`), so neither leaf can be met by a
  table chosen independently of the other.

It also records that installing the contraction certificate as the
partition predicate commutes with the substitutions made by the wiring:
the genus partner (`withHstar`, `withChoices`) and an override of the fixed
support, final companion and prepared filter (`overrideSupport`), which is
the shape of the canonical data choice of the kernel-fields construction.
All of these are `rfl`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenAuxFaithful

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary

variable {ℓ : ℕ}

/-! ## Target 1: the even upper shape -/

/-- **The faithful even upper content**: type data and a table with the
fixed-level source consequences. -/
def EvenUpperFaithful (W : WData ℓ) : Prop :=
  ∃ (L : Type) (_ : AddCommGroup L) (ε : L →+ ZMod 2) (T : TypeData L ε)
    (A : L → Config L → ZMod 2), SourceConsequenceInputs W T A

/-- **The faithful shape implies the existing leaf** (through
`rc11Inputs_of_sourceConsequences`, which takes the level `N₀ ℓ`). -/
theorem rc11Inputs_of_evenUpperFaithful {W : WData ℓ} (h : EvenUpperFaithful W) :
    EvenUpperRC11Inputs W := by
  obtain ⟨L, _, ε, T, A, hA⟩ := h
  exact rc11Inputs_of_sourceConsequences hA

theorem evenUpperFaithful_of_sourceConsequences {W : WData ℓ} {L : Type} [AddCommGroup L]
    {ε : L →+ ZMod 2} {T : TypeData L ε} {A : L → Config L → ZMod 2}
    (h : SourceConsequenceInputs W T A) : EvenUpperFaithful W :=
  ⟨L, inferInstance, ε, T, A, h⟩

/-! ## The auxiliary factor at a given table, and the joint shape -/

/-- The five clauses of `AuxFactorInputs` at the given type data `T` and
table `A`. -/
def AuxFactorAt (W : WData ℓ) {L : Type} [AddCommGroup L] {ε : L →+ ZMod 2}
    (T : TypeData L ε) (A : L → Config L → ZMod 2) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ T.m → p ∈ W.S) ∧
    (∀ τ : L, CoefficientRules ε (A τ)) ∧
    (∀ τ : L, VanishesOffFilter (A τ) τ) ∧
    (∀ τ : L, PreparedType W T τ → ∃ Γ : Config L, IsUnitSeed ε (A τ) Γ) ∧
    ∀ d : ℤ, d < 0 → Squarefree d → (∀ p ∈ W.S, ¬ (p : ℤ) ∣ d) →
      IsPartitionable ε (A (primeConfig d.natAbs.primeFactors T.typ).total)
        (primeConfig d.natAbs.primeFactors T.typ) → W.Partitionable d

theorem auxFactorInputs_of_auxFactorAt {W : WData ℓ} {L : Type} [AddCommGroup L] [Fintype L]
    {ε : L →+ ZMod 2} {T : TypeData L ε} {A : L → Config L → ZMod 2}
    (h : AuxFactorAt W T A) : AuxFactorInputs W :=
  ⟨L, inferInstance, inferInstance, ε, T, A, h⟩

/-- **Both leaves at one data record, one type data and one table.** -/
structure JointAt (W : WData ℓ) {L : Type} [AddCommGroup L] {ε : L →+ ZMod 2}
    (T : TypeData L ε) (A : L → Config L → ZMod 2) : Prop where
  aux : AuxFactorAt W T A
  upper : SourceConsequenceInputs W T A

/-- The joint shape over a finite alphabet. -/
def JointFaithful (W : WData ℓ) : Prop :=
  ∃ (L : Type) (_ : AddCommGroup L) (_ : Fintype L) (ε : L →+ ZMod 2) (T : TypeData L ε)
    (A : L → Config L → ZMod 2), JointAt W T A

theorem jointFaithful_of_jointAt {W : WData ℓ} {L : Type} [AddCommGroup L] [Fintype L]
    {ε : L →+ ZMod 2} {T : TypeData L ε} {A : L → Config L → ZMod 2} (h : JointAt W T A) :
    JointFaithful W :=
  ⟨L, inferInstance, inferInstance, ε, T, A, h⟩

/-- **The joint shape implies both existing leaves at the same data.** -/
theorem leaves_of_jointFaithful {W : WData ℓ} (h : JointFaithful W) :
    AuxFactorInputs W ∧ EvenUpperFaithful W ∧ EvenUpperRC11Inputs W := by
  obtain ⟨L, _, _, ε, T, A, hJ⟩ := h
  exact ⟨auxFactorInputs_of_auxFactorAt hJ.aux, evenUpperFaithful_of_sourceConsequences hJ.upper,
    rc11Inputs_of_sourceConsequences hJ.upper⟩

/-! ## Target 2: compatibility with the substitutions of the wiring -/

theorem supportSpec_withHstar {W : WData ℓ} (hS : SupportSpec W) (h : ℤ) :
    SupportSpec (W.withHstar h) := hS

theorem partitionCertificate_withHstar (W : WData ℓ) (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2) (h : ℤ) :
    partitionCertificate (W.withHstar h) hS A = partitionCertificate W hS A := rfl

/-- **Installing the certificate commutes with substituting the genus
partner.** -/
theorem withPartitionCertificate_withHstar (W : WData ℓ) (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2) (h : ℤ) :
    (withPartitionCertificate W hS A).withHstar h =
      withPartitionCertificate (W.withHstar h) hS A := rfl

/-- The same for the genus partner and the odd minimum together. -/
theorem withPartitionCertificate_withChoices (W : WData ℓ) (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2) (h δ : ℤ) :
    (withPartitionCertificate W hS A).withChoices h δ =
      withPartitionCertificate (W.withChoices h δ) hS A := rfl

/-- An override of the fixed support, the final companion and the prepared
filter, every other field kept. The canonical data choice of the
kernel-fields construction is of this form at every `(ℓ, h)`. -/
def overrideSupport (W : WData ℓ) (S : Finset ℕ) (k : ℤ) (prep : ℤ → Prop) : WData ℓ :=
  { W with S := S, kfin := k, prepared := prep }

/-- Replacing the partition predicate of a data record. -/
def withPartition (W : WData ℓ) (Q : ℤ → Prop) : WData ℓ :=
  { W with Partitionable := Q }

theorem withPartitionCertificate_eq_withPartition (W : WData ℓ) (hS : SupportSpec W)
    (A : SqClass (conductor W.S) → Config (SqClass (conductor W.S)) → ZMod 2) :
    withPartitionCertificate W hS A = withPartition W (partitionCertificate W hS A) := rfl

/-- **Overriding the support fields commutes with replacing the partition
predicate.** -/
theorem overrideSupport_withPartition (W : WData ℓ) (S : Finset ℕ) (k : ℤ) (prep : ℤ → Prop)
    (Q : ℤ → Prop) :
    overrideSupport (withPartition W Q) S k prep = withPartition (overrideSupport W S k prep) Q :=
  rfl

/-- The certificate reads only the support of the record. -/
theorem partitionCertificate_overrideSupport (W : WData ℓ) (S : Finset ℕ) (k : ℤ)
    (prep : ℤ → Prop) (Q : ℤ → Prop) (hS : SupportSpec (overrideSupport W S k prep))
    (A : SqClass (conductor S) → Config (SqClass (conductor S)) → ZMod 2) :
    partitionCertificate (overrideSupport (withPartition W Q) S k prep) hS A =
      partitionCertificate (overrideSupport W S k prep) hS A := rfl

/-- **The certificate installed after the override is the override of a base
record carrying the certificate.** Thus a data family built by the
override from base data whose partition predicate is the certificate of the
overridden record has the certificate installed, with no change to the
override. -/
theorem withPartitionCertificate_overrideSupport (W : WData ℓ) (S : Finset ℕ) (k : ℤ)
    (prep : ℤ → Prop) (hS : SupportSpec (overrideSupport W S k prep))
    (A : SqClass (conductor S) → Config (SqClass (conductor S)) → ZMod 2) :
    withPartitionCertificate (overrideSupport W S k prep) hS A =
      overrideSupport (withPartition W (partitionCertificate (overrideSupport W S k prep) hS A))
        S k prep := rfl

/-- The override followed by the genus partner, with the certificate
installed at either end. -/
theorem withPartitionCertificate_overrideSupport_withHstar (W : WData ℓ) (S : Finset ℕ) (k : ℤ)
    (prep : ℤ → Prop) (hS : SupportSpec (overrideSupport W S k prep))
    (A : SqClass (conductor S) → Config (SqClass (conductor S)) → ZMod 2) (h : ℤ) :
    (withPartitionCertificate (overrideSupport W S k prep) hS A).withHstar h =
      (overrideSupport (withPartition W (partitionCertificate (overrideSupport W S k prep) hS A))
        S k prep).withHstar h := rfl

/-- The override preserves the central-value function, so the source
families of the two records have the same type. -/
theorem overrideSupport_Lstar (W : WData ℓ) (S : Finset ℕ) (k : ℤ) (prep : ℤ → Prop) :
    (overrideSupport W S k prep).Lstar = W.Lstar := rfl

theorem withPartition_S (W : WData ℓ) (Q : ℤ → Prop) : (withPartition W Q).S = W.S := rfl

theorem withPartition_Lstar (W : WData ℓ) (Q : ℤ → Prop) :
    (withPartition W Q).Lstar = W.Lstar := rfl

end ZInQ.Manuscript.RC.EvenAuxFaithful
