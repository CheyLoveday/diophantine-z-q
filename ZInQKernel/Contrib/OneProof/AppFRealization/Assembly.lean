import ZInQKernel.Contrib.OneProof.AppFRealization.Printed

/-!
# The App F realization producer

`scopedRealizations_of_components` produces `ScopedRealizations` for the
scoped data constructed from the character orders (`scopedOfOrigin`), and
`preparedScopedRealizations_of_components` the narrowed
`PreparedScopedRealizations`, from:

* `CarayolThmAFrob` (printed; the existing Carayol leaf, which supplies the
  attached representations of the sources);
* for every reference source (prepared reference source, for the narrowed
  table), local components at the tested primes (`LocalComponents`) with
  the Whittaker normalization (manuscript), Casselman's Theorem 1 and his
  oldspace dimension (printed), the interchange of inducing characters
  (manuscript), and Carayol's Théorème A at those primes (printed).

Everything else in the App F per-set realization is proved: the actual
lists and their placed fields, the old/new independence, the coordinate
comparison, the Hecke formula, the local stages from the local inputs, the
place above two, the comparison maps and the sign of the parity index.

`jointFaithful_of_components` feeds the result to the joint adapter of the
auxiliary factor and the even upper estimate; `jointFaithful_prepared_of_components`
does the same for the narrowed table.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppFRealization

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenAuxFaithful EvenUpperText PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
variable (hS : SupportSpec W)

/-- The local-component inputs of one reference source, at its constructed
scoped data. -/
structure SourceLocalInputs (Q : EvenSource W C τ) (hO : PhaseOrigin Q.phaseData)
    (hCarayol : CarayolRefold.CarayolThmAFrob) where
  components : LocalComponents hS Q (scopedOfSource hS Q hO)
  whittaker : components.Whittaker
  casselman : components.CasselmanThm1
  oldspace : components.CasselmanOldspace
  interchange : components.Interchange
  carayol : components.Carayol (origin_two hS Q hO) hCarayol

theorem SourceLocalInputs.leaf {Q : EvenSource W C τ}
    {hO : PhaseOrigin Q.phaseData} {hCarayol : CarayolRefold.CarayolThmAFrob}
    (I : SourceLocalInputs hS Q hO hCarayol) :
    PrincipalInputsLeaf hS Q (scopedOfSource hS Q hO) (origin_two hS Q hO) hCarayol :=
  principalInputsLeaf_of_components hS Q _ _ hCarayol I.components I.whittaker I.casselman
    I.oldspace I.interchange I.carayol

/-- **`ScopedRealizations` from Carayol's leaf and the local inputs.** -/
theorem scopedRealizations_of_components (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ τ h, SourceLocalInputs hS (P τ h) (hO τ h) hCarayol) :
    ScopedRealizations hS (scopedOfOrigin hS P hO) :=
  scopedRealizations_of_principal hS P hO hCarayol fun τ h => (I τ h).leaf

/-- **`PreparedScopedRealizations` from Carayol's leaf and the local inputs
at the prepared reference sources only.** -/
theorem preparedScopedRealizations_of_components (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ τ h, PreparedType W (evenTypes W.S hS.1) τ →
      SourceLocalInputs hS (P τ h) (hO τ h) hCarayol) :
    PreparedScopedRealizations hS ((scopedOfOrigin hS P hO).toPrepared hS) :=
  preparedScopedRealizations_of_principal hS P hO hCarayol fun τ h hp => (I τ h hp).leaf

/-- **Both leaves at one record from the App F producer.** A source family
with its character orders exists from the App E prints; for each such
family, the local inputs, (3.2) at the fixed level and the printed leaves
give the joint shape of the auxiliary factor and the even upper estimate on
the record carrying its certificate. -/
theorem jointFaithful_of_components (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hP : Prints)
    (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) (hCarayol : CarayolRefold.CarayolThmAFrob) :
    (∃ P : SourceFamily W C, ∀ τ h, PhaseOrigin (P τ h).phaseData) ∧
      ∀ (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData),
        (∀ τ h, SourceLocalInputs hS (P τ h) (hO τ h) hCarayol) →
        JointFaithful (withPartitionCertificate W hS (symbolFamily P hS)) :=
  ⟨exists_family_with_origin hS hCW hℓ hWN hW hR hP.bcdt hH (hcond_of_support hS hℓ hM)
      (evenLowerBound_of_scalar32 hℓ hP hH hs),
    fun P hO I => jointFaithful_scoped hS P (scopedOfOrigin hS P hO)
      (scopedRealizations_of_components hS P hO hCarayol I) hCW hℓ hM hH hs⟩

/-- **The same for the narrowed table**, with local inputs only at the
prepared reference sources. -/
theorem jointAt_prepared_of_components (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ τ h, PreparedType W (evenTypes W.S hS.1) τ →
      SourceLocalInputs hS (P τ h) (hO τ h) hCarayol)
    (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    JointAt (withPartitionCertificate W hS (symbolPrepared P hS)) (evenTypes W.S hS.1)
      (symbolPrepared P hS) :=
  jointAt_prepared hS P _ (preparedScopedRealizations_of_components hS P hO hCarayol I)
    hCW hℓ hM hH hs

end ZInQ.Manuscript.RC.AppFRealization
