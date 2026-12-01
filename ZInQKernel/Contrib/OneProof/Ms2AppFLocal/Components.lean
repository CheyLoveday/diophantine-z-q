import ZInQKernel.Contrib.OneProof.AppFRealization.Assembly
import ZInQKernel.Contrib.OneProof.MsAppFLocal.Route

/-!
# The local components, quantified over the actual rows only

`AppFRealization.LocalComponents` asks for a local component at every expansion family `A` of a
tested set, without the moving and unary character facts of the row. Without them the `q`-part
of the nebentypus of a source is not known to be the primitive quadratic character
(tex 9754–9757), and the constructed component `msComponent` cannot be offered: it is built
from those facts.

`LocalComponentsM` restates the interface with the two hypotheses `IsMovingCharacter` and
`IsUnaryCharacter` that the consumer `PrincipalInputsLeaf` already carries. All results here
are PROVED:

* `LocalComponents.toM` and its companions: the old, over-quantified form implies the new one
  (it is a genuine weakening);
* `principalInputsLeaf_of_componentsM`: the new form with its five predicates gives the
  per-source leaf `PrincipalInputsLeaf`;
* `SourceLocalInputsM`, `scopedRealizations_of_componentsM`,
  `preparedScopedRealizations_of_componentsM`, `jointFaithful_of_componentsM`: the restated
  inputs give what `scopedRealizations_of_components` and its companions give;
* `msLocalComponents`: the constructed components are an instance of the new form, with the
  Whittaker normalization and the interchange proved (`msLocalComponents_whittaker`,
  `msLocalComponents_interchange`), and `MsPrintedLeaves` is exactly the conjunction of the
  three remaining predicates (`msPrintedLeaves_iff`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2AppFLocal

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix EvenUpperText PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC.AppFRealization ZInQ.Manuscript.RC.MsAppFLocal

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
variable (hS : SupportSpec W)

/-- **The local components of one source, on the actual rows**: for every tested set, every
expansion family of it with the moving and unary character facts, every placed row of that
family, every tested prime and every source of the row whose level the prime divides. -/
def LocalComponentsM (Q : EvenSource W C τ) (S : ScopedSource Q) : Type 1 :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (_ : IsMovingCharacter Q U (A none).χ)
      (_ : ∀ j : ↥(subscripts U), IsUnaryCharacter Q S.i j.val (A (some j)).χ)
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ s : RowSources A, q ∣ s.val.level → LocalComponent D (p := q) s

variable {hS} {Q : EvenSource W C τ} {S : ScopedSource Q}

/-- The Whittaker normalization at every local component of the source. -/
def LocalComponentsM.Whittaker (Λ : LocalComponentsM hS Q S) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (hB : IsMovingCharacter Q U (A none).χ)
      (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter Q S.i j.val (A (some j)).χ)
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level), (Λ U hU A hB hJ D q hq s hs).WhittakerLeaf

/-- Casselman's Theorem 1 at every local component, with the half-modulus of every positive
square root of the prime. -/
def LocalComponentsM.CasselmanThm1 (Λ : LocalComponentsM hS Q S) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (hB : IsMovingCharacter Q U (A none).χ)
      (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter Q S.i j.val (A (some j)).χ)
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level) (r : (FixedField D.w)ˣ),
        D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
          (Λ U hU A hB hJ D q hq s hs).CasselmanThm1Leaf (halfModulusOfRoot q r)

/-- Casselman's oldspace dimension at every local component. -/
def LocalComponentsM.CasselmanOldspace (Λ : LocalComponentsM hS Q S) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (hB : IsMovingCharacter Q U (A none).χ)
      (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter Q S.i j.val (A (some j)).χ)
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level),
        (Λ U hU A hB hJ D q hq s hs).CasselmanOldspaceLeaf

/-- The interchange of inducing characters at every local component. -/
def LocalComponentsM.Interchange (Λ : LocalComponentsM hS Q S) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (hB : IsMovingCharacter Q U (A none).χ)
      (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter Q S.i j.val (A (some j)).χ)
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level) (r : (FixedField D.w)ˣ),
        D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
          (Λ U hU A hB hJ D q hq s hs).InterchangeLeaf (halfModulusOfRoot q r)

/-- Carayol's Théorème A at every local component, for the attachments of `CarayolThmAFrob`,
the local Weil reciprocity of every local pair and the half-modulus of every positive square
root of the prime. -/
def LocalComponentsM.Carayol (Λ : LocalComponentsM hS Q S) (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal)
    (hCarayol : CarayolRefold.CarayolThmAFrob) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (hB : IsMovingCharacter Q U (A none).χ)
      (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter Q S.i j.val (A (some j)).χ)
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level) (Qp : LocalPair q) (r : (FixedField D.w)ˣ),
        D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
          (Λ U hU A hB hJ D q hq s hs).CarayolThmALeaf
            ((D.attachmentsOfCarayol (T := evenTypes W.S hS.1) oldNewIndependenceWeightTwo_proved
              htwo hCarayol) s).ρ
            (localWeilReciprocity Qp) (halfModulusOfRoot q r)

/-! ## The old form implies the new one -/

/-- Forget the two character hypotheses. -/
def _root_.ZInQ.Manuscript.RC.AppFRealization.LocalComponents.toM
    (Λ : LocalComponents hS Q S) : LocalComponentsM hS Q S :=
  fun U hU A _ _ D q hq s hs => Λ U hU A D q hq s hs

theorem toM_whittaker {Λ : LocalComponents hS Q S} (h : Λ.Whittaker) : Λ.toM.Whittaker :=
  fun U hU A _ _ D q hq s hs => h U hU A D q hq s hs

theorem toM_casselmanThm1 {Λ : LocalComponents hS Q S} (h : Λ.CasselmanThm1) :
    Λ.toM.CasselmanThm1 :=
  fun U hU A _ _ D q hq s hs r hr => h U hU A D q hq s hs r hr

theorem toM_casselmanOldspace {Λ : LocalComponents hS Q S} (h : Λ.CasselmanOldspace) :
    Λ.toM.CasselmanOldspace :=
  fun U hU A _ _ D q hq s hs => h U hU A D q hq s hs

theorem toM_interchange {Λ : LocalComponents hS Q S} (h : Λ.Interchange) :
    Λ.toM.Interchange :=
  fun U hU A _ _ D q hq s hs r hr => h U hU A D q hq s hs r hr

theorem toM_carayol {Λ : LocalComponents hS Q S} {htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal}
    {hCarayol : CarayolRefold.CarayolThmAFrob} (h : Λ.Carayol htwo hCarayol) :
    Λ.toM.Carayol htwo hCarayol :=
  fun U hU A _ _ D q hq s hs Qp r hr => h U hU A D q hq s hs Qp r hr

/-! ## The new form gives the per-source leaf -/

variable (hS) in
/-- **The per-source leaf of the producer from the restated local components** (PROVED). -/
theorem principalInputsLeaf_of_componentsM (Q : EvenSource W C τ) (S : ScopedSource Q)
    (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (Λ : LocalComponentsM hS Q S) (hW : Λ.Whittaker) (h1 : Λ.CasselmanThm1)
    (hold : Λ.CasselmanOldspace) (hswap : Λ.Interchange)
    (hcar : Λ.Carayol htwo hCarayol) :
    PrincipalInputsLeaf hS Q S htwo hCarayol := by
  intro U hU A hB hJ D _ q hq Qp r hr
  let : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
  let : Fact q.Prime := ⟨(hU q hq).1⟩
  exact ramifiedPrincipalInputsAt_of_components D oldNewIndependenceWeightTwo_proved
    (D.attachmentsOfCarayol oldNewIndependenceWeightTwo_proved htwo hCarayol) hU hB hJ hq
    (localWeilReciprocity Qp) (halfModulusOfRoot q r) (Λ U hU A hB hJ D q hq)
    (fun s hs => hW U hU A hB hJ D q hq s hs) (fun s hs => h1 U hU A hB hJ D q hq s hs r hr)
    (fun s hs => hold U hU A hB hJ D q hq s hs)
    (fun s hs => hswap U hU A hB hJ D q hq s hs r hr)
    (fun s hs => hcar U hU A hB hJ D q hq s hs Qp r hr)

variable (hS)

/-- The restated local-component inputs of one reference source, at its constructed scoped
data. -/
structure SourceLocalInputsM (Q : EvenSource W C τ) (hO : PhaseOrigin Q.phaseData)
    (hCarayol : CarayolRefold.CarayolThmAFrob) where
  components : LocalComponentsM hS Q (scopedOfSource hS Q hO)
  whittaker : components.Whittaker
  casselman : components.CasselmanThm1
  oldspace : components.CasselmanOldspace
  interchange : components.Interchange
  carayol : components.Carayol (origin_two hS Q hO) hCarayol

variable {hS}

theorem SourceLocalInputsM.leaf {Q : EvenSource W C τ}
    {hO : PhaseOrigin Q.phaseData} {hCarayol : CarayolRefold.CarayolThmAFrob}
    (I : SourceLocalInputsM hS Q hO hCarayol) :
    PrincipalInputsLeaf hS Q (scopedOfSource hS Q hO) (origin_two hS Q hO) hCarayol :=
  principalInputsLeaf_of_componentsM hS Q _ _ hCarayol I.components I.whittaker I.casselman
    I.oldspace I.interchange I.carayol

/-- The old inputs give the restated ones. -/
def _root_.ZInQ.Manuscript.RC.AppFRealization.SourceLocalInputs.toM {Q : EvenSource W C τ}
    {hO : PhaseOrigin Q.phaseData} {hCarayol : CarayolRefold.CarayolThmAFrob}
    (I : SourceLocalInputs hS Q hO hCarayol) : SourceLocalInputsM hS Q hO hCarayol where
  components := I.components.toM
  whittaker := toM_whittaker I.whittaker
  casselman := toM_casselmanThm1 I.casselman
  oldspace := toM_casselmanOldspace I.oldspace
  interchange := toM_interchange I.interchange
  carayol := toM_carayol I.carayol

variable (hS)

/-- **`ScopedRealizations` from Carayol's leaf and the restated local inputs** (PROVED). -/
theorem scopedRealizations_of_componentsM (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ τ h, SourceLocalInputsM hS (P τ h) (hO τ h) hCarayol) :
    ScopedRealizations hS (scopedOfOrigin hS P hO) :=
  scopedRealizations_of_principal hS P hO hCarayol fun τ h => (I τ h).leaf

/-- **`PreparedScopedRealizations` from the restated local inputs at the prepared reference
sources only** (PROVED). -/
theorem preparedScopedRealizations_of_componentsM (P : SourceFamily W C)
    (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (I : ∀ τ h, PreparedType W (evenTypes W.S hS.1) τ →
      SourceLocalInputsM hS (P τ h) (hO τ h) hCarayol) :
    PreparedScopedRealizations hS ((scopedOfOrigin hS P hO).toPrepared hS) :=
  preparedScopedRealizations_of_principal hS P hO hCarayol fun τ h hp => (I τ h hp).leaf

/-- **Both leaves at one record from the restated local inputs** (PROVED; the statement of
`jointFaithful_of_components` with `SourceLocalInputsM`). -/
theorem jointFaithful_of_componentsM (hCW : C.Lstar = W.Lstar) (hℓ : 0 < ℓ) (hP : Prints)
    (hM : ModularNewform) (hH : HasseConvergence)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hs : EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) (hCarayol : CarayolRefold.CarayolThmAFrob) :
    (∃ P : SourceFamily W C, ∀ τ h, PhaseOrigin (P τ h).phaseData) ∧
      ∀ (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData),
        (∀ τ h, SourceLocalInputsM hS (P τ h) (hO τ h) hCarayol) →
        JointFaithful (withPartitionCertificate W hS (symbolFamily P hS)) :=
  ⟨(jointFaithful_of_components hS hCW hℓ hP hM hH hWN hW hR hs hCarayol).1,
    fun P hO I => jointFaithful_scoped hS P (scopedOfOrigin hS P hO)
      (scopedRealizations_of_componentsM hS P hO hCarayol I) hCW hℓ hM hH hs⟩

/-! ## The constructed components are an instance of the restated form -/

/-- **The constructed components** `msComponent` as restated local components. -/
def msLocalComponents (hMiy : MiyakeThm4617) : LocalComponentsM hS Q S :=
  fun U hU _A hB hJ D q hq s hs =>
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    letI : Fact q.Prime := ⟨(hU q hq).1⟩
    msComponent D hU hB hJ hq hMiy s hs

/-- The Whittaker normalization at the constructed components (PROVED, by construction). -/
theorem msLocalComponents_whittaker (hMiy : MiyakeThm4617) :
    (msLocalComponents hS (Q := Q) (S := S) hMiy).Whittaker :=
  fun U hU _A hB hJ D q hq s hs =>
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    letI : Fact q.Prime := ⟨(hU q hq).1⟩
    msComponent_whittaker D hU hB hJ hq hMiy s hs

/-- The interchange at the constructed components (PROVED). -/
theorem msLocalComponents_interchange (hMiy : MiyakeThm4617) :
    (msLocalComponents hS (Q := Q) (S := S) hMiy).Interchange :=
  fun U hU _A hB hJ D q hq s hs r hr =>
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    letI : Fact q.Prime := ⟨(hU q hq).1⟩
    msComponent_interchange D hU hB hJ hq hMiy s hs r hr

/-- `MsPrintedLeaves` is the conjunction of the three remaining predicates at the constructed
components (PROVED, definitional rearrangement). -/
theorem msPrintedLeaves_iff (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal)
    (hCarayol : CarayolRefold.CarayolThmAFrob) (hMiy : MiyakeThm4617) :
    MsPrintedLeaves hS Q S htwo hCarayol hMiy ↔
      (msLocalComponents hS (Q := Q) (S := S) hMiy).CasselmanThm1 ∧
      (msLocalComponents hS (Q := Q) (S := S) hMiy).CasselmanOldspace ∧
      (msLocalComponents hS (Q := Q) (S := S) hMiy).Carayol htwo hCarayol := by
  constructor
  · intro h
    exact ⟨fun U hU A hB hJ D q hq s hs r hr => (h U hU A hB hJ D q hq s hs).1 r hr,
      fun U hU A hB hJ D q hq s hs => (h U hU A hB hJ D q hq s hs).2.1,
      fun U hU A hB hJ D q hq s hs Qp r hr => (h U hU A hB hJ D q hq s hs).2.2 Qp r hr⟩
  · rintro ⟨h1, h2, h3⟩ U hU A hB hJ D q hq s hs
    exact ⟨fun r hr => h1 U hU A hB hJ D q hq s hs r hr, h2 U hU A hB hJ D q hq s hs,
      fun Qp r hr => h3 U hU A hB hJ D q hq s hs Qp r hr⟩

/-- The restated inputs at the constructed components, from the printed leaves there. -/
def msSourceLocalInputs (Q : EvenSource W C τ) (hO : PhaseOrigin Q.phaseData)
    (hCarayol : CarayolRefold.CarayolThmAFrob) (hMiy : MiyakeThm4617)
    (hL : MsPrintedLeaves hS Q (scopedOfSource hS Q hO) (origin_two hS Q hO) hCarayol hMiy) :
    SourceLocalInputsM hS Q hO hCarayol where
  components := msLocalComponents hS hMiy
  whittaker := msLocalComponents_whittaker hS hMiy
  casselman := ((msPrintedLeaves_iff hS _ hCarayol hMiy).mp hL).1
  oldspace := ((msPrintedLeaves_iff hS _ hCarayol hMiy).mp hL).2.1
  interchange := msLocalComponents_interchange hS hMiy
  carayol := ((msPrintedLeaves_iff hS _ hCarayol hMiy).mp hL).2.2

end ZInQ.Manuscript.RC.Ms2AppFLocal
