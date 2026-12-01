import ZInQKernel.Contrib.OneProof.AppFRealization.Producer

/-!
# The ramified local inputs from the printed theorems

`PlacedCuspLists.RamifiedPrincipalInputsAt` (GLUE, tex 9773–9840,
9855–9861) asks, at a tested prime `p` and for every source of the row whose
level `p` divides, for a local principal-series action with its newvector,
the Carayol comparison of its inducing pair with the attached Galois
representation, and the Whittaker reading of its newvector. This file
splits it into:

* **the local component** of the source at `p`, realized over the receiving
  completion (`LocalComponent`): a smooth, admissible, irreducible,
  infinite-dimensional action of `GL₂(ℚ_p)`, its central character reading
  the source nebentypus on norm-one scalars, and a nonzero vector fixed by
  `K₁(p)` (the newform vector: the tested prime divides the level exactly
  once, `tested_sourceLevel_exponent_one`). The tree has no adelic local
  component of a newform, so this is an explicit input;
* the Whittaker normalization of that vector (`WhittakerLeaf`, the
  manuscript's Fourier comparison, tex 9841–9856);
* three printed statements on that action, each in the form of its print
  (`CasselmanThm1Leaf`, `CasselmanOldspaceLeaf`, `CarayolThmALeaf`) and the
  interchange of inducing characters (`InterchangeLeaf`, tex 9825–9827).

`ramifiedPrincipalInputsAt_of_components` proves the GLUE statement from
these, and `principalInputsLeaf_of_components` the per-source leaf of the
realization producer. The conductor is computed in the kernel: the central
character has conductor one (`sourceCentralCharacter_of_tested`,
`charConductor_of_localUnitResidue`), so the conductor of the action is one
(`O12Local.conductor_one`), and the ordered principal-series case is read
off Casselman's classification (`O12Local.ordered_principal`).

Page readings: the locators below are those the manuscript gives; none of
the pages was read for this file (UNREAD).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppFRealization

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix PrintsArith
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField

/-! ## Representation-theoretic predicates -/

section Rep

variable (p : ℕ) [Fact p.Prime] {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- The principal congruence test: integral entries, unit determinant, and
congruent to the identity modulo `p^n`. -/
def atPrincipal (n : ℕ) (g : GL (Fin 2) ℚ_[p]) : Prop :=
  let M : Matrix (Fin 2) (Fin 2) ℚ_[p] := g
  (∀ i j, ‖M i j‖ ≤ 1) ∧ ‖M.det‖ = 1 ∧
    ∀ i j, ‖M i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ ((p : ℝ)⁻¹) ^ n

/-- The vectors fixed by the principal congruence subgroup of level `p^n`. -/
def principalSpace (π : LocalAction p E V) (n : ℕ) : Submodule E V where
  carrier := {v | ∀ g, atPrincipal p n g → π g v = v}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw g hg
    rw [map_add, hv g hg, hw g hg]
  smul_mem' := by
    intro c v hv g hg
    rw [map_smul, hv g hg]

/-- Every vector is fixed by some open compact subgroup. -/
def IsSmoothAction (π : LocalAction p E V) : Prop :=
  ∀ v : V, ∃ n, v ∈ principalSpace p π n

/-- The fixed vectors of every principal congruence subgroup are finite in
number of dimensions. -/
def IsAdmissibleAction (π : LocalAction p E V) : Prop :=
  ∀ n, FiniteDimensional E (principalSpace p π n)

/-- The space is nonzero and has no stable subspace other than `0` and the
whole space. -/
def IsIrreducibleAction (π : LocalAction p E V) : Prop :=
  Nontrivial V ∧ ∀ W' : Submodule E V, (∀ g, ∀ x ∈ W', π g x ∈ W') → W' = ⊥ ∨ W' = ⊤

end Rep

/-! ## The local component of a source at a tested prime -/

section Component

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSource W C τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel P b)
  (evenBlockSeries P hS i b)}
variable [NeZero (movingLevel P U)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvd (P := P)) v)
variable {p : ℕ} [Fact p.Prime]

variable (A) in
/-- The distinct sources of the actual lists of a row. -/
abbrev RowSources : Type := ↥(cuspSources (distinctCuspColumns A (evenBlockLevel_dvd (P := P))))

/-- **The local component of a source at `p`, realized over the receiving
completion** (interface; tex 9773–9776 for the unitary adelic
normalization). The fixed vector is the vector of the newform at `K₁(p)`. -/
structure LocalComponent (s : RowSources A) where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module (FixedField D.w) V]
  π : LocalAction p (FixedField D.w) V
  smooth : IsSmoothAction p π
  admissible : IsAdmissibleAction p π
  irreducible : IsIrreducibleAction p π
  infinite : ¬ FiniteDimensional (FixedField D.w) V
  χ : LocalCharacter p (FixedField D.w)
  central : centralAction p π χ
  central_source : SourceCentralCharacterAt D.κ s χ
  v : V
  v_fixed : v ∈ levelSpace p π 1
  v_ne_zero : v ≠ 0

attribute [instance] LocalComponent.addV LocalComponent.modV

variable {D}

/-- Manuscript (tex 9841–9856): the Whittaker functional of the local
component, normalized on its newvector, has diagonal value `a_p / p`. -/
def LocalComponent.WhittakerLeaf {s : RowSources A} (Λ : LocalComponent D (p := p) s) : Prop :=
  s.val.LocalWhittakerDiagonal D.κ Λ.π Λ.v

/-- PRINT: Casselman, Math. Ann. 201 (1973), Theorem 1, pp. 302–306
(UNREAD). For the irreducible admissible infinite-dimensional local
component, at its conductor `c` (the least level with a nonzero `K₁(p^c)`
fixed vector): a principal series `Ind(μ₁, μ₂)` (normalized induction with
the half-modulus `half`) has `c = a(μ₁) + a(μ₂)`; a special representation
has `c = 1` only as an unramified twist, otherwise `c ≥ 2`; a supercuspidal
representation has `c ≥ 2`. -/
def LocalComponent.CasselmanThm1Leaf {s : RowSources A} (Λ : LocalComponent D (p := p) s)
    (half : LocalCharacter p (FixedField D.w)) : Prop :=
  ∀ c, repConductor p Λ.π c → CasselmanCases p Λ.π half Λ.χ c

/-- PRINT: Casselman, Math. Ann. 201 (1973), Corollary, p. 306, and
Theorem 4, p. 313 (UNREAD). At the conductor `c`, the `K₁(p^n)`-fixed
space has dimension `n + 1 - c`. -/
def LocalComponent.CasselmanOldspaceLeaf {s : RowSources A} (Λ : LocalComponent D (p := p) s) :
    Prop :=
  ∀ c, repConductor p Λ.π c → CasselmanOldspace p Λ.π c

/-- Manuscript (tex 9825–9827): an irreducible principal series is
isomorphic to the one with its inducing characters interchanged. -/
def LocalComponent.InterchangeLeaf {s : RowSources A} (Λ : LocalComponent D (p := p) s)
    (half : LocalCharacter p (FixedField D.w)) : Prop :=
  PrincipalInterchange p Λ.π half

/-- PRINT: Carayol, Ann. Sci. ENS 19 (1986), §§0.3–0.7, Théorème A,
pp. 409–411 (UNREAD), in the principal-series case. For the attached
representation `ρ` of the source and the local component written as
`Ind(μ₁, μ₂)`, the restriction of `ρ` to the decomposition group at `p` is
`σ(Π^∨)^∨`, read through the reciprocity map `C`: on the Weil group the
two lines are `μ₁⁻¹ · |·|^{1/2}` and `μ₂⁻¹ · |·|^{1/2}` up to the duals. -/
def LocalComponent.CarayolThmALeaf {s : RowSources A} (Λ : LocalComponent D (p := p) s)
    {Q : LocalPair p} (ρ : GalQ →* GL (Fin 2) (FixedField D.w)) (Crec : ReciprocityAt Q)
    (half : LocalCharacter p (FixedField D.w)) : Prop :=
  ∀ μ₁ μ₂ : LocalCharacter p (FixedField D.w), charConductor p μ₁ 0 → charConductor p μ₂ 1 →
    Nonempty (InducedModel p Λ.π half μ₁ μ₂) →
    Nonempty (CarayolPrincipal Q ρ Crec μ₁ μ₂ half)

variable (D)
variable (hLi : OldNewIndependenceWeightTwo) (H : D.sourceAttachments (hS := hS) hLi)
variable (hU : ∀ q ∈ U, (evenTypes W.S hS.1).Good q)
variable (hB : IsMovingCharacter P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter P i j.val (A (some j)).χ)

include hU hB hJ in
/-- **The GLUE statement from the local components and the printed
leaves.** -/
theorem ramifiedPrincipalInputsAt_of_components (hpU : p ∈ U) {Q : LocalPair p}
    (Crec : ReciprocityAt Q) (half : LocalCharacter p (FixedField D.w))
    (Λ : ∀ s : RowSources A, p ∣ s.val.level → LocalComponent D (p := p) s)
    (hW : ∀ s hs, (Λ s hs).WhittakerLeaf)
    (h1 : ∀ s hs, (Λ s hs).CasselmanThm1Leaf half)
    (hold : ∀ s hs, (Λ s hs).CasselmanOldspaceLeaf)
    (hswap : ∀ s hs, (Λ s hs).InterchangeLeaf half)
    (hcar : ∀ s hs, (Λ s hs).CarayolThmALeaf (H s).ρ Crec half) :
    D.RamifiedPrincipalInputsAt hLi H Crec half := by
  classical
  intro s hs
  let L := Λ s hs
  have hχ := sourceCentralCharacter_of_tested hU hpU hB hJ D.κ s hs L.χ L.central_source
  have hcond : charConductor p L.χ 1 :=
    charConductor_of_localUnitResidue (hU p hpU).ne_two L.χ hχ
  have hlev : hasLevel p L.π 1 := ⟨L.v, L.v_fixed, L.v_ne_zero⟩
  have hex : ∃ n, hasLevel p L.π n := ⟨1, hlev⟩
  have hrep : repConductor p L.π (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hc : Nat.find hex = 1 := conductor_one p L.π L.χ L.central hcond hrep hlev le_rfl
  have hclass : CasselmanCases p L.π half L.χ 1 := hc ▸ h1 s hs _ hrep
  have hold1 : CasselmanOldspace p L.π 1 := hc ▸ hold s hs _ hrep
  obtain ⟨μ₁, μ₂, h₁, h₂, -, ⟨M⟩⟩ := ordered_principal p L.π half L.χ hcond hclass (hswap s hs)
  let J : LocalPrincipalAction half :=
    { V := L.V
      π := L.π
      χ := L.χ
      v := L.v
      v_fixed := L.v_fixed
      v_ne_zero := L.v_ne_zero
      central := L.central
      μ₁ := μ₁
      μ₂ := μ₂
      unramified := h₁
      ramified := h₂
      induced := M
      oldspace := hold1
      interchange := hswap s hs }
  exact ⟨J, L.central_source, hcar s hs μ₁ μ₂ h₁ h₂ ⟨M⟩, fun _ => hW s hs⟩

end Component

/-! ## The per-source leaf of the realization producer -/

section Family

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
variable (hS : SupportSpec W)

/-- **The local components of one source**: for every tested set, every
actual list of it, every placed row of that list, every tested prime and
every source of the row whose level the prime divides. -/
def LocalComponents (Q : EvenSource W C τ) (S : ScopedSource Q) : Type 1 :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ s : RowSources A, q ∣ s.val.level → LocalComponent D (p := q) s

variable {hS} {Q : EvenSource W C τ} {S : ScopedSource Q}

/-- The Whittaker normalization at every local component of the source. -/
def LocalComponents.Whittaker (Λ : LocalComponents hS Q S) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level), (Λ U hU A D q hq s hs).WhittakerLeaf

/-- Casselman's Theorem 1 at every local component, with the half-modulus
of every positive square root of the prime. -/
def LocalComponents.CasselmanThm1 (Λ : LocalComponents hS Q S) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level) (r : (FixedField D.w)ˣ),
        D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
          (Λ U hU A D q hq s hs).CasselmanThm1Leaf (halfModulusOfRoot q r)

/-- Casselman's oldspace dimension at every local component. -/
def LocalComponents.CasselmanOldspace (Λ : LocalComponents hS Q S) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level), (Λ U hU A D q hq s hs).CasselmanOldspaceLeaf

/-- The interchange of inducing characters at every local component. -/
def LocalComponents.Interchange (Λ : LocalComponents hS Q S) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level) (r : (FixedField D.w)ˣ),
        D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
          (Λ U hU A D q hq s hs).InterchangeLeaf (halfModulusOfRoot q r)

/-- Carayol's Théorème A at every local component, for the attachments of
`CarayolThmAFrob`, the local Weil reciprocity of every local pair and the
half-modulus of every positive square root of the prime. -/
def LocalComponents.Carayol (Λ : LocalComponents hS Q S) (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal)
    (hCarayol : CarayolRefold.CarayolThmAFrob) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level) (Qp : LocalPair q) (r : (FixedField D.w)ˣ),
        D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
          (Λ U hU A D q hq s hs).CarayolThmALeaf
            ((D.attachmentsOfCarayol (T := evenTypes W.S hS.1) oldNewIndependenceWeightTwo_proved
              htwo hCarayol) s).ρ
            (localWeilReciprocity Qp) (halfModulusOfRoot q r)

variable (hS) in
/-- **The per-source leaf of the producer from the local components and the
printed leaves.** -/
theorem principalInputsLeaf_of_components (Q : EvenSource W C τ) (S : ScopedSource Q)
    (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (Λ : LocalComponents hS Q S) (hW : Λ.Whittaker) (h1 : Λ.CasselmanThm1)
    (hold : Λ.CasselmanOldspace) (hswap : Λ.Interchange)
    (hcar : Λ.Carayol htwo hCarayol) :
    PrincipalInputsLeaf hS Q S htwo hCarayol := by
  intro U hU A hB hJ D _ q hq Qp r hr
  let : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
  let : Fact q.Prime := ⟨(hU q hq).1⟩
  exact ramifiedPrincipalInputsAt_of_components D oldNewIndependenceWeightTwo_proved
    (D.attachmentsOfCarayol oldNewIndependenceWeightTwo_proved htwo hCarayol) hU hB hJ hq
    (localWeilReciprocity Qp) (halfModulusOfRoot q r) (Λ U hU A D q hq)
    (fun s hs => hW U hU A D q hq s hs) (fun s hs => h1 U hU A D q hq s hs r hr)
    (fun s hs => hold U hU A D q hq s hs) (fun s hs => hswap U hU A D q hq s hs r hr)
    (fun s hs => hcar U hU A D q hq s hs Qp r hr)

end Family

end ZInQ.Manuscript.RC.AppFRealization
