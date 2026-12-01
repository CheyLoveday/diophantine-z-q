import ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedSourceAttachment
import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBMain

/-!
# Source attachments from the joint Carayol leaf

The attachments of a placed row (`PlacedCuspLists.sourceAttachments`) are an existential choice
in the per-set input `PlacedGaloisInput`. Here they are built from the joint printed leaf
`CarayolThmAJointDet` (Carayol 1986, Théorème A, UNREAD), exactly as
`PlacedCuspLists.attachmentsOfCarayol` builds them from `CarayolThmAFrob`: restrict the
receiving prime to the coefficient field of the source, take the representation of the leaf at
the coefficient place above two, and extend scalars along the completed inclusion.

Because the attachment *is* the representation of the joint leaf (after extension of scalars),
the leaf's two local clauses at a tested prime `q ∥ N` hold for the attached representation
itself (no identification of two representations is needed):

* the ramified line (`RamLineAt`, with Frobenius value a lift of `a_q`), from
  `RamLineClause` and `ramLineAt_map`;
* the determinant on inertia (`DetFlip`), from `InertiaDetClause` and the quadratic
  nebentypus on inertia (`QuadOnInertia`, a hypothesis here), by `detFlip_of_inertiaDet'` and
  `detFlip_map`.

All results PROVED from the leaf.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2AppFLocal

open ZInQ.Manuscript.RC.EvenJoin
open ZInQ.Manuscript.RC AddressGenuine BlocksPerU HeckeRing.GL2 IsDedekindDomain NumberField
open PrintsArith ThetaCoeff
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped MatrixGroups

section Source

variable {L : Type} [AddCommGroup L] {ε : L →+ ZMod 2} {T : TypeData L ε}

/-- The local clauses of the joint leaf at the tested primes, for a representation attached
to a normalized source over a field with a complex embedding `κ`. -/
def JointLocalClauses (s : NormalizedCuspSource) {K : Type} [Field K] (κ : K →+* ℂ)
    (ρ : GalQ →* GL (Fin 2) K) : Prop :=
  letI : NeZero s.level := ⟨s.level_ne⟩
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ s.level → ¬ q ^ 2 ∣ s.level →
    (∃ u : (ZMod s.level)ˣ, ((u : ZMod s.level).cast : ZMod (s.level / q)) = 1 ∧
      s.newform.χ u ≠ 1) →
    (∃ a : K, κ a = s.coeff q ∧ EvenDensity.BridgeB.RamLineAt ρ q a) ∧
      (EvenDensity.BridgeB.QuadOnInertia s.newform q → EvenDensity.BridgeB.DetFlip ρ q)

/-- **The attachment of one source from the joint leaf**, together with the leaf's local
clauses at the tested primes for that very representation (PROVED from the leaf). -/
def jointAttachment (s : NormalizedCuspSource)
    {E : IntermediateField ℚ ℂ} [NumberField E] (hs : s.field ≤ E)
    (w : HeightOneSpectrum (𝓞 E)) (hw : (2 : 𝓞 E) ∈ w.asIdeal)
    (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
    (κ : FixedField w →+* ℂ)
    (hκ : ∀ x : E, κ (algebraMap E (FixedField w) x) = (x : ℂ))
    (ha : ∀ n, ∃ x : FixedField w, κ x = s.coeff n)
    (hχ : ∀ u, ∃ x : FixedField w, κ x = (s.char u : ℂ)) :
    {H : SourceAttachment (T := T) s.level (chooseFrob frobeniusExists) (s.eigen κ ha hχ) //
      JointLocalClauses s κ H.ρ} := by
  letI : NeZero s.level := ⟨s.level_ne⟩
  let K := DSCoeffExt.coeffField (s.newform.toCuspForm : PkgI4.CF s.level 2)
  have hKE : K ≤ E := s.attachment_field.trans_le hs
  let j := IntermediateField.inclusion hKE
  letI : NumberField K := {
    to_finiteDimensional := FiniteDimensional.of_injective j.toLinearMap j.injective }
  letI : Algebra K E := j.toAlgebra
  let Q := w.asIdeal.under (𝓞 K)
  have hQ : (2 : 𝓞 K) ∈ Q := by
    change algebraMap (𝓞 K) (𝓞 E) 2 ∈ w.asIdeal
    rwa [map_ofNat]
  have hQ0 : Q ≠ ⊥ := fun h => two_ne_zero (Ideal.mem_bot.mp (h ▸ hQ))
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, inferInstance, hQ0⟩
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let data := hJoint s.level s.newform 2 v (by exact_mod_cast hQ)
  let ρ := data.choose
  obtain ⟨hc, hgood, hram, hinert⟩ := data.choose_spec
  let e : v.adicCompletion K →+* w.adicCompletion E := v.adicCompletionExtension K E w
  let ρE : GalQ →* GL (Fin 2) (FixedField w) := (Matrix.GeneralLinearGroup.map e).comp ρ
  have he (x : K) : κ (e (algebraMap K (v.adicCompletion K) x)) = (x : ℂ) := by
    change κ (v.adicCompletionExtension K E w (x : v.adicCompletion K)) = _
    rw [v.adicCompletionExtension_coe K E w x]
    exact hκ (j x)
  have hmat (g : GalQ) :
      (ρE g : Matrix (Fin 2) (Fin 2) (FixedField w)) =
        (ρ g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).map e := rfl
  have hconj : ∀ g, ρE g = 1 * Matrix.GeneralLinearGroup.map e (ρ g) * 1⁻¹ := fun g => by
    rw [inv_one, mul_one, one_mul]
    rfl
  refine ⟨SourceAttachment.ofCusp _ _ _ _ ρE ?_ ?_, ?_⟩
  · simp only [hmat]
    exact (Units.continuous_val.comp hc).matrix_map
      (v.continuous_adicCompletionExtension K E w)
  · intro q hq
    have hqn : q.Coprime s.level := hq.2
    have hq2 : ¬ q ∣ 2 := fun h => hq.1.ne_two ((Nat.prime_dvd_prime_iff_eq hq.1.1
      Nat.prime_two).mp h)
    obtain ⟨hI, hF⟩ := hgood q hq.1.1 hqn hq2
    refine ⟨?_, ?_⟩
    · intro Q hQ hqQ g hg
      let := hQ.isPrime
      have hqQ' : (q : Zbar) ∈ Q := by exact_mod_cast hqQ
      obtain ⟨z, hz, rfl⟩ := PrimeComparison.inertia Q hq.1.1 hqQ' hg
      have h1 := hI _ (PrimeComparison.liesOver Q hq.1.1 hqQ') z hz
      change Matrix.GeneralLinearGroup.map e (ρ (z : GalQ)) = 1
      rw [h1, map_one]
    · obtain ⟨Q, hQ, hqQ, hf⟩ := chooseFrob_spec frobeniusExists hq.1.1
      let := hQ.isPrime
      have hqQ' : (q : Zbar) ∈ Q := by exact_mod_cast hqQ
      obtain ⟨htr, c, hc, hdet⟩ := hF _ _ (PrimeComparison.liesOver Q hq.1.1 hqQ')
        (PrimeComparison.arithFrob Q hq.1.1 hqQ' hQ hf)
      change GoodValues ρE _ (s.eigen (T := T) κ ha hχ).a (s.eigen (T := T) κ ha hχ).χ q
      constructor
      · rw [hmat, ← AddMonoidHom.map_trace e, htr]
        apply κ.injective
        rw [he, s.eigen_a]
        rfl
      · rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det e, hdet]
        apply κ.injective
        rw [he, map_mul, map_natCast, s.eigen_char κ ha hχ hq.2, charAt_apply]
        exact hc
  · intro q hq hq2 hqN hq2N hwit
    refine ⟨⟨e (EvenDensity.BridgeB.apAt s.newform v q), ?_, ?_⟩, fun hquad => ?_⟩
    · change κ (e (algebraMap K (v.adicCompletion K) _)) = _
      rw [he]
      rfl
    · exact EvenDensity.BridgeB.ramLineAt_map e ρ ρE 1 hconj
        (hram q hq (by exact hq2) hqN hq2N hwit)
    · exact EvenDensity.BridgeB.detFlip_map e ρ ρE 1 hconj
        (EvenDensity.BridgeB.detFlip_of_inertiaDet' s.newform hinert hq (by exact hq2) hquad)

end Source

section Inventory

variable {L : Type} [AddCommGroup L] {ε : L →+ ZMod 2}
variable {T : TypeData L ε}
variable {D : Type} [Fintype D] {N : ℕ} [NeZero N]
variable {m : D → ℕ} {a : D → ℕ → ℂ}
variable {A : ∀ b, CuspBlockExpansion (m b) (a b)} {hm : ∀ b, m b ∣ N}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable (P : PlacedCuspLists A hm v)

/-- **Attach one representation per distinct source from the joint leaf** (PROVED from the
leaf), with the local clauses of the leaf on each attached representation. -/
def attachmentsOfJointWithClauses (hLi : OldNewIndependenceWeightTwo)
    (h2 : (2 : 𝓞 F) ∈ v.asIdeal) (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) :
    ∀ s, {H : SourceAttachment ((P.inventory T hLi).sourceLevel s) (chooseFrob frobeniusExists)
      ((P.inventory T hLi).source s) // JointLocalClauses s.val P.κ H.ρ} := by
  intro s
  have hs : s.val.field ≤ P.E := by
    obtain ⟨x, hx⟩ := cuspSource_exists _ s
    rw [← hx]
    exact P.source_mem x
  exact jointAttachment s.val hs P.w (P.two_mem_receiving h2) hJoint P.κ
    (constituentComplexEmbedding_constituent P.w) _ _

/-- The attachments from the joint leaf. -/
def attachmentsOfJoint (hLi : OldNewIndependenceWeightTwo)
    (h2 : (2 : 𝓞 F) ∈ v.asIdeal) (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) :
    ∀ s, SourceAttachment ((P.inventory T hLi).sourceLevel s) (chooseFrob frobeniusExists)
      ((P.inventory T hLi).source s) :=
  fun s => (attachmentsOfJointWithClauses P hLi h2 hJoint s).val

/-- The local clauses of the joint leaf hold for the attached representations. -/
theorem attachmentsOfJoint_clauses (hLi : OldNewIndependenceWeightTwo)
    (h2 : (2 : 𝓞 F) ∈ v.asIdeal) (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet) (s) :
    JointLocalClauses s.val P.κ (attachmentsOfJoint (T := T) P hLi h2 hJoint s).ρ :=
  (attachmentsOfJointWithClauses P hLi h2 hJoint s).property

end Inventory

end ZInQ.Manuscript.RC.Ms2AppFLocal
