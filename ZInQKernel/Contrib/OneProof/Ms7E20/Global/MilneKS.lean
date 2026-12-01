import ZInQKernel.Contrib.CloudB3RC53.RankCounts.GlobalPrints

/-!
# Milne's `K_S` is the field `unramifiedOutside K S` (lane E20)

Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, p. 48: `K_S` is the maximal subfield of
`K^s` ramified only in `S`. The field `unramifiedOutside K S` (`RankCounts/GlobalPrints.lean`) is
defined as the supremum of the finite *normal* subextensions of `AlgebraicClosure K` that are
unramified outside `S` (predicate `IsUnramifiedOutside`). This file defines Milne's field literally,
as the supremum of *all* finite subextensions unramified outside `S`,

  `milneKS K S := ⨆ (L) (_ : FiniteDimensional K L ∧ IsUnramifiedOutside K S L), L`,

and proves:

* `milneKS_eq_unramifiedOutside`: `milneKS K S = unramifiedOutside K S`;
* `isUnramifiedOutside_iff_le_milneKS`: a finite subextension is unramified outside `S` iff it is
  contained in `milneKS K S`; and `le_milneKS_of_forall`: every subextension all of whose finite
  subextensions are unramified outside `S` is contained in `milneKS K S`. So `milneKS K S` is
  literally the largest subfield of `K̄` ramified only in `S`.
* the closure properties behind these (being unramified outside `S` is preserved by):
  - conjugation and, more generally, `K`-isomorphism: `isUnramifiedOutside_of_algEquiv`,
    `isUnramifiedOutside_map`;
  - finite composita: `isUnramifiedOutside_sup`;
  - finite subextensions: `isUnramifiedOutside_of_le`;
  - normal closure: `isUnramifiedOutside_normalClosure`.

Method. For a finite Galois extension `E/K` with group `G`, a prime `P` of `𝓞 E` and an
intermediate field `F` with fixing group `H`, the inertia counts `e(P | K) = |I_G(P)|`,
`e(P | F) = |I_H(P)| = |I_G(P) ∩ H|` (Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn`) and the
tower formula `e(P | K) = e(P ∩ F | K) · e(P | F)` give
`e(P ∩ F | K) = 1 ↔ I_G(P) ≤ H ↔ F ⊆ E^{I_G(P)}` (`ramificationIdx_under_eq_one_iff`). Hence the
intermediate fields of `E` unramified outside `S` are exactly those contained in the intersection
of the fixed fields of the inertia groups of the primes above `v ∉ S`; this class is closed under
arbitrary suprema and under passing to subfields (`isUnramifiedOutside_of_le_iSup`). The
predicate `IsUnramifiedOutside` (stated with the integral closure of `𝓞 K` in `L`) is moved to
`𝓞 L` along `𝓞 K`-algebra isomorphisms, which preserve ramification indices
(`ramificationIdx_map_algEquiv`).

All declarations other than the definitions are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E20

open NumberField IsDedekindDomain ZInQ.Contrib.CloudB3RC53.RankCounts

/-! ### Ramification indices under ring isomorphisms -/

/-- The ramification index of a prime over `R` is invariant under `R`-algebra isomorphisms. -/
theorem ramificationIdx_map_algEquiv {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R S'] (f : S ≃ₐ[R] S') (q : Ideal S) [q.IsPrime] :
    (q.map f).ramificationIdx R = q.ramificationIdx R := by
  let p := q.under R
  have : (q.map f).IsPrime := Ideal.map_isPrime_of_equiv f
  have hlo : (q.map f).LiesOver p := by
    refine ⟨?_⟩
    ext x
    simp only [p, Ideal.under, Ideal.mem_comap]
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro h
      exact ⟨_, h, f.commutes x⟩
    · rintro ⟨y, hy, hxy⟩
      rw [← f.commutes x] at hxy
      rwa [← f.injective hxy]
  let Sq := Localization.AtPrime q
  let Sq' := Localization.AtPrime (q.map f)
  let e : Sq ≃ₐ[R] Sq' :=
    Localization.localAlgEquiv q (q.map f) f (Ideal.comap_map_of_bijective f f.bijective).symm
  let : Algebra Sq Sq' := e.toRingHom.toAlgebra
  have : IsScalarTower R Sq Sq' := IsScalarTower.of_algHom e.toAlgHom
  let e' : (Sq ⧸ p.map (algebraMap R Sq)) ≃ₐ[Sq] Sq' ⧸ p.map (algebraMap R Sq') :=
    Ideal.quotientEquivAlg _ _ (AlgEquiv.ofBijective (Algebra.ofId Sq Sq') (by exact e.bijective))
      (by rw [Ideal.map_map, IsScalarTower.algebraMap_eq R Sq Sq']; rfl)
  rw [Ideal.ramificationIdx_eq p q, Ideal.ramificationIdx_eq p (q.map f),
    e'.toLinearEquiv.length_eq, Module.length_eq_of_surjective e.surjective]

/-- "Every prime over `p` has ramification index one" is transported along an `R`-algebra
isomorphism. -/
theorem ramificationIdx_eq_one_of_algEquiv {R B B' : Type*} [CommRing R] [CommRing B]
    [CommRing B'] [Algebra R B] [Algebra R B'] (e : B ≃ₐ[R] B') (p : Ideal R)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.LiesOver p → Q.ramificationIdx R = 1) :
    ∀ Q : Ideal B', Q.IsPrime → Q.LiesOver p → Q.ramificationIdx R = 1 := by
  intro Q hQ hlo
  have hQ' : (Q.comap e).IsPrime := Ideal.comap_isPrime e Q
  have hlo' : (Q.comap e).LiesOver p := by
    refine ⟨?_⟩
    rw [hlo.over]
    ext x
    simp [Ideal.under, Ideal.mem_comap]
  have hmap : (Q.comap e).map e = Q := Ideal.map_comap_of_surjective e e.surjective Q
  rw [← hmap, ramificationIdx_map_algEquiv e]
  exact h _ hQ' hlo'

/-! ### Unramified outside `S`, for a number field over `K` -/

section NF

variable (K : Type) [Field K] [NumberField K]

/-- A number field `E` over `K` is **unramified outside `S`** if every prime of `𝓞 E` above a
prime `v ∉ S` of `K` has ramification index one over `𝓞 K` (no condition at infinite places). -/
def IsUnramifiedOutsideNF (S : Set (HeightOneSpectrum (𝓞 K))) (E : Type) [Field E]
    [NumberField E] [Algebra K E] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ Q : Ideal (𝓞 E), Q.IsPrime →
    Q.LiesOver v.asIdeal → Q.ramificationIdx (𝓞 K) = 1

variable {K}

omit [NumberField K] in
/-- `IsUnramifiedOutside` for a subextension `L` of `K̄` is `IsUnramifiedOutsideNF` for any number
field `K`-isomorphic to `L`: the integral closure of `𝓞 K` in `L` is `𝓞 K`-isomorphic to `𝓞 E`. -/
theorem isUnramifiedOutside_iff_of_algEquiv (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) (E : Type) [Field E] [NumberField E]
    [Algebra K E] (e : L ≃ₐ[K] E) :
    IsUnramifiedOutside K S L ↔ IsUnramifiedOutsideNF K S E := by
  let φ₁ : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] integralClosure (𝓞 K) E :=
    (e.restrictScalars (𝓞 K)).mapIntegralClosure
  let φ₂ : integralClosure (𝓞 K) E ≃ₐ[𝓞 K] 𝓞 E :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) E) E (𝓞 E)
  let φ := φ₁.trans φ₂
  constructor
  · intro h v hv
    exact ramificationIdx_eq_one_of_algEquiv φ v.asIdeal (h v hv)
  · intro h v hv
    exact ramificationIdx_eq_one_of_algEquiv φ.symm v.asIdeal (h v hv)

omit [NumberField K] in
/-- `IsUnramifiedOutsideNF` is invariant under `K`-isomorphism. -/
theorem isUnramifiedOutsideNF_of_algEquiv (S : Set (HeightOneSpectrum (𝓞 K)))
    {E E' : Type} [Field E] [NumberField E] [Algebra K E] [Field E'] [NumberField E']
    [Algebra K E'] (e : E ≃ₐ[K] E') (h : IsUnramifiedOutsideNF K S E) :
    IsUnramifiedOutsideNF K S E' := fun v hv =>
  ramificationIdx_eq_one_of_algEquiv (RingOfIntegers.mapAlgEquiv e) v.asIdeal (h v hv)

omit [NumberField K] in
/-- **`IsUnramifiedOutside` is invariant under `K`-isomorphism** of subextensions of `K̄` (no
finiteness needed). -/
theorem isUnramifiedOutside_of_algEquiv (S : Set (HeightOneSpectrum (𝓞 K)))
    {L L' : IntermediateField K (AlgebraicClosure K)} (e : L ≃ₐ[K] L')
    (h : IsUnramifiedOutside K S L) : IsUnramifiedOutside K S L' := fun v hv =>
  ramificationIdx_eq_one_of_algEquiv (e.restrictScalars (𝓞 K)).mapIntegralClosure v.asIdeal
    (h v hv)

/-! ### Inertia groups -/

variable {E : Type} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]

/-- For `E/K` Galois and `F` an intermediate field, the fixing group of `F` is a Galois group of
`𝓞 E` over `𝓞 F`. -/
theorem isGaloisGroup_fixingSubgroup (F : IntermediateField K E) :
    IsGaloisGroup (fixingSubgroup Gal(E/K) (F : Set E)) (𝓞 F) (𝓞 E) :=
  IsGaloisGroup.of_isFractionRing _ (𝓞 F) (𝓞 E) F E

/-- `|I_G(P)| = e(P | K)`. -/
theorem card_inertia_eq_ramificationIdx (P : Ideal (𝓞 E)) [P.IsPrime] :
    Nat.card (P.inertia Gal(E/K)) = P.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.under (𝓞 K)) P,
    Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 K)) P Gal(E/K)]

/-- `|I_H(P)| = e(P | F)` for `H` the fixing group of `F`. -/
theorem card_inertia_fixingSubgroup_eq_ramificationIdx (F : IntermediateField K E)
    (P : Ideal (𝓞 E)) [P.IsPrime] :
    Nat.card (P.inertia (fixingSubgroup Gal(E/K) (F : Set E))) = P.ramificationIdx (𝓞 F) := by
  have := isGaloisGroup_fixingSubgroup (K := K) F
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.under (𝓞 F)) P,
    Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 F)) P
      (fixingSubgroup Gal(E/K) (F : Set E))]

/-- **Inertia criterion**: for `E/K` Galois, `F` an intermediate field and `P` a prime of `𝓞 E`,
the prime `P ∩ 𝓞 F` is unramified over `K` iff the inertia group of `P` fixes `F`. -/
theorem ramificationIdx_under_eq_one_iff (F : IntermediateField K E) (P : Ideal (𝓞 E))
    [P.IsPrime] :
    (P.under (𝓞 F)).ramificationIdx (𝓞 K) = 1 ↔ P.inertia Gal(E/K) ≤ F.fixingSubgroup := by
  let H := fixingSubgroup Gal(E/K) (F : Set E)
  have htow := Ideal.ramificationIdx_tower (R := 𝓞 K) (P.under (𝓞 F)) P
  rw [← card_inertia_eq_ramificationIdx, ← card_inertia_fixingSubgroup_eq_ramificationIdx F]
    at htow
  have hpos : 0 < Nat.card (P.inertia H) := Nat.card_pos
  let J := (P.inertia H).map H.subtype
  have hJ : Nat.card J = Nat.card (P.inertia H) :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hJle : J ≤ P.inertia Gal(E/K) := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_inertia] at hσ
    rw [Ideal.mem_inertia]
    exact hσ
  have hJH : J ≤ H := Subgroup.map_subtype_le _
  constructor
  · intro h1
    rw [h1, one_mul] at htow
    have : J = P.inertia Gal(E/K) := Subgroup.eq_of_le_of_card_ge hJle (by rw [hJ, htow])
    rw [← this]
    exact hJH
  · intro hle
    have hge : P.inertia Gal(E/K) ≤ J := by
      intro σ hσ
      refine ⟨⟨σ, by exact hle hσ⟩, ?_, rfl⟩
      rw [Ideal.mem_inertia] at hσ
      rw [SetLike.mem_coe, Ideal.mem_inertia]
      exact hσ
    have heq : Nat.card (P.inertia Gal(E/K)) = Nat.card (P.inertia H) := by
      rw [← hJ, le_antisymm hJle hge]
    rw [heq] at htow
    have h2 : 1 * Nat.card (P.inertia H) =
        (P.under (𝓞 F)).ramificationIdx (𝓞 K) * Nat.card (P.inertia H) := by
      rw [one_mul]
      exact htow
    exact (Nat.eq_of_mul_eq_mul_right hpos h2).symm

/-- **Intermediate fields unramified outside `S`**: for `E/K` Galois, `F` is unramified outside
`S` iff `F` lies in the fixed field of the inertia group of every prime of `𝓞 E` above every
`v ∉ S`. -/
theorem isUnramifiedOutsideNF_iff (S : Set (HeightOneSpectrum (𝓞 K)))
    (F : IntermediateField K E) :
    IsUnramifiedOutsideNF K S F ↔ ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ P : Ideal (𝓞 E), P.IsPrime → P.LiesOver v.asIdeal →
        F ≤ IntermediateField.fixedField (P.inertia Gal(E/K)) := by
  constructor
  · intro h v hv P hP hlo
    rw [IntermediateField.le_iff_le, ← ramificationIdx_under_eq_one_iff F P]
    have : (P.under (𝓞 F)).LiesOver v.asIdeal :=
      Ideal.LiesOver.tower_bot P (P.under (𝓞 F)) v.asIdeal
    exact h v hv _ (Ideal.IsPrime.under _ _) this
  · intro h v hv Q hQ hlo
    obtain ⟨P, -, hP, hPQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal (𝓞 E))
      (Ideal.comap_bot_le_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
    have : P.LiesOver Q := ⟨hPQ.symm⟩
    have : P.LiesOver v.asIdeal := Ideal.LiesOver.trans P Q v.asIdeal
    rw [← hPQ, ramificationIdx_under_eq_one_iff F P, ← IntermediateField.le_iff_le]
    exact h v hv P hP this

end NF

/-! ### Subextensions of `K̄` unramified outside `S` -/

section Kbar

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- `L ≤ N` restricted to `N` lies in `U` iff `L` lies in the image of `U`. -/
theorem restrict_le_iff {Ω : Type*} [Field Ω] [Algebra K Ω] {L N : IntermediateField K Ω}
    (h : L ≤ N) (U : IntermediateField K N) :
    IntermediateField.restrict h ≤ U ↔ L ≤ U.map N.val := by
  constructor
  · intro hle x hx
    exact ⟨⟨x, h hx⟩, hle ((IntermediateField.mem_restrict h _).mpr hx), rfl⟩
  · intro hle y hy
    rw [IntermediateField.mem_restrict] at hy
    obtain ⟨z, hz, hzy⟩ := hle hy
    have : z = y := Subtype.ext hzy
    rwa [← this]

/-- **Main closure lemma**: inside a finite normal subextension `N` of `K̄`, the subextensions
unramified outside `S` are closed under suprema and subfields. -/
theorem isUnramifiedOutside_of_le_iSup (S : Set (HeightOneSpectrum (𝓞 K)))
    (N : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K N] [Normal K N]
    {ι : Type*} (f : ι → IntermediateField K (AlgebraicClosure K)) (hf : ∀ i, f i ≤ N)
    (hu : ∀ i, IsUnramifiedOutside K S (f i)) (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ ⨆ i, f i) : IsUnramifiedOutside K S L := by
  have : NumberField N := NumberField.of_module_finite K N
  have : IsGalois K N := { }
  have hLN : L ≤ N := hL.trans (iSup_le hf)
  rw [isUnramifiedOutside_iff_of_algEquiv S L (IntermediateField.restrict hLN)
    (IntermediateField.restrictAlgEquiv hLN), isUnramifiedOutsideNF_iff]
  intro v hv P hP hlo
  rw [restrict_le_iff]
  refine hL.trans (iSup_le fun i => ?_)
  have hi := (isUnramifiedOutside_iff_of_algEquiv S (f i) _
    (IntermediateField.restrictAlgEquiv (hf i))).mp (hu i)
  rw [isUnramifiedOutsideNF_iff] at hi
  rw [← restrict_le_iff (hf i)]
  exact hi v hv P hP hlo

/-- **Subfields**: a subextension of a finite subextension unramified outside `S` is unramified
outside `S`. -/
theorem isUnramifiedOutside_of_le (S : Set (HeightOneSpectrum (𝓞 K)))
    {L L' : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K L'] (hle : L ≤ L')
    (h : IsUnramifiedOutside K S L') : IsUnramifiedOutside K S L :=
  isUnramifiedOutside_of_le_iSup S (IntermediateField.normalClosure K L' (AlgebraicClosure K))
    (fun _ : Unit => L') (fun _ => IntermediateField.le_normalClosure L') (fun _ => h) L
    (hle.trans (le_iSup (fun _ : Unit => L') ()))

/-- **Composita**: the compositum of two finite subextensions unramified outside `S` is unramified
outside `S`. -/
theorem isUnramifiedOutside_sup (S : Set (HeightOneSpectrum (𝓞 K)))
    {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K L₁]
    [FiniteDimensional K L₂] (h₁ : IsUnramifiedOutside K S L₁)
    (h₂ : IsUnramifiedOutside K S L₂) : IsUnramifiedOutside K S (L₁ ⊔ L₂) := by
  let f : Bool → IntermediateField K (AlgebraicClosure K) := fun b => bif b then L₁ else L₂
  refine isUnramifiedOutside_of_le_iSup S
    (IntermediateField.normalClosure K ↥(L₁ ⊔ L₂) (AlgebraicClosure K)) f ?_ ?_ _
    (sup_le (le_iSup f true) (le_iSup f false))
  · intro b
    cases b
    · exact le_sup_right.trans (IntermediateField.le_normalClosure _)
    · exact le_sup_left.trans (IntermediateField.le_normalClosure _)
  · intro b
    cases b
    · exact h₂
    · exact h₁

/-- `K` itself is unramified outside `S`. -/
theorem isUnramifiedOutside_bot (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsUnramifiedOutside K S ⊥ :=
  isUnramifiedOutside_of_le_iSup S ⊥ (Empty.elim : Empty → IntermediateField K _)
    (fun i => i.elim) (fun i => i.elim) ⊥ bot_le

/-- **Normal closure**: the normal closure of a finite subextension unramified outside `S` is
unramified outside `S` (it is the compositum of the conjugates). -/
theorem isUnramifiedOutside_normalClosure (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (h : IsUnramifiedOutside K S L) :
    IsUnramifiedOutside K S (IntermediateField.normalClosure K L (AlgebraicClosure K)) :=
  isUnramifiedOutside_of_le_iSup S (IntermediateField.normalClosure K L (AlgebraicClosure K))
    (fun φ : L →ₐ[K] AlgebraicClosure K => φ.fieldRange)
    (fun φ => φ.fieldRange_le_normalClosure)
    (fun φ => isUnramifiedOutside_of_algEquiv S (AlgHom.equivFieldRange φ) h) _ le_rfl

omit [NumberField K] in
/-- **Conjugation**: a conjugate of a subextension unramified outside `S` is unramified outside
`S`. -/
theorem isUnramifiedOutside_map (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K))
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (h : IsUnramifiedOutside K S L) :
    IsUnramifiedOutside K S (L.map (g : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)) :=
  isUnramifiedOutside_of_algEquiv S (IntermediateField.equivMap L _) h

/-! ### Milne's `K_S` -/

variable (K) in
/-- **Milne's `K_S`** (Milne ADT, Ch. I, p. 48: the maximal subfield of `K^s` ramified only
in `S`): the compositum of all finite subextensions of `K̄/K` unramified outside `S`. -/
def milneKS (S : Set (HeightOneSpectrum (𝓞 K))) : IntermediateField K (AlgebraicClosure K) :=
  ⨆ (L : IntermediateField K (AlgebraicClosure K))
    (_ : FiniteDimensional K L ∧ IsUnramifiedOutside K S L), L

/-- **`milneKS K S = unramifiedOutside K S`**: Milne's `K_S` is the field used for `G_S`. -/
theorem milneKS_eq_unramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) :
    milneKS K S = unramifiedOutside K S := by
  apply le_antisymm
  · refine iSup₂_le fun L hL => ?_
    have := hL.1
    exact (IntermediateField.le_normalClosure L).trans
      (le_iSup₂_of_le (IntermediateField.normalClosure K L (AlgebraicClosure K))
        ⟨inferInstance, inferInstance, isUnramifiedOutside_normalClosure S L hL.2⟩ le_rfl)
  · exact iSup₂_le fun L hL => le_iSup₂_of_le L ⟨hL.1, hL.2.2⟩ le_rfl

/-- **Every finite subextension of `milneKS K S` is unramified outside `S`.** -/
theorem isUnramifiedOutside_of_le_milneKS (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (hL : L ≤ milneKS K S) : IsUnramifiedOutside K S L := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  have hmem : (α : AlgebraicClosure K) ∈ milneKS K S := hL α.2
  rw [milneKS, iSup_subtype'] at hmem
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup hmem
  rw [iSup_subtype'] at hs
  let f : s → IntermediateField K (AlgebraicClosure K) := fun j => (j.1 : IntermediateField K _)
  have hfin : ∀ j, FiniteDimensional K (f j) := fun j => j.1.2.1
  have hC : FiniteDimensional K ↥(⨆ j, f j) := IntermediateField.finiteDimensional_iSup_of_finite
  have hLeq : L = IntermediateField.adjoin K (L.val '' {α}) := by
    rw [← IntermediateField.adjoin_map, hα, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have hLC : L ≤ ⨆ j, f j := by
    rw [hLeq, IntermediateField.adjoin_le_iff, Set.image_singleton, Set.singleton_subset_iff]
    exact hs
  exact isUnramifiedOutside_of_le_iSup S
    (IntermediateField.normalClosure K ↥(⨆ j, f j) (AlgebraicClosure K)) f
    (fun j => (le_iSup f j).trans (IntermediateField.le_normalClosure _)) (fun j => j.1.2.2) L hLC

/-- A finite subextension is unramified outside `S` iff it lies in `milneKS K S`. -/
theorem isUnramifiedOutside_iff_le_milneKS (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    IsUnramifiedOutside K S L ↔ L ≤ milneKS K S :=
  ⟨fun h => le_iSup₂_of_le L ⟨inferInstance, h⟩ le_rfl,
    isUnramifiedOutside_of_le_milneKS S L⟩

/-- **Maximality**: a subextension all of whose finite subextensions are unramified outside `S`
lies in `milneKS K S`. -/
theorem le_milneKS_of_forall (S : Set (HeightOneSpectrum (𝓞 K)))
    (M : IntermediateField K (AlgebraicClosure K))
    (hM : ∀ L : IntermediateField K (AlgebraicClosure K), L ≤ M → FiniteDimensional K L →
      IsUnramifiedOutside K S L) :
    M ≤ milneKS K S := by
  intro x hx
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hfin : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hle : IntermediateField.adjoin K {x} ≤ M :=
    IntermediateField.adjoin_simple_le_iff.mpr hx
  have hu := hM _ hle hfin
  exact (isUnramifiedOutside_iff_le_milneKS S _).mp hu
    (IntermediateField.mem_adjoin_simple_self K x)

/-- Every finite subextension of `unramifiedOutside K S` is unramified outside `S`. -/
theorem isUnramifiedOutside_of_le_unramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (hL : L ≤ unramifiedOutside K S) : IsUnramifiedOutside K S L :=
  isUnramifiedOutside_of_le_milneKS S L (hL.trans (milneKS_eq_unramifiedOutside S).ge)

end Kbar

end ZInQ.Contrib.OneProof.Ms7E20
