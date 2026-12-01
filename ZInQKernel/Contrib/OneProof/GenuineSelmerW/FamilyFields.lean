import ZInQKernel.Contrib.OneProof.GenuineSelmerW.PinExisting
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Clearing

/-!
# The family fields of the genuine Selmer package, derived

Manuscript `diophantine_zq.tex`, the stage ultrafilter (tex 4401–4406), the genuine moving
character over `ℚ(√k)` with exact moving supports (tex 2720–2731, 3500–3702) and the Frobenius
datum of the clearing leaf (tex 5239–5247).

`FamilyPackage C D F h28 hI` carries a nonprincipal ultrafilter `U`, `hU`, a genuine moving
character `Ψ` over `C.K` with exact moving supports `hex`, and the address packages. Here:

* `famU`, `famU_le` (definition, PROVED): a nonprincipal ultrafilter on `ℕ` (the hyperfilter);
* `sqrtQbar k`, `sqrtQbar_sq` (definition, PROVED): one chosen square root of `k` in `ℚ̄`;
* `quadField_neg`, `quadField_eq_of_sq` (PROVED): `ℚ(−s) = ℚ(s)`, so all square roots of `k`
  generate the same subfield of `ℚ̄`;
* `GenuineFamilyMovingCharacter.transport` (PROVED): a genuine moving character with exact moving
  supports over a subfield `L₁ ⊆ ℚ̄` gives one over any equal subfield `L₂`;
* **`exists_genuineFamilyMovingCharacter_sqrtQbar`** (PROVED): from the companion fact, the
  existing construction `exists_genuineFamilyMovingCharacter_exactSrC` gives, for every
  admissible family, a genuine moving character with exact moving supports over the fixed field
  `quadField (sqrtQbar k)`;
* **`famΨ`, `famΨ_hex`** (definition, PROVED): the chosen character and its exact supports;
* `FamilyPackage.ofCompanion` (definition): the family package with `U = famU` and a given
  character with exact supports (for the package: `Ψ = famΨ`), from the address packages alone;
* **`FrobDatum.ofFamily`** (definition): a Frobenius datum over a family package, with `hU` the
  family's `hU`; `FrobDatum.hU_eq_family` (PROVED): the field `hU` of every Frobenius datum over
  the family's ultrafilter is the family's.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)

/-! ### The ultrafilter -/

/-- **The family's ultrafilter**: a nonprincipal ultrafilter on `ℕ` (tex 4401–4406).
Definition. -/
def famU : Ultrafilter ℕ := Filter.hyperfilter ℕ

/-- It is nonprincipal. PROVED. -/
theorem famU_le : (famU : Filter ℕ) ≤ Filter.cofinite := Filter.hyperfilter_le_cofinite

/-! ### One square root of `k` in `ℚ̄` -/

/-- A chosen square root of `k` in `ℚ̄`. Definition. -/
def sqrtQbar (k : ℤ) : Qbar :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qbar (k : ℚ)) (by norm_num : 0 < 2))

/-- `(sqrtQbar k)² = k`. PROVED. -/
theorem sqrtQbar_sq (k : ℤ) : sqrtQbar k ^ 2 = algebraMap ℚ Qbar (k : ℚ) :=
  Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qbar (k : ℚ)) (by norm_num : 0 < 2))

/-- `ℚ(−s) = ℚ(s)` in `ℚ̄`. PROVED. -/
theorem quadField_neg (s : Qbar) : quadField (-s) = quadField s := by
  change IntermediateField.adjoin ℚ {-s} = IntermediateField.adjoin ℚ {s}
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ s)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := neg_mem (IntermediateField.mem_adjoin_simple_self ℚ (-s))
    rwa [neg_neg] at h

/-- Two square roots of the same element generate the same subfield of `ℚ̄`. PROVED. -/
theorem quadField_eq_of_sq {s t : Qbar} (h : s ^ 2 = t ^ 2) : quadField s = quadField t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · rfl
  · exact quadField_neg t

/-! ### The moving character over the fixed field -/

/-- **Transport of a genuine moving character with exact moving supports along an equality of
subfields of `ℚ̄`.** PROVED. -/
theorem GenuineFamilyMovingCharacter.transport {L₁ L₂ : IntermediateField ℚ Qbar} (h : L₁ = L₂)
    [NumberField L₁] [NumberField L₂] {ℓ : ℕ} {Q : Finset ℕ}
    (G : GenuineFamilyMovingCharacter L₁ ℓ Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf L₁ (G.r i : ℤ)) :
    ∃ G' : GenuineFamilyMovingCharacter L₂ ℓ Q,
      ∀ i, G'.C.Sr (G'.r i) = placesOf L₂ (G'.r i : ℤ) := by
  subst h
  exact ⟨G, hex⟩

/-- **The genuine moving character of an admissible family over the fixed field
`quadField (sqrtQbar k)`** (tex 2720–2731, 3500–3702): the existing companion-only construction
`exists_genuineFamilyMovingCharacter_exactSrC` gives one over `quadField s` for some square root
`s` of `k`, and `quadField s = quadField (sqrtQbar k)`. PROVED. -/
theorem exists_genuineFamilyMovingCharacter_sqrtQbar {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFact D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ G : GenuineFamilyMovingCharacter (quadField (sqrtQbar D.kfin)) ℓ F.Q,
      ∀ i, G.C.Sr (G.r i) = placesOf (quadField (sqrtQbar D.kfin)) (G.r i : ℤ) := by
  obtain ⟨s, hs, G, -, -, hex⟩ :=
    exists_genuineFamilyMovingCharacter_exactSrC hcomp hS2N hF (subset_refl _) hS hcm hℓ hT
  exact GenuineFamilyMovingCharacter.transport
    (quadField_eq_of_sq (hs.trans (sqrtQbar_sq D.kfin).symm)) G hex

/-- **The family's genuine moving character** (tex 3500–3702): the character of
`exists_genuineFamilyMovingCharacter_sqrtQbar`. Definition. -/
def famΨ {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFact D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    GenuineFamilyMovingCharacter (quadField (sqrtQbar D.kfin)) ℓ F.Q :=
  Classical.choose (exists_genuineFamilyMovingCharacter_sqrtQbar hcomp hS2N hF hS hcm hℓ hT)

/-- **Its moving supports are exact** (tex 2729–2731). PROVED. -/
theorem famΨ_hex {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFact D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) (i : ℕ) :
    (famΨ hcomp hS2N hF hS hcm hℓ hT).C.Sr ((famΨ hcomp hS2N hF hS hcm hℓ hT).r i) =
      placesOf (quadField (sqrtQbar D.kfin)) ((famΨ hcomp hS2N hF hS hcm hℓ hT).r i : ℤ) :=
  Classical.choose_spec (exists_genuineFamilyMovingCharacter_sqrtQbar hcomp hS2N hF hS hcm hℓ hT) i

/-! ### The family package from the address packages -/

/-- **The family package with the derived ultrafilter** (tex 2720–2760, 3500–3702): with
`U = famU` and a character with exact moving supports, the family package is given by its address
packages alone. Definition. -/
def FamilyPackage.ofCompanion {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {D : RCData ℓ}
    (C : TateCoef (Ecurve ℓ)) {F : Family} (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (hex : ∀ i, Ψ.C.Sr (Ψ.r i) = placesOf C.K (Ψ.r i : ℤ)) {h28 : MilneADT_I_2_8}
    {hI : IwasawaGenerators}
    (addr : ∀ x : Addr F.b, AddressPackage C D F x Ψ famU famU_le h28 hI) :
    FamilyPackage C D F h28 hI where
  U := famU
  hU := famU_le
  Ψ := Ψ
  hex := hex
  addr := addr

/-! ### The Frobenius datum's `hU` -/

section Frob

open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces Gloc locMap GKS)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion tlamBasis TLam)
open ZInQ.Contrib.OneProof.GenuineSelmerB

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The field `hU` of a Frobenius datum over a family's ultrafilter is the family's `hU`**
(proof irrelevance). PROVED. -/
theorem FrobDatum.hU_eq_family (P : FamilyPackage C D F h28 hI)
    {S S' : Set (HeightOneSpectrum (𝓞 C.K))} {hS : S ⊆ S'} [Fintype (NewPlaces C.K S S')]
    [DecidableEq (NewPlaces C.K S S')] {dK hK cE tK : ℕ}
    {M : Identification3Q2 C.K S S' hS F dK hK cE tK} (fd : FrobDatum C P.Ψ P.U M) :
    fd.hU = P.hU := rfl

/-- **A Frobenius datum over a family package, its `hU` supplied by the family** (tex
5239–5247): every field of `FrobDatum` except `hU`. Definition. -/
def FrobDatum.ofFamily (P : FamilyPackage C D F h28 hI)
    {S S' : Set (HeightOneSpectrum (𝓞 C.K))} {hS : S ⊆ S'} [Fintype (NewPlaces C.K S S')]
    [DecidableEq (NewPlaces C.K S S')] {dK hK cE tK : ℕ}
    {M : Identification3Q2 C.K S S' hS F dK hK cE tK}
    (Sm : Set (HeightOneSpectrum (𝓞 C.K)))
    [full : HasFullTwoTorsion C.K Sm ((Ecurve ℓ).baseChange C.K)]
    (α : GKS C.K Sm →* ZInQ.Manuscript.RC.Limits.Lambdaˣ)
    (pos : NewPlaces C.K S S' → Bool)
    (hpos : ∀ v : NewPlaces C.K S S',
      (v : HeightOneSpectrum (𝓞 C.K)) =
        if pos v = true then P.Ψ.C.𝔭 (P.Ψ.o (M.below v)) else P.Ψ.C.𝔭bar (P.Ψ.o (M.below v)))
    (φ : (v : NewPlaces C.K S S') → Gloc C.K v)
    (hφ : ∀ v : NewPlaces C.K S S',
      TauCeti.IsArithFrobeniusLift
        (HeightOneSpectrum.adicCompletion C.K (v : HeightOneSpectrum (𝓞 C.K))) (φ v))
    (hlim : ∀ v : NewPlaces C.K S S', ∀ᶠ i in (P.U : Filter ℕ),
      (ZInQ.Manuscript.RC.Limits.stageMap i) (α (locMap C.K Sm v (φ v)) : _) =
        (stageChar P.Ψ i (locMap C.K (P.Ψ.C.Sr (P.Ψ.r i)) v (φ v)) : _))
    (eι : M.ιn ≃ Fin 2)
    (hmodel : ∀ v : NewPlaces C.K S S',
      (M.A v).submatrix eι.symm eι.symm =
        LinearMap.toMatrix tlamBasis tlamBasis
            (TLam.act (W := (Ecurve ℓ).baseChange C.K) (α := α) (locMap C.K Sm v (φ v))) -
          ((M.qq v : ZInQ.Manuscript.RC.Uniform.Lambda)) • 1)
    (hdq : ∀ v : NewPlaces C.K S S', M.dq v = 2)
    (hv : ∀ v : NewPlaces C.K S S',
      M.v v =
        ZInQ.Contrib.OneProof.ClearingLeaf.uLam ^ ((if pos v = true then (1 : ℤ) else -1) - 1))
    (qq_odd : ∀ v : NewPlaces C.K S S', Odd (M.qq v))
    (hconj : ∀ v w : NewPlaces C.K S S', M.below v = M.below w → v ≠ w → pos w = !pos v) :
    FrobDatum C P.Ψ P.U M :=
  FrobDatum.mk Sm α pos hpos φ hφ P.hU hlim eι hmodel hdq hv qq_odd hconj

end Frob

end ZInQ.Contrib.OneProof.GenuineSelmerW
