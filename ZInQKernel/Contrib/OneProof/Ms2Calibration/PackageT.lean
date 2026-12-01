import ZInQKernel.Contrib.OneProof.Ms2Calibration.MovingTrace
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.PackageSeven
import ZInQKernel.Contrib.OneProof.MsCalibration.Gaps

/-!
# The pinned package with the bounded moving character; the two package gaps proved

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-moving-character` (tex 3500–3702) and its
use in Proposition `ex:arith-central-calibration` (tex 4066–4075).

The pinned package `genuineSelmerPackageK_of_companionSeven` takes its family characters from
`exists_genuineFamilyMovingCharacter_exactSrSeven`, which uses the moving construction with
`B = 0` and forgets the trace bounds. So the two package statements of the calibration
(`PackageMovingTraceBound`, `PackagePresentations`) cannot be read off that package. Here the
package is rebuilt over the character that keeps them:

* **`exists_genuineFamilyMovingCharacterT_exactSrSeven`** (PROVED): the same construction as
  `exists_genuineFamilyMovingCharacter_exactSrSeven`, through
  `GenuineFamilyMovingCharacterT.ofInputs`: a character with `r_i ≡ 1 (mod 2^{2i})` and the
  trace bounds with `c_E = cEE`.
* `famΨSevenT`, `famΨSevenT_hex` (definition, PROVED): the chosen bounded character over
  `quadField (sqrtQbar k)` and its exact supports.
* `CompanionAddressDataSevenT`, `genuineSelmerPackageK_of_companionSevenT` (definitions): the
  pinned package with `Ψ = famΨSevenT` (the address packages over this character are the
  remaining input, as for `genuineSelmerPackageK_of_companionSeven`).
* **`packageMovingTraceBound_of_companionSevenT`** (PROVED): `PackageMovingTraceBound pkg c_E`
  for this package, with `c_E = cEE hS hcm hℓ` (one constant, independent of `K`, the families,
  the stages and the active lists), given that the primes of `3ℓ` divide `2N`.
* **`packagePresentations_of_companionSevenT`** (PROVED): `PackagePresentations pkg` for this
  package.
* `exists_moving_index_companionSevenT` (PROVED): the moving-prime fields of the calibration
  model at every address, from the two results above.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel SplitsIn)
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open scoped nonZeroDivisors

/-! ### The bounded character with exact moving supports -/

/-- **The bounded moving character with exact moving supports, from the seven companion
conjuncts** (tex 2595–2603, 3500–3702, 4255–4280): the construction of
`exists_genuineFamilyMovingCharacter_exactSrSeven`, through the bounded
`GenuineFamilyMovingCharacterT.ofInputs`. Kind: PROVED. -/
theorem exists_genuineFamilyMovingCharacterT_exactSrSeven {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin) {Q : Finset ℕ} (hQ : Q ⊆ F.Q)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ (s : Qbar) (_ : s ^ 2 = algebraMap ℚ Qbar D.kfin)
      (G : GenuineFamilyMovingCharacterT (quadField s) ℓ Q (cEE hS hcm hℓ)),
      (∀ i, (G.I i).sqrtD = s ∧ (G.I i).D = D.kfin) ∧
      (∀ r, G.C.Sr r = {v | ((max r 1 : ℕ) : 𝓞 (quadField s)) ∈ v.asIdeal}) ∧
      ∀ i, G.C.Sr (G.r i) = placesOf (quadField s) (G.r i : ℤ) := by
  classical
  obtain ⟨hk0, hksq, hk1, hk3, hkS, hk4, hk2N⟩ := hcomp
  set N := newformLevel (Ecurve ℓ)
  have hN := twoN_ne_zero hS2N
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qbar D.kfin) (by norm_num : 0 < 2)
  set K := quadField s
  let T2N : Finset ℕ := (2 * N).primeFactors
  let U : Finset ℕ := T2N ∪ F.Q
  have h2T : 2 ∈ T2N := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 N, hN⟩
  have h2U : 2 ∈ U := Finset.mem_union_left _ h2T
  have hsplit : ∀ p ∈ U, p.Prime ∧ SplitsIn K p := by
    intro p hpU
    rcases Finset.mem_union.mp hpU with hpT | hpQ
    · obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.mp hpT
      exact ⟨hp, splitsIn_of_squareAt hs hk0 hksq hk4 hp (hk2N p hp hpd)⟩
    · obtain ⟨hp, hp2, hpS, hj, -⟩ := hF p hpQ
      exact ⟨hp, splitsIn_of_squareAt hs hk0 hksq hk4 hp
        (squareAt_of_jacobiSym hp hp2 (fun hd => hpS (hkS p hp hd)) hj)⟩
  have hpair : ∀ x : U, ∃ P Q : HeightOneSpectrum (𝓞 K), P ≠ Q ∧
      P.asIdeal * Q.asIdeal = Ideal.span {((((x : ℕ) : ℤ)) : 𝓞 K)} := fun x =>
    exists_pair_of_splitsIn (hsplit x x.2).1 (hsplit x x.2).2
  choose Pc Qc hneC hmulC using hpair
  let e : U ≃ Fin U.card := U.equivFin
  let p₀ : Fin U.card → ℕ := fun j => (e.symm j : ℕ)
  let P₀ : Fin U.card → HeightOneSpectrum (𝓞 K) := fun j => Pc (e.symm j)
  let Q₀ : Fin U.card → HeightOneSpectrum (𝓞 K) := fun j => Qc (e.symm j)
  have hp₀ : ∀ j, (p₀ j).Prime := fun j => (hsplit _ (e.symm j).2).1
  have hinj₀ : Function.Injective p₀ := fun a b h =>
    e.symm.injective (Subtype.ext h)
  let act₀ : Fin U.card → Prop := fun j => p₀ j ∈ F.Q
  let over2N₀ : Fin U.card → Prop := fun j => p₀ j ∈ T2N
  have hdis : ∀ j, act₀ j → ¬ over2N₀ j := by
    intro j hQj hTj
    obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.mp hTj
    exact (hF _ hQj).2.2.1 (hS2N _ hp hpd)
  have hodd2 : ∀ j, act₀ j → p₀ j ≠ 2 := fun j hj => (hF _ hj).2.1
  have hsD : s ^ 2 = algebraMap ℚ Qbar ((D.kfin : ℤ) : ℚ) := hs
  obtain ⟨S₁, C, I0, hpre, -, hlab, -, -, hDk, hSr⟩ :=
    exists_genuineMovingComplete_Sr (Ecurve ℓ) 0 hsD (by exact_mod_cast hk0)
      (no_sqrt_neg_one_k hs hk0 hksq hk1) (no_cube_root_k hs hk0 hksq hk3) P₀ Q₀ p₀ hp₀ hinj₀
      (fun j => hneC _) (fun j => hmulC _) act₀ over2N₀ hdis hodd2 ∅ ∅ ∅ (Pc ⟨2, h2U⟩)
  let I : ∀ i, GenuineMovingInputs (Ecurve ℓ) (2 * i) C := fun i => (I0.changeN (2 * i)).toInputs
  have hIact : ∀ i j, (I i).act j ↔ I0.act j := fun _ _ => Iff.rfl
  have hIover : ∀ i j, (I i).over2N j ↔ I0.over2N j := fun _ _ => Iff.rfl
  let idx : ℕ → Fin U.card := fun q => if h : q ∈ U then e ⟨q, h⟩ else e ⟨2, h2U⟩
  have hidx : ∀ q (h : q ∈ U), p₀ (idx q) = q := by
    intro q h
    simp only [idx, h, ↓reduceDIte, p₀, Equiv.symm_apply_apply]
  let o : ℕ → Fin (U.card + S₁) := fun q => Fin.castAdd S₁ (idx q)
  have hQU : ∀ q ∈ Q, q ∈ U := fun q hq => Finset.mem_union_right _ (hQ hq)
  have act_o : ∀ i, ∀ q ∈ Q, (I i).act (o q) := by
    intro i q hq
    rw [hIact]
    refine ((hlab (idx q)).1).mpr ?_
    change p₀ (idx q) ∈ F.Q
    rw [hidx q (hQU q hq)]
    exact hQ hq
  have p_o : ∀ q ∈ Q, C.p (o q) = q := by
    intro q hq
    rw [(hpre (idx q)).2.2, hidx q (hQU q hq)]
  have over2N : ∀ i, ∀ v ∈ placesTwoN K ℓ, ∃ j, (I i).over2N j ∧ (v = C.𝔭 j ∨ v = C.𝔭bar j) := by
    intro i v hv
    obtain ⟨p, hp, hpd, hpv⟩ := exists_prime_dvd_of_mem v hN hv
    have hpT : p ∈ T2N := Nat.mem_primeFactors.mpr ⟨hp, hpd, hN⟩
    have hpU : p ∈ U := Finset.mem_union_left _ hpT
    refine ⟨Fin.castAdd S₁ (idx p), ?_, ?_⟩
    · rw [hIover]
      refine ((hlab (idx p)).2).mpr ?_
      change p₀ (idx p) ∈ T2N
      rw [hidx p hpU]; exact hpT
    · rw [(hpre (idx p)).1, (hpre (idx p)).2.1]
      have hw : (((p₀ (idx p) : ℤ)) : 𝓞 K) ∈ v.asIdeal := by
        rw [hidx p hpU, Int.cast_natCast]; exact hpv
      exact eq_or_eq_of_mem_split (hmulC _) hw
  have Sr_finite : ∀ r, (C.Sr r).Finite := by
    intro r
    rw [hSr r, Set.empty_union]
    exact finite_setOf_natCast_mem (by omega)
  refine ⟨s, hs, GenuineFamilyMovingCharacterT.ofInputs C I o act_o p_o over2N Sr_finite hS hcm
    hℓ hT, fun i => ⟨rfl, hDk⟩, fun r => by
      change C.Sr r = _
      rw [hSr r, Set.empty_union], fun i => ?_⟩
  change C.Sr _ = _
  set G := GenuineFamilyMovingCharacterT.ofInputs C I o act_o p_o over2N Sr_finite hS hcm hℓ hT
  have hr1 : max (G.r i) 1 = G.r i := max_eq_left (G.r_prime i).one_lt.le
  rw [hSr, Set.empty_union, hr1]
  ext v
  simp only [placesOf, Set.mem_ofPred_eq, Int.cast_natCast]

/-- **Transport of a bounded character with exact moving supports along an equality of subfields
of `ℚ̄`.** PROVED. -/
theorem GenuineFamilyMovingCharacterT.transport {L₁ L₂ : IntermediateField ℚ Qbar} (h : L₁ = L₂)
    [NumberField L₁] [NumberField L₂] {ℓ : ℕ} {Q : Finset ℕ} {cE : ℕ}
    (G : GenuineFamilyMovingCharacterT L₁ ℓ Q cE)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf L₁ (G.r i : ℤ)) :
    ∃ G' : GenuineFamilyMovingCharacterT L₂ ℓ Q cE,
      ∀ i, G'.C.Sr (G'.r i) = placesOf L₂ (G'.r i : ℤ) := by
  subst h
  exact ⟨G, hex⟩

/-- **The bounded moving character of an admissible family over `quadField (sqrtQbar k)`**
(tex 2720–2731, 3500–3702). PROVED. -/
theorem exists_genuineFamilyMovingCharacterT_sqrtQbarSeven {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ G : GenuineFamilyMovingCharacterT (quadField (sqrtQbar D.kfin)) ℓ F.Q (cEE hS hcm hℓ),
      ∀ i, G.C.Sr (G.r i) = placesOf (quadField (sqrtQbar D.kfin)) (G.r i : ℤ) := by
  obtain ⟨s, hs, G, -, -, hex⟩ :=
    exists_genuineFamilyMovingCharacterT_exactSrSeven hcomp hS2N hF (subset_refl _) hS hcm hℓ hT
  exact GenuineFamilyMovingCharacterT.transport
    (quadField_eq_of_sq (hs.trans (sqrtQbar_sq D.kfin).symm)) G hex

/-- **The family's bounded moving character** (tex 3500–3702). Definition. -/
def famΨSevenT {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    GenuineFamilyMovingCharacterT (quadField (sqrtQbar D.kfin)) ℓ F.Q (cEE hS hcm hℓ) :=
  Classical.choose (exists_genuineFamilyMovingCharacterT_sqrtQbarSeven hcomp hS2N hF hS hcm hℓ hT)

/-- **Its moving supports are exact** (tex 2729–2731). PROVED. -/
theorem famΨSevenT_hex {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) (i : ℕ) :
    (famΨSevenT hcomp hS2N hF hS hcm hℓ hT).C.Sr ((famΨSevenT hcomp hS2N hF hS hcm hℓ hT).r i) =
      placesOf (quadField (sqrtQbar D.kfin))
        ((famΨSevenT hcomp hS2N hF hS hcm hℓ hT).r i : ℤ) :=
  Classical.choose_spec
    (exists_genuineFamilyMovingCharacterT_sqrtQbarSeven hcomp hS2N hF hS hcm hℓ hT) i

/-! ### The package over the bounded character -/

/-- **The address data over the bounded character**: at every address of every final family, an
address package over `companionCoef`, `famU` and `famΨSevenT`. Definition. -/
abbrev CompanionAddressDataSevenT {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))] : Type 1 :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    AddressPackage (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (famΨSevenT hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter famU famU_le h28 hI

/-- **The genuine Selmer package over the bounded character** (unpinned form). Definition. -/
def genuineSelmerPackage_of_companionSevenT {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : CompanionAddressDataSevenT W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    GenuineSelmerPackage W where
  milne := h28
  iwasawa := hI
  C := companionCoef ℓ W.toRCData.kfin S
  fam := fun Co Ce F hF =>
    FamilyPackage.ofCompanion (companionCoef ℓ W.toRCData.kfin S)
      (famΨSevenT hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter
      (famΨSevenT_hex hcomp hS2N hF.1 hS hcm hℓ hT) (addr Co Ce F hF)

/-- **The pinned genuine Selmer package over the bounded character** (tex 2720, 2747–2781,
3500–3702, 4142–4194, 4385–4451): `genuineSelmerPackageK_of_companionSeven` with the family
characters `famΨSevenT`. Remaining inputs as there: `hcomp`, the side conditions `hS2N`, `hS`,
`hcm`, `hℓ`, `hT`, the prints `h28`, `hI`, the support `S` with `HasFullTwoTorsion`, the
address data. Definition. -/
def genuineSelmerPackageK_of_companionSevenT {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : CompanionAddressDataSevenT W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    GenuineSelmerPackageK W :=
  GenuineSelmerPackageK.ofQuad
    (genuineSelmerPackage_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S addr) hcomp.1
    (sqrtQbar W.toRCData.kfin) (sqrtQbar_sq W.toRCData.kfin)
    (ratAlgEquivSelf ↥(quadField (sqrtQbar W.toRCData.kfin)) _ _)

section Fields

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    {addr : CompanionAddressDataSevenT W hcomp hS2N hS hcm hℓ hT h28 hI S}

/-- The package's family character is the bounded `famΨSevenT`. PROVED (`rfl`). -/
theorem genuineSelmerPackageK_of_companionSevenT_fam_Ψ {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
      Co Ce F hF).Ψ = (famΨSevenT hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter :=
  rfl

/-- **`PackageMovingTraceBound` for the package over the bounded character** (tex 3507–3512,
3686–3693): at every final family and stage, `v₂(2 ± a_{r_i}) ≤ c_E` with the one constant
`c_E = cEE hS hcm hℓ`. PROVED, given that the primes of `3ℓ` divide `2N`. -/
theorem packageMovingTraceBound_of_companionSevenT
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) :
    ZInQ.Contrib.OneProof.MsCalibration.PackageMovingTraceBound
      (genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S addr)
      (cEE hS hcm hℓ) :=
  fun _ _ _ hF i => (famΨSevenT hcomp hS2N hF.1 hS hcm hℓ hT).movingTraceBound hN i

/-- **`PackagePresentations` for the package over the bounded character** (tex 3566–3586,
3686–3692): a ring-class presentation datum at every moving prime. PROVED. -/
theorem packagePresentations_of_companionSevenT :
    ZInQ.Contrib.OneProof.MsCalibration.PackagePresentations
      (genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  fun _ _ _ hF i => (famΨSevenT hcomp hS2N hF.1 hS hcm hℓ hT).pres i

/-- **The moving index at every address of the package over the bounded character**
(tex 4066–4075): `exists_moving_index` with the two package statements proved. PROVED. -/
theorem exists_moving_index_companionSevenT
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) :
    ∃ i : ℕ, cEE hS hcm hℓ + 1 ≤ 2 * i ∧
      Nonempty ((((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
        addr).fam Co Ce F hF).Ψ.I i).Pl
        (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
          addr).fam Co Ce F hF).Ψ.r i)) ∧
      ZInQ.Contrib.OneProof.MsCalibration.MovingTraceBound ℓ
        (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
          addr).fam Co Ce F hF).Ψ.r i) (cEE hS hcm hℓ) ∧
      ZInQ.Contrib.RC53Assist.Calibration.MovingPrimeData ℓ (F.h x)
        (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
          addr).fam Co Ce F hF).Ψ.r i)
        (ZInQ.Contrib.OneProof.MsCalibration.aTrace ℓ
          (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
            addr).fam Co Ce F hF).Ψ.r i))
        (ZInQ.Contrib.OneProof.MsCalibration.chiSign
          (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
            addr).fam Co Ce F hF).Ψ.r i)
          (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
            addr).fam Co Ce F hF).Ψ.r_prime i) (F.h x)) ∧
      ¬ (2 : ℤ) ^ (cEE hS hcm hℓ + 1) ∣ ZInQ.Contrib.OneProof.MsCalibration.aTrace ℓ
          (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
            addr).fam Co Ce F hF).Ψ.r i) -
        2 * ZInQ.Contrib.OneProof.MsCalibration.chiSign
          (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
            addr).fam Co Ce F hF).Ψ.r i)
          (((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
            addr).fam Co Ce F hF).Ψ.r_prime i) (F.h x) ∧
      cEE hS hcm hℓ + 1 ≤ padicValNat 2
        ((((genuineSelmerPackageK_of_companionSevenT hcomp hS2N hS hcm hℓ hT h28 hI S
          addr).fam Co Ce F hF).Ψ.r i) - 1) :=
  ZInQ.Contrib.OneProof.MsCalibration.exists_moving_index
    (packageMovingTraceBound_of_companionSevenT hN) packagePresentations_of_companionSevenT hN hF x

end Fields

end ZInQ.Contrib.OneProof.Ms2Calibration
