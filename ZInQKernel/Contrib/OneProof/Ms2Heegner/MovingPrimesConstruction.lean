import ZInQKernel.Contrib.OneProof.Ms2Heegner.MovingPrimes
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.PackageSeven
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeSplit

/-!
# The construction satisfies `InputsOver k`; `hr6`, `hrs` at the companion package

Manuscript `diophantine_zq.tex`, tex 2595–2603 (the final companion `k`), 2720 (`K = ℚ(√k)`),
2920–2921 and 3677 (the moving primes avoid the excluded primes, which contain those of `D_K`),
3500–3702 (the genuine moving character).

`InputsOverCompanion pkg hF` (in `Ms2Heegner.MovingPrimes`) is the one statement used for `hr6`,
`hrs` that the package does not retain. For the package of the final assembly,
`genuineSelmerPackageK_of_companionSeven`, the family character is `famΨSeven`, a choice of a
character satisfying only the exact-support property; the construction behind it gives more.
Here:

* **`exists_genuineFamilyMovingCharacter_exactSrSeven_disc`** (PROVED): the construction of
  `exists_genuineFamilyMovingCharacter_exactSrSeven` (same proof) also gives
  `GenuineDiscExcluded s G` (from the complete moving data's excluded set);
* `inputsOver_of_disc` (PROVED): over `ℚ(s)`, `s² = k`, the radicand `k` at every stage and
  `GenuineDiscExcluded` give `InputsOver k G` (`D_K = k`);
* `GenuineFamilyMovingCharacter.transportOver` (PROVED): transport along an equality of subfields
  of `ℚ̄` keeps the exact supports and `InputsOver k`;
* **`exists_genuineFamilyMovingCharacter_sqrtQbarSeven_over`** (PROVED): a genuine moving
  character over `quadField (sqrtQbar k)` with exact supports and `InputsOver k`, from the seven
  companion conjuncts;
* `famΨSevenOver`, `famΨSevenOver_hex`, `famΨSevenOver_inputsOver` (definition, PROVED): such a
  chosen character;
* `inputsOverCompanion_companionSeven_iff` (PROVED, `Iff.rfl`): for the companion package the
  missing statement is `InputsOver k (famΨSeven …)`;
* **`movingPrimes_hr6_companionSeven`**, **`movingPrimes_hrs_companionSeven`** (PROVED): the fields
  `hr6`, `hrs` at the companion package from `InputsOverCompanion` alone, the companion facts
  `k < 0`, `k` squarefree, `k ≡ 1 (mod 4)` being read off `hcomp`.

Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.ChebFD.C10 (Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel SplitsIn)
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (GenuineDiscExcluded)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open scoped nonZeroDivisors

/-! ### The construction excludes the discriminant -/

/-- **The curve-specific genuine moving character from the seven companion conjuncts excludes
the discriminant** (tex 2595–2603, 3500–3702, 4255–4280): the construction of
`exists_genuineFamilyMovingCharacter_exactSrSeven`, with the further conclusion
`GenuineDiscExcluded s G` (the excluded set of the complete moving data contains the primes of
`D_K`). The proof is the same construction. Kind: PROVED. -/
theorem exists_genuineFamilyMovingCharacter_exactSrSeven_disc {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin) {Q : Finset ℕ} (hQ : Q ⊆ F.Q)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ (s : Qbar) (_ : s ^ 2 = algebraMap ℚ Qbar D.kfin)
      (G : GenuineFamilyMovingCharacter (quadField s) ℓ Q),
      (∀ i, (G.I i).sqrtD = s ∧ (G.I i).D = D.kfin) ∧
      (∀ r, G.C.Sr r = {v | ((max r 1 : ℕ) : 𝓞 (quadField s)) ∈ v.asIdeal}) ∧
      (∀ i, G.C.Sr (G.r i) = placesOf (quadField s) (G.r i : ℤ)) ∧
      GenuineDiscExcluded s G := by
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
  refine ⟨s, hs, GenuineFamilyMovingCharacter.ofInputs C I o act_o p_o over2N Sr_finite hS hcm hℓ
    hT, fun i => ⟨rfl, hDk⟩, fun r => by
      change C.Sr r = _
      rw [hSr r, Set.empty_union], fun i => ?_, fun i q hq hqd => I0.hSdisc q hq hqd⟩
  change C.Sr _ = _
  set G := GenuineFamilyMovingCharacter.ofInputs C I o act_o p_o over2N Sr_finite hS hcm hℓ hT
  have hr1 : max (G.r i) 1 = G.r i := max_eq_left (G.r_prime i).one_lt.le
  rw [hSr, Set.empty_union, hr1]
  ext v
  simp only [placesOf, Set.mem_ofPred_eq, Int.cast_natCast]

/-! ### `InputsOver k` for the construction -/

/-- **The construction is over `k`** (tex 2720, 2920–2921, 3677): over `ℚ(s)`, `s² = k`, `k < 0`
squarefree, `k ≡ 1 (mod 4)`, a genuine moving character whose stage radicands are `k` and which
excludes the primes of `D_K` satisfies `InputsOver k G` (`D_K = k`, `discr_quadField`).
Kind: PROVED. -/
theorem inputsOver_of_disc {ℓ : ℕ} {Q : Finset ℕ} {k : ℤ} {s : Qbar}
    (hs : s ^ 2 = algebraMap ℚ Qbar k) (hk0 : k < 0) (hksq : Squarefree k) (hk4 : k % 4 = 1)
    (G : GenuineFamilyMovingCharacter (quadField s) ℓ Q) (hD : ∀ i, (G.I i).D = k)
    (hex : GenuineDiscExcluded s G) : InputsOver k G := by
  intro i
  refine ⟨hD i, fun q hq hqk => hex i q hq ?_⟩
  rw [discr_quadField hs hk0 hksq hk4]
  exact hqk

/-- **Transport along an equality of subfields of `ℚ̄` keeps the exact supports and
`InputsOver k`.** Kind: PROVED. -/
theorem GenuineFamilyMovingCharacter.transportOver {L₁ L₂ : IntermediateField ℚ Qbar}
    (h : L₁ = L₂) [NumberField L₁] [NumberField L₂] {ℓ : ℕ} {Q : Finset ℕ} {k : ℤ}
    (G : GenuineFamilyMovingCharacter L₁ ℓ Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf L₁ (G.r i : ℤ)) (hG : InputsOver k G) :
    ∃ G' : GenuineFamilyMovingCharacter L₂ ℓ Q,
      (∀ i, G'.C.Sr (G'.r i) = placesOf L₂ (G'.r i : ℤ)) ∧ InputsOver k G' := by
  subst h
  exact ⟨G, hex, hG⟩

/-- **A genuine moving character over `quadField (sqrtQbar k)` with exact supports and
`InputsOver k`, from the seven companion conjuncts** (tex 2720–2731, 3500–3702). PROVED. -/
theorem exists_genuineFamilyMovingCharacter_sqrtQbarSeven_over {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ G : GenuineFamilyMovingCharacter (quadField (sqrtQbar D.kfin)) ℓ F.Q,
      (∀ i, G.C.Sr (G.r i) = placesOf (quadField (sqrtQbar D.kfin)) (G.r i : ℤ)) ∧
      InputsOver D.kfin G := by
  obtain ⟨s, hs, G, hsD, -, hex, hdisc⟩ :=
    exists_genuineFamilyMovingCharacter_exactSrSeven_disc hcomp hS2N hF (subset_refl _) hS hcm
      hℓ hT
  exact GenuineFamilyMovingCharacter.transportOver
    (quadField_eq_of_sq (hs.trans (sqrtQbar_sq D.kfin).symm)) G hex
    (inputsOver_of_disc hs hcomp.1 hcomp.2.1 hcomp.2.2.2.2.2.1 G (fun i => (hsD i).2) hdisc)

/-- **A family character over the companion** (tex 3500–3702): the character of
`exists_genuineFamilyMovingCharacter_sqrtQbarSeven_over`. Definition. -/
def famΨSevenOver {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    GenuineFamilyMovingCharacter (quadField (sqrtQbar D.kfin)) ℓ F.Q :=
  Classical.choose
    (exists_genuineFamilyMovingCharacter_sqrtQbarSeven_over hcomp hS2N hF hS hcm hℓ hT)

/-- Its moving supports are exact (tex 2729–2731). PROVED. -/
theorem famΨSevenOver_hex {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) (i : ℕ) :
    (famΨSevenOver hcomp hS2N hF hS hcm hℓ hT).C.Sr
        ((famΨSevenOver hcomp hS2N hF hS hcm hℓ hT).r i) =
      placesOf (quadField (sqrtQbar D.kfin))
        ((famΨSevenOver hcomp hS2N hF hS hcm hℓ hT).r i : ℤ) :=
  (Classical.choose_spec
    (exists_genuineFamilyMovingCharacter_sqrtQbarSeven_over hcomp hS2N hF hS hcm hℓ hT)).1 i

/-- It is over the companion: `InputsOver k` (tex 2720, 2920–2921, 3677). PROVED. -/
theorem famΨSevenOver_inputsOver {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    InputsOver D.kfin (famΨSevenOver hcomp hS2N hF hS hcm hℓ hT) :=
  (Classical.choose_spec
    (exists_genuineFamilyMovingCharacter_sqrtQbarSeven_over hcomp hS2N hF hS hcm hℓ hT)).2

/-! ### The fields `hr6`, `hrs` at the companion package -/

section Companion

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    {addr : CompanionAddressDataSeven W hcomp hS2N hS hcm hℓ hT h28 hI S}
    {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F}

/-- **The missing statement at the companion package** is `InputsOver k` for its family
character `famΨSeven`. PROVED (`Iff.rfl`). -/
theorem inputsOverCompanion_companionSeven_iff :
    InputsOverCompanion (genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI
        S addr) hF ↔
      InputsOver W.toRCData.kfin (famΨSeven hcomp hS2N hF.1 hS hcm hℓ hT) := Iff.rfl

/-- **The field `hr6` at the companion package** (tex 2920–2921). PROVED from
`InputsOverCompanion`; the companion facts are those of `hcomp`. -/
theorem movingPrimes_hr6_companionSeven
    (hM : InputsOverCompanion (genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT
      h28 hI S addr) hF) :
    ∀ s, ¬ ((genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
        Co Ce F hF).Ψ.r s ∣ 6 * newformLevel (Ecurve ℓ) *
      (discr (genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S
        addr).C.K).natAbs :=
  movingPrimes_hr6 hM hcomp.1 hcomp.2.1 hcomp.2.2.2.2.2.1

/-- **The field `hrs` at the companion package** (tex 3566, 3677, 3912–3916). PROVED from
`InputsOverCompanion`; the companion facts are those of `hcomp`. -/
theorem movingPrimes_hrs_companionSeven
    (hM : InputsOverCompanion (genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT
      h28 hI S addr) hF) :
    ∀ s, jacobiSym
      (discr (genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr).C.K)
      (((genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
        Co Ce F hF).Ψ.r s) = 1 :=
  movingPrimes_hrs hM hcomp.1 hcomp.2.1 hcomp.2.2.2.2.2.1

end Companion

end ZInQ.Contrib.OneProof.Ms2Heegner
