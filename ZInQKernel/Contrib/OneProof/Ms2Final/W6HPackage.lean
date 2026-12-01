import ZInQKernel.Contrib.OneProof.Ms2Calibration.PackageT
import ZInQKernel.Contrib.OneProof.Ms2Heegner.MovingPrimesConstruction

/-!
# The pinned package over the bounded character over the companion

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-moving-character` (tex 3500–3702), tex 2720
(`K = ℚ(√k)` is the field of the moving data), 2920–2921 and 3677 (the moving primes avoid the
excluded primes, which contain those of `D_K`), and Proposition `ex:arith-central-calibration`
(tex 4066–4075).

The package `genuineSelmerPackageK_of_companionSevenT` takes its family characters from a
`Classical.choose` of a statement that keeps the trace bounds of the bounded character but drops
that its stage inputs are over `ℚ(√k)` and exclude the primes of `k`; so the statement
`InputsOverCompanion` of the Heegner-stage route cannot be read off it. The same construction gives
both. Here the package is restated (add-only) over a character chosen from a statement that keeps
both:

* **`w6h_exists_charT_disc`** (PROVED): the construction of
  `exists_genuineFamilyMovingCharacterT_exactSrSeven` (same proof) also gives
  `GenuineDiscExcluded`;
* **`w6h_exists_charT_over`** (PROVED): a bounded character over `quadField (sqrtQbar k)` with exact
  moving supports and `InputsOver k`;
* `w6hFamΨ`, `w6hFamΨ_hex`, `w6hFamΨ_inputsOver` (definition, PROVED): the chosen character;
* `W6hAddrData`, `w6hPkg` (definitions): the pinned package with `Ψ = w6hFamΨ`;
* **`w6h_inputsOverCompanion`** (PROVED): `InputsOverCompanion w6hPkg hF` at every final family;
* **`w6h_packageMovingTraceBound`**, **`w6h_packagePresentations`** (PROVED): the two package
  statements of the calibration, as for `genuineSelmerPackageK_of_companionSevenT`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel SplitsIn)
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (GenuineDiscExcluded)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Calibration
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver InputsOverCompanion inputsOver_of_disc)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open scoped nonZeroDivisors

/-! ### The bounded character excludes the discriminant -/

/-- **The bounded moving character from the seven companion conjuncts excludes the
discriminant** (tex 2595–2603, 3500–3702, 4255–4280): the construction of
`exists_genuineFamilyMovingCharacterT_exactSrSeven`, with the further conclusion
`GenuineDiscExcluded` (the excluded set of the complete moving data contains the primes of
`D_K`). The proof is the same construction. Kind: PROVED. -/
theorem w6h_exists_charT_disc {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin) {Q : Finset ℕ} (hQ : Q ⊆ F.Q)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ (s : Qbar) (_ : s ^ 2 = algebraMap ℚ Qbar D.kfin)
      (G : GenuineFamilyMovingCharacterT (quadField s) ℓ Q (cEE hS hcm hℓ)),
      (∀ i, (G.I i).sqrtD = s ∧ (G.I i).D = D.kfin) ∧
      (∀ i, G.C.Sr (G.r i) = placesOf (quadField s) (G.r i : ℤ)) ∧
      GenuineDiscExcluded s G.toGenuineFamilyMovingCharacter := by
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
    hℓ hT, fun i => ⟨rfl, hDk⟩, fun i => ?_, fun i q hq hqd => I0.hSdisc q hq hqd⟩
  change C.Sr _ = _
  set G := GenuineFamilyMovingCharacterT.ofInputs C I o act_o p_o over2N Sr_finite hS hcm hℓ hT
  have hr1 : max (G.r i) 1 = G.r i := max_eq_left (G.r_prime i).one_lt.le
  rw [hSr, Set.empty_union, hr1]
  ext v
  simp only [placesOf, Set.mem_ofPred_eq, Int.cast_natCast]

/-- **Transport of a bounded character with exact moving supports and `InputsOver k` along an
equality of subfields of `ℚ̄`.** PROVED. -/
theorem w6h_charT_transport {L₁ L₂ : IntermediateField ℚ Qbar} (h : L₁ = L₂)
    [NumberField L₁] [NumberField L₂] {ℓ : ℕ} {Q : Finset ℕ} {cE : ℕ} {k : ℤ}
    (G : GenuineFamilyMovingCharacterT L₁ ℓ Q cE)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf L₁ (G.r i : ℤ))
    (hG : InputsOver k G.toGenuineFamilyMovingCharacter) :
    ∃ G' : GenuineFamilyMovingCharacterT L₂ ℓ Q cE,
      (∀ i, G'.C.Sr (G'.r i) = placesOf L₂ (G'.r i : ℤ)) ∧
        InputsOver k G'.toGenuineFamilyMovingCharacter := by
  subst h
  exact ⟨G, hex, hG⟩

/-- **A bounded moving character over `quadField (sqrtQbar k)` with exact moving supports and
`InputsOver k`, from the seven companion conjuncts** (tex 2720–2731, 3500–3702). PROVED. -/
theorem w6h_exists_charT_over {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ G : GenuineFamilyMovingCharacterT (quadField (sqrtQbar D.kfin)) ℓ F.Q (cEE hS hcm hℓ),
      (∀ i, G.C.Sr (G.r i) = placesOf (quadField (sqrtQbar D.kfin)) (G.r i : ℤ)) ∧
        InputsOver D.kfin G.toGenuineFamilyMovingCharacter := by
  obtain ⟨s, hs, G, hsD, hex, hdisc⟩ :=
    w6h_exists_charT_disc hcomp hS2N hF (subset_refl _) hS hcm hℓ hT
  exact w6h_charT_transport (quadField_eq_of_sq (hs.trans (sqrtQbar_sq D.kfin).symm)) G hex
    (inputsOver_of_disc hs hcomp.1 hcomp.2.1 hcomp.2.2.2.2.2.1 G.toGenuineFamilyMovingCharacter
      (fun i => (hsD i).2) hdisc)

/-- **The family's bounded moving character over the companion** (tex 3500–3702): the character
of `w6h_exists_charT_over`. Definition. -/
def w6hFamΨ {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    GenuineFamilyMovingCharacterT (quadField (sqrtQbar D.kfin)) ℓ F.Q (cEE hS hcm hℓ) :=
  Classical.choose (w6h_exists_charT_over hcomp hS2N hF hS hcm hℓ hT)

/-- Its moving supports are exact (tex 2729–2731). PROVED. -/
theorem w6hFamΨ_hex {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) (i : ℕ) :
    (w6hFamΨ hcomp hS2N hF hS hcm hℓ hT).C.Sr ((w6hFamΨ hcomp hS2N hF hS hcm hℓ hT).r i) =
      placesOf (quadField (sqrtQbar D.kfin)) ((w6hFamΨ hcomp hS2N hF hS hcm hℓ hT).r i : ℤ) :=
  (Classical.choose_spec (w6h_exists_charT_over hcomp hS2N hF hS hcm hℓ hT)).1 i

/-- It is over the companion: `InputsOver k` (tex 2720, 2920–2921, 3677). PROVED. -/
theorem w6hFamΨ_inputsOver {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    InputsOver D.kfin (w6hFamΨ hcomp hS2N hF hS hcm hℓ hT).toGenuineFamilyMovingCharacter :=
  (Classical.choose_spec (w6h_exists_charT_over hcomp hS2N hF hS hcm hℓ hT)).2

/-! ### The package over the bounded character over the companion -/

/-- **The address data over the bounded character over the companion**: at every address of
every final family, an address package over `companionCoef`, `famU` and `w6hFamΨ`. Definition. -/
abbrev W6hAddrData {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))] : Type 1 :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    AddressPackage (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter famU famU_le h28 hI

/-- **The genuine Selmer package over the bounded character over the companion** (unpinned
form). Definition. -/
def w6hPkgU {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrData W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    GenuineSelmerPackage W where
  milne := h28
  iwasawa := hI
  C := companionCoef ℓ W.toRCData.kfin S
  fam := fun Co Ce F hF =>
    FamilyPackage.ofCompanion (companionCoef ℓ W.toRCData.kfin S)
      (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter
      (w6hFamΨ_hex hcomp hS2N hF.1 hS hcm hℓ hT) (addr Co Ce F hF)

/-- **The pinned genuine Selmer package over the bounded character over the companion**
(tex 2720, 2747–2781, 3500–3702, 4142–4194, 4385–4451): as
`genuineSelmerPackageK_of_companionSevenT`, with the family characters `w6hFamΨ`. Remaining inputs
as there. Definition. -/
def w6hPkg {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrData W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    GenuineSelmerPackageK W :=
  GenuineSelmerPackageK.ofQuad (w6hPkgU hcomp hS2N hS hcm hℓ hT h28 hI S addr) hcomp.1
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
    {addr : W6hAddrData W hcomp hS2N hS hcm hℓ hT h28 hI S}

/-- The package's family character is `w6hFamΨ`. PROVED (`rfl`). -/
theorem w6hPkg_fam_Ψ {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ((w6hPkg hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam Co Ce F hF).Ψ =
      (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter :=
  rfl

/-- **`InputsOverCompanion` for the package over the companion** (tex 2720, 2920–2921, 3677): at
every final family the stage inputs of the package's moving character are over `ℚ(√k)` and exclude
the primes of `k`. PROVED. -/
theorem w6h_inputsOverCompanion :
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOverCompanion (w6hPkg hcomp hS2N hS hcm hℓ hT h28 hI S addr) hF :=
  fun _ _ _ hF => w6hFamΨ_inputsOver hcomp hS2N hF.1 hS hcm hℓ hT

/-- **`PackageMovingTraceBound` for the package over the companion** (tex 3507–3512,
3686–3693): `v₂(2 ± a_{r_i}) ≤ c_E` with `c_E = cEE hS hcm hℓ`. PROVED, given that the primes of
`3ℓ` divide `2N`. -/
theorem w6h_packageMovingTraceBound
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) :
    ZInQ.Contrib.OneProof.MsCalibration.PackageMovingTraceBound
      (w6hPkg hcomp hS2N hS hcm hℓ hT h28 hI S addr) (cEE hS hcm hℓ) :=
  fun _ _ _ hF i => (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).movingTraceBound hN i

/-- **`PackagePresentations` for the package over the companion** (tex 3566–3586, 3686–3692).
PROVED. -/
theorem w6h_packagePresentations :
    ZInQ.Contrib.OneProof.MsCalibration.PackagePresentations
      (w6hPkg hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  fun _ _ _ hF i => (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).pres i

end Fields

end ZInQ.Contrib.OneProof.Ms2Final
