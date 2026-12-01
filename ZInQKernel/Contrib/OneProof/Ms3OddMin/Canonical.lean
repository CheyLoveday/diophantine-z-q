import ZInQKernel.Contrib.OneProof.Ms3OddMin.Generic
import ZInQKernel.Contrib.OneProof.Ms3Interface.FinalAll

/-!
# The odd minimum `δ_o` on the intrinsic odd filter: the canonical final datum

Manuscript `diophantine_zq.tex`, Proposition `ex:app-odd-minimum` (tex 10151–10206) and the proof
of Theorem 5.3 (tex 2584–2603), at the canonical data of the pinned stage setups. The intrinsic odd
filter at a genus partner `h` is `positivePrepared (avoidSet ℓ h) ∧ (D/ℓ₀) = 1` (the filter of the
canonical label data, tex 2016–2029, 9471–9489); its unit support `avoidSet ℓ h` does not contain
the primes of the final `k` (tex 2600–2603: "The intrinsic odd symbol continues to omit the primes
of `k`").

Results (all PROVED, standard axioms):
* `addressDensityLeafI_at`: the density form of the address leaf at the canonical label data, with
  its intrinsic filter recorded (the construction of `MsFinalGlue.addressDensityLeaf_at`);
* `vis_bound`: (O.8) in its visibility form on every odd filter inside `positivePrepared Su`, at the
  bound data, with constant `C_det = 0` (`vis_lam`, tex 9407–9445);
* `oddI_canon` (definition), `oddI_canon_sub`: the intrinsic filter and the stage support inside it;
* `f5_intrinsic_at`, `vis_intrinsic_at`: (F.5) and (O.8) on the intrinsic filter at every
  `δ` (tex 10171–10188), from (F.3) and (3.5) on the intrinsic filter, which do not involve `δ`;
* `oddModels_intrinsic`: the odd density models at the canonical label data when `δ` is the least
  visible depth over the intrinsic filter (`sieved_oddDensityModels`, the input `hmin` supplied
  directly, with no comparison of minima).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddMin

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels LabelData KSplitSeed)
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData f5_bound f5Const vis_lam f5_hlevel f5_hstar
  prepared_of_positivePrepared SievedOddPackage SievedConstituentInputs sieved_oddDensityModels
  ms3_hleg_of extraRows_oddFilterCoeff sievedOddPackage_of_coords RefsOdd extraRows_hSunit)

/-! ## The address leaf at the canonical label data -/

/-- **The density form of the address leaf, with its intrinsic filter** (PROVED; the construction
of `MsFinalGlue.addressDensityLeaf_at`, tex 10508–10861): the genuine even source, the even
models and seed, and the label data of the coordinated inputs, whose intrinsic odd filter is
recorded. -/
theorem addressDensityLeafI_at (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hB : PoleS12.BCDTThmA) (hH : PrintsAnalytic.HasseConvergence)
    (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)
    (C : CentralNormalization (Ecurve ℓ)) (hC : C.Lstar = W.Lstar) (hcomp : CompanionLeaf W)
    (hbranch : ¬ W.OddEmptyUnit) (hodd : OddDensityModels W I.labelData)
    (heven : ∀ (hk : W.kfin < 0) (G : GenuineEvenSource C hk I.T),
      EvenDensityModels W I.labelData (RevGen I.T G.r) ∧
        KSplitSeed W I.labelData (RevGen I.T G.r)) :
    AddressDensityLeafI W I.labelData.oddAdmissible := by
  obtain ⟨hk, _, _, _, _, _, _, _, hLk⟩ := hcomp hbranch
  obtain ⟨G⟩ := AddressLeaf.genuineEvenSource_exact hWN hW hR hB hH I.pos C hk (by rwa [hC])
    I.T I.T_prime I.two_mem_T
    (AddressLeaf.levelPrimes_mem hLS I.pos hk.ne I.S0_sub_T I.k_sub_T)
  obtain ⟨he, hs⟩ := heven hk G
  exact ⟨I.labelData, RevGen I.T G.r, rfl,
    EvenReading.freshPrime_of_support I.labelData hcomp hbranch I.m₁_primes I.Sunit_avoid, hodd,
    I.oddFilter, I.preparedFilter, he,
    EvenReading.evenFilter_of_genuineEven I.labelData I.m₂_primeFactors.le, hs,
    EvenReading.evenReading_of_genuineEven I.labelData G hC hcomp hbranch⟩

/-! ## (O.8) at the bound data -/

section Bound

variable {ℓ : ℕ} {W₀ : WData ℓ} (I : GenusOddInstance W₀) {L : ℕ} (s : StageKummer.Setup I L)
  (N : ℕ)

/-- **(O.8) in its visibility form on every odd filter inside `positivePrepared Su`** (PROVED;
tex 9407–9445): at the bound data `boundData s N` (theta coefficient `c₀ · 2^{ω(N)} · λ_θ`), a
visible coefficient at an index of the filter is a simple zero with `j_gen ≤ v₂ a_θ` (constant
`C_det = 0`), from `vis_lam` (the native-index bound and the torsion clause), the odd sign from
the twist sign and `w(E_ℓ) = −1`. -/
theorem vis_bound (P : Prints) (hArtin : GenusOdd.ArtinFactorization)
    (hTS : Nonvanishing.BFHTwistSign) (hℓ : 0 < ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hL : Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W₀.hstar L)
    {Su : Finset ℕ} (hbase : S0 ℓ ⊆ Su)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W₀.hstar.natAbs.primeFactors ⊆ Su)
    (odd : ℕ → ℤ → Prop) (hodd : ∀ j n, odd j n → Stages.positivePrepared Su n) :
    ∀ j (n : ℤ), odd j n → vZ ((boundData s N).aθ j n) < (W₀.Mθ j : WithTop ℤ) →
      AnalyticRank (Etw ℓ n) 1 ∧
        (W₀.jgen n : WithTop ℤ) ≤ vZ ((boundData s N).aθ j n) + ((0 : ℤ) : WithTop ℤ) := by
  have := I.hE
  intro j d hd hlt
  have hpp := hodd j d hd
  have hP : GenusOdd.Prepared (Ecurve ℓ) W₀.hstar d :=
    prepared_of_positivePrepared I.hgp.1.ne hlevel hh hpp
  have hsign : RootNumber (qtwist (Ecurve ℓ) d) (-1) :=
    OddStagedLeaf.rootNumber_Etw_of_positivePrepared hTS P.bcdt hℓ hw hbase hpp
  have hv := vis_lam P hArtin I.hf I.hLat I.hNC I.hκ I.hgp W₀.Mθ I.selG s.ev hL hP hsign j
    ((Odd.c0 : ℤ) * 2 ^ N.primeFactors.card) (by simpa [boundData_aθ, mul_assoc] using hlt)
  refine ⟨hv.1, ?_⟩
  rw [I.hjg]
  simpa [boundData_aθ, mul_assoc] using hv.2

end Bound

/-! ## The canonical data -/

section Canonical

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

variable (P hM shim car fal D₀ C₀ T Θ) in
/-- **The intrinsic odd filter at a genus partner** (definition; tex 2016–2029, 9471–9489,
2600–2603): `D` is positive, squarefree, prime to and a unit square at the primes of
`avoidSet ℓ h` (the primes of `2N`, of `6ℓ` and of `h`; not those of the final `k`), and
`(D/ℓ₀) = 1` at the moving theta prime of the stage. It is the odd filter of the canonical label
data at every `δ` (`oddI_canon_eq`). -/
def oddI_canon (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ,
      IsGenusPartner ℓ h → Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (hG : IsGenusPartner ℓ h) :
    ℕ → ℤ → Prop :=
  fun θ d => Stages.positivePrepared (avoidSet ℓ h) d ∧
    Stages.stageTest (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG).q θ d

/-- **The intrinsic filter is the odd filter of the canonical label data** (PROVED, by
definition), at every `δ`. -/
theorem oddI_canon_eq (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)) :
    (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible =
      oddI_canon P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG :=
  rfl

/-- **The stage support lies in the intrinsic filter** (PROVED): the stage support is the prepared
filter `preparedSeparated (avoidSet ℓ h) S` cut by the stage test (`StagesFrom`), and the
prepared filter is inside `positivePrepared (avoidSet ℓ h)`. -/
theorem oddI_canon_sub
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    ∀ θ d, ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h).admissible
      θ d → oddI_canon P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG θ d := by
  intro θ d hd
  rw [(odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG).hstages.admissible_eq] at hd
  exact ⟨hd.1.1, hd.2⟩

/-- **(F.5) on the intrinsic filter, at every `δ`** (PROVED; tex 10171–10188): `f5_bound` at the
stage setup of the pinned data, from (F.3) and (3.5) on the intrinsic filter (which read only the
prepared filter, the companions, `L_*`, `j_gen`, `j_rc` and `h_*`, none of which involves `δ`). -/
theorem f5_intrinsic_at
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (δ : ℤ) (hℓ : 0 < ℓ) {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withHstar h) (avoidSet ℓ h)) A CE)
    (h35 : Eq35At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withHstar h) (avoidSet ℓ h)) A CR) :
    ∀ j (n : ℤ), oddI_canon P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG j n →
      AppGEndpoints.QLe
        (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ j :
          ℚ) (AppGEndpoints.omega n -
            f5Const ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
              A CR CE))
        (vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j
          n)) :=
  have hRN : Nonvanishing.FromRC8.RootNumberExists := fun _ hA =>
    PrintsAnalytic.exists_rootNumber hM ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA
  f5_bound _ (MsFinalGlue.setupWithChoices
      (W := MsFinalGlue.dataMθ D₀ C₀ T Θ ℓ h) δ (rethetaSetup (Θ ℓ h).s (Θ ℓ h).rep))
    (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional hM)
    hRN (OddStagedLeaf.bfhTwistSign_of_fields P shim car fal) hℓ
    (rootNumberNode_proof P ℓ hadm hSel) (X ℓ hadm hSel h hG).hL (S0_subset_avoidSet ℓ h)
    (@f5_hlevel ℓ h (neZero_newformLevel P hadm.1).out) (f5_hstar ℓ h)
    (lstarTarget_of hℓ hRN (lstarNormalized_of_instance
      (MsFinalGlue.genusOddInstanceWithChoices (W := MsFinalGlue.dataMθ D₀ C₀ T Θ ℓ h) (h := h)
        δ (rethetaInstance (Θ ℓ h).I (Θ ℓ h).rep)))) h33 h35 _
    (fun _ _ hn => hn.1)

/-- **(O.8) on the intrinsic filter, at every `δ`** (PROVED; tex 9407–9445): `vis_bound` at the
stage setup of the pinned data, constant `C_det = 0`. -/
theorem vis_intrinsic_at
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (δ : ℤ) (hℓ : 0 < ℓ) :
    ∀ θ Dd, oddI_canon P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG θ Dd →
      vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ θ Dd) <
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ θ →
      AnalyticRank (Etw ℓ Dd) 1 ∧
        (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).jgen Dd :
          WithTop ℤ) ≤
          vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ θ
            Dd) + ((0 : ℤ) : WithTop ℤ) :=
  vis_bound _ (MsFinalGlue.setupWithChoices
      (W := MsFinalGlue.dataMθ D₀ C₀ T Θ ℓ h) δ (rethetaSetup (Θ ℓ h).s (Θ ℓ h).rep))
    (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional hM)
    (OddStagedLeaf.bfhTwistSign_of_fields P shim car fal) hℓ
    (rootNumberNode_proof P ℓ hadm hSel) (X ℓ hadm hSel h hG).hL (S0_subset_avoidSet ℓ h)
    (@f5_hlevel ℓ h (neZero_newformLevel P hadm.1).out) (f5_hstar ℓ h) _ (fun _ _ hn => hn.1)

/-- **The odd density models when `δ` is the minimum over the intrinsic filter** (PROVED): the
proof of `Ms3OddAppF.ms3_oddModels` (`sieved_oddDensityModels` at the actual stages of the
leaves), with the minimum input supplied by `hmin` itself; (F.5) from `f5_intrinsic_at`; (O.7) at
the extra indices and the sieved packages from the row references and the constituent inputs. -/
theorem oddModels_intrinsic (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withHstar h) (avoidSet ℓ h)) A CE)
    (h35 : Eq35At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withHstar h) (avoidSet ℓ h)) A CR)
    (hmin : IsLeast (AppGEndpoints.DepthSet
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h).stages
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ
        (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h).aθ θ Dd))
      (oddI_canon P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)) δ)
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest (Θ ℓ h).s.q i (n : ℤ) → ((Θ ℓ h).I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
      (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h)
      (extraRows_hSunit X hadm hSel hG) selOdd)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
      Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
        (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c
          hodd (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
          (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData Wc θ
        (odd2_stage (X ℓ hadm hSel h hG) θ))) :
    OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData := by
  have := neZero_newformLevel P hadm.1
  have := neZero_level P hadm.1
  have := isElliptic_EcurveZ hadm.1
  let J := oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)
  let Φ := odd2_faithful (X ℓ hadm hSel h hG)
  have hMt : Tendsto ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).Mθ (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).stages : Filter ℕ) atTop := by
    rw [J.hstages.Mθ_eq, J.hstages.stages_eq]
    have h1 : Tendsto (fun i : ℕ => J.a + 1 + 1 + i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id
    exact h1.mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  exact sieved_oddDensityModels _ J.T (fun θ => odd2_stage (X ℓ hadm hSel h hG) θ) Φ.hm
    (w4o_m_pos Φ) (fun θ => Ms2OddSide.stage_m Φ θ) (fun _ _ => rfl) hMt _
    (f5_intrinsic_at (shim := shim) (car := car) (fal := fal) X hadm hSel hG δ hℓ h33 h35) hmin
    (fun θ n hn => ms3_hleg_of Φ J.T θ (fun _ => rfl) rfl rfl n hn)
    (fun θ => w4o_hgood_of Φ _ θ (w4o_unit_dvd_of Φ _ rfl) rfl)
    (fun θ => odd2_stage_ap (X ℓ hadm hSel h hG) θ)
    (fun θ => w4o_hbad_of hM hadm Φ θ)
    (fun θ => w4o_supp_of Φ θ)
    (fun θ n _ hD => odd2_hζ (X ℓ hadm hSel h hG) θ n hD)
    (fun Wc => (hdata Wc).mono fun θ ⟨Ci⟩ =>
      ⟨extraRows_oddFilterCoeff hK X hB hadm hSel hG hodd hℓ c θ selOdd refsOdd,
        ⟨sievedOddPackage_of_coords Ci⟩⟩)

end Canonical

end ZInQ.Contrib.OneProof.Ms3OddMin
