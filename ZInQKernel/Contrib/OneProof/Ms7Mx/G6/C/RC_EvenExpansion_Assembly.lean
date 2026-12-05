import ZInQKernel.Contrib.OneProof.RC.EvenExpansion.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenBudget_Compare
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenExpansion_Mask
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenBudget_Realization

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenExpansion.Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenExpansion

open AddressGenuine AuxInputs BlocksPerU CongruenceSubgroup EvenBudget Matrix.SpecialLinearGroup
open ModularForm O12 PrintsAnalytic ThetaCoeff UpperHalfPlane Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53
open scoped BigOperators MatrixGroups ModularForm
set_option maxHeartbeats 800000
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
/-- The common Gamma1 level of the theta products for this particular operator set. -/
def movingLevelNC (P : EvenSourceNC W L τ) (U : Finset ℕ) : ℕ :=
  maskedLevelNC P * ∏ p ∈ U, p

/-- The moving character evaluated on the units of the common level. -/
def IsMovingCharacterNC (P : EvenSourceNC W L τ) (U : Finset ℕ)
    (χ : DirichletCharacter ℂ (movingLevelNC P U)) : Prop :=
  ∀ n : ℕ, n.Coprime (movingLevelNC P U) →
    χ n = maskedCharacterNC P n * ∏ p ∈ U, (kronecker (p : ℤ) n : ℂ)

/-- The unary character evaluated on the units of the intrinsic level. -/
def IsUnaryCharacterNC (P : EvenSourceNC W L τ) (i : Fin 2) (j : ℕ)
    (χ : DirichletCharacter ℂ (maskedLevelNC P * j)) : Prop :=
  ∀ n : ℕ, n.Coprime (maskedLevelNC P * j) →
    χ n = P.phaseData.η n * (jacobiSym (-1) n : ℂ) ^ i.val * (kronecker (-(j : ℤ)) n : ℂ)

/-- The remaining moving transformation on one exact half-integral series at
its intrinsic level. The character is specified on every unit. -/
def EvenMovingSieveLawNC (P : EvenSourceNC W L τ) (U : Finset ℕ) : Prop :=
  ∃ χ : DirichletCharacter ℂ (movingLevelNC P U),
    IsMovingCharacterNC P U χ ∧
    HasThreeHalvesExpansion (RingHom.id ℂ) (movingLevelNC P U) χ.toUnitHom
      (TL (fun p => P.phaseData.η p) U.toList P.sievedCoeff)

/-- The remaining unary Poisson law for one shell, at its intrinsic old
level times the shell index. The parity premise is on the character at -1. -/
def EvenUnaryStageLawNC (P : EvenSourceNC W L τ) (hS : SupportSpec W) (i : Fin 2) (j : ℕ) : Prop :=
  P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1 →
  ∃ χ : DirichletCharacter ℂ (maskedLevelNC P * j),
    IsUnaryCharacterNC P i j χ ∧
    HalfIntegralThreeHalves (maskedLevelNC P * j) χ.toUnitHom
      (unaryFun (evenTypes W.S hS.1).Good P.phaseData.η i j)

/-- The moving law at the empty operator set is the actual masked App E form. -/
theorem moving_nilNC (P : EvenSourceNC W L τ) (hS : SupportSpec W) :
    EvenMovingSieveLawNC P ∅ := by
  have hm : movingLevelNC P ∅ = maskedLevelNC P := by simp [movingLevelNC]
  unfold EvenMovingSieveLawNC IsMovingCharacterNC
  rw [hm]
  simp only [Finset.prod_empty, mul_one, Finset.toList_empty, TL_nil]
  exact ⟨maskedCharacterNC P, fun _ _ => rfl, evenMasked_expansionNC P hS⟩

/-- Iterate the single-prime comparison. At each step the prime is fresh
at the level at which its actual operator is applied. -/
theorem moving_of_stepNC (P : EvenSourceNC W L τ) (hS : SupportSpec W) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hstep : ∀ (M p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      Odd p → 4 ∣ M → ¬ p ∣ M →
      ∀ (χ : DirichletCharacter ℂ M) (g : ℍ → ℂ),
        HalfIntegralThreeHalves M χ.toUnitHom g →
        MovingStepLaw M p χ (P.phaseData.η p) g) :
    EvenMovingSieveLawNC P U := by
  classical
  have hbase := evenMaskedNC P hS
  have aux (J : List ℕ) (hJ : J.Nodup) (hg : ∀ p ∈ J, (evenTypes W.S hS.1).Good p) :
      ∃ χ : DirichletCharacter ℂ (movingLevelNC P J.toFinset),
        (∀ n : ℕ, n.Coprime (movingLevelNC P J.toFinset) →
          χ n = maskedCharacterNC P n *
            ∏ p ∈ J.toFinset, (kronecker (p : ℤ) n : ℂ)) ∧
        HasThreeHalvesExpansion (RingHom.id ℂ) (movingLevelNC P J.toFinset) χ.toUnitHom
          (TL (fun p => P.phaseData.η p) J P.sievedCoeff) := by
    induction J with
    | nil =>
      rw [List.toFinset_nil]
      simpa only [EvenMovingSieveLawNC, IsMovingCharacterNC, Finset.toList_empty] using moving_nilNC P hS
    | cons p J ih =>
      obtain ⟨hpJ, hJ'⟩ := List.nodup_cons.mp hJ
      have hp := (good_iff hS p).mp (hg p (by simp))
      letI : NeZero p := ⟨hp.1.ne_zero⟩
      let M := movingLevelNC P J.toFinset
      have hM4 : 4 ∣ M := hbase.1.trans (dvd_mul_right _ _)
      have hpM : ¬ p ∣ M := by
        intro hd
        rcases hp.1.dvd_mul.mp hd with h | h
        · exact hp.2 (hbase.2.1 p hp.1 h)
        · obtain ⟨q, hq, hdq⟩ := (hp.1.prime.dvd_finsetProd_iff id).mp h
          have hqJ := List.mem_toFinset.mp hq
          have hqp := (Nat.prime_dvd_prime_iff_eq hp.1
            (hg q (List.mem_cons_of_mem _ hqJ)).1).mp hdq
          exact hpJ (by simpa only [hqp] using hqJ)
      obtain ⟨χ, hχ, g, hform, hq⟩ := ih hJ' (fun q hq => hg q (List.mem_cons_of_mem _ hq))
      obtain ⟨ξ, hξ, hmove⟩ := hstep M p hp.1
        (hp.1.odd_of_ne_two (fun e => hp.2 (e.symm ▸ hS.2.1))) hM4 hpM χ g hform
      have hpJ' : p ∉ J.toFinset := fun h => hpJ (List.mem_toFinset.mp h)
      have he : movingLevelNC P (p :: J).toFinset = M * p := by
        simp [movingLevelNC, M, List.toFinset_cons, Finset.prod_insert hpJ', mul_left_comm, mul_comm]
      rw [he]
      refine ⟨ξ, ?_, ?_⟩
      · simp only [List.toFinset_cons]
        intro n hn
        rw [hξ n hn, hχ n (hn.of_dvd_right (dvd_mul_right _ _)), Finset.prod_insert hpJ']
        ring
      · simp only [TL_cons]
        exact ⟨movingOp p (P.phaseData.η p) g, hmove,
          movingOp_series p _ hq⟩
  have h := aux U.toList U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp))
  rw [Finset.toList_toFinset] at h
  exact h

private theorem subscripts_dvd {U : Finset ℕ} {j : ℕ} (hj : j ∈ subscripts U) :
    j ∣ ∏ p ∈ U, p := by
  classical
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp hJ)

theorem unaryLevel_dvdNC (P : EvenSourceNC W L τ) (U : Finset ℕ) (j : ↥(subscripts U)) :
    maskedLevelNC P * j.val ∣ movingLevelNC P U :=
  Nat.mul_dvd_mul_left _ (subscripts_dvd j.property)

/-- View the unary product in the common level without changing its function. -/
def includeUnaryNC (P : EvenSourceNC W L τ) (U : Finset ℕ) (j : ↥(subscripts U))
    (f : WeightTwo (maskedLevelNC P * j.val)) : WeightTwo (movingLevelNC P U) :=
  f.restrict (Gamma1_map_le_Gamma1_map_of_dvd (unaryLevel_dvdNC P U j))

/-- The diamond character of the included unary product is lifted from
its intrinsic level, so missing primes have no primitive character. -/
theorem includeUnary_memNC (P : EvenSourceNC W L τ) (U : Finset ℕ) (j : ↥(subscripts U))
    {χ : (ZMod (maskedLevelNC P * j.val))ˣ →* ℂˣ} {f : WeightTwo (maskedLevelNC P * j.val)}
    (hf : f ∈ modFormCharSpace 2 χ) :
    includeUnaryNC P U j f ∈ modFormCharSpace 2 (χ.comp (ZMod.unitsMap (unaryLevel_dvdNC P U j))) :=
  TauCeti.ModularForm.restrict_mem_modFormCharSpace χ (unaryLevel_dvdNC P U j) hf

private def thetaLinear (K : Type) [CommRing K] : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun a := timesTheta a
  map_add' a b := by
    ext n
    simp only [timesTheta, Pi.add_apply, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' c a := by
    ext n
    simp only [RingHom.id_apply, timesTheta, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

private def coeffLinear (m n : ℕ) : WeightTwo m →ₗ[ℂ] ℂ where
  toFun f := (qExpansion 1 f).coeff n
  map_add' f g := by
    change (qExpansion 1 (f + g)).coeff n = (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n
    rw [ModularForm.qExpansion_add one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map m), map_add]
  map_smul' c f := by
    change (qExpansion 1 (c • f)).coeff n = c • (qExpansion 1 f).coeff n
    simp only [ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map m),
      PowerSeries.coeff_smul, smul_eq_mul]

/-- The actual modular-form combination, retaining each unary block's
intrinsic level until it is included in the common space. -/
def assembleFormNC (P : EvenSourceNC W L τ) (U : Finset ℕ)
    (fB : WeightTwo (movingLevelNC P U))
    (fJ : ∀ j : ↥(subscripts U), WeightTwo (maskedLevelNC P * j.val)) :
    WeightTwo (movingLevelNC P U) :=
  let raw := TL (fun p => P.phaseData.η p) U.toList P.sievedCoeff
  let s : ℂ := (2 : ℂ) ^ (-(P.δ + U.card + 1))
  s • (fB - ∑ j : ↥(subscripts U), raw j.val • includeUnaryNC P U j (fJ j))

/-- Assemble the actual form at the common level. Each unary block comes
from its own space, and the sum need not have a single diamond character. -/
theorem evenWeightTwoNC (hS : SupportSpec W) (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hB : EvenMovingSieveLawNC P U)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
    (hUnary : ∀ j ∈ subscripts U, EvenUnaryStageLawNC P hS i j) :
    ∃ (χB : DirichletCharacter ℂ (movingLevelNC P U))
      (χJ : ∀ j : ↥(subscripts U), DirichletCharacter ℂ (maskedLevelNC P * j.val))
      (fB : WeightTwo (movingLevelNC P U))
      (fJ : ∀ j : ↥(subscripts U), WeightTwo (maskedLevelNC P * j.val))
      (f : WeightTwo (movingLevelNC P U)),
      f = assembleFormNC P U fB fJ ∧
      IsMovingCharacterNC P U χB ∧ (∀ j, IsUnaryCharacterNC P i j.val (χJ j)) ∧
      fB ∈ modFormCharSpace 2 χB.toUnitHom ∧
      (∀ j, fJ j ∈ modFormCharSpace 2 (χJ j).toUnitHom) ∧
      (∀ j, includeUnaryNC P U j (fJ j) ∈ modFormCharSpace 2
        ((χJ j).toUnitHom.comp (ZMod.unitsMap (unaryLevel_dvdNC P U j)))) ∧
      (∀ n, (qExpansion 1 fB).coeff n =
        timesTheta (TL (fun p => P.phaseData.η p) U.toList P.sievedCoeff) n) ∧
      (∀ j n, (qExpansion 1 (fJ j)).coeff n =
        timesTheta (unaryCoeff (evenTypes W.S hS.1).Good (fun p => P.phaseData.η p) i j.val) n) ∧
      ∀ n, (qExpansion 1 f).coeff n =
        timesTheta (halfDivided (evenTypes W.S hS.1).Good
          (fun p => P.phaseData.η p) P.sievedCoeff P.δ i U.toList) n := by
  classical
  let phase : ℕ → ℂ := fun p => P.phaseData.η p
  let raw := TL phase U.toList P.sievedCoeff
  let good : ℕ → Prop := (evenTypes W.S hS.1).Good
  let un (j : ℕ) := unaryCoeff good phase i j
  have h4 := (evenMaskedNC P hS).1
  have h4U : 4 ∣ movingLevelNC P U := h4.trans (dvd_mul_right _ _)
  obtain ⟨χ, hχ, hb⟩ := hB
  obtain ⟨fB, hBm, hBq⟩ := weightTwoBlock h4U ordinaryThetaLaw hb
  have hu (j : ↥(subscripts U)) : ∃ (ξ : DirichletCharacter ℂ (maskedLevelNC P * j.val))
      (f : WeightTwo (maskedLevelNC P * j.val)), IsUnaryCharacterNC P i j.val ξ ∧
        f ∈ modFormCharSpace 2 ξ.toUnitHom ∧
        ∀ n, (qExpansion 1 f).coeff n = timesTheta (un j.val) n := by
    obtain ⟨ξ, hξ, hx⟩ := hUnary _ j.property hodd
    haveI : NeZero P.phaseData.N := ⟨even_level_ne_zeroNC P⟩
    have hj : 0 < j.val := by
      -- Positivity of the shell follows from its nonzero divisor of the common product.
      have hpos : 0 < ∏ p ∈ U, p := Finset.prod_pos
        (fun p hp => ((hU p hp).1).pos)
      exact Nat.pos_of_dvd_of_pos (subscripts_dvd j.property) hpos
    have hsum : HasThreeHalvesExpansion (RingHom.id ℂ) (maskedLevelNC P * j.val) ξ.toUnitHom
        (un j.val) :=
      ⟨_, hx, unary_hasSum _ _ _ hj⟩
    obtain ⟨f, hf, hq⟩ := weightTwoBlock (h4.trans (dvd_mul_right _ _)) ordinaryThetaLaw hsum
    exact ⟨ξ, f, hξ, hf, hq⟩
  choose χJ fJ hJχ hJm hJq using hu
  let lift (j : ↥(subscripts U)) : WeightTwo (movingLevelNC P U) :=
    includeUnaryNC P U j (fJ j)
  let s : ℂ := (2 : ℂ) ^ (-(P.δ + U.card + 1))
  let f : WeightTwo (movingLevelNC P U) := s • (fB - ∑ j : ↥(subscripts U), raw j.val • lift j)
  refine ⟨χ, χJ, fB, fJ, f, rfl, hχ, hJχ, hBm, hJm,
    fun j => includeUnary_memNC P U j (hJm j), hBq, hJq, fun n => ?_⟩
  have hl (j : ↥(subscripts U)) : coeffLinear (movingLevelNC P U) n (lift j) =
      timesTheta (un j.val) n := hJq j n
  have hbq : coeffLinear (movingLevelNC P U) n fB = timesTheta raw n := hBq n
  have hraw : halfDivided good phase P.sievedCoeff P.δ i U.toList =
      s • (raw - ∑ j : ↥(subscripts U), raw j.val • un j.val) := by
    funext k
    have hsum : (∑ j : ↥(subscripts U), raw j.val * un j.val k) =
        ∑ j ∈ subscripts U, raw j * un j k := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (subscripts U) (fun j => raw j * un j k)
    simp only [halfDivided, rawNumerator, Finset.toList_toFinset, Finset.length_toList,
      Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
    change s * (raw k - ∑ j ∈ subscripts U, raw j * un j k) =
      s * (raw k - ∑ j : ↥(subscripts U), raw j.val * un j.val k)
    rw [hsum]
  change coeffLinear (movingLevelNC P U) n f =
    thetaLinear ℂ (halfDivided good phase P.sievedCoeff P.δ i U.toList) n
  simp only [f, hraw, map_smul, map_sum, map_sub, Pi.smul_apply, Pi.sub_apply,
    Finset.sum_apply, hbq, hl]
  rfl

variable (hS : SupportSpec W) {B : ℕ} [NeZero (conductor W.S)]
variable {X : ModelNC P hS B} [CharZero X.K] (A : FourierData X) (C : SourceAtPlaceNC P X.O X.K)
/-- Transfer the expansion of the actual form from its complex constituent
coordinates to the lattice over the single chosen place. -/
theorem evenExpansionNC (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (f : WeightTwo (movingLevelNC P U))
    (hf : ∀ n, (qExpansion 1 f).coeff n =
      timesTheta (halfDivided (evenTypes W.S hS.1).Good
        (fun p => P.phaseData.η p) P.sievedCoeff P.δ i U.toList) n)
    (κ : X.K →+* ℂ) (hκ : κ.comp C.eK = C.eC)
    (hcoord : ∀ n, n ≠ 0 →
      κ (algebraMap X.O X.K (A.coeff n (X.F U))) = (qExpansion 1 f).coeff n) :
    ∀ n, n ≠ 0 → A.coeff n (X.F U) = timesTheta (evenHNC hS A C i U) n := by
  intro n hn
  apply A.integral_inclusion
  apply κ.injective
  rw [hcoord n hn]
  have hgood (p : ℕ) (hp : p ∈ U.toList) := hU p (Finset.mem_toList.mp hp)
  have hplace := commonCoeff_placeNC C hS A.integral_inclusion i U.toList U.nodup_toList hgood n
  have heven : evenHNC hS A C i U =
      dividedCoeff (source_at_placeNC C hS A.integral_inclusion) i U.toList U.nodup_toList hgood := by
    funext k
    rw [evenHNC, dite_eq_left hU]
  rw [heven, hplace, ← RingHom.comp_apply, hκ, commonCoeff_complexNC C hS i U.toList n]
  exact hf n

end ZInQ.Manuscript.RC.EvenExpansion
