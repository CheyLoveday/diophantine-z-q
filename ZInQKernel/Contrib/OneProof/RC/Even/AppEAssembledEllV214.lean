import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV214Chain
import ZInQKernel.Contrib.OneProof.RC.Even.AppEP9bPins
import ZInQKernel.Contrib.OneProof.RC.Even.AppEP9bParts
import ZInQKernel.Contrib.OneProof.GaloisSixTermRowsNSW
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistWald
import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel
import ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewform
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato124TwoTwist
import ZInQKernel.Contrib.OneProof.RC.Even.AppECentralBases
import ZInQKernel.Contrib.OneProof.RC.Even.AppEGlobalEulerChar
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoH97Glue
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoVfLattice
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoVfFacts
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSContinuationCusp
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarColmezHeadline
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoFrobAssembly
import ZInQKernel.Contrib.OneProof.RC.Even.EllKatoLevelBCDT
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistContinuation

/-!
# Appendix E, version 2.14: Theorem 5.3, (3.2) for `E_ℓ`

`evenScalar32_Ecurve_v214` proves `EvenScalar32 (Ecurve ℓ) N L` from the printed rows and leaves
listed as its hypotheses and one Kato hypothesis `EllMainV214`, through
`evenScalar32_Ecurve_v212pre_v214`.

* The newform of `E_ℓ`: its level and functional equation from the board rows and the newform
  functional equation (`NewformLevel.hFE_proved_adm`, `hNW_proved_adm`, `ellNW_levelMult_adm`); Kato's
  `V(f)` from Kato's quoted facts `KatoVfFacts` (`ellVf214`), its Deligne–Serre newform representation
  (`ellW214`) and Kato's lattice `V_O(f)` (`ellLat214`).
* Route A from Waldspurger's theorem and Li's root numbers (`RouteAWald.routeATwistExists_of_wald`).
* Kato's Prop. 12.4 (2) at the twists from Kato's Theorem 12.4 (2) for newforms
  (`Kato124Two.kato1242Eta_twCurve`).
* The six-term hypotheses from the rows (`ellSixTermHypW_of_rowsNSW`); the Weil data and Milne's
  Lemma I.3.3 at `2` from the rows.
* The cone clause from the local bound at `2` and the bad-prime bound (`ellConeF₂`, `ellConeFbad`).
* Ribet's Theorem 3 as a row (`RibetThm3Row`), giving the vanishing used at every constituent.
* The level support of the newform (`LevelBCDT.katoLevelBCDT_of_level`) and the entire continuation of
  the twisted `L`-functions (`TwistCont.isLContinuation_qtwist`), from the board rows.
* In `EllMainV214` the uniform data is the reduced `EllKatoUniformV214` over the Deligne–Serre
  representation of Kato's `V(f)`, with the choices pinned: Kato's lattice, the local data at `2` (to
  the canonical family at the canonical coordinate; the twist naturality is then PROVED,
  `hres_of_loc2`), Kato's `L_S`, the route factors, `e_B`, `Ω`, `b_ε` and the bound `B_F`. The
  continuation of Kato's `L_S` is proved from the strong newform (`katoLSContinuationAll_of_pin`), the
  norm relation from Kato's elements at the generic point (`ellKatoNorm_of_Kd`) and the compatibility
  `katoFrobCompat`, Theorem 9.7 at the level from Theorem 9.7 of the family node
  (`katoThm97Lvl_of_family`), and the central bases from the six-term hypotheses and the global Euler
  characteristic (`centralLength_bases`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
  ZInQ.Manuscript.RC.Even.FamilyCharFac

open scoped TensorProduct
open ZInQ.Contrib.K16KatoTwist

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc katoELAtPrimeAlgebra

attribute [local instance] Nat.fact_prime_two

attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.zmodTwoAlgebra
  ZInQ.Manuscript.RC.Even.AppE.tensorDistribMulAction

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

namespace RouteAWald

open ZInQ.Manuscript.PoleS12.HRankTwist.Local in
/-- **`RouteATwistExists ℓ` from Waldspurger's theorem and Li's root numbers**, uniformly off the
newform of `E_ℓ` (`TwistWald.routeA_exists_twist_wald`): the auxiliary twist consumed by Route A. -/
theorem routeATwistExists_of_wald
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (hNFE : NewformLevel.NewformFE2)
    (hW : TwistWald.WaldspurgerTwistNonvanishingNF) (hLi : TwistWald.LiQuadTwistRootNumberNF)
    {ℓ : ℕ} (hAdm : Adm ℓ) (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p) :
    RouteATwistExists ℓ := by
  intro N h3 w hw hFE A hA h hh
  exact TwistWald.routeA_exists_twist_wald bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae
    alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hNFE hW hLi hAdm hM94 h3 hw hFE hA hh

end RouteAWald

/-- An admissible `ℓ` is odd. -/
theorem adm_odd_int {ℓ : ℕ} (hAdm : Adm ℓ) : Odd (ℓ : ℤ) := by
  obtain ⟨-, -, h12⟩ := hAdm
  have h : ℓ % 2 = 1 := by omega
  exact_mod_cast (Nat.odd_iff.mpr h : Odd ℓ)

/-- An admissible `ℓ` is not divisible by `2`. -/
theorem adm_not_two_dvd {ℓ : ℕ} (hAdm : Adm ℓ) : ¬ 2 ∣ ℓ := by
  obtain ⟨-, -, h12⟩ := hAdm
  omega

/-- An admissible `ℓ` is `2` modulo `3`. -/
theorem adm_mod_three {ℓ : ℕ} (hAdm : Adm ℓ) : ℓ % 3 = 2 := by
  obtain ⟨-, -, h12⟩ := hAdm
  omega

/-- Ribet, L'Enseignement Math. 27 (1981), appendix, Theorem 3, p. 315, at an elliptic curve `E` over
`ℚ`, the number field `K = ℚ(s)` with `s² ∈ ℚ`, and `p = 2`: the rational `2`-adic Tate module of `E`
has no nonzero vector fixed by `Gal(ℚ̄ / K(μ_∞))`. -/
def RibetThm3Row : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (s : Qb), s ^ 2 ∈ Set.range (algebraMap ℚ Qb) →
    ZInQ.Contrib.MjTorsionFree.RibetVanishing (fun g => (concσV E g).toAddMonoidHom) (ribetH s)

/-- The square of the family's square root is rational. -/
theorem familySqrt_sq_mem_range {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    familySqrt Qb fam x ^ 2 ∈ Set.range (algebraMap ℚ Qb) :=
  ⟨((fam.h x : ℤ) : ℚ), by rw [familySqrt_sq]; simp⟩

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam

attribute [local instance] hasExt_gp2 FinSys.md

section Newform

/-- **Kato's `V(f)` for the newform of `E_ℓ`** from Kato's quoted facts, with the irreducibility
derived (`KatoVfFacts.irred`, `KatoVfRep.ofKatoFacts`). -/
def ellVf214 (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hHasse : HasseCMIntegralE1)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ)) (hM81 : MilneEC2Prop81All)
    (Fk : KatoVfFacts (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ)) :
    KatoVfRep (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ) :=
  KatoVfRep.ofKatoFacts Fk (Fk.irred (ExpStar.ellNW_pos hFE) (KatoLS.ellAW_good ℓ) hDS hSerre
    (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
      (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
    (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
    (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))

/-- **The newform representation of `E_ℓ`**: the Deligne–Serre construction from Kato's `V(f)`. -/
def ellW214 (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hHasse : HasseCMIntegralE1)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ)) (hM81 : MilneEC2Prop81All)
    (Fk : KatoVfFacts (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ)) : KatoNewformRep (Ecurve ℓ) :=
  ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
    ((ellVf214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk).toRep₀ (ExpStar.ellNW_pos hFE)
      (KatoLS.ellAW_good ℓ)) hDS hSerre
    (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
      (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
    (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
    (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))

/-- **Kato's lattice `V_O(f)`** as a lattice of `ellW214` (`KatoVfRep.katoLattice`). -/
def ellLat214 (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hHasse : HasseCMIntegralE1)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ)) (hM81 : MilneEC2Prop81All)
    (Fk : KatoVfFacts (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ)) :
    KatoLattice (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk) :=
  (ellVf214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk).katoLattice (ExpStar.ellNW_pos hFE)
    (KatoLS.ellAW_good ℓ) hDS hSerre
    (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
      (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
    (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
    (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))

end Newform

/-- **The constituent statements, version 2.14**: the fields of `EllConstituentKatoF` other than
Ribet's vanishing, which comes from the row `RibetThm3Row` (`EllConstituentKatoF.ofV214`). -/
structure EllConstituentKatoFV214 (W : KatoNewformRep (Ecurve ℓ))
    (fam : BinaryFamily N) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) :
    Prop where
  /-- PRINTED: Kato (12.2.1). -/
  h1221 : KatoNAProp1221 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))
  /-- PRINTED: Kato (12.2.2). -/
  h1222 : KatoNAProp1222 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) qbConj
  /-- PRINTED (Kato 12.4(1), p. 221) up to the node reading for the twist curve's newform. -/
  hmodh : ZInQ.Contrib.K16KatoModular.KatoModularWith (qtwist (Ecurve ℓ) (fam.h x))
    (ZInQ.Contrib.K16KatoModular.Kato124One (ellFamilyM ℓ fam))
  /-- PRINTED (family `KatoYPrintedCharsDy`, without the link): at the constituent's character. -/
  hPy : KatoYPrintedCharsDyNLR Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (katoEllD fam x) (ellψ fam x) (ellψ₂ fam x)
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (ellψ₂ fam x) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x)
      (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
    (Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
  /-- PRINTED: the Kato 13.4 node at `χ_o`. -/
  hnode : ZInQ.Contrib.K16Kato134.Kato134TwoTate (ellFamilyM ℓ fam) (Ecurve ℓ) (ellChiO fam x)
    (isOpen_ker_katoEllChiO fam x (ellψ fam x))
    (katoRTTwistRep_cont _ (isOpen_ker_katoEllChiO fam x (ellψ fam x))) (ellSg fam x W Z)
    (ellTr fam x W)
    (katoZDTwClass Z (ellChiO fam x) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (d := katoEllD fam x) (ellψ fam x) (fun _ => rfl))
  /-- PRINTED (family `KatoYPrintedCharsDy`, without the link): at the companion `χ_p = χ_o`. -/
  hPp : KatoYPrintedCharsDyNLR Z (katoEllChiO fam x (ellψ fam x))
    (isOpen_ker_katoEllChiO fam x (ellψ fam x)) (katoEllD fam x) (ellψ fam x) 1
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)) 1
      (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (hfac_dyChar_one (katoEllChiO fam x (ellψ fam x))) (katoEllD fam x) (ellψ fam x)
      (fun _ => rfl))
    (Z.spTw (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x)))
  /-- PRINTED (the same family, without the link): at the companion `χ_m = χ_o · χ₋₄ ∘ κ₈`. -/
  hm : ∃ (χm : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχm : IsOpen (χm.ker : Set Gal(katoGTOmega/ℚ)))
      (hfacm : ∀ σ, χm σ = katoEllChiO fam x (ellψ fam x) σ * katoDyChar chi4Unit σ),
    KatoYPrintedCharsDyNLR Z χm hχm (katoEllD fam x) (ellψ fam x) chi4Unit
      (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
        chi4Unit χm hχm hfacm (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
      (Z.spTw χm hχm)

/-- The constituent statements from the version 2.14 ones and Ribet's Theorem 3. -/
theorem EllConstituentKatoF.ofV214 {W : KatoNewformRep (Ecurve ℓ)} {fam : BinaryFamily N}
    {Z : KatoZetaData W (ellFamilyM ℓ fam)} {x : Fin fam.b → ZMod 2}
    (Q : EllConstituentKatoFV214 ℓ W fam Z x) (hR : RibetThm3Row) : EllConstituentKatoF ℓ W fam Z x :=
  ⟨hR _ _ (familySqrt_sq_mem_range fam x), Q.h1221, Q.h1222, Q.hmodh, Q.hPy, Q.hnode, Q.hPp, Q.hm⟩

section LocalTwo

/-- **The twist naturality of the local data at `2`, PROVED from the pin** of `loc2` to the canonical
family at a coordinate `c` with trivial kernel (`hresNative_coordFamN`, `katoBetaHFam_nat`). -/
theorem hres_of_loc2 {hN : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    {W : KatoNewformRep (Ecurve ℓ)} (K₀ : ExpStar.EllKatoUniformV214 ℓ N (NeZero.ne ℓ) hN L cE W)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718) (hM81 : MilneEC2Prop81All)
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    (c : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2]) (hc : LinearMap.ker c = ⊥)
    (hloc2 : K₀.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
      (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
      (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
        (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
      (coordFamN c) (ker_coordFamN c hc)
      (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r)) :
    ExpStarCurveIsoNaturalII5 (fun _ hh => ellE_isElliptic_of_odd (NeZero.ne ℓ) hh) K₀.loc2 := by
  rw [hloc2]
  exact hresNative_coordFamN (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
    (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
    (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
      (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
    c hc (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r)
    (katoBetaHFam_nat (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))

/-- The canonical family at `2` depends only on the coordinate. -/
theorem loc2V2Fam_congr_coord (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718) (hM81 : MilneEC2Prop81All)
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    (c₁ c₂ : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (h₁ : LinearMap.ker c₁ = ⊥) (h₂ : LinearMap.ker c₂ = ⊥) (hcc : c₁ = c₂) :
    loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN c₁) (ker_coordFamN c₁ h₁)
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r) =
      loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN c₂) (ker_coordFamN c₂ h₂)
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r) := by
  subst hcc
  rfl

end LocalTwo

/-- **The family part of the Kato hypothesis**, over the uniform data `K₀.toUniform hL hres`: the pins
of Kato's `L_S`, the route factors, `e_B`, `Ω`, `b_ε` and `B_F` (for the cone series `FE`); and for every
family, the family node with Kato's statements about it and, for every corank-zero constituent, the
reduced constituent data over the same node. -/
def EllMainFamV214 (hN : EllPinnedN ℓ N) (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All) (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hHasse : HasseCMIntegralE1)
    (FE : PowerSeries ℤ_[2]) (Fk : KatoVfFacts (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ))
    (K₀ : ExpStar.EllKatoUniformV214 ℓ N (NeZero.ne ℓ) hN L
      (katoLatIdx (ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
      (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
    (hL : ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
    (hres : ExpStarCurveIsoNaturalII5 (fun _ hh => ellE_isElliptic_of_odd (NeZero.ne ℓ) hh) K₀.loc2) :
    Prop :=
  ∃ (_hLS : ∀ (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D),
      (K₀.toUniform hL hres).Pd.LS S D χ = KatoLS.katoLSAt (K₀.toUniform hL hres).W S χ 1)
    (_hrp : (K₀.toUniform hL hres).rp = (K₀.toUniform hL hres).routeRat true)
    (_hrm : (K₀.toUniform hL hres).rm = (K₀.toUniform hL hres).routeRat false)
    (_hEB : K₀.PdDR.eB = KatoPeriodDatum.ebDef K₀.PdDR.toKatoPeriodDatum)
    (_hΩ : K₀.PdDR.Ωper = KatoPeriodDatum.ΩperDef K₀.PdDR.toKatoPeriodDatum)
    (_hbε : K₀.bε = KatoPeriodDatum.bεDef K₀.PdDR.toKatoPeriodDatum)
    (_hBF : K₀.BF = |(((PowerSeries.constantCoeff FE : ℤ_[2]) : ℚ_[2])).valuation|),
    ∀ fam : BinaryFamily N,
      ∃ (Zl₀ : KatoZetaDataLocPre (K₀.toUniform hL hres).W (ellFamilyM ℓ fam) (K₀.toUniform hL hres).Pd)
        (zl : (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat
          (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ
            (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl).Sf = 1 ∧
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hZL : (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)).L =
          ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk)
        (e : ℕ)
        (_hK5 : ExpStar.K5Shape (K₀.toUniform hL hres).W.N (familyF fam) e
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl).c
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl).ds)
        (_Kd : EllKatoKd
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl))
        (_h97 : ZD.KatoThm9_7
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoFV214 ℓ (K₀.toUniform hL hres).W fam
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (_hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ P : ExpStar.EllKatoCoreV214 (ellKatoAtLevel ℓ (K₀.toUniform hL hres) (ellFamilyM ℓ fam)) fam x,
            (⟨katoNodeOf (ellKatoAtLevel ℓ (K₀.toUniform hL hres) (ellFamilyM ℓ fam)) P.Zl₀, P.zl⟩ :
                Σ Z' : KatoZetaDataLoc (K₀.toUniform hL hres).W (ellFamilyM ℓ fam)
                  (K₀.toUniform hL hres).Pd, Z'.ZlocCoord) =
              ⟨(Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)).withNativeSpTw ellFac,
                zl⟩

/-- **The Kato hypothesis of the version 2.14 headline.** Kato's quoted facts `Fk` about his `V(f)`;
the reduced uniform data `K₀` over the Deligne–Serre representation `ellW214 … Fk` with index `cE` of
Kato's lattice, its de Rham lattice pinned to Kato's lattice, and its local data at `2` pinned to the
canonical family at a coordinate `c` with trivial kernel, `c` pinned to the canonical coordinate
`ellCoord1`; the uniform data is `K₀.toUniform` with the level support from `hLev` and the twist
naturality PROVED from the pin (`hres_of_loc2`); and the family part `EllMainFamV214`. -/
def EllMainV214 (hN : EllPinnedN ℓ N) (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All) (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hHasse : HasseCMIntegralE1)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    (hLev : ∀ W : KatoNewformRep (Ecurve ℓ), W.N = ExpStar.ellNW hFE →
      ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W)
    (FE : PowerSeries ℤ_[2]) : Prop :=
  ∃ (Fk : KatoVfFacts (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ))
    (K₀ : ExpStar.EllKatoUniformV214 ℓ N (NeZero.ne ℓ) hN L
      (katoLatIdx (ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
      (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
    (_hL0 : K₀.PdDR.L₀ = ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk)
    (c : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2]) (hc : LinearMap.ker c = ⊥)
    (_hloc2 : K₀.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
      (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
      (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
        (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
      (coordFamN c) (ker_coordFamN c hc)
      (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
    (_hc : c = @ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L _ (ellHE ℓ 1 odd_one)
      (K₀.toUniform (hLev _ rfl) (hres_of_loc2 ℓ K₀ hTS hC hTate718 hM81 hP352r c hc _hloc2))
      (hC 1 odd_one) hD1),
    EllMainFamV214 ℓ hN L hM81 hTr hFE hDS hSerre hHasse FE Fk K₀ (hLev _ rfl)
      (hres_of_loc2 ℓ K₀ hTS hC hTate718 hM81 hP352r c hc _hloc2)

attribute [local instance] HasDerivedCategory.standard in
/-- **Theorem 5.3, (3.2) for `E_ℓ`, App E version 2.14**: from the printed rows and leaves listed as
hypotheses and the Kato hypothesis `EllMainV214`. Proved from `evenScalar32_Ecurve_v212pre_v214`. -/
theorem evenScalar32_Ecurve_v214
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hDegG : (ecurveZ ℓ).Δ ≠ 0 → MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hCountG : (ecurveZ ℓ).Δ ≠ 0 → MilneAV191Count (ecurveZ ℓ) (ellBadSet ℓ))
    (hM94all : ∀ (W : WeierstrassCurve ℤ) (q : ℕ), ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 W q)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)
    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)
    (serre1972Sec41Rem2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2)
    (tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob)
    (hNFE : NewformLevel.NewformFE2)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hW : WeilAVRow ℓ N) (hR2 : GlobalFinite415) (hT : LocalTate718W.{1}) (hR3 : ADTI33Row)
    (hR5 : NSWDualityRowAll) (hR5f : PRKummerRow ℓ hN)
    (hEuler : ∀ S : Finset ℕ, GlobalEulerCharQ S)
    (hND : LocDual.NSWDualQ2)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (hK : Kato124Two.KatoThm124TwoNF)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hCol : ∀ (h : ℤ) (hh : Odd h), @ColmezPairingLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh)
        (ellE_hfin_of_tate ℓ (fun S => (hT S).1) Milne81Native.milneEC2Prop81All_proved h hh)
        (katoBetaHFam (ellHE ℓ)
          (ellE_hfin_of_tate ℓ (fun S => (hT S).1) Milne81Native.milneEC2Prop81All_proved) h hh))
    (hD1 : V2HodgeTateLeaf1 (ellE ℓ 1))
    (hWald : TwistWald.WaldspurgerTwistNonvanishingNF) (hLi : TwistWald.LiQuadTwistRootNumberNF)
    (hRib : RibetThm3Row)
    (hmain : EllMainV214 ℓ hN L Milne81Native.milneEC2Prop81All_proved (ellTr_of_guards ℓ hDegG hCountG)
      (NewformLevel.hFE_proved_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE (hM94all (ecurveZ ℓ)))
      hDS hSerre hHasse hTS (hC_of_colmez hCol) (fun S => (hT S).1) hP352r
      (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) hDegG hCountG hTS hD1)
      (LevelBCDT.katoLevelBCDT_of_level bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE (hM94all (ecurveZ ℓ))
        (NewformLevel.hFE_proved_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
          serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE (hM94all (ecurveZ ℓ))))
      (LocDual.ellConeF₂ ℓ N hND Milne81Native.milneEC2Prop81All_proved (milneADT_I_3_3_two_of_row hR3)
          (hWP_of_row hN hN6 hW) *
        LocDual.ellConeFbad ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  classical
  have hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p := hM94all (ecurveZ ℓ)
  set hM81 : MilneEC2Prop81All := Milne81Native.milneEC2Prop81All_proved with hM81_def
  set hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ) := ellTr_of_guards ℓ hDegG hCountG with hTr_def
  set hFE := NewformLevel.hFE_proved_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE hM94 with hFE_def
  have hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * ExpStar.ellNW hFE :=
    NewformLevel.hNW_proved_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE hM94
  have hLev : ∀ W : KatoNewformRep (Ecurve ℓ), W.N = ExpStar.ellNW hFE →
      ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W :=
    LevelBCDT.katoLevelBCDT_of_level bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE hM94 hFE
  have hF : ∀ h : ℤ, h ≠ 0 → Odd h → Squarefree h →
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F :=
    TwistCont.isLContinuation_qtwist bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hM94all
  obtain ⟨Fk, K₀, _hL0, c, hc, hloc2, hc', hfamp⟩ := hmain
  obtain ⟨hLS, hrp, hrm, hEB, hΩ, hbε, hBF, hfam⟩ := hfamp
  obtain ⟨hF₂0, hF₂⟩ := (LocDual.ellCone_loc2_bound ℓ N hND hM81 (milneADT_I_3_3_two_of_row hR3)
    (hWP_of_row hN hN6 hW)).choose_spec
  obtain ⟨hFb0, hFb⟩ := (ConeBad.ellCone_bad_bound ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG)).choose_spec
  have hFE0 : (((PowerSeries.constantCoeff
      (LocDual.ellConeF₂ ℓ N hND hM81 (milneADT_I_3_3_two_of_row hR3) (hWP_of_row hN hN6 hW) *
        LocDual.ellConeFbad ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG)) : ℤ_[2]) : ℚ_[2])) ≠ 0 := by
    rw [map_mul]
    have hF₂0' : PowerSeries.constantCoeff
        (LocDual.ellConeF₂ ℓ N hND hM81 (milneADT_I_3_3_two_of_row hR3) (hWP_of_row hN hN6 hW)) ≠ 0 :=
      hF₂0
    have hFb0' : PowerSeries.constantCoeff
        (LocDual.ellConeFbad ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG)) ≠ 0 := hFb0
    intro h0
    exact mul_ne_zero hF₂0' hFb0' (PadicInt.coe_eq_zero.mp h0)
  have hN0 : (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk).N ≠ 0 := (ExpStar.ellNW_pos hFE).ne'
  have hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (ecurveZ ℓ).Δ →
      p ∣ 2 * (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk).N := fun p hp hpΔ =>
    hNW p hp (KatoLS.mem_ellBadSet_of_dvd_Δ (NeZero.ne ℓ) hp hpΔ)
  have hpin : (K₀.toUniform (hLev _ rfl)
      (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc hloc2)).loc2 =
      loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ (fun S => (hT S).1) hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ (fun S => (hT S).1) hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC_of_colmez hCol h hh))
        (coordFamN (@ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L _ (ellHE ℓ 1 odd_one)
          (K₀.toUniform (hLev _ rfl)
            (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc hloc2))
          (hC_of_colmez hCol 1 odd_one) (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) hDegG hCountG hTS hD1)))
        (ker_coordFamN _ (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L _ (ellHE ℓ 1 odd_one)
          (K₀.toUniform (hLev _ rfl)
            (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc hloc2))
          (hC_of_colmez hCol 1 odd_one) (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) hDegG hCountG hTS hD1)))
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ (fun S => (hT S).1) hM81) hP352r) := by
    show K₀.loc2 = _
    rw [hloc2]
    exact loc2V2Fam_congr_coord ℓ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c _ hc
      (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L _ (ellHE ℓ 1 odd_one) _ _ _) hc'
  refine evenScalar32_Ecurve_v212pre_v214 ℓ hN hN6 hAdm L hM81 hTr (ellDeg_of_guard ℓ hDegG)
    (milneADT_I_3_3_two_of_row hR3) hM94 hSerre hHasse hFE hNW
    (ellVf214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk) hDS
    (fun fam x hcz => ellSixTermHypW_of_rowsNSW hN hN6 hM81 hW hR2 hT hR3 hR5 hR5f hNSWZ fam x hcz)
    (katoLatIdx (ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
    hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb
    (Kato124Two.kato1242Eta_twCurve hK bcdtThmAPrinted hDS ℓ (adm_odd_int hAdm) hSerre
      (ellNoCMOpen_of_hasse hHasse) hTr)
    (hWP_of_row hN hN6 hW) hTS (hC_of_colmez hCol) (fun S => (hT S).1) hP352r
    (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) hDegG hCountG hTS hD1)
    (RouteAWald.routeATwistExists_of_wald bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob hNFE hWald hLi hAdm hM94)
    (NewformLevel.ellNW_levelMult_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE hM94)
    ⟨LocDual.ellConeF₂ ℓ N hND hM81 (milneADT_I_3_3_two_of_row hR3) (hWP_of_row hN hN6 hW),
      LocDual.ellConeFbad ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG), ?_,
      K₀.toUniform (hLev _ rfl)
        (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc hloc2),
      rfl, hpin, ?_, hrp, hrm, ?_⟩
  · intro fam x 𝔭 _ h𝔭
    exact ⟨(hF₂ fam x 𝔭 h𝔭).1, (hF₂ fam x 𝔭 h𝔭).2, (hFb fam x 𝔭 h𝔭).1, (hFb fam x 𝔭 h𝔭).2⟩
  · obtain ⟨M, hM, g, -, -, hco⟩ := StrongNewform.strongNewform_cuspForm bcdtThmAPrinted ddtProp212a
      serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm.1 hAdm.2.1
      (adm_not_two_dvd hAdm) (adm_mod_three hAdm)
    exact (K₀.toUniform (hLev _ rfl)
        (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc
          hloc2)).katoLSContinuationAll_of_pin g.toCuspForm (KatoLS.one_mem_strictPeriods_Gamma1 M)
      (CongruenceSubgroup.strictWidthInfty_Gamma1 M) hco (hasse_of_milne94 ℓ hM94) rfl hN0 hbad hLS
  · intro fam
    obtain ⟨Zl₀, zl, hzl, hSf1, hZL, e, hK5, Kd, h97K, hcons, hx⟩ := hfam fam
    refine ⟨Zl₀, zl, hzl, hSf1, congrArg katoLatIdx hZL, e, hK5,
      ellKatoNorm_of_Kd _ hN0 (fun D hodd => katoFrobCompat _ _ _ _ D hodd) Kd,
      fun x => EllConstituentKatoF.ofV214 ℓ (hcons x) hRib, ?_⟩
    intro x hcz
    obtain ⟨P, hZ⟩ := hx x hcz
    have hNSW' : NSW8610iiZ (ExpStar.famS N fam x) := by
      rw [famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x]
      exact hNSWZ fam
    exact ⟨EllKatoCoreNTR.ofV214 P hM81 (hF (fam.h x) (fam.sqfree x).ne_zero (fam.odd x) (fam.sqfree x))
      hEB hΩ hbε (katoThm97Lvl_of_family _ zl hZ hzl h97K) _ hFE0 (le_of_eq hBF.symm)
      (centralLength_bases (ellSixTermHypW_of_rowsNSW hN hN6 hM81 hW hR2 hT hR3 hR5 hR5f hNSWZ fam x hcz)
        hM81 hNSW' (hEuler _)), hZ, rfl⟩

end ZInQ.Manuscript.RC.Even.AssembledV2
