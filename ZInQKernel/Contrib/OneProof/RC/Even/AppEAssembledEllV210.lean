import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV27E3
import ZInQKernel.Contrib.OneProof.MilneCor42bAllProved
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCoeffZ
import ZInQKernel.Contrib.OneProof.K16KatoEtaLattice
import ZInQKernel.Contrib.OneProof.RC.Even.EllE1NoCMHasse
import ZInQKernel.Contrib.OneProof.GaloisSixTermHypW
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneRed83Proved
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarRootIndep
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarCurveIsoNative
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Witness
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoBetaHTwist
import ZInQKernel.Contrib.PAdicHodge.KatoFormulaLeaf
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteAWire
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoLiTwist
import ZInQKernel.Contrib.OneProof.K16KatoW0Concrete
import ZInQKernel.Contrib.OneProof.K16KatoExpStarNativeEq
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarP352Rational
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarHiInst

/-!
# Appendix E, version 2.10: the even scalar (3.2) for `E_ℓ`

`evenScalar32_Ecurve_v210` concludes `EvenScalar32 (Ecurve ℓ) N L` (Theorem 5.3, (3.2) for `E_ℓ`) from its
binders. It is the last theorem of a chain whose links are single binder swaps:

* `evenScalar32_Ecurve_v210pre8a`: the version 2.7 (edition 3) headline with swaps 1–6, swap 14 (the native
  `loc2` pin, so `K.hres` is the theorem `ellKatoUniform_hres_of_pin`; `hfin` derived from Tate's local
  finiteness, `LocalTateFinite718`) and swap 15 (the newform representation `ellNewformRep₀` at the posited
  level and coefficients `NW`, `aW`);
* `evenScalar32_Ecurve_v210pre8`: swaps 11–13 (the matching-sign period comparison: the reduced core
  `EllKatoCoreNTR` with the builder `EllKatoCoreNTR.toNT`, the grouped leaves at the top level, and the
  field equations `K.rp = K.routeRat true`, `K.rm = K.routeRat false` with the reading `K.KatoLSReadingAll`
  inside `∃ K`);
* `evenScalar32_Ecurve_v210pre9`: swap 16 (the per-family node is Kato's native one, so its
  `KatoExpStarEquivariant` conjunct is proved);
* `evenScalar32_Ecurve_v210pre10`: swap 17 (the single Bloch–Kato leaf in its rational form `hP352r`; the
  integral form used by the `loc2` pin is `p352_of_rational`).
* `evenScalar32_Ecurve_v210pre10hi`: swap 18 (the constituent twist link `NativeTwistLinkLat` is proved by
  `ell_nativeTwistLinkLat`; the choice of the coordinate on `Fil⁰` at `h = 1` becomes the construction
  `ellCoord1`, at the cost of the Hodge–Tate leaf `hD1` for `E_{ℓ,1}`).

The binders are classified, with sources and pages, in the edition's leaf / glue table.
-/
universe w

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

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam

attribute [local instance] hasExt_gp2 FinSys.md

/-- The odd-twist ellipticity family used by `EllKatoUniform.loc2` / `hres`. -/
abbrev ellHE : ∀ h : ℤ, Odd h → (ellE ℓ h).IsElliptic := fun _ hh => ellE_isElliptic_of_odd (NeZero.ne ℓ) hh

/-- The finite set of primes used for the odd twist `E_{ℓ,h}`: `2`, `3` and the primes of `ℓ` and `h`. -/
def ellTwistS (h : ℤ) : Finset ℕ := insert 2 (insert 3 (ℓ.primeFactors ∪ h.natAbs.primeFactors))

theorem ellTwistS_good (h : ℤ) (hh : Odd h) :
    ∀ p : ℕ, p.Prime → p ∉ ellTwistS ℓ h → padicValRat p (ellE ℓ h).Δ = 0 := by
  intro p hp hpS
  simp only [ellTwistS, Finset.mem_insert, Finset.mem_union, not_or] at hpS
  obtain ⟨h2, h3, hℓ', hh'⟩ := hpS
  have hh0 : h ≠ 0 := by
    obtain ⟨k, hk⟩ := hh
    omega
  refine ellE_padicValRat_Δ hp h2 h3 ?_ ?_
  · intro hd
    exact hℓ' (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne ℓ⟩)
  · intro hd
    exact hh' (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hh0⟩)

/-- **Tate's local finiteness**: Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Thm. (7.1.8)(iii), p. 376 (proof pp. 376–377): for a local field `k` and a finite `G_k`-module `A` of
order prime to `char k`, the groups `H^i(k, A)` are finite for all `i ≥ 0`.

Reading: for every finite set `S` of primes, `FiniteCohLocal` of `gsDataS S invv₀ invR₀` asks, for every
prime `p ∈ S` (the index type `placesS S`, which contains no archimedean place), every finite 2-primary
discrete `G_S`-module `A` and every `q`, that `Hv v q A = Ext^q (ℤ, A|_{G_{ℚ_p}})` in discrete modules
over `G_{ℚ_p} = Gal(Ω_p/ℚ_p)` with its Krull topology is finite. That `Ext` is the continuous-cochain
cohomology `H^q(ℚ_p, A)` of the source, and `A` has 2-power order, prime to `char ℚ_p = 0`.
`FiniteCohLocal` does not involve the invariant maps `invv₀` / `invR₀`. -/
def LocalTateFinite718 : Prop :=
  ∀ S : Finset ℕ, (gsDataS S (invv₀ S) (invR₀ S)).FiniteCohLocal

/-- `hfin` for every odd twist, from Tate's local finiteness and Milne EC2 Prop. 8.1 (`hM81`). -/
theorem ellE_hfin_of_tate (hTate : LocalTateFinite718) (hM81 : MilneEC2Prop81All) :
    ∀ (h : ℤ), Odd h → ∀ (n : ℕ), Finite (Abelian.Ext (ZInQ.Contrib.HochschildSerre.trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1) := by
  intro h hh n
  have := ellHE ℓ h hh
  exact finite_ext_torsΩ2 (ellTwistS ℓ h) (ellE ℓ h) (invv₀ _) (invR₀ _) (hTate _)
    (Finset.mem_insert_self _ _) (hM81 (ellE ℓ h) (ellTwistS ℓ h)) (ellEZ ℓ h) (ellEZ_map ℓ h)
    (ellTwistS_good ℓ h hh) n

/-- Swap 14: with `K.loc2` pinned to the native family, `K.hres` (T17) is a theorem (PK-F ed4 + C2 β_h). -/
theorem ellKatoUniform_hres_of_pin {hN : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hfin : ∀ (h : ℤ), Odd h → ∀ (n : ℕ), Finite (Abelian.Ext (ZInQ.Contrib.HochschildSerre.trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellHE ℓ h hh) (hfin h hh) ↔
        @ratV2 (ellE ℓ h) (ellHE ℓ h hh) (katoBetaHFam (ellHE ℓ) hfin h hh y) ∈
          ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    (hpin : K.loc2 = loc2V2Fam (ellHE ℓ) hfin (katoBetaHFam (ellHE ℓ) hfin)
      (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
        (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
      (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352) :
    ExpStarCurveIsoNaturalII5 (ellHE ℓ) K.loc2 := by
  rw [hpin]
  exact hresNative_coordFamN (ellHE ℓ) hfin (katoBetaHFam (ellHE ℓ) hfin)
    (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
      (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
    coord1 hc1 hP352 (katoBetaHFam_nat (ellHE ℓ) hfin)


/-- W₀ swap, consistency of the posited level: `hNW` holds for the level of any newform
representation satisfying `KatoLevelBCDT` (as `K.W` does in `hmain`, via `K.hLev`), for squarefree `ℓ`. -/
theorem hNW_of_katoLevelBCDT (hℓsq : Squarefree ℓ)
    (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep (Ecurve ℓ)) (hW : KatoLevelBCDT W) :
    ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * W.N := by
  intro p hp hpS
  have h6 : p ∣ 6 * ℓ := by
    simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with (rfl | rfl) | h
    · exact ⟨3 * ℓ, by ring⟩
    · exact ⟨2 * ℓ, by ring⟩
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h) 6
  exact dvd_mul_of_dvd_right
    ((katoLevel_ecurve (Nat.pos_of_ne_zero (NeZero.ne ℓ)) hℓsq W hW hp).mpr h6) 2

theorem evenScalar32_Ecurve_v210pre8a [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (hKato1242 : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoModularWith E' (KatoNAProp1242EtaLattice M))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    (hP352 : ∀ (h : ℤ) (hh : Odd h)
      (y : (sysΩ2 (ellE ℓ h) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh) ↔
        @ratV2 (ellE ℓ h) (ellHE ℓ h hh)
          (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh y) ∈
          ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      (∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        𝔭.height = 1 →
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}) ∧
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
            (fun q => katoK16EllType ℓ fam x q = .oldBad)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)})) ∧
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE,
      K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)) ∧
      K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352 ∧
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0)
        (_hLat : katoLatIdx Zl.L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (_hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode Zl zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pn : ExpStar.EllKatoCoreNT (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pn.Zl, Pn.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pn.FE0),
              ExpStar.NativeTwistLinkLat Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, _hpin, hrest⟩ := hmain
  have hNoCM := ellNoCMOpen_of_hasse hHasse
  exact evenScalar32_Ecurve_v27_ed3 ℓ hN hN6 hAdm L milneEC2Cor42bAll_proved hM81 hTr (milneEC2Red83_proved _ _) hDeg hM2 hM94 hRZB
    (fun hn => (hn hNoCM).elim)
    (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW)
    hDS (fun fam x hcz => (hSixW fam x hcz).toHyp) cE hFin hAll29
    (fun fam => nsw8610ii_of_Z (hNSWZ fam)) hL1 hL2 hL3 hWeb (katoNAProp1242Eta_of_modular hKato1242) hWP
    ⟨F₂, Fbad, hcone, K, hW, hrest⟩

theorem evenScalar32_Ecurve_v210pre8 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (hKato1242 : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoModularWith E' (KatoNAProp1242EtaLattice M))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    (hP352 : ∀ (h : ℤ) (hh : Odd h)
      (y : (sysΩ2 (ellE ℓ h) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh) ↔
        @ratV2 (ellE ℓ h) (ellHE ℓ h hh)
          (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh y) ∈
          ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … NW hNWpos hNW aW haW) hDS …` (the `K.W` of `hmain`).
    (hBFH : BFHTwistNonvanishing)
    (hLi : LiTwistRootNumber)
    (hFE₀ : EllFunctionalEquation ℓ (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      (∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        𝔭.height = 1 →
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}) ∧
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
            (fun q => katoK16EllType ℓ fam x q = .oldBad)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)})) ∧
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE,
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352)
      (hLSA : K.KatoLSReadingAll) (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0)
        (_hLat : katoLatIdx Zl.L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (_hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode Zl zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0),
              ExpStar.NativeTwistLinkLat
                (Pr.toNT ((congrArg (EllFunctionalEquation ℓ) _hW).mpr hFE₀) hBFH (atkinLiTwistSign_of_li hLi)
                  ((congrArg ZInQ.Contrib.EcurveMultThree.KatoLevelMult _hW).mpr hMult₀) hLSA hrp hrm).toFull
                (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, hrest⟩ := hmain
  refine evenScalar32_Ecurve_v210pre8a ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hRZB hHasse NW hNWpos hNW aW haW hDS hSixW cE hFin
    hAll29 hNSWZ hL1 hL2 hL3 hWeb hKato1242 hWP hTS hC hTate718 hP352 coord1 hc1
    ⟨F₂, Fbad, hcone, K, hW, hpin, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, hLat, e, hK5, hP, hF, hx⟩ := hrest fam
  refine ⟨Zl, zl, hzl, hEq, hSf1, hLat, e, hK5, hP, hF, fun x hcz => ?_⟩
  obtain ⟨Pr, hZ, hFE, hlink⟩ := hx x hcz
  exact ⟨Pr.toNT ((congrArg (EllFunctionalEquation ℓ) hW).mpr hFE₀) hBFH (atkinLiTwistSign_of_li hLi)
    ((congrArg ZInQ.Contrib.EcurveMultThree.KatoLevelMult hW).mpr hMult₀) hLSA hrp hrm, hZ, hFE, hlink⟩

omit [NeZero ℓ] in
/-- `E_{ℓ,1} = E_ℓ` (PROVED): the twist by `1` of the short model is the curve itself. -/
theorem ellE_one_eq : ellE ℓ 1 = Ecurve ℓ := by
  ext
  · simp [ellE, ZInQ.Contrib.CloudB3RC53.qtwist, Ecurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  · simp [ellE, ZInQ.Contrib.CloudB3RC53.qtwist, Ecurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  · simp [ellE, ZInQ.Contrib.CloudB3RC53.qtwist, Ecurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  · simp [ellE, ZInQ.Contrib.CloudB3RC53.qtwist, Ecurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  · simp [ellE, ZInQ.Contrib.CloudB3RC53.qtwist, Ecurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]

/-- `V2DeRhamLeaf` transports along an equality of curves (PROVED). -/
theorem v2DeRhamLeaf_of_eq {E E' : WeierstrassCurve ℚ} [E.IsElliptic] [E'.IsElliptic] (h : E = E') :
    V2DeRhamLeaf E → V2DeRhamLeaf E' := by
  subst h
  exact id

/-- **Swap 16 (O1)**: the per-family node is Kato's native one. `∃ Zl` becomes `∃ Zl₀ : KatoZetaDataLocPre`, with
`Zl := Zl₀.withExpStar (katoExpStarFNative K.PdDR Zl₀)` (`exp*_f` Kato's by definition), and `_hEq :
KatoExpStarEquivariant Zl` leaves the headline: it is `katoExpStarEquivariant_native K.PdDR Zl₀ hTS hLC` with
`hLC : V2DeRhamLeaf (Ecurve ℓ)` from `hC 1 odd_one` (`ellE ℓ 1 = Ecurve ℓ`). The fields reading the node's
`expStarF` — `h97`, `hT` (EllKatoConstituent / EllKatoCore), `hE1` (EllKatoConstituentNT), and here the
twist link `NativeTwistLinkLat` through `Pr.toNT … |>.toFull` — are statements about Kato's `exp*`, by
`katoExpStarFNative_eq_bridge` under the leaf binders `hTS` (Tate–Sen) and `hC` (L-C, Scholze). -/
theorem evenScalar32_Ecurve_v210pre9 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (hKato1242 : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoModularWith E' (KatoNAProp1242EtaLattice M))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    (hP352 : ∀ (h : ℤ) (hh : Odd h)
      (y : (sysΩ2 (ellE ℓ h) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh) ↔
        @ratV2 (ellE ℓ h) (ellHE ℓ h hh)
          (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh y) ∈
          ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … NW hNWpos hNW aW haW) hDS …` (the `K.W` of `hmain`).
    (hBFH : BFHTwistNonvanishing)
    (hLi : LiTwistRootNumber)
    (hFE₀ : EllFunctionalEquation ℓ (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      (∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        𝔭.height = 1 →
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}) ∧
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
            (fun q => katoK16EllType ℓ fam x q = .oldBad)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)})) ∧
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE,
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352)
      (hLSA : K.KatoLSReadingAll) (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0),
              ExpStar.NativeTwistLinkLat
                (Pr.toNT ((congrArg (EllFunctionalEquation ℓ) _hW).mpr hFE₀) hBFH (atkinLiTwistSign_of_li hLi)
                  ((congrArg ZInQ.Contrib.EcurveMultThree.KatoLevelMult _hW).mpr hMult₀) hLSA hrp hrm).toFull
                (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, hrest⟩ := hmain
  have hLC : V2DeRhamLeaf (Ecurve ℓ) :=
    @v2DeRhamLeaf_of_eq _ _ (ellHE ℓ 1 odd_one) _ (ellE_one_eq ℓ) (hC 1 odd_one)
  refine evenScalar32_Ecurve_v210pre8 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hRZB hHasse NW hNWpos hNW aW haW hDS hSixW
    cE hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb hKato1242 hWP hTS hC hTate718 hP352 coord1 hc1 hBFH hLi hFE₀ hMult₀
    ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, fun fam => ?_⟩
  obtain ⟨Zl₀, zl, hzl, hSf1, hLat, e, hK5, hP, hF, hx⟩ := hrest fam
  exact ⟨Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀), zl, hzl,
    ZInQ.Manuscript.RC.KatoSupport.katoExpStarEquivariant_native K.PdDR Zl₀ hTS hLC, hSf1, hLat, e, hK5, hP, hF, hx⟩

/-- Swap 17 consumption check (PROVED): `K.hres` from the `loc2` pin whose BK input is the rational leaf
`hP352r`, through `p352_of_rational`. -/
theorem ellKatoUniform_hres_of_pin_rational {hN : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)}
    {cE : ℕ} (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718) (hM81 : MilneEC2Prop81All)
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    (hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
      (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
      (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
        (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
      (coordFamN coord1) (ker_coordFamN coord1 hc1)
      (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r)) :
    ExpStarCurveIsoNaturalII5 (ellHE ℓ) K.loc2 :=
  ellKatoUniform_hres_of_pin ℓ K hTS hC (ellE_hfin_of_tate ℓ hTate718 hM81)
    (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r) coord1 hc1 hpin

/-- **Swap 17 (hP352 → rational BK leaf)**: the single BK leaf `hP352` is replaced by its rational form
`hP352r` (Bloch–Kato (3.11.1) image part + (3.11.2), p. 361); the integral form used by the `loc2` pin is
derived by `p352_of_rational`. Proved from `evenScalar32_Ecurve_v210pre9`. -/
theorem evenScalar32_Ecurve_v210pre10 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (hKato1242 : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoModularWith E' (KatoNAProp1242EtaLattice M))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    -- Swap 17: the single BK leaf in its rational form, Bloch–Kato (3.11.1) + (3.11.2) at `ℚ₂`
    -- (`BlochKatoP352Rational`); the integral form consumed by the `loc2` pin is derived (`p352_of_rational`).
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … NW hNWpos hNW aW haW) hDS …` (the `K.W` of `hmain`).
    (hBFH : BFHTwistNonvanishing)
    (hLi : LiTwistRootNumber)
    (hFE₀ : EllFunctionalEquation ℓ (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      (∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        𝔭.height = 1 →
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}) ∧
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
            (fun q => katoK16EllType ℓ fam x q = .oldBad)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)})) ∧
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE,
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN coord1) (ker_coordFamN coord1 hc1)
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
      (hLSA : K.KatoLSReadingAll) (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0),
              ExpStar.NativeTwistLinkLat
                (Pr.toNT ((congrArg (EllFunctionalEquation ℓ) _hW).mpr hFE₀) hBFH (atkinLiTwistSign_of_li hLi)
                  ((congrArg ZInQ.Contrib.EcurveMultThree.KatoLevelMult _hW).mpr hMult₀) hLSA hrp hrm).toFull
                (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L :=
  evenScalar32_Ecurve_v210pre9 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hRZB hHasse NW hNWpos hNW aW haW hDS hSixW
    cE hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb hKato1242 hWP hTS hC hTate718
    (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r) coord1 hc1 hBFH hLi hFE₀ hMult₀ hmain


/-- **hi swap (T7(i)) on the version 2.10 chain**: the per-constituent `NativeTwistLinkLat` obligation and the CHOICE `coord1` /
`hc1` leave the headline. The pin conjunct uses the canonical coordinate `ellCoord1 K` (`ker_ellCoord1`), with the new
leaf `hD1` (L-D for `E¹`); `NativeTwistLinkLat` at each constituent is `ell_nativeTwistLinkLat` (PK-F ed10c). The
conclusion is unchanged. Proved from `evenScalar32_Ecurve_v210pre10`. -/
theorem evenScalar32_Ecurve_v210pre10hi [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (hKato1242 : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoModularWith E' (KatoNAProp1242EtaLattice M))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    -- Swap 17: the single BK leaf in its rational form, Bloch–Kato (3.11.1) + (3.11.2) at `ℚ₂`
    -- (`BlochKatoP352Rational`); the integral form consumed by the `loc2` pin is derived (`p352_of_rational`).
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    -- hi swap (T7(i)): the CHOICE `coord1` / `hc1` leave; the canonical coordinate `ellCoord1 K` of the pin needs
    -- L-D for `E¹` (Hodge–Tate weights 0 and 1 occur; Fontaine, Invent. Math. 65 (1982), Thm 2).
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … NW hNWpos hNW aW haW) hDS …` (the `K.W` of `hmain`).
    (hBFH : BFHTwistNonvanishing)
    (hLi : LiTwistRootNumber)
    (hFE₀ : EllFunctionalEquation ℓ (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      (∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        𝔭.height = 1 →
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}) ∧
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
            (fun q => katoK16EllType ℓ fam x q = .oldBad)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)})) ∧
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE,
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          NW hNWpos hNW aW haW) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN (@ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (ker_coordFamN _ (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
      (_hLSA : K.KatoLSReadingAll) (_hrp : K.rp = K.routeRat true) (_hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩),
              ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, hrest⟩ := hmain
  have : (ellE ℓ 1).IsElliptic := ellHE ℓ 1 odd_one
  have hLCE : V2DeRhamLeaf (Ecurve ℓ) :=
    @v2DeRhamLeaf_of_eq _ _ (ellHE ℓ 1 odd_one) _ (ellE_one_eq ℓ) (hC 1 odd_one)
  refine evenScalar32_Ecurve_v210pre10 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hRZB hHasse NW hNWpos hNW aW haW hDS
    hSixW cE hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb hKato1242 hWP hTS hC hTate718 hP352r
    (ellCoord1 K (hC 1 odd_one) hD1) (ker_ellCoord1 K (hC 1 odd_one) hD1) hBFH hLi hFE₀ hMult₀
    ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, fun fam => ?_⟩
  obtain ⟨Zl₀, zl, hzl, hSf1, hLat, e, hK5, hP, hEll, hcons⟩ := hrest fam
  refine ⟨Zl₀, zl, hzl, hSf1, hLat, e, hK5, hP, hEll, fun x hcz => ?_⟩
  obtain ⟨Pr, hZ, hFE⟩ := hcons x hcz
  exact ⟨Pr, hZ, hFE, ell_nativeTwistLinkLat _ _ (ellE_hfin_of_tate ℓ hTate718 hM81)
    (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
      (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
    hTS hLCE (hC (fam.h x) (fam.odd x)) (hC 1 odd_one) hD1
    (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r) hpin⟩


/-- **Theorem 5.3, (3.2) for `E_ℓ`, App E version 2.10**: the last theorem of the chain above, under
the edition name. -/
alias evenScalar32_Ecurve_v210 := evenScalar32_Ecurve_v210pre10hi

end ZInQ.Manuscript.RC.Even.AssembledV2
