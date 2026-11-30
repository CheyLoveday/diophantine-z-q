import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllGen
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllConst
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModelRest
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamGroupHalf
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroEll
import ZInQKernel.Contrib.OneProof.RC.Even.EllPrimeAdapter
import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharConductorFam
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfKrull
import ZInQKernel.Contrib.OneProof.KatoEtaleEllLoc
import ZInQKernel.Contrib.OneProof.KatoEtaleEllCone

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 1)

`evenScalar32_Ecurve_v1` proves the even scalar statement (3.2) for `E_ℓ`. The composition:

* **per prime** (every constituent `x`, every height-one `𝔭`): the receivers' `E4aRest` is built by
  `restOfWedgeModelG` at the glue's (K16) cone `ellCone`, with
  - `finMj`, `hrank`, `finH2j`, `torH2j` from C2's `katoELConeAtPrime_global` (Milne EC2 8.1C, Kato
    12.2.1 / 12.2.2, and `KatoH2Torsion`);
  - `tfMj` from the coefficient lane (Milne EC2 8.1C and Ribet's Theorem 3);
  - the place types, Euler factors, `hactive`, `hinactive` from the glue (Milne EC2 8.1C, 8.3C);
  - `y` lane (b)'s Kato class `katoK16EllY`, with the conductor factorization `ell_hψ` (PROVED);
  - `hy` lane (c)'s `katoK16EllY_ne_zero_atPrime` (OPEN `hsmul` and the printed bundle);
  - `H2loc`, `loc` C2's `katoELH2loc`, `katoELLoc`;
  - (K15) the constituent input `hK15` (its composition from Kato 13.4 is the next step);
  - the manuscript's fixed `F₂`, `F_bad` (tex 7280–7297) with `hF₂`, `hFbad`;
  - the localized two-term model from the common model's `InnerAt` at `F = F₂ F_bad ∏ E_q`;
  - `hrep` from `InnerAt.hrep_of_tIdeal` at `(t)` and (K2) at `(t)` (`k2_addVal_of_cone`);
* **outer**: `outer_of_restG` (Krull intersection over the same `E4aRest`) and `E.outer`;
* **const / zero_iff**: `ell_const_zeroIff` from ONE canonical six-term witness `H` per constituent.
-/

universe w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Assembled

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory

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

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- **The conductor factorization in Kato's form, with the dyadic factor's two cases** (PROVED,
from `familyChar_factors` with `katoCycD_spec`). -/
theorem ell_hψ' (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∃ (ψ : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ),
      (ψ₂ = 1 ∨ ψ₂ = chi4Unit) ∧ ∀ σ : Gal(Qb/ℚ),
        familyChar Qb fam x σ = ψ (katoCycD (fam.h x).natAbs σ) * ψ₂ (katoCycD 8 σ) := by
  obtain ⟨ψ, ψ₂, h2, h⟩ := familyChar_factors Qb fam x
    (katoCycD (fam.h x).natAbs) (fun σ _ hζ => katoCycD_spec _ σ hζ)
    (katoCycD 8) (fun σ _ hζ => katoCycD_spec 8 σ hζ)
  exact ⟨ψ, ψ₂, h2, h⟩

/-- The conductor factorization of `χ_x` in Kato's form (choice of `ψ`, from `ell_hψ'`). -/
def ellψ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : (ZMod (fam.h x).natAbs)ˣ →* ℤˣ :=
  Classical.choose (ell_hψ' fam x)

/-- The dyadic factor `ψ₂` of the conductor factorization (choice, from `ell_hψ'`). -/
def ellψ₂ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : FullGroup 1 →* ℤˣ :=
  Classical.choose (Classical.choose_spec (ell_hψ' fam x))

/-- The dyadic factor is trivial or `χ₋₄` (PROVED). -/
theorem ellψ₂_cases (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ellψ₂ fam x = 1 ∨ ellψ₂ fam x = chi4Unit :=
  (Classical.choose_spec (Classical.choose_spec (ell_hψ' fam x))).1

/-- The conductor factorization (PROVED). -/
theorem ellψ_spec (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∀ σ, familyChar Qb fam x σ =
      ellψ fam x (katoCycD (fam.h x).natAbs σ) * ellψ₂ fam x (katoCycD 8 σ) :=
  (Classical.choose_spec (Classical.choose_spec (ell_hψ' fam x))).2

/-- **Kato's class `y_{2^∞}` at `𝔭`** (lane (b)'s `katoK16EllY`). -/
abbrev ellY (W : KatoNewformRep (Ecurve ℓ)) (fam : BinaryFamily N)
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf)
    [𝔭.IsPrime] : (ellCone ℓ fam x 𝔭).Mj :=
  katoK16EllY 𝔭 W Z (ellψ fam x) (ellψ₂ fam x) (ellψ_spec fam x)

/-- An integral power series as an element of `A = lamHalf`. -/
abbrev lamOf (F : PowerSeries ℤ_[2]) : lamHalf := ⟨Outer.coeLam F, Outer.coeLam_mem_lamHalf F⟩

/-- **The factor `F = F₂ F_bad ∏_{inactive good} E_q` at `𝔭`** (tex 7297, 7328). -/
abbrev ellF (F₂ Fbad : PowerSeries ℤ_[2]) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : Localization.AtPrime 𝔭 :=
  algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) *
    algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) *
    ∏ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
      (fun q => katoK16EllType ℓ fam x q = .inactiveGood)
      (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ, katoK16EllE ℓ fam x 𝔭 q

/-- **The constituent's Kato-side inputs** at every height-one prime, each labelled. -/
structure EllConstituentKato (W : KatoNewformRep (Ecurve ℓ))
    (fam : BinaryFamily N) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2) :
    Prop where
  /-- PRINTED: Ribet, Theorem 3, at the twist. -/
  hRibet : ZInQ.Contrib.MjTorsionFree.RibetVanishing
    (fun g => (concσV (Ecurve ℓ) g).toAddMonoidHom) (ribetH (familySqrt Qb fam x))
  /-- PRINTED: Kato (12.2.1). -/
  h1221 : KatoNAProp1221 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))
  /-- PRINTED: Kato (12.2.2). -/
  h1222 : KatoNAProp1222 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
    (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) qbConj
  /-- PRINTED: the torsion of Kato's `𝐇²` (Kato 12.4(3)/12.5). -/
  htor : ∀ hc : KatoContinuous (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)),
    KatoH2Torsion (katoNATH (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
      (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) hc)
  /-- OPEN: the twisted specialization is `Λ`-semilinear (`hsmul`). -/
  hsmul : ∀ (ζ : AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1),
    Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) ζ (l • m) =
      katoEv ζ l • Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) ζ m
  /-- PRINTED: Kato's characters bundle (13.5(2) etc.) for `y ≠ 0`. -/
  hPy : KatoYPrintedCharsDy Z (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (katoEllD fam x) (ellψ fam x) (ellψ₂ fam x)
    (katoZDDyNat Z (katoEllChiO fam x (ellψ fam x)) (isOpen_ker_katoEllChiO fam x (ellψ fam x))
      (ellψ₂ fam x) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) (ellψ_spec fam x)
      (katoEllD fam x) (ellψ fam x) (fun _ => rfl))
    (Z.spTw (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
  /-- (K15) at the receiver: Kato 13.4 through C2's kernel identification (composition step). -/
  hK15 : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
    ∀ e : (ellCone ℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      Module.length (Localization.AtPrime 𝔭) (LinearMap.ker (katoELLoc ℓ (NeZero.ne ℓ) fam x 𝔭)) ≤
        Module.length (Localization.AtPrime 𝔭)
          (Localization.AtPrime 𝔭 ⧸ Ideal.span {e (ellY ℓ W fam Z x 𝔭)})

/-- **The per-prime `E4aRest` at `E_ℓ`** (PROVED: assembly). -/
def ellRest (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (W : KatoNewformRep (Ecurve ℓ)) (fam : BinaryFamily N)
    (Z : KatoZetaData W (ellFamilyM ℓ fam)) (x : Fin fam.b → ZMod 2)
    (hK : EllConstituentKato ℓ W fam Z x) (F₂ Fbad : PowerSeries ℤ_[2])
    {cE : ℕ} (M : AppE.EvenWedgeModel lamHalf fam.b cE) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (h : 𝔭.height = 1)
    (hF₂0 : algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0)
    (hF₂ : Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}))
    (hFbad0 : algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0)
    (hFbad : ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
        (fun q => katoK16EllType ℓ fam x q = .oldBad)
        (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)}))
    (L : @AppE.EvenLocalModel lamHalf fam.b cE M x (Localization.AtPrime 𝔭) _ _ _
      (ellCone ℓ fam x 𝔭).Mj _ _ (ellY ℓ W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
      (ellCone ℓ fam x 𝔭).H2full _ _)
    (hrep : ∃ w, AppE.IsPowerSeriesRep lamHalf (M.scalar x) w) :
    @E4aRest 𝔭 _ (heightOneDVR 𝔭 h) (charEval M.u x) (ellCone ℓ fam x 𝔭) :=
  have hC := katoELConeAtPrime_global ℓ (NeZero.ne ℓ) fam x 𝔭 hM81C hK.h1221 hK.h1222 hK.htor
  @restOfWedgeModelG 𝔭 _ (heightOneDVR 𝔭 h) fam.b cE M x (ellCone ℓ fam x 𝔭) hC.2.1
    (katoK16EllConeData_noZeroSMulDivisors_Mj ℓ (NeZero.ne ℓ) fam x 𝔭 h hM81C hK.hRibet) hC.1
    (ellY ℓ W fam Z x 𝔭)
    (katoK16EllY_ne_zero_atPrime 𝔭 W Z (ellψ fam x) (ellψ₂ fam x) (ellψ_spec fam x) hK.hsmul
      hK.hPy)
    (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) _ _ (katoELLoc ℓ (NeZero.ne ℓ) fam x 𝔭) (hK.hK15 𝔭 h)
    _ hF₂0 hF₂ (katoK16EllType ℓ fam x) (katoK16EllE ℓ fam x 𝔭)
    (katoK16Ell_hactive ℓ fam x hM81C hM83C 𝔭) (katoK16Ell_hinactive ℓ fam x hM81C hM83C 𝔭) _
    hFbad0 hFbad hC.2.2.1 hC.2.2.2 L hrep

/-- The twists of `E_ℓ` at the constituents are elliptic (PROVED). -/
theorem ellE_isElliptic_fam (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    (ellE ℓ (fam.h x)).IsElliptic :=
  qtwist_ecurve_isElliptic (NeZero.ne ℓ) (fam.sqfree x).ne_zero

attribute [local instance] ellE_isElliptic_fam

/-- `0 ≤ K.CE` (PROVED). -/
theorem ellKato_CE_nonneg {hNp : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hNp L cE) : 0 ≤ K.CE := by
  unfold EllKatoUniform.CE
  positivity

/-- `0 ≤ K.Ce` (PROVED). -/
theorem ellKato_Ce_nonneg {hNp : EllPinnedN ℓ N} {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hNp L cE) : 0 ≤ K.Ce := by
  unfold EllKatoUniform.Ce
  positivity

/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 1). -/
theorem evenScalar32_Ecurve_v1 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      PowerSeries.constantCoeff (F₂ * Fbad) ≠ 0 ∧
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
      ∀ fam : BinaryFamily N, ∃ Z : KatoZetaData K.W (ellFamilyM ℓ fam),
        (∀ x, EllConstituentKato ℓ K.W fam Z x) ∧
        ∃ (M : AppE.EvenWedgeModel lamHalf fam.b cE)
          (E : AppE.EvenCommonModel M Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
            (Outer.lamGroupToOuter fam.b)),
          (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
            Nonempty (E.InnerAt x (Localization.AtPrime 𝔭)
              (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
              (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
              (ellCone ℓ fam x 𝔭).H2full)) ∧
          (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
            ∃ Kx : EllKatoConstituent K fam x (hSix fam x hcz).invv (hSix fam x hcz).invR
                (hSix fam x hcz).h1' (hSix fam x hcz).hloc' (hSix fam x hcz).C (hSix fam x hcz).eM,
              Kx.FE0 = ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) ∧
              Kx.D = 4 * (fam.h x).natAbs ∧
              Nonempty (E.CentralAt x (centralSpec x) (hSix fam x hcz).C.P (hSix fam x hcz).C.H2p
                ((hSix fam x hcz).C.a Kx.t₀) Kx.b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, -, hF, K, hfam⟩ := hmain
  obtain ⟨Cg, hgB⟩ := ell_hgB (NeZero.ne ℓ) hN.ne_zero hM2
  have hCg : 0 ≤ Cg := le_trans (by positivity) (hgB 1 one_ne_zero)
  refine evenScalar32_EcurveG (NeZero.ne ℓ) hN hM42b (fun fam x 𝔭 _ _ => ellCone ℓ fam x 𝔭)
    ⟨cE, K.CE, Cg, 2, K.Ce, ellKato_CE_nonneg ℓ K, hCg, by norm_num, ellKato_Ce_nonneg ℓ K,
      fun fam => ?_⟩
  obtain ⟨Z, hK, M, E, hInner, hKx⟩ := hfam fam
  -- the localized two-term models
  have I := fun (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1) =>
    (hInner x 𝔭 h).some
  -- `hrep` at every constituent, from `InnerAt` and (K2) at `(t)`
  have hrep : ∀ x, ∃ v, AppE.IsPowerSeriesRep lamHalf (M.scalar x) v := by
    intro x
    have : IsDiscreteValuationRing (Localization.AtPrime tIdeal) := heightOneDVR tIdeal tIdeal_height
    have hC := katoELConeAtPrime_global ℓ (NeZero.ne ℓ) fam x tIdeal hM81C (hK x).h1221
      (hK x).h1222 (hK x).htor
    have := hC.2.1
    have := katoK16EllConeData_noZeroSMulDivisors_Mj ℓ (NeZero.ne ℓ) fam x tIdeal tIdeal_height
      hM81C (hK x).hRibet
    obtain ⟨e⟩ := exists_linearEquiv_self_of_rank_one hC.1
    obtain ⟨hF₂0, hF₂, hFbad0, hFbad⟩ := hF fam x tIdeal tIdeal_height
    have hy := katoK16EllY_ne_zero_atPrime tIdeal K.W Z (ellψ fam x) (ellψ₂ fam x) (ellψ_spec fam x)
      (hK x).hsmul (hK x).hPy
    obtain ⟨hK2, hne⟩ := k2_addVal_of_cone (ellCone ℓ fam x tIdeal) e (ellY ℓ K.W fam Z x tIdeal) hy
      (katoELLoc ℓ (NeZero.ne ℓ) fam x tIdeal) ((hK x).hK15 tIdeal tIdeal_height e) _ hF₂0 hF₂
      (katoK16EllType ℓ fam x) (katoK16EllE ℓ fam x tIdeal)
      (katoK16Ell_hactive ℓ fam x hM81C hM83C tIdeal)
      (katoK16Ell_hinactive ℓ fam x hM81C hM83C tIdeal) _ hFbad0 hFbad
    exact (I x tIdeal tIdeal_height).hrep_of_tIdeal e hK2 hne
  -- the height-one data
  let rest := fun (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1) =>
    haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := heightOneDVR 𝔭 h
    ellRest ℓ hM81C hM83C K.W fam Z x (hK x) F₂ Fbad M 𝔭 h (hF fam x 𝔭 h).1 (hF fam x 𝔭 h).2.1
      (hF fam x 𝔭 h).2.2.1 (hF fam x 𝔭 h).2.2.2 (I x 𝔭 h).toLocalModel (hrep x)
  refine ⟨{
    u := M.u
    rest := rest
    outer := outer_of_restG E.outer heightOneDVR krullIntersection
      (fun x 𝔭 _ _ => ellCone ℓ fam x 𝔭) rest hrep
    const := fun x hcz hL => by
      obtain ⟨Kx, -, -, ⟨Cc⟩⟩ := hKx x hcz
      exact (ell_const_zeroIff K fam x (hSix fam x hcz) Kx Cc Cg hgB).2 hL
    zero_iff := fun x hcz => by
      obtain ⟨Kx, -, -, ⟨Cc⟩⟩ := hKx x hcz
      exact (ell_const_zeroIff K fam x (hSix fam x hcz) Kx Cc Cg hgB).1 }⟩

end ZInQ.Manuscript.RC.Even.Assembled
