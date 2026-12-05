import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoDataF
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlKatoData

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoDataF` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

universe u v w
noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
section Control

variable {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
namespace EllKatoCoreNC

variable (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
/-- `χo = ψ ∘ κ` at the family level, for the character data of step 2 (PROVED). -/
theorem ctrlHψ' : ∀ σ : Gal(katoGTOmega/ℚ),
    ctrlχoNC P σ = ((ctrlψNC P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlDNC P))))
      (katoCycD (famLevelPNat fam x (ctrlDNC P) : ℕ) σ) := by
  intro σ
  rw [MonoidHom.comp_apply, katoCycD_unitsMap]
  exact ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x) σ

/-- The specialized dyadic class at the family level (a definition). -/
def ctrlyF : ctrlYNC P :=
  katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoZDDyNat P.Z (ctrlχoNC P) (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x)
      (fam.odd x)) (ctrlψ₂NC P) (ctrlχNC P) (ctrlχ_isOpenNC P) (ctrlyDNC.ctrl_hfac' P)
      (famLevelPNat fam x (ctrlDNC P)) ((ctrlψNC P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlDNC P))))
      (ctrlHψ' P))

/-- The specialized Euler factors for the character data of step 2 (a definition). -/
def ctrlu (q : ℕ) : ℤ_[2] :=
  trivAug (katoEulerFullD (K.W.a q) (katoPsiAt (ctrlψNC P) q * katoPsi8At (ctrlψ₂NC P) q) q)

/-- The Legendre values at the unused primes (PROVED, step 2). -/
theorem ctrlLeg : ∀ q ∈ unusedPrimes fam.support (fam.h x), ∀ _ : Fact q.Prime,
    katoPsiAt (ctrlψNC P) q * katoPsi8At (ctrlψ₂NC P) q = ((legendreSym q (fam.h x) : ℤ) : ℤ_[2]) :=
  fun q hq _ => ctrlChar_psiOdd_mul_psi2_eq_legendreSym P.hs P.hs2 P.hDdvd (fam.sqfree x)
    (fam.odd x) (fun h2 => by
      have := odd_of_mem_unused hNp.ne_zero fam x hq
      rw [h2] at this
      exact absurd this (by decide)) (not_dvd_h_of_mem_unused fam x hq)

/-- **The specialized Euler factors are `#E^h(𝔽_q)/q` at the unused primes** (PROVED). -/
theorem ctrlHu : ∀ q ∈ unusedPrimes fam.support (fam.h x), ((P.ctrlu q : ℤ_[2]) : ℚ_[2]) =
    (((ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q : ℚ) / q : ℚ) : ℚ_[2]) := by
  intro q hq
  have _inst : Fact q.Prime := ⟨prime_of_mem_unused fam x hq⟩
  rw [ctrlu, trivAug_katoEulerFullD_twist K.W (not_dvd_six_of_mem_unused hNp fam x hq)
    (not_dvd_ell_of_mem_unused hℓ hNp fam x hq) (not_dvd_h_of_mem_unused fam x hq)
    (P.ctrlLeg q hq _inst)]
  push_cast
  rfl

/-- **The specialized (E.1) at the constituent, from the leaf and the (K5) shape** (PROVED). -/
theorem ctrlHspec (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds) :
    P.ctrlyF = spLimZ2 K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (∏ q ∈ unusedPrimes fam.support (fam.h x), P.ctrlu q) (ctrlyDNC P) := by
  have hcd : (P.Z.c * P.Z.ds).Coprime (6 * K.W.N) := coprime_six_mul_of_K5 P.hcd6 P.hdN P.hcN
  have hdh : (((ctrlDNC P : ℕ+) : ℕ) : ℤ) ∣ fam.h x := by
    rw [ctrlCharOddLevel_coe]
    exact Int.natAbs_dvd.mpr dvd_rfl
  have hE1 := katoZDE1_dyNat_of_c P.Z (ctrlχoNC P)
    (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
    (ctrlψ₂NC P) (ctrlχNC P) (ctrlχ_isOpenNC P) (ctrlyDNC.ctrl_hfac' P) hP hcd
    (D := ctrlDNC P) (D' := famLevelPNat fam x (ctrlDNC P)) (dvd_famLevelPNat fam x (ctrlDNC P))
    (famLevelPNat_odd hNp.ne_zero fam x (ctrlDNC P)
      (ctrlCharOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
    (famLevelPNat_coprime fam x (ctrlDNC P) hdh (hcdF_of_K5 fam hK5)) (ctrlψNC P)
    (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)) (P.ctrlHψ')
  have h2 := katoSpecialize_E1 (M := K.Mk) hE1
  rw [katoNewPrimes_famLevelPNat K.W hNp.ne_zero fam x K.hWN0 K.hWN (ctrlDNC P) hdh] at h2
  exact h2

/-- **The control data for general `F_E(0)`** (a definition, all fields PROVED from the inputs). -/
def toControlDataF (S45 : EllKatoStep45NC P) (hP : KatoNorm812c P.Z) {e : ℕ}
    (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds) (FE : ℤ_[2])
    (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) : EllControlDataNC P where
  Y := ctrlYNC P
  instY := inferInstance
  modY := spLimModule K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
  sp := @linearOfTwoSeparated _ _ _
    (spLimModule K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))) _ _
    (TwoSeparated.of_linearEquiv eM (finSys_twoSeparated _)) S45.spAdd
  locK := @linearOfTwoSeparated _ _ _
    (spLimModule K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))) _ _
    (finSys_twoSeparated _) S45.locAdd
  hd1 := S45.hd1
  yF := P.ctrlyF
  yD := ctrlyDNC P
  FE := FE
  hFE := hFE
  u := P.ctrlu
  hu := P.ctrlHu
  hspec := by
    rw [P.ctrlHspec hP hK5]
    exact (spLimModule_smul K.Mk (concτA (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P))
      (katoGL_concA_tors (Ecurve ℓ) (ctrlχNC P) (ctrlχ_isOpenNC P)) _ _).symm
  hTr := S45.hTr

end EllKatoCoreNC

/-- **The generalized constructor** (a definition, PROVED): from the core, steps 4–5 with the transcription
`S45`, the leaf `KatoNorm812c`, the family's (K5) shape, `F_E(0) = FE ∈ ℤ₂` and the real `H¹` killed by `2`,
the cp11 constituent with `z = sp(FE • Sp(katoZDDyNat … D'))`. -/
def ellKatoConstituentOfControlFNC (P : EllKatoCoreNC K fam x invv invR h1 hloc C eM)
    (S45 : EllKatoStep45NC P) (hP : KatoNorm812c P.Z) {e : ℕ}
    (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds) (FE : ℤ_[2])
    (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituentNC K fam x invv invR h1 hloc C eM :=
  P.toConstituent (P.toControlDataF S45 hP hK5 FE hFE) h2

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
