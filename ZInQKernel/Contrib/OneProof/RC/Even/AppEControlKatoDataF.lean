import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoData
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoK5

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the control constructor for general `F_E(0)` and the (K5) shape

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7755 (`z = 2^{c_E} F_E (Z_F)_h`) and (K5). This file
generalizes the cp12b constructor `ellKatoConstituentOfControl` in two ways (the cp12b files are unchanged):

* `F_E(0)` is a parameter `FE : ℤ_[2]` with `(FE : ℚ₂) = P.FE0` (in the assembly `FE0 = constantCoeff(F₂ · Fbad)`,
  integral by type); `z := sp(FE • Sp(katoZDDyNat … D'))`, and `hE1` follows by linearity;
* the coprimality of `c d_s` with the family primes is derived from the family's (K5) choice
  `K5Shape W.N (familyF fam) e Z.c Z.ds` (`hcdF_of_K5`, PROVED: `c = d_s = 1 + 2^e · 3 N_odd F` with
  `F = familyF fam`, so `c ≡ 1` modulo every prime of the support).

`ellKatoConstituentOfControlF P S45 hP e hK5 FE hFE h2` (PROVED) is the generalized constructor.
-/

universe u v w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

/-! ## (K5) gives the coprimality with the family primes -/

/-- The primes of the support divide `familyF` (PROVED). -/
theorem dvd_familyF_of_mem_support {N : ℕ} (fam : BinaryFamily N) {q : ℕ} (hq : q ∈ fam.support) :
    q ∣ familyF fam := by
  simp only [BinaryFamily.support, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Nat.mem_primeFactors] at hq
  obtain ⟨y, -, hqy, -⟩ := hq
  exact dvd_trans hqy (natAbs_dvd_familyF fam y)

/-- **The (K5) shape makes `c d_s` prime to the family primes** (PROVED). -/
theorem hcdF_of_K5 {N W e c d : ℕ} (fam : BinaryFamily N) (hK5 : K5Shape W (familyF fam) e c d) :
    ∀ q ∈ fam.support, ¬ q ∣ c * d := by
  intro q hq hqcd
  obtain ⟨-, Nodd, -, -, hc, hd⟩ := hK5
  have hqp : q.Prime := prime_of_mem_support fam hq
  have hqF : q ∣ familyF fam := dvd_familyF_of_mem_support fam hq
  have hqc : q ∣ c := by
    rcases (Nat.Prime.dvd_mul hqp).mp hqcd with h | h
    · exact h
    · rw [hd] at h; exact h
  have hq1 : q ∣ 1 := by
    have h2 : q ∣ 2 ^ e * (3 * Nodd * familyF fam) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left hqF _) _
    rw [hc] at hqc
    exact (Nat.dvd_add_right h2).mp (by rw [add_comm]; exact hqc)
  exact hqp.one_lt.ne' (Nat.dvd_one.mp hq1)

/-! ## The class data and the generalized constructor -/

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

section Control

variable {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

namespace EllKatoCore

variable (P : EllKatoCore K fam x invv invR h1 hloc C eM)

/-- `χo = ψ ∘ κ` at the family level, for the character data of step 2 (PROVED). -/
theorem ctrlHψ' : ∀ σ : Gal(katoGTOmega/ℚ),
    ctrlχo P σ = ((ctrlψ P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlD P))))
      (katoCycD (famLevelPNat fam x (ctrlD P) : ℕ) σ) := by
  intro σ
  rw [MonoidHom.comp_apply, katoCycD_unitsMap]
  exact ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x) σ

/-- The specialized dyadic class at the family level (a definition). -/
def ctrlyF : ctrlY P :=
  katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (katoZDDyNat P.Z (ctrlχo P) (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x)
      (fam.odd x)) (ctrlψ₂ P) (ctrlχ P) (ctrlχ_isOpen P) (ctrlyD.ctrl_hfac' P)
      (famLevelPNat fam x (ctrlD P)) ((ctrlψ P).comp (ZMod.unitsMap (dvd_famLevelPNat fam x (ctrlD P))))
      (ctrlHψ' P))

/-- The specialized Euler factors for the character data of step 2 (a definition). -/
def ctrlu (q : ℕ) : ℤ_[2] :=
  trivAug (katoEulerFullD (K.W.a q) (katoPsiAt (ctrlψ P) q * katoPsi8At (ctrlψ₂ P) q) q)

/-- The Legendre values at the unused primes (PROVED, step 2). -/
theorem ctrlLeg : ∀ q ∈ unusedPrimes fam.support (fam.h x), ∀ _ : Fact q.Prime,
    katoPsiAt (ctrlψ P) q * katoPsi8At (ctrlψ₂ P) q = ((legendreSym q (fam.h x) : ℤ) : ℤ_[2]) :=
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
    P.ctrlyF = spLimZ2 K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (∏ q ∈ unusedPrimes fam.support (fam.h x), P.ctrlu q) (ctrlyD P) := by
  have hcd : (P.Z.c * P.Z.ds).Coprime (6 * K.W.N) := coprime_six_mul_of_K5 P.hcd6 P.hdN P.hcN
  have hdh : (((ctrlD P : ℕ+) : ℕ) : ℤ) ∣ fam.h x := by
    rw [ctrlCharOddLevel_coe]
    exact Int.natAbs_dvd.mpr dvd_rfl
  have hE1 := katoZDE1_dyNat_of_c P.Z (ctrlχo P)
    (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
    (ctrlψ₂ P) (ctrlχ P) (ctrlχ_isOpen P) (ctrlyD.ctrl_hfac' P) hP hcd
    (D := ctrlD P) (D' := famLevelPNat fam x (ctrlD P)) (dvd_famLevelPNat fam x (ctrlD P))
    (famLevelPNat_odd hNp.ne_zero fam x (ctrlD P)
      (ctrlCharOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)))
    (famLevelPNat_coprime fam x (ctrlD P) hdh (hcdF_of_K5 fam hK5)) (ctrlψ P)
    (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)) (P.ctrlHψ')
  have h2 := katoSpecialize_E1 (M := K.Mk) hE1
  rw [katoNewPrimes_famLevelPNat K.W hNp.ne_zero fam x K.hWN0 K.hWN (ctrlD P) hdh] at h2
  exact h2

/-- **The control data for general `F_E(0)`** (a definition, all fields PROVED from the inputs). -/
def toControlDataF (S45 : EllKatoStep45 P) (hP : KatoNorm812c P.Z) {e : ℕ}
    (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds) (FE : ℤ_[2])
    (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) : EllControlData P where
  Y := ctrlY P
  instY := inferInstance
  modY := spLimModule K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
  sp := @linearOfTwoSeparated _ _ _
    (spLimModule K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))) _ _
    (TwoSeparated.of_linearEquiv eM (finSys_twoSeparated _)) S45.spAdd
  locK := @linearOfTwoSeparated _ _ _
    (spLimModule K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))) _ _
    (finSys_twoSeparated _) S45.locAdd
  hd1 := S45.hd1
  yF := P.ctrlyF
  yD := ctrlyD P
  FE := FE
  hFE := hFE
  u := P.ctrlu
  hu := P.ctrlHu
  hspec := by
    rw [P.ctrlHspec hP hK5]
    exact (spLimModule_smul K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
      (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P)) _ _).symm
  hTr := S45.hTr

end EllKatoCore

/-- **The generalized constructor** (a definition, PROVED): from the core, steps 4–5 with the transcription
`S45`, the leaf `KatoNorm812c`, the family's (K5) shape, `F_E(0) = FE ∈ ℤ₂` and the real `H¹` killed by `2`,
the cp11 constituent with `z = sp(FE • Sp(katoZDDyNat … D'))`. -/
def ellKatoConstituentOfControlF (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (S45 : EllKatoStep45 P) (hP : KatoNorm812c P.Z) {e : ℕ}
    (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds) (FE : ℤ_[2])
    (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  P.toConstituent (P.toControlDataF S45 hP hK5 FE hFE) h2

/-- The retained class of the generalized constructor (by definition). -/
theorem ellKatoConstituentOfControlF_z (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (S45 : EllKatoStep45 P) (hP : KatoNorm812c P.Z) {e : ℕ}
    (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds) (FE : ℤ_[2])
    (hFE : ((FE : ℤ_[2]) : ℚ_[2]) = P.FE0) (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    (ellKatoConstituentOfControlF P S45 hP hK5 FE hFE h2).z =
      (P.toControlDataF S45 hP hK5 FE hFE).sp ((P.toControlDataF S45 hP hK5 FE hFE).FE •
        (P.toControlDataF S45 hP hK5 FE hFE).yF) :=
  rfl

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
