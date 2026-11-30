import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlE1Spec
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoInputs
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCharDyadic

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the control data from Kato's classes

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7752–7755 and (E.1). This file fills the
specialization data `EllControlData` of a constituent from Kato's objects, leaving as inputs only the
comparison with the six-term modules (steps 4 and 5) and the remaining transcription:

* the specialized classes are `yF := Sp(katoZDDyNat … D')` and `yD := Sp(katoZDDyNat … d)`, where `Sp` is the
  specialization at the trivial character (`katoSpecialize`), `katoZDDyNat` is lane (b)'s dyadic class (the
  `2`-part `χ₀ = ψ₂ ∘ κ₈` of `χ_h` moved into the coefficients by lane (a)'s `ψ`-twist, so the class lies in
  `𝐇¹_nat(T(χ_h))` for the full character `χ_h`), `d ∣ h` is the odd level and
  `D' = d · ∏_{q ∈ unused} q` the family level;
* `hspec` (PROVED): the specialized (E.1), from lane (b)'s `katoZDE1_dyNat` fed by the literature leaf
  `KatoNorm812c` (`katoZDE1_dyNat_of_c`), `katoSpecialize_E1`, and `katoNewPrimes_famLevel`;
* `hu` (PROVED): the specialized Euler factors are `#E^h(𝔽_q)/q` (`trivAug_katoEulerFullD_twist`), given the
  character values `ψ(q) ψ₂(q mod 8) = (h/q)` at the unused primes (`hleg`);
* `sp`, `locK` are the given additive comparison maps, `ℤ₂`-linear by `2`-adic separation.

`EllKatoControlInputs` collects the inputs; `EllKatoControlInputs.toControlData` and
`EllKatoControlInputs.toConstituent` (PROVED) build the control data and the cp11 structure.
`EllKatoControlInputs.ofChar` (PROVED) fills the character data from step 2: `χ` is the character of the
image of the structure's `s = √h ∈ ℚ(ζ_D)`, `χo`, `ψ₂`, `d = |h|`, `ψ` its odd / dyadic factorization, and
`hleg` the Legendre values (`ctrlChar_psiOdd_mul_psi2_eq_legendreSym`), at exactly the unused primes. The
remaining inputs are `EllKatoStep45` (the comparison maps and the global–local square, steps 4 and 5, and
the transcription `hTr`), `KatoNorm812c`, the (K5) choice `hcdF` and `F_E(0) = 1`.
-/

universe u v w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] gsDataSDecEq hasExt_gp2 omegaDecEq FinSys.md

/-! ## The unused primes avoid `6 ℓ` -/

/-- An unused prime does not divide `6` (PROVED: it is odd and `3 ∣ N`). -/
theorem not_dvd_six_of_mem_unused {ℓ N : ℕ} (hNp : EllPinnedN ℓ N) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) {q : ℕ} (hq : q ∈ unusedPrimes fam.support (fam.h x)) : ¬ q ∣ 6 := by
  have hqp := prime_of_mem_unused fam x hq
  intro h6
  have h6' : q ∣ 2 * 3 := by norm_num; exact h6
  rcases (Nat.Prime.dvd_mul hqp).mp h6' with h2 | h3
  · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2
    exact Finset.disjoint_left.mp (unused_disjoint_fixed fam x) hq
      (Nat.mem_primeFactors.mpr ⟨hqp, hq2 ▸ dvd_mul_right 2 N, mul_ne_zero two_ne_zero hNp.ne_zero⟩)
  · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp h3
    exact Finset.disjoint_left.mp (unused_disjoint_fixed fam x) hq
      (Nat.mem_primeFactors.mpr ⟨hqp, hq3 ▸ dvd_mul_of_dvd_right hNp.three_dvd 2,
        mul_ne_zero two_ne_zero hNp.ne_zero⟩)

/-- An unused prime does not divide `ℓ` (PROVED: `prime(ℓ) ⊆ prime(N)`). -/
theorem not_dvd_ell_of_mem_unused {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) {q : ℕ} (hq : q ∈ unusedPrimes fam.support (fam.h x)) : ¬ q ∣ ℓ := by
  have hqp := prime_of_mem_unused fam x hq
  intro hqℓ
  have hqN := (Nat.mem_primeFactors.mp
    (hNp.primeFactors_subset (Nat.mem_primeFactors.mpr ⟨hqp, hqℓ, hℓ⟩))).2.1
  exact Finset.disjoint_left.mp (unused_disjoint_fixed fam x) hq
    (Nat.mem_primeFactors.mpr ⟨hqp, dvd_mul_of_dvd_right hqN 2, mul_ne_zero two_ne_zero hNp.ne_zero⟩)

/-- An unused prime does not divide `h` (by definition). -/
theorem not_dvd_h_of_mem_unused {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {q : ℕ}
    (hq : q ∈ unusedPrimes fam.support (fam.h x)) : ¬ (q : ℤ) ∣ fam.h x :=
  (Finset.mem_filter.mp hq).2

/-! ## The family level -/

/-- The family level `D' = d · ∏_{q ∈ unused} q` (a definition). -/
def famLevelPNat {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (d : ℕ+) : ℕ+ :=
  ⟨d * ∏ q ∈ unusedPrimes fam.support (fam.h x), q,
    Nat.pos_of_ne_zero (mul_ne_zero d.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ hr => (prime_of_mem_unused fam x hr).ne_zero))⟩

theorem famLevelPNat_coe {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (d : ℕ+) :
    ((famLevelPNat fam x d : ℕ+) : ℕ) = d * ∏ q ∈ unusedPrimes fam.support (fam.h x), q :=
  rfl

/-- `d` divides the family level (PROVED). -/
theorem dvd_famLevelPNat {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (d : ℕ+) :
    (d : ℕ) ∣ (famLevelPNat fam x d : ℕ) :=
  dvd_famLevel fam x (d : ℕ)

/-- The new primes from `d` to the family level are the unused primes (PROVED). -/
theorem katoNewPrimes_famLevelPNat {E' : WeierstrassCurve ℚ}
    (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E') {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (hWN0 : W.N ≠ 0) (hWN : W.N.primeFactors ⊆ (2 * N).primeFactors) (d : ℕ+)
    (hdh : ((d : ℕ) : ℤ) ∣ fam.h x) :
    katoNewPrimes W d (famLevelPNat fam x d : ℕ) = unusedPrimes fam.support (fam.h x) :=
  katoNewPrimes_famLevel W hN fam x hWN0 hWN d.ne_zero hdh

/-- The family level is odd when `d` is (PROVED). -/
theorem famLevelPNat_odd {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (d : ℕ+)
    (hd : Odd (d : ℕ)) : Odd (famLevelPNat fam x d : ℕ) :=
  famLevel_odd hN fam x hd

/-- The family level is prime to `c d` under the (K5) choice (PROVED). -/
theorem famLevelPNat_coprime {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (d : ℕ+) {m : ℕ}
    (hdh : ((d : ℕ) : ℤ) ∣ fam.h x) (hm : ∀ q ∈ fam.support, ¬ q ∣ m) :
    (famLevelPNat fam x d : ℕ).Coprime m :=
  famLevel_coprime fam x hdh hm

/-! ## The control inputs and the constructor -/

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

/-- **The Kato-side control inputs of a constituent** (module docstring). Classification: `χ`, …, `hψ`
CHOICE / derived data of the character of `√h` (sub-lane of step 2); `hleg` DERIVABLE (step 2); `hP`
PRINTED (Kato (8.1.2), lane (b)'s leaf); `hcdF` CHOICE ((K5): `c ≡ d_s ≡ 1` modulo the family primes);
`spAdd`, `locAdd`, `hd1` DERIVABLE (steps 4 and 5: the étale–Galois comparison, the coefficient
identification and the local comparison); `hTr` TRANSCRIPTION (parts (c) and (e)); `hFE` CHOICE
(`F_E = 1`, the classes being integral). -/
structure EllKatoControlInputs (P : EllKatoCore K fam x invv invR h1 hloc C eM) where
  /-- the character of `√h` -/
  χ : Gal(katoGTOmega/ℚ) →* ℤˣ
  /-- its kernel is open -/
  hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ))
  /-- its odd part -/
  χo : Gal(katoGTOmega/ℚ) →* ℤˣ
  /-- the kernel of the odd part is open -/
  hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ))
  /-- its `2`-part, a character of `(ℤ/8)ˣ` -/
  ψ₂ : FullGroup 1 →* ℤˣ
  /-- `χ = χo · (ψ₂ ∘ κ₈)` -/
  hfac : ∀ σ : Gal(katoGTOmega/ℚ), χ σ = χo σ * katoDyChar ψ₂ σ
  /-- the odd level -/
  d : ℕ+
  /-- it is odd -/
  hdodd : Odd (d : ℕ)
  /-- it divides `h` -/
  hdh : ((d : ℕ) : ℤ) ∣ fam.h x
  /-- the Dirichlet character of the odd part -/
  ψ : (ZMod d)ˣ →* ℤˣ
  /-- `χo = ψ ∘ κ_d` -/
  hψ : ∀ σ : Gal(katoGTOmega/ℚ), χo σ = ψ (katoCycD d σ)
  /-- the character values at the unused primes are the Legendre symbols `(h/q)` -/
  hleg : ∀ q ∈ unusedPrimes fam.support (fam.h x), ∀ _ : Fact q.Prime,
    katoPsiAt ψ q * katoPsi8At ψ₂ q = ((legendreSym q (fam.h x) : ℤ) : ℤ_[2])
  /-- Kato's norm relation, the literature leaf (8.1.2) -/
  hP : KatoNorm812c P.Z
  /-- (K5): `c d_s` is prime to the family primes -/
  hcdF : ∀ q ∈ fam.support, ¬ q ∣ P.Z.c * P.Z.ds
  /-- the comparison of the specialized global classes with the six-term global module -/
  spAdd : ↥(katoSpLim K.Mk (concτA (Ecurve ℓ) χ hχ)) →+ C.M
  /-- the specialized local class at `2` in the six-term local module -/
  locAdd : ↥(katoSpLim K.Mk (concτA (Ecurve ℓ) χ hχ)) →+
    (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L
  /-- part (d1): the global–local square -/
  hd1 : ∀ y, (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
    (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
      (eM (spAdd y)) = locAdd y
  /-- the remaining TRANSCRIPTION (parts (c) and (e)) -/
  hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAdd (katoSpecialize K.Mk (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ)
        (katoZDDyNat P.Z χo hχo ψ₂ χ hχ hfac d ψ hψ))) = P.κ
  /-- `F_E(0) = 1` -/
  hFE : P.FE0 = 1

namespace EllKatoControlInputs

variable {P : EllKatoCore K fam x invv invR h1 hloc C eM} (I : EllKatoControlInputs P)

/-- The level-`D'` form of `χo = ψ ∘ κ` (PROVED). -/
theorem hψ' : ∀ σ : Gal(katoGTOmega/ℚ),
    I.χo σ = (I.ψ.comp (ZMod.unitsMap (dvd_famLevelPNat fam x I.d))) (katoCycD
      (famLevelPNat fam x I.d : ℕ) σ) := by
  intro σ
  rw [MonoidHom.comp_apply, katoCycD_unitsMap]
  exact I.hψ σ

/-- The specialized class at the family level (a definition). -/
def yF : ↥(katoSpLim K.Mk (concτA (Ecurve ℓ) I.χ I.hχ)) :=
  katoSpecialize K.Mk (concτA (Ecurve ℓ) I.χ I.hχ) (katoGL_concA_tors (Ecurve ℓ) I.χ I.hχ)
    (katoZDDyNat P.Z I.χo I.hχo I.ψ₂ I.χ I.hχ I.hfac (famLevelPNat fam x I.d)
      (I.ψ.comp (ZMod.unitsMap (dvd_famLevelPNat fam x I.d))) I.hψ')

/-- The specialized class at the odd level (a definition). -/
def yD : ↥(katoSpLim K.Mk (concτA (Ecurve ℓ) I.χ I.hχ)) :=
  katoSpecialize K.Mk (concτA (Ecurve ℓ) I.χ I.hχ) (katoGL_concA_tors (Ecurve ℓ) I.χ I.hχ)
    (katoZDDyNat P.Z I.χo I.hχo I.ψ₂ I.χ I.hχ I.hfac I.d I.ψ I.hψ)

/-- The specialized Euler factors (a definition). -/
def u (q : ℕ) : ℤ_[2] :=
  trivAug (katoEulerFullD (K.W.a q) (katoPsiAt I.ψ q * katoPsi8At I.ψ₂ q) q)

/-- **The specialized Euler factors are `#E^h(𝔽_q)/q` at the unused primes** (PROVED). -/
theorem hu : ∀ q ∈ unusedPrimes fam.support (fam.h x), ((I.u q : ℤ_[2]) : ℚ_[2]) =
    (((ellReductionCount (ecurveTwistZ ℓ (fam.h x)) q : ℚ) / q : ℚ) : ℚ_[2]) := by
  intro q hq
  have _inst : Fact q.Prime := ⟨prime_of_mem_unused fam x hq⟩
  rw [u, trivAug_katoEulerFullD_twist K.W (not_dvd_six_of_mem_unused hNp fam x hq)
    (not_dvd_ell_of_mem_unused hℓ hNp fam x hq) (not_dvd_h_of_mem_unused fam x hq)
    (I.hleg q hq _inst)]
  push_cast
  rfl

/-- **The specialized (E.1) at the constituent** (PROVED): `yF = (∏_{q ∈ unused} u q) • yD` for the
`ℤ₂`-action of the specialized module. -/
theorem hspec : I.yF = spLimZ2 K.Mk (concτA (Ecurve ℓ) I.χ I.hχ) (katoGL_concA_tors (Ecurve ℓ) I.χ I.hχ)
    (∏ q ∈ unusedPrimes fam.support (fam.h x), I.u q) I.yD := by
  have hcd : (P.Z.c * P.Z.ds).Coprime (6 * K.W.N) := coprime_six_mul_of_K5 P.hcd6 P.hdN P.hcN
  have hE1 := katoZDE1_dyNat_of_c P.Z I.χo I.hχo I.ψ₂ I.χ I.hχ I.hfac I.hP hcd
    (D := I.d) (D' := famLevelPNat fam x I.d) (dvd_famLevelPNat fam x I.d)
    (famLevelPNat_odd hNp.ne_zero fam x I.d I.hdodd) (famLevelPNat_coprime fam x I.d I.hdh I.hcdF)
    I.ψ I.hψ I.hψ'
  have h2 := katoSpecialize_E1 (M := K.Mk) hE1
  rw [katoNewPrimes_famLevelPNat K.W hNp.ne_zero fam x K.hWN0 K.hWN I.d I.hdh] at h2
  exact h2

/-- **The control data of the constituent** (a definition, all fields PROVED from the inputs). -/
def toControlData : EllControlData P where
  Y := ↥(katoSpLim K.Mk (concτA (Ecurve ℓ) I.χ I.hχ))
  instY := inferInstance
  modY := spLimModule K.Mk (concτA (Ecurve ℓ) I.χ I.hχ) (katoGL_concA_tors (Ecurve ℓ) I.χ I.hχ)
  sp := @linearOfTwoSeparated _ _ _
    (spLimModule K.Mk (concτA (Ecurve ℓ) I.χ I.hχ) (katoGL_concA_tors (Ecurve ℓ) I.χ I.hχ)) _ _
    (TwoSeparated.of_linearEquiv eM (finSys_twoSeparated _)) I.spAdd
  locK := @linearOfTwoSeparated _ _ _
    (spLimModule K.Mk (concτA (Ecurve ℓ) I.χ I.hχ) (katoGL_concA_tors (Ecurve ℓ) I.χ I.hχ)) _ _
    (finSys_twoSeparated _) I.locAdd
  hd1 := I.hd1
  yF := I.yF
  yD := I.yD
  FE := 1
  hFE := by rw [I.hFE]; rfl
  u := I.u
  hu := I.hu
  hspec := by
    rw [I.hspec]
    exact (spLimModule_smul K.Mk (concτA (Ecurve ℓ) I.χ I.hχ) (katoGL_concA_tors (Ecurve ℓ) I.χ I.hχ)
      _ _).symm
  hTr := I.hTr

/-- **The cp11 constituent from the Kato-side control inputs** (a definition, PROVED): `z` is the
comparison of `F_E(0) · Sp(katoZDDyNat … D')`, `b` a lift of `2z`, and `hE1` holds. -/
def toConstituent (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  P.toConstituent I.toControlData h2

end EllKatoControlInputs

/-! ## The character data of step 2 -/

/-- The character of `√h` at the constituent (a definition). -/
abbrev ctrlχ (P : EllKatoCore K fam x invv invR h1 hloc C eM) : Gal(katoGTOmega/ℚ) →* ℤˣ :=
  ctrlCharChi P.D P.s P.hs ((fam.h x : ℤ) : ℚ) P.hs2

theorem ctrlχ_isOpen (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    IsOpen ((ctrlχ P).ker : Set Gal(katoGTOmega/ℚ)) :=
  ctrlCharChi_isOpen_ker P.D P.s P.hs _ P.hs2

/-- The odd level `d = |h|` (a definition). -/
abbrev ctrlD (_P : EllKatoCore K fam x invv invR h1 hloc C eM) : ℕ+ :=
  ctrlCharOddLevel (fam.h x) (fam.sqfree x).ne_zero

/-- The odd part `ψ` of the character (a definition). -/
abbrev ctrlψ (P : EllKatoCore K fam x invv invR h1 hloc C eM) : (ZMod (ctrlD P))ˣ →* ℤˣ :=
  ctrlCharPsiOdd P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)

/-- The odd Galois part `χo` (a definition). -/
abbrev ctrlχo (P : EllKatoCore K fam x invv invR h1 hloc C eM) : Gal(katoGTOmega/ℚ) →* ℤˣ :=
  ctrlCharChiOdd P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)

/-- The dyadic part `ψ₂` (a definition). -/
abbrev ctrlψ₂ (P : EllKatoCore K fam x invv invR h1 hloc C eM) : FullGroup 1 →* ℤˣ :=
  ctrlCharPsi2 P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)

/-- The module of specialized classes at the constituent (a definition). -/
abbrev ctrlY (P : EllKatoCore K fam x invv invR h1 hloc C eM) : Type :=
  ↥(katoSpLim K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P)))

/-- The specialized dyadic class at the odd level (a definition). -/
def ctrlyD (P : EllKatoCore K fam x invv invR h1 hloc C eM) : ctrlY P :=
  katoSpecialize K.Mk (concτA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (katoGL_concA_tors (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P))
    (katoZDDyNat P.Z (ctrlχo P) (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x)
      (fam.odd x)) (ctrlψ₂ P) (ctrlχ P) (ctrlχ_isOpen P)
      (ctrl_hfac' P) (ctrlD P) (ctrlψ P)
      (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
where
  /-- `χ = χo · (ψ₂ ∘ κ₈)` at the constituent. -/
  ctrl_hfac' (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
      ∀ σ : Gal(katoGTOmega/ℚ), ctrlχ P σ = ctrlχo P σ * katoDyChar (ctrlψ₂ P) σ :=
    ctrlChar_hfac P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)

/-- **The inputs of steps 4 and 5 and the transcription** (module docstring): the comparison maps of the
specialized module with the six-term global and local modules, the global–local square (d1), and the
TRANSCRIPTION `hTr` (parts (c) and (e)) at the specialized dyadic class of the odd level. -/
structure EllKatoStep45 (P : EllKatoCore K fam x invv invR h1 hloc C eM) where
  /-- the global comparison -/
  spAdd : ctrlY P →+ C.M
  /-- the local comparison at `2` -/
  locAdd : ctrlY P →+ (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L
  /-- part (d1): the global–local square -/
  hd1 : ∀ y, (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
    (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
      (eM (spAdd y)) = locAdd y
  /-- the remaining TRANSCRIPTION (parts (c) and (e)) -/
  hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM (locAdd (ctrlyD P)) = P.κ

/-- **The control inputs with the character data of step 2** (a definition, PROVED). -/
def EllKatoControlInputs.ofChar (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (S45 : EllKatoStep45 P) (hP : KatoNorm812c P.Z) (hcdF : ∀ q ∈ fam.support, ¬ q ∣ P.Z.c * P.Z.ds)
    (hFE : P.FE0 = 1) : EllKatoControlInputs P where
  χ := ctrlχ P
  hχ := ctrlχ_isOpen P
  χo := ctrlχo P
  hχo := ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)
  ψ₂ := ctrlψ₂ P
  hfac := ctrlyD.ctrl_hfac' P
  d := ctrlD P
  hdodd := ctrlCharOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)
  hdh := by
    rw [ctrlCharOddLevel_coe]
    exact Int.natAbs_dvd.mpr dvd_rfl
  ψ := ctrlψ P
  hψ := ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)
  hleg := fun q hq _ => ctrlChar_psiOdd_mul_psi2_eq_legendreSym P.hs P.hs2 P.hDdvd (fam.sqfree x)
    (fam.odd x) (fun h2 => by
      have := odd_of_mem_unused hNp.ne_zero fam x hq
      rw [h2] at this
      exact absurd this (by decide)) (not_dvd_h_of_mem_unused fam x hq)
  hP := hP
  hcdF := hcdF
  spAdd := S45.spAdd
  locAdd := S45.locAdd
  hd1 := S45.hd1
  hTr := S45.hTr
  hFE := hFE

/-- **The cp11 constituent from steps 4–5, the transcription and the choices** (a definition, PROVED). -/
def ellKatoConstituentOfControl (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (S45 : EllKatoStep45 P) (hP : KatoNorm812c P.Z) (hcdF : ∀ q ∈ fam.support, ¬ q ∣ P.Z.c * P.Z.ds)
    (hFE : P.FE0 = 1) (h2 : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  (EllKatoControlInputs.ofChar P S45 hP hcdF hFE).toConstituent h2

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
