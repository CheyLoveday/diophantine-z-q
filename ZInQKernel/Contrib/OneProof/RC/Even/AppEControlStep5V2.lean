import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep5
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalEmbeddingDecomp

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the constructor with the decomposition discharged (v2)

In the v2 embedding world (the étale–Galois lane's embedding edition: the local instance `ℚ̄ → Ω₂` is the
Galois-group package's fixed embedding), the decomposition `etaleGaloisLocPi M = locMap (k16S M) 2` is a theorem
(`katoLEResKS_comp_iota (k16S M)`), so the step-4–5 constructor takes no decomposition hypothesis:

* `etaleGaloisLocPi_eq_locMap` (PROVED);
* `locAddCtrlV2` (a definition), `hd1CtrlV2` (PROVED);
* `ellKatoStep45OfCmpV2`, `ellKatoConstituentOfCmpV2` (definitions): inputs `hMk` (PROVED at the shared level
  under `hN6`), `hE` (OPEN), `hB` (PRINTED + TRANSCRIPTION) and the TRANSCRIPTION `hTr` only.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

/-- **The decomposition at `2`** (PROVED in the v2 embedding world): the composite `G₂ → Gal(ℚ̄/ℚ) → G_S` used by
the étale–Galois lane's local comparison is the six-term decomposition map at `2`. -/
theorem etaleGaloisLocPi_eq_locMap (M : ℕ) [NeZero M] : etaleGaloisLocPi M = locMap (k16S M) 2 :=
  katoLEResKS_comp_iota (k16S M)

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- **The local comparison map of a constituent** (v2; a definition; no free data). -/
def locAddCtrlV2 (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) :
    ctrlY P →+ (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L :=
  locAddCtrlW P hMk hE hB (etaleGaloisLocPi_eq_locMap K.Mk)

/-- **The square (d1) at a constituent** (v2; PROVED). -/
theorem hd1CtrlV2 (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) (y : ctrlY P) :
    (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
        (eM (spAddCtrlW P hMk hE hB y)) = locAddCtrlV2 P hMk hE hB y :=
  hd1Ctrl P hMk hE hB (etaleGaloisLocPi_eq_locMap K.Mk) y

/-- **The inputs of steps 4–5** (v2; a definition): no free maps and no decomposition hypothesis. -/
def ellKatoStep45OfCmpV2 (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ) :
    EllKatoStep45 P :=
  ellKatoStep45OfCmp P hMk hE hB (etaleGaloisLocPi_eq_locMap K.Mk) hTr

/-- **The cp11 constituent from the core** (v2; a definition): inputs `hMk`, `hE` (OPEN), `hB` (PRINTED +
TRANSCRIPTION), the TRANSCRIPTION `hTr`, and the K3 / normalization data of cp12c. -/
def ellKatoConstituentOfCmpV2 (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  ellKatoConstituentOfCmp P hMk hE hB (etaleGaloisLocPi_eq_locMap K.Mk) hTr hP hK5 FE hFE h2R

section Fields

variable (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
  (hE : EtaleGaloisExactE K.Mk)
  (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
  (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
    (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ)
  (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
  (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0)

/-- The family node of the constructed constituent is the core's (by definition). -/
@[simp] theorem ellKatoConstituentOfCmpV2_Zl :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).Zl = P.Zl :=
  rfl

/-- The node coordinate of the constructed constituent is the core's (by definition). -/
@[simp] theorem ellKatoConstituentOfCmpV2_zl :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).zl = P.zl :=
  rfl

/-- The zeta data of the constructed constituent is the core's (by definition). -/
@[simp] theorem ellKatoConstituentOfCmpV2_Z :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).Z = P.Z :=
  rfl

/-- The generator `t₀` of the constructed constituent is the core's (by definition). -/
@[simp] theorem ellKatoConstituentOfCmpV2_t₀ :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).t₀ = P.t₀ :=
  rfl

/-- The retained class of the constructed constituent (by definition): `z = sp(FE • yF)`, `yF = Sp(katoZDDyNat … D')`. -/
theorem ellKatoConstituentOfCmpV2_z :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z =
      (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).sp
        ((P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).FE •
          (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).yF) :=
  rfl

/-- The lift `b` of the constructed constituent (by definition): a chosen `π`-preimage of `2z`
(`exists_lift_two_of_killed`); the core carries no `b`. -/
theorem ellKatoConstituentOfCmpV2_b :
    (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).b =
      Classical.choose (exists_lift_two_of_killed C h2R
        ((P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).sp
          ((P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).FE •
            (P.toControlDataF (ellKatoStep45OfCmpV2 P hMk hE hB hTr) hP hK5 FE hFE).yF))) :=
  rfl

/-- **The constituent with a given lift `b` of `2z`** (a definition): `ellKatoConstituentOfCmpV2` with the
chosen lift replaced by a given one. Lifts of `2z` are not unique: they form the coset `b + ℤ₂ • a(t₀)`
(`C.exaπ`, `C.ht₀`), so a consumer that needs a specific lift passes it here. -/
def ellKatoConstituentOfCmpV2' (b : C.P)
    (hb : ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) =
      (2 : ℤ_[2]) • (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  { ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R with b := b, hb := hb }

/-- The lift of the given-lift constructor is the given one (by definition). -/
@[simp] theorem ellKatoConstituentOfCmpV2'_b (b : C.P)
    (hb : ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) =
      (2 : ℤ_[2]) • (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z) :
    (ellKatoConstituentOfCmpV2' P hMk hE hB hTr hP hK5 FE hFE h2R b hb).b = b :=
  rfl

/-- The retained class of the given-lift constructor is that of `ellKatoConstituentOfCmpV2` (by definition). -/
@[simp] theorem ellKatoConstituentOfCmpV2'_z (b : C.P)
    (hb : ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) =
      (2 : ℤ_[2]) • (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z) :
    (ellKatoConstituentOfCmpV2' P hMk hE hB hTr hP hK5 FE hFE h2R b hb).z =
      (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z :=
  rfl

/-- The generator and the family node of the given-lift constructor are the core's (by definition). -/
@[simp] theorem ellKatoConstituentOfCmpV2'_t₀ (b : C.P)
    (hb : ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) =
      (2 : ℤ_[2]) • (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z) :
    (ellKatoConstituentOfCmpV2' P hMk hE hB hTr hP hK5 FE hFE h2R b hb).t₀ = P.t₀ :=
  rfl

@[simp] theorem ellKatoConstituentOfCmpV2'_Zl (b : C.P)
    (hb : ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) =
      (2 : ℤ_[2]) • (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z) :
    (ellKatoConstituentOfCmpV2' P hMk hE hB hTr hP hK5 FE hFE h2R b hb).Zl = P.Zl :=
  rfl

@[simp] theorem ellKatoConstituentOfCmpV2'_zl (b : C.P)
    (hb : ((C.π b : ↥(LinearMap.ker C.ρ)) : C.M) =
      (2 : ℤ_[2]) • (ellKatoConstituentOfCmpV2 P hMk hE hB hTr hP hK5 FE hFE h2R).z) :
    (ellKatoConstituentOfCmpV2' P hMk hE hB hTr hP hK5 FE hFE h2R b hb).zl = P.zl :=
  rfl

end Fields

end ZInQ.Manuscript.RC.Even.ExpStar
