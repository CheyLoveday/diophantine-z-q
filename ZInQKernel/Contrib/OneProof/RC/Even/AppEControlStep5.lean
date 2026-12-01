import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlLocalW
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoDataF

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): steps 4–5 assembled, the constructor with no free maps

* `locAddAt` (a definition): **the local comparison of the specialized module** at `S = prime(2M)`:
  `locLim ∘ hqUToSheafH ∘ katoSpLimToHqU` (the étale–Galois lane's `katoRUExt`, `etaleGaloisLocCq⁻¹`, the
  decomposition `hπ` and the `Ext` bridge at `G₂`, levelwise);
* `hd1At` (PROVED): **the square (d1)**: `resv₂ ∘ globalCmpW = locAddAt`;
* `locCmpOf`, `hd1Of`: transported along `hS : k16S M = S`;
* `locAddCtrlW`, `hd1Ctrl` (a definition, PROVED) at a constituent;
* `ellKatoStep45OfCmp` (a definition): `EllKatoStep45 P` with `spAdd := spAddCtrlW`, `locAdd := locAddCtrlW`,
  `hd1 := hd1Ctrl` — no free maps; the remaining field is the TRANSCRIPTION `hTr`;
* `ellKatoConstituentOfCmp` (a definition): the cp11 constituent from the core, the transcription `hTr` and
  the comparison inputs (`hE` OPEN, `hB` PRINTED + TRANSCRIPTION, `hπ` — a theorem in the v2 embedding world).

`hπ : etaleGaloisLocPi M = locMap (k16S M) 2` is an intermediate hypothesis only: in the current embedding world
it is not proved (the two embeddings are independent choices) and must not become a binder of an assembled
theorem; in the v2 world it is the étale–Galois lane's `katoLEResKS_comp_iota (k16S M)`.

`etaleGaloisLocTwist` cancels in `hd1At` (the matched pair `etaleGaloisLocCq⁻¹` / `etaleGaloisCq_loc`); it is
moreover proved `= 𝟙` by the étale–Galois lane (`etaleGaloisLocTwist_eq_id`).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

section At

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]
  (hM : MilneEC2Prop81C (ellE ℓ h) (k16S M)) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ k16S M)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S M → padicValRat p (ellE ℓ h).Δ = 0)
  (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
  (hE : EtaleGaloisExactE M)
  (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1)
  (invv : ∀ v : placesS (k16S M),
    Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
    ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
  (h1 : (gsDataS (k16S M) invv invR).FiniteCohGS) (hloc : (gsDataS (k16S M) invv invR).FiniteCohLocal)
  (hπ : etaleGaloisLocPi M = locMap (k16S M) 2)

/-- **The local comparison of the specialized module** at `S = prime(2M)` (a definition). -/
def locAddAt :
    ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) →+
      (sysLoc (k16S M) (ellE ℓ h) invv invR hloc (placeTwo _ h2)).L :=
  (locLim ℓ h M hM W hW h2 hgood hE hB invv invR h1 hloc hπ).comp
    ((hqUToSheafH ℓ h M (katoK16HqU_equiv_sheafH M 1)
      (fun f x => katoK16HqU_equiv_sheafH_natural M 1 f x)).toAddMonoidHom.comp
      (katoSpLimToHqU ℓ h M hM W hW h2 hgood s hs hs0).toAddMonoidHom)

/-- **The square (d1)** at `S = prime(2M)` (PROVED): the six-term restriction to `2` of the global comparison
is the local comparison. -/
theorem hd1At
    (y : ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))) :
    (resv (k16S M) (ellE ℓ h) invv invR hloc h1 (placeTwo _ h2)).lim
        (globalCmpW ℓ h M hM W hW h2 hgood s hs hs0 hE hB invv invR h1 y) =
      locAddAt ℓ h M hM W hW h2 hgood s hs hs0 hE hB invv invR h1 hloc hπ y :=
  Subtype.ext (funext fun n => (locLevel_eq_resv ℓ h M hM W hW h2 hgood hE hB invv invR h1 hloc hπ
    (hqUToSheafH ℓ h M (katoK16HqU_equiv_sheafH M 1) (fun f x => katoK16HqU_equiv_sheafH_natural M 1 f x)
      (katoSpLimToHqU ℓ h M hM W hW h2 hgood s hs hs0 y)) n).symm)

end At

section Of

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]

/-- **The local comparison at a place set `S = prime(2M)`** (a definition: `locAddAt`, transported along
`hS`). -/
def locCmpOf (S : Finset ℕ) (hS : k16S M = S) (hM : MilneEC2Prop81C (ellE ℓ h) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
    (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (hE : EtaleGaloisExactE M)
    (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (h1 : (gsDataS S invv invR).FiniteCohGS) (hloc : (gsDataS S invv invR).FiniteCohLocal)
    (hπ : etaleGaloisLocPi M = locMap (k16S M) 2) :
    ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) →+
      (sysLoc S (ellE ℓ h) invv invR hloc (placeTwo S h2)).L := by
  subst hS
  exact locAddAt ℓ h M hM W hW h2 hgood s hs hs0 hE hB invv invR h1 hloc hπ

/-- **The square (d1) at a place set `S = prime(2M)`** (PROVED: `hd1At`, transported along `hS`). -/
theorem hd1Of (S : Finset ℕ) (hS : k16S M = S) (hM : MilneEC2Prop81C (ellE ℓ h) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
    (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (hE : EtaleGaloisExactE M)
    (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (h1 : (gsDataS S invv invR).FiniteCohGS) (hloc : (gsDataS S invv invR).FiniteCohLocal)
    (hπ : etaleGaloisLocPi M = locMap (k16S M) 2)
    (y : ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))) :
    (resv S (ellE ℓ h) invv invR hloc h1 (placeTwo S h2)).lim
        (globalCmpOf ℓ h M (katoK16HqU_equiv_sheafH M 1)
          (fun f x => katoK16HqU_equiv_sheafH_natural M 1 f x) S hS hM W hW h2 hgood s hs hs0 hE hB
          invv invR h1 y) =
      locCmpOf ℓ h M S hS hM W hW h2 hgood s hs hs0 hE hB invv invR h1 hloc hπ y := by
  subst hS
  exact hd1At ℓ h M hM W hW h2 hgood s hs hs0 hE hB invv invR h1 hloc hπ y

end Of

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

/-- **The local comparison map of a constituent** (a definition; no free data). -/
def locAddCtrlW (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hπ : etaleGaloisLocPi K.Mk = locMap (k16S K.Mk) 2) :
    ctrlY P →+ (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L :=
  locCmpOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR h1 hloc hπ

/-- **The square (d1) at a constituent** (PROVED): `resv₂ (eM (spAdd y)) = locAdd y`. -/
theorem hd1Ctrl (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hπ : etaleGaloisLocPi K.Mk = locMap (k16S K.Mk) 2) (y : ctrlY P) :
    (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
        (eM (spAddCtrlW P hMk hE hB y)) = locAddCtrlW P hMk hE hB hπ y :=
  (congrArg (resv (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc h1
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).lim
    (eM.apply_symm_apply _)).trans
    (hd1Of ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
      (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR h1 hloc hπ y)

/-- **The inputs of steps 4–5 with no free maps** (a definition): `spAdd := spAddCtrlW`,
`locAdd := locAddCtrlW`, `hd1 := hd1Ctrl`; the remaining field `hTr` is the TRANSCRIPTION (parts (c), (e)). -/
def ellKatoStep45OfCmp (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hπ : etaleGaloisLocPi K.Mk = locMap (k16S K.Mk) 2)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlW P hMk hE hB hπ (ctrlyD P)) = P.κ) :
    EllKatoStep45 P where
  spAdd := spAddCtrlW P hMk hE hB
  locAdd := locAddCtrlW P hMk hE hB hπ
  hd1 := hd1Ctrl P hMk hE hB hπ
  hTr := hTr

/-- **The cp11 constituent from the core, with no free comparison maps** (a definition): the comparison inputs
are `hE` (OPEN), `hB` (Milne ADT II 2.9, PRINTED + TRANSCRIPTION), `hπ` (the decomposition; a theorem in the v2
embedding world; never a binder of an assembled theorem in the current world), `hMk` (PROVED at the shared level
under `hN6`); the remaining TRANSCRIPTION is `hTr`. -/
def ellKatoConstituentOfCmp (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hπ : etaleGaloisLocPi K.Mk = locMap (k16S K.Mk) 2)
    (hTr : ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlW P hMk hE hB hπ (ctrlyD P)) = P.κ)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  ellKatoConstituentOfControlF P (ellKatoStep45OfCmp P hMk hE hB hπ hTr) hP hK5 FE hFE h2R

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
