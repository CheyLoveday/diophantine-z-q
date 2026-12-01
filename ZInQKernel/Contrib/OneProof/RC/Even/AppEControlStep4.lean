import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlGlobal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoDataF

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): step 4, the global comparison at a constituent

`globalCmpAt` (the coefficient transport, `H¹(U, ·) = Sheaf.H(·) 1`, the étale–Galois comparison and the
six-term bridge) is stated at the place set `k16S M = prime(2M)`. At a constituent the six-term module lives at
`famS N fam x`; with `prime(2·M_k) = famS N fam x` (`hMk`, from `famS_eq_primeFactors` at a per-family
`M_k`) the comparison is transported along `hMk`:

* `globalCmpOf` (a definition): the global comparison at any `S` with `k16S M = S`;
* `spAddCtrl` (a definition): **the global comparison map of a constituent**,
  `ctrlY P → C.M`, `y ↦ eM⁻¹ (globalCmpOf … y)`. It is the intended `spAdd` field of `EllKatoStep45 P`
  (no free data: every map in the composite is a definition; the inputs are the natural identification
  `bridge` / `hnat` of `H¹(U, ·)` with sheaf `Ext`, the exactness `hE` and Milne's ADT II 2.9 `hB`).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

section Gen

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]
  (bridge : ∀ F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0},
    (katoK16HqU ℚ M 1).obj F ≃+ Sheaf.H F 1)
  (hnat : ∀ {F F' : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}} (f : F ⟶ F')
    (x : (katoK16HqU ℚ M 1).obj F), bridge F' (((katoK16HqU ℚ M 1).map f).hom x) =
      Sheaf.H.map f 1 (bridge F x))

/-- **The global comparison at a place set `S = prime(2M)`** (a definition: `globalCmpAt`, transported along
`hS`). -/
def globalCmpOf (S : Finset ℕ) (hS : k16S M = S) (hM : MilneEC2Prop81C (ellE ℓ h) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
    (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (hE : EtaleGaloisExactE M)
    (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (h1 : (gsDataS S invv invR).FiniteCohGS) :
    ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) ≃+
      ((gsTowerS S (ellE ℓ h) invv invR).sysH 1 h1).L := by
  subst hS
  exact globalCmpAt ℓ h M hM W hW h2 hgood s hs hs0 bridge hnat hE hB invv invR h1

end Gen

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

/-- **The global comparison map of a constituent** (a definition; no free data): the specialized module
`ctrlY P` is carried to `C.M` by `eM⁻¹ ∘ globalCmpOf`, at Kato's level `M_k` with `prime(2·M_k) = famS`. -/
def spAddCtrl (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (bridge : ∀ F : Sheaf (katoTowU K.Mk).smallEtaleTopology AddCommGrpCat.{0},
      (katoK16HqU ℚ K.Mk 1).obj F ≃+ Sheaf.H F 1)
    (hnat : ∀ {F F' : Sheaf (katoTowU K.Mk).smallEtaleTopology AddCommGrpCat.{0}} (f : F ⟶ F')
      (y : (katoK16HqU ℚ K.Mk 1).obj F), bridge F' (((katoK16HqU ℚ K.Mk 1).map f).hom y) =
        Sheaf.H.map f 1 (bridge F y))
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) :
    ctrlY P →+ C.M :=
  (eM.symm.toAddEquiv.toAddMonoidHom).comp
    (globalCmpOf ℓ (fam.h x) K.Mk bridge hnat (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
      (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR
      h1).toAddMonoidHom

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
