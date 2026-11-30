import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep4
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlMk
import ZInQKernel.Contrib.OneProof.KatoK16HqUSheafH

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): step 4 wired, the global comparison with no abstract input

The natural identification of the derived-functor `H¹(U, ·)` with sheaf `Ext` is the étale–Galois lane's
`katoK16HqU_equiv_sheafH M 1` with `katoK16HqU_equiv_sheafH_natural` (PROVED there). With it:

* `globalCmpW` (a definition): the global comparison at `k16S M` — Kato's specialized module is the six-term
  global module — with remaining inputs only the exactness `hE` (OPEN) and Milne's ADT II 2.9 `hB`
  (PRINTED + TRANSCRIPTION);
* `spAddCtrlW` (a definition): **the global comparison map of a constituent**, `ctrlY P →+ C.M`, at the shared
  Kato level `M_k` with `prime(2·M_k) = famS` (`hMk`, PROVED at `M_k = ellFamilyM ℓ fam` from
  `primeFactors_two_mul_ellFamilyM` under the consumer hypothesis `prime(N) ⊆ prime(6ℓ)`).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

/-- **The global comparison at `S = prime(2M)`** with the étale–Galois lane's identification of `H¹(U, ·)`
with sheaf `Ext` (a definition). -/
def globalCmpW (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]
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
    (h1 : (gsDataS (k16S M) invv invR).FiniteCohGS) :
    ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) ≃+
      ((gsTowerS (k16S M) (ellE ℓ h) invv invR).sysH 1 h1).L :=
  globalCmpAt ℓ h M hM W hW h2 hgood s hs hs0 (katoK16HqU_equiv_sheafH M 1)
    (fun f x => katoK16HqU_equiv_sheafH_natural M 1 f x) hE hB invv invR h1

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

/-- **The global comparison map of a constituent, wired** (a definition; no free data and no abstract
bridge): `eM⁻¹ ∘ globalCmpOf` with the étale–Galois lane's `katoK16HqU_equiv_sheafH`. -/
def spAddCtrlW (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) :
    ctrlY P →+ C.M :=
  spAddCtrl P hMk (katoK16HqU_equiv_sheafH K.Mk 1)
    (fun f y => katoK16HqU_equiv_sheafH_natural K.Mk 1 f y) hE hB

/-- `spAddCtrlW` is `spAddCtrl` at the étale–Galois lane's identification (by definition). -/
theorem spAddCtrlW_eq (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1) :
    spAddCtrlW P hMk hE hB = spAddCtrl P hMk (katoK16HqU_equiv_sheafH K.Mk 1)
      (fun f y => katoK16HqU_equiv_sheafH_natural K.Mk 1 f y) hE hB :=
  rfl

omit [(ellE ℓ (fam.h x)).IsElliptic] in
/-- **`prime(2·M_k) = famS` at the shared level `M_k = ellFamilyM ℓ fam`** (PROVED, under the consumer
hypothesis `prime(N) ⊆ prime(6ℓ)`). -/
theorem hMk_ellFamilyM (hMk0 : K.Mk = ellFamilyM ℓ fam) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) :
    k16S K.Mk = famS N fam x := by
  change (2 * K.Mk).primeFactors = famS N fam x
  rw [hMk0]
  exact primeFactors_two_mul_ellFamilyM hℓ hNp hN6 fam x

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
