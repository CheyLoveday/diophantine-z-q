import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalEngine
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlGlobal

/-! # E9 global chain: the six-term global comparison is the engine

The global comparison of the constituent chain (`ExpStar.globalCmpAt`, with the étale–Galois lane's
identification `katoK16HqU_equiv_sheafH`) is, levelwise, the engine `e9Cmp` at the descent

  `e9DescTowerCq n := ⟨towerCq (k16S M) E^h n, _, (coeffInflIsoInfl … n).symm⟩`

of Kato's coefficient `concA E_ℓ χ_h n` (`χ_h = quadChar s`): after the six-term bridge `sixCqLim`,

  `(sixCqLim (globalCmpAt … y)).1 n = e9Cmp hB (e9DescTowerCq n) (y.1 n)`   (`globalCmpAt_level`).

So every comparison between `globalCmpAt` and a class transported by the engine reduces, through
`e9Cmp_natural`, to a coefficient identity (a morphism of descents into `e9DescTowerCq`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Even.ExpStar

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]
  (hM : MilneEC2Prop81C (ellE ℓ h) (k16S M)) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ k16S M)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S M → padicValRat p (ellE ℓ h).Δ = 0)
  (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)

/-- Kato's coefficient `concA E_ℓ χ_h n`, as a discrete `Gal(katoGTOmega/ℚ)`-module. -/
abbrev e9ConcA (n : ℕ) : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n

/-- **The six-term descent of Kato's coefficient** `concA E_ℓ χ_h n`: `N = E^{(h)}[2ⁿ](K_S)`. -/
def e9DescTowerCq (n : ℕ) : E9Desc M (e9ConcA ℓ h s hs hs0 n) :=
  ⟨towerCq (k16S M) (ellE ℓ h) n, towerCq_isFiniteTwoPower (k16S M) (ellE ℓ h) hM W hW h2 hgood n,
    (coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n).symm⟩

omit [NeZero M] in
theorem e9DescTowerCq_N (n : ℕ) :
    (e9DescTowerCq ℓ h M hM W hW h2 hgood s hs hs0 n).N = towerCq (k16S M) (ellE ℓ h) n := rfl

/-- The transition `towerU` as a morphism of descents over `concτA`. -/
def e9DescTowerCqTrans (n : ℕ) :
    E9DescHom (e9DescTowerCq ℓ h M hM W hW h2 hgood s hs hs0 (n + 1))
      (e9DescTowerCq ℓ h M hM W hW h2 hgood s hs hs0 n)
      (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n) where
  fN := towerUCq (k16S M) (ellE ℓ h) n
  comm := ((Iso.inv_comp_eq _).mpr (((Iso.eq_comp_inv _).mpr
    (coeffInflIsoInfl_trans ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n)).trans (Category.assoc _ _ _))).symm

variable (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
  (invv : ∀ v : placesS (k16S M),
    Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
    ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
  (h1 : (gsDataS (k16S M) invv invR).FiniteCohGS)

/-- **The global comparison is levelwise the engine** at `e9DescTowerCq`. -/
theorem globalCmpAt_level
    (y : ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))) (n : ℕ) :
    (sixCqLim M (ellE ℓ h) invv invR h1
        (globalCmpAt ℓ h M hM W hW h2 hgood s hs hs0 (katoK16HqU_equiv_sheafH M 1)
          (fun f x => katoK16HqU_equiv_sheafH_natural M 1 f x) (etaleGaloisExactE M)
          (fun _ => hB _) invv invR h1 y)).1 n =
      e9Cmp hB (e9DescTowerCq ℓ h M hM W hW h2 hgood s hs hs0 n) (y.1 n) := by
  apply (e9CqEquiv hB (e9DescTowerCq ℓ h M hM W hW h2 hgood s hs hs0 n)).injective
  refine Eq.trans ?_ (e9CqEquiv_e9Cmp hB (e9DescTowerCq ℓ h M hM W hW h2 hgood s hs hs0 n) (y.1 n)).symm
  have hL := congrArg (fun z : ↥(cqLimSrc M (ellE ℓ h)) => z.1 n)
    (AddEquiv.apply_symm_apply (sixCqLim M (ellE ℓ h) invv invR h1)
      ((etaleGaloisCqLim M (etaleGaloisExactE M) (towerUCq (k16S M) (ellE ℓ h))
        (towerCq_isFiniteTwoPower (k16S M) (ellE ℓ h) hM W hW h2 hgood) (fun n => hB _)).symm
        ((hqUToSheafH ℓ h M (katoK16HqU_equiv_sheafH M 1)
          (fun f x => katoK16HqU_equiv_sheafH_natural M 1 f x))
          (katoSpLimToHqU ℓ h M hM W hW h2 hgood s hs hs0 y))))
  refine (congrArg (e9CqEquiv hB (e9DescTowerCq ℓ h M hM W hW h2 hgood s hs hs0 n)) hL).trans ?_
  refine (AddEquiv.apply_symm_apply (e9CqEquiv hB (e9DescTowerCq ℓ h M hM W hW h2 hgood s hs hs0 n)) _).trans ?_
  exact katoK16HqU_equiv_sheafH_natural M 1 _ (y.1 n)

end ZInQ.Manuscript.RC.Even.AppE
