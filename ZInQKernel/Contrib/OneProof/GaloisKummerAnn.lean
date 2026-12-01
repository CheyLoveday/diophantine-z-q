import ZInQKernel.Contrib.OneProof.GaloisPTDegreeOne
import ZInQKernel.Contrib.OneProof.GaloisWeilCompat

/-! # The Kummer conditions are the annihilators of the Kummer images

For the Kummer local conditions `Lₙ = ∏_v wₙ(Kᵥ) × wₙ(K_ℝ)` (`kummerConds`) and
`Wₙ = ∏_v Kᵥ × K_ℝ ⊆ P¹(A n)` (the Kummer images), the self-annihilation leaf
(`KummerSelfAnnihilating`, Poonen–Rains Prop. 4.11 in bilinear form) gives
`Wₙ = ann(Lₙ)` for the sum of the local pairings in degree one (`kummer_hann`): the annihilator
of a product is the product of the local annihilators (`annPair_prod`), and the local pairing
`⟪x, wₙ y⟫ᵥ` is `inv_v(x ∪_{e} y)` by definition.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even WeierstrassCurve

noncomputable section

namespace ZInQ.Contrib.GaloisPT

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-- The Kummer images `Wₙ = ∏_v Kᵥ × K_ℝ ⊆ P¹(A n)`. -/
def kummerW (h2 : 2 ∈ S) (n : ℕ) :
    AddSubgroup ((gsDataS S invv invR).Ploc 1 ((gsTowerS S E invv invR).A n)) :=
  (AddSubgroup.pi Set.univ fun v => kummerImage S E v n).prod (kummerImageR S E h2 n)

/-- **`Wₙ = ann(Lₙ)`** for the Kummer conditions, from self-annihilation. -/
theorem kummer_hann (h2 : 2 ∈ S) (ep : ∀ n, WeilPairingData S E n)
    (hWc : WeilTowerCompat S E invv invR ep)
    (hSA : KummerSelfAnnihilating S E h2 ep invv invR) (n : ℕ) :
    kummerW S E invv invR h2 n =
      annPair ((gsDataS S invv invR).plocPair ((gsTowerS S E invv invR).A n)
        ((gsTowerS S E invv invR).hA n).1) ((kummerConds S E invv invR h2 ep hWc).L n) := by
  dsimp only [kummerConds]
  rw [GSData.annPair_prod]
  unfold kummerW
  congr 1
  · congr 1
    funext v
    ext x
    exact (Set.ext_iff.mp (hSA.1 v n) x).trans
      (mem_annPair_map ((gsDataS S invv invR).pairLoc ((gsTowerS S E invv invR).A n)
        ((gsTowerS S E invv invR).hA n).1 v) (kummerImage S E v n) (wLoc S E ep v n) x).symm
  · ext x
    exact (Set.ext_iff.mp (hSA.2 n) x).trans
      (mem_annPair_map ((gsDataS S invv invR).pairR ((gsTowerS S E invv invR).A n)
        ((gsTowerS S E invv invR).hA n).1) (kummerImageR S E h2 n) (wR S E ep n) x).symm

end ZInQ.Contrib.GaloisPT
