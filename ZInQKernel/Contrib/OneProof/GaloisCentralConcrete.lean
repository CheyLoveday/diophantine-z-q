import ZInQKernel.Contrib.OneProof.GaloisLimitFacts
import ZInQKernel.Contrib.OneProof.GaloisConcreteFacts
import ZInQKernel.Contrib.OneProof.GaloisConcreteIncl

/-! # The held-free central length input for `E/ℚ` and `G_{ℚ,S}`

For `E : WeierstrassCurve ℚ` elliptic and a finite set `S` of primes containing `2` and every
prime of bad reduction (as `MilneEC2Prop81C E S` with an integral model `W` and `hgood`), with
`G_S = Gal(K_S/ℚ)`, the tower `A_n = E[2ⁿ](K_S)`, and any compatible local conditions `LC`:

**`centralLengthE`** is the held-free `CentralLengthGalois`, from the literature statements
* `FiniteCohGS` (NSW (8.3.20)(i)), `FiniteCohLocal` (NSW (7.1.8)(iii)),
* `PoitouTate410b` (Milne ADT I 4.10(b)), Poitou–Tate isomorphisms `e` (NSW (8.6.7)),
* `LocalDualityH2` at every finite place (NSW (7.2.6)),
* Weil pairings on `E[2ⁿ]` (the descent's `WeilPairing` node; Milne's chapters in *Arithmetic
  Geometry* (1986), Ch. V §16 p. 131 and Ch. VII Thm 6.6),
* `MilneADT_I_3_3 p` for `p ∈ S` (finiteness of `E(ℚ_p)[2^∞]`),
the open obligation `ShaPairingNatural` (naturality of the Poitou–Tate isomorphisms along the
tower, not printed in the sources), and finiteness of `lim_n Sel_n^∨` (the corank-zero
hypothesis). Finiteness of the real cohomology is native.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even WeierstrassCurve

noncomputable section

namespace ZInQ.Contrib.GaloisPT

variable (S : Finset ℕ)
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
  (hM3 : ∀ v : placesS S, MilneADT_I_3_3 v.1)
  (hWP : ∀ n, WeilPairing (towerA S E n) (μS S))
  (h1 : (gsDataS S invv invR).FiniteCohGS) (hloc : (gsDataS S invv invR).FiniteCohLocal)
  (hPT : (gsDataS S invv invR).PoitouTate410b)
  (hLD : ∀ v, (gsDataS S invv invR).LocalDualityH2 v)
  (e : ∀ n, (gsDataS S invv invR).Sha 2 ((gsTowerS S E invv invR).A n) ≃+
    ((gsDataS S invv invR).Sha 1 (dualTwo ((gsTowerS S E invv invR).A n)
      ((gsTowerS S E invv invR).hA n).1 (gsDataS S invv invR).μ) →+ Λ₂))
  (he : (gsDataS S invv invR).ShaPairingNatural (gsTowerS S E invv invR).A
    (gsTowerS S E invv invR).hA (gsTowerS S E invv invR).u e)
  (LC : (gsTowerS S E invv invR).LocalConds)

/-- The compactness, Hausdorff and total disconnectedness of `G_S`. -/
lemma gsDataS_compact : CompactSpace (gsDataS S invv invR).G := GS_compactSpace S

lemma gsDataS_t2 : T2Space (gsDataS S invv invR).G := GS_t2Space S

lemma gsDataS_td : TotallyDisconnectedSpace (gsDataS S invv invR).G :=
  GS_totallyDisconnectedSpace S

include hM W hW h2 hgood hM3 hWP hLD in
/-- **The limit-level facts on the concrete tower.** -/
theorem limitFactsE
    (fin₂ : Finite ((gsTowerS S E invv invR).sysSd h1 (μS_fin S) LC).L) :
    (gsTowerS S E invv invR).LimitFacts h1 hloc (finiteCohReal_S S invv invR) (μS_fin S) LC := by
  obtain ⟨B, hB⟩ := H0_card_bound S invv invR E h2 hM3
  exact (gsTowerS S E invv invR).limitFactsOfBounds h1 hloc (finiteCohReal_S S invv invR)
    (μS_fin S) LC (towerIncl_S S E invv invR hM W hW h2 hgood) hB hWP fin₂
    (finLoc_S S invv invR E hloc hLD hWP hM3)
    (finR_S S invv invR E hM W hW h2 hgood _)
    (finHR_S S invv invR E hM W hW h2 hgood _)
    (torsFree_S S invv invR E _)

include hM W hW h2 hgood hM3 hWP hLD hPT in
/-- **The held-free central length input for `E` over `G_{ℚ,S}`.** -/
def centralLengthE
    (fin₂ : Finite ((gsTowerS S E invv invR).sysSd h1 (μS_fin S) LC).L) :
    CentralLengthGalois :=
  haveI := gsDataS_compact S invv invR
  haveI := gsDataS_t2 S invv invR
  haveI := gsDataS_td S invv invR
  (gsTowerS S E invv invR).centralLength h1 hloc (finiteCohReal_S S invv invR) (μS_fin S) LC e
    he hPT ⟨2, h2, Nat.prime_two⟩ (hLD _)
    (limitFactsE S invv invR E hM W hW h2 hgood hM3 hWP h1 hloc hLD LC fin₂)

end ZInQ.Contrib.GaloisPT
