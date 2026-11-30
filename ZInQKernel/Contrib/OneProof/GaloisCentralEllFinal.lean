import ZInQKernel.Contrib.OneProof.GaloisSelmerLevelIso
import ZInQKernel.Contrib.OneProof.GaloisLocalCompare

/-! # The central length input of a constituent at corank zero

For `E := qtwist (Ecurve ℓ) h`, `S := act ∪ U ∪ fix` and the pinned `N`, at corank zero
(`CorankZero (Ecurve ℓ) h`) the bridge hypotheses of `centralLength_ell_exists` are discharged:
* the local conditions of the tower and of the genuine Selmer groups match
  (`selmerLocalMatch_ell`, from `inflGQ_mem_selmerAt_iff`: the places of `S` and `∞` by the local
  comparison, the primes outside `S` by good reduction and Milne's Lemma 3.3);
* hence the level comparison `Sel_n ≃ Sel_{2ⁿ}(E/ℚ)`, and `KummerShaBridge` and `fin₂`
  (`kummerShaBridge_of_match`, `fin₂_of_match`).
`centralLength_ell_corankZero` is the resulting central length input with `s = shaLen (Ecurve ℓ) h`.
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower
  CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent WeierstrassCurve

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  (hU : ∀ p ∈ U, p.Prime) [(ellE ℓ h).IsElliptic]

include hℓ hh in
/-- **The local conditions match** for the constituent, given Milne's Lemma 3.3 (printed form)
at the primes outside `S`. -/
theorem selmerLocalMatch_ell
    (hpr : ∀ p : Nat.Primes, (p : ℕ) ∉ ellS N h U → MilneADT_I_3_3_printed (p : ℕ)) :
    SelmerLocalMatch (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) :=
  fun n y => inflGQ_mem_selmerAt_iff (ellS N h U) (ellE ℓ h) (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) (hgood_ell hℓ hNp hh U) hpr n y

variable (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
  (hM3 : ∀ v : placesS (ellS N h U), MilneADT_I_3_3 v.1)
  (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n) (hLvl : WeilLevelCompat _ _ ep)
  (h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS)
  (hloc : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohLocal)
  (e : ∀ (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂) (n : ℕ),
    (gsDataS _ invv invR).Sha 2 ((gsTowerS _ (ellE ℓ h) invv invR).A n) ≃+
      ((gsDataS _ invv invR).Sha 1 (dualTwo ((gsTowerS _ (ellE ℓ h) invv invR).A n)
        ((gsTowerS _ (ellE ℓ h) invv invR).hA n).1 (gsDataS _ invv invR).μ) →+ Λ₂))
  (he : ∀ invv invR, (gsDataS (ellS N h U) invv invR).ShaPairingNatural
    (gsTowerS _ (ellE ℓ h) invv invR).A (gsTowerS _ (ellE ℓ h) invv invR).hA
    (gsTowerS _ (ellE ℓ h) invv invR).u (e invv invR))

include hℓ hh hU hM hM3 hLvl h1 hloc e he in
/-- **The central length input of the constituent `E_ℓ^{(h)}` at corank zero.** Under corank
zero and Milne's Lemma 3.3 (printed form) at every prime, for a witness of the joint invariant
hypotheses (returned) the held-free input `C` has `s = shaLen (Ecurve ℓ) h`, `i = ℓ(L₂/J₂)`,
`G = Σ_{p ∈ act ∪ U ∪ fix} g_p`, `g = log₂ #E(ℚ)[2^∞]`, `r₁ ≤ 2`, and `C.toInput` with any held
data satisfying `wedge` and `expStar` has `s = shaLen (Ecurve ℓ) h`. -/
theorem centralLength_ell_corankZero [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hcz : CorankZero (Ecurve ℓ) h)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hTop : ∀ v : placesS (ellS N h U), TopDegreeVanishing (GvS _ v))
    (hLR : MilneADT_I_3_7_real)
    (hN : ∃ invv invR, (∀ v, (gsDataS (ellS N h U) invv invR).LocalDualityH2 v) ∧
      (gsDataS _ invv invR).PoitouTate410b ∧ (∀ v, (gsDataS _ invv invR).LocalDualityH1 v) ∧
      (gsDataS _ invv invR).LocalDualityH1R ∧ (gsDataS _ invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR) :
    ∃ invv invR, ((∀ v, (gsDataS (ellS N h U) invv invR).LocalDualityH2 v) ∧
      (gsDataS _ invv invR).PoitouTate410b ∧ (∀ v, (gsDataS _ invv invR).LocalDualityH1 v) ∧
      (gsDataS _ invv invR).LocalDualityH1R ∧ (gsDataS _ invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR) ∧
      ∃ (h1' : (gsDataS (ellS N h U) invv invR).FiniteCohGS)
        (hloc' : (gsDataS (ellS N h U) invv invR).FiniteCohLocal) (C : CentralLengthGalois),
      C.s = shaLen (Ecurve ℓ) h ∧
      C.i = flen (L₂ (ellS N h U) (ellE ℓ h) invv invR hloc' (two_mem_ellS hNp.ne_zero h U) ⧸
        J₂ (ellS N h U) (ellE ℓ h) invv invR hloc' h1' (two_mem_ellS hNp.ne_zero h U)) ∧
      (C.G : ℤ) = ∑ p ∈ ellS N h U, (appEBdLocalTorsLen (ellE ℓ h) p : ℤ) ∧
      C.g = Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (ellE ℓ h).toAffine.Point 2)) ∧
      C.r₁ ≤ 2 ∧
      ∀ (v2u vfree e₂ v2exp : ℤ)
        (wedge : v2u = ((C.aₛ : ℤ) + 1 + vfree - C.m) + ((C.p₀ : ℤ) - C.lH2p))
        (expStar : v2exp = vfree + C.i + e₂),
        (C.toInput v2u vfree e₂ v2exp wedge expStar).s = shaLen (Ecurve ℓ) h := by
  have hmatch := selmerLocalMatch_ell hℓ hNp hh U fun p _ => hpr p
  exact centralLength_ell_exists hℓ hNp hh U hU hM hM3 ep hLvl h1 hloc e he
    (fin₂_of_match hℓ hNp hh U hM ep hLvl h1 hmatch hcz) hTop
    (fun v => hpr ⟨v.1, v.2.2⟩) hLR (kummerShaBridge_of_match hℓ hNp hh U hM ep hLvl h1 hmatch hcz)
    hN

end ZInQ.Contrib.GaloisPT
