import ZInQKernel.Contrib.OneProof.ShaPairingNaturalProof

/-! # The constituent's central length input with its limit modules exposed

`centralLength_ell_corankZero_exposed` has the hypotheses of `centralLength_ell_corankZero_perfect`
(`ShaPairingNatural` proved; the leaves as listed there) and its conclusion, with two more conjuncts
for the same witness and the same `C`:
* `C.M` is the limit `lim_n H¹(G_S, E[2ⁿ](K_S))` of the tower (`sysH 1`), by the identity;
* `L₂ ⧸ J₂` is finite (it is `X₁ = ker(X₂ → X₃)` by `centralLengthE_X1_equiv`, and `X₂` is finite).
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois Abelian
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.SelmerTwoPower WeierstrassCurve

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  (hU : ∀ p ∈ U, p.Prime) [(ellE ℓ h).IsElliptic]

include hℓ hh hU in
/-- **The central length input of `E_ℓ^{(h)}` at corank zero, with `C.M` and `L₂ ⧸ J₂` exposed.**
As `centralLength_ell_corankZero_perfect`, plus: `C.M` is the limit module of the tower by the
identity (`LinearEquiv.refl`), and `L₂ ⧸ J₂` is finite. -/
theorem centralLength_ell_corankZero_exposed [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n) (hLvl : WeilLevelCompat _ _ ep)
    (h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS)
    (hloc : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohLocal)
    (hH3 : ∀ invv invR, (gsDataS (ellS N h U) invv invR).H3RealInjective)
    (hcz : CorankZero (Ecurve ℓ) h)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hTop : ∀ v : placesS (ellS N h U), TopDegreeVanishing (GvS _ v))
    (hLR : MilneADT_I_3_7_real)
    (hN : ∃ invv invR, (∀ v, (gsDataS (ellS N h U) invv invR).LocalDualityH2 v) ∧
      (gsDataS _ invv invR).PoitouTate410b ∧ (∀ v, (gsDataS _ invv invR).LocalDualityH1 v) ∧
      (gsDataS _ invv invR).LocalDualityH1R ∧ (gsDataS _ invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR ∧
      (gsDataS _ invv invR).ShaPairingPerfect) :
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
      (∀ (v2u vfree e₂ v2exp : ℤ)
        (wedge : v2u = ((C.aₛ : ℤ) + 1 + vfree - C.m) + ((C.p₀ : ℤ) - C.lH2p))
        (expStar : v2exp = vfree + C.i + e₂),
        (C.toInput v2u vfree e₂ v2exp wedge expStar).s = shaLen (Ecurve ℓ) h) ∧
      Nonempty (C.M ≃ₗ[ℤ_[2]] ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysH 1 h1').L) ∧
      Finite (L₂ (ellS N h U) (ellE ℓ h) invv invR hloc' (two_mem_ellS hNp.ne_zero h U) ⧸
        J₂ (ellS N h U) (ellE ℓ h) invv invR hloc' h1' (two_mem_ellS hNp.ne_zero h U)) := by
  obtain ⟨invv, invR, hLD, hPT, hLD1, hLD1R, hPT1, hSA0, hP⟩ := hN
  choose e he using fun invv' invR' => exists_shaPairingNatural (ellS N h U) invv' invR'
    (two_mem_ellS hNp.ne_zero h U) (ellE ℓ h) invv invR hP (hH3 invv invR) hPT
  have h2 := two_mem_ellS hNp.ne_zero h U
  have hgood := hgood_ell hℓ hNp hh U
  have hM3 : ∀ v : placesS (ellS N h U), MilneADT_I_3_3 v.1 :=
    fun v => milneADT_I_3_3_of_printed v.1 (hpr ⟨v.1, v.2.2⟩)
  have hmatch := selmerLocalMatch_ell hℓ hNp hh U fun p _ => hpr p
  have hsha := kummerShaBridge_of_match hℓ hNp hh U hM ep hLvl h1 hmatch hcz
  have hSA := kummerSelfAnnihilating_of_PR (ellS N h U) (ellE ℓ h) h2 ep invv invR hSA0
  have hWP : ∀ n, WeilPairing (towerA (ellS N h U) (ellE ℓ h) n) (μS _) :=
    fun n => (ep n).weilPairing
  have h1' : (gsDataS (ellS N h U) invv invR).FiniteCohGS := h1
  have hloc' : (gsDataS (ellS N h U) invv invR).FiniteCohLocal := hloc
  have hWc := weilTowerCompat_of_levelCompat (ellS N h U) (ellE ℓ h) invv invR hM
    (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h) h2 hgood ep hLvl
  have fin₂' : Finite ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysSd h1' (μS_fin _)
      (kummerConds (ellS N h U) (ellE ℓ h) invv invR h2 ep hWc)).L :=
    fin₂_of_match hℓ hNp hh U hM ep hLvl h1 hmatch hcz invv invR
  have hs : flen ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysSd h1' (μS_fin _)
      (kummerConds (ellS N h U) (ellE ℓ h) invv invR h2 ep hWc)).L = shaLen (Ecurve ℓ) h :=
    hsha invv invR
  refine ⟨invv, invR, ⟨hLD, hPT, hLD1, hLD1R, hPT1, hSA0⟩, h1', hloc',
    centralLengthE (ellS N h U) invv invR (ellE ℓ h) hM (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h)
      h2 hgood hM3 hWP h1' hloc' hPT hLD (e invv invR) (he invv invR)
      (kummerConds (ellS N h U) (ellE ℓ h) invv invR h2 ep hWc) fin₂',
    hs, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => hs, ⟨LinearEquiv.refl _ _⟩, ?_⟩
  · exact centralLengthE_i (ellS N h U) (ellE ℓ h) invv invR hloc' h1' h2 hM (ecurveTwistZ ℓ h)
      (ecurveTwistZ_map ℓ h) hgood ep hWc hSA (fun v => odd_of_printed v.1 (hpr ⟨v.1, v.2.2⟩))
      (hLR) hPT1 hLD1 hLD1R (e invv invR) (he invv invR) hM3 hWP hPT hLD fin₂'
  · exact centralLengthE_G_eq_sum_S (ellS N h U) invv invR (ellE ℓ h) hM (ecurveTwistZ ℓ h)
      (ecurveTwistZ_map ℓ h) h2 hgood hM3 hWP h1' hloc' hPT hLD (e invv invR) (he invv invR) _
      fin₂' hTop (prime_of_mem_ellS hU)
  · exact centralLengthE_g_eq (ellS N h U) invv invR (ellE ℓ h) hM (ecurveTwistZ ℓ h)
      (ecurveTwistZ_map ℓ h) h2 hgood hM3 hWP h1' hloc' hPT hLD (e invv invR) (he invv invR) _
      fin₂'
  · exact centralLengthE_r₁_le (ellS N h U) invv invR (ellE ℓ h) hM (ecurveTwistZ ℓ h)
      (ecurveTwistZ_map ℓ h) h2 hgood hM3 hWP h1' hloc' hPT hLD (e invv invR) (he invv invR) _
      fin₂'
  · have h2fin : Finite (centralLengthE (ellS N h U) invv invR (ellE ℓ h) hM
        (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h) h2 hgood hM3 hWP h1' hloc' hPT hLD (e invv invR)
        (he invv invR) (kummerConds (ellS N h U) (ellE ℓ h) invv invR h2 ep hWc) fin₂').X₂ := fin₂'
    have : Finite (centralLengthE (ellS N h U) invv invR (ellE ℓ h) hM
        (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h) h2 hgood hM3 hWP h1' hloc' hPT hLD (e invv invR)
        (he invv invR) (kummerConds (ellS N h U) (ellE ℓ h) invv invR h2 ep hWc) fin₂').X₁ :=
      Finite.of_injective _ (centralLengthE (ellS N h U) invv invR (ellE ℓ h) hM
        (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h) h2 hgood hM3 hWP h1' hloc' hPT hLD (e invv invR)
        (he invv invR) (kummerConds (ellS N h U) (ellE ℓ h) invv invR h2 ep hWc) fin₂').ex₁
    exact Finite.of_equiv _ (centralLengthE_X1_equiv (ellS N h U) (ellE ℓ h) invv invR hloc' h1' h2
      hM (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h) hgood ep hWc hSA
      (fun v => odd_of_printed v.1 (hpr ⟨v.1, v.2.2⟩)) (hLR) hPT1 hLD1 hLD1R
      (e invv invR) (he invv invR) hM3 hWP hPT hLD fin₂').toEquiv

end ZInQ.Contrib.GaloisPT
