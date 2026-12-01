import ZInQKernel.Contrib.OneProof.GaloisShaBridge
import ZInQKernel.Contrib.OneProof.GaloisSelmerH1
import ZInQKernel.Contrib.OneProof.GaloisInflationGQ

/-! # The level comparison of Selmer groups

For the tower `A_n = E[2ⁿ](K_S)` with the Kummer local conditions, the Selmer group `Sel_n` (on the
dual side, through the Weil isomorphisms) is identified with `SelH1 n ⊆ H¹(G_S, A_n)`
(`selH1Equiv`), and inflation `H¹(G_S, A_n) → H¹(G_ℚ, E[2ⁿ](ℚˢ))` (`inflGQ`) is injective with
every genuine Selmer class in its image (`selmerAt_subset_range_inflGQ`). Given that the local
conditions match (`hcond : inflGQ y ∈ selmerAt E n ↔ y ∈ SelH1 n`), the composite is an
isomorphism `Sel_n ≃ Sel_{2ⁿ}(E/ℚ)` compatible with the transitions
(`inflGQ_H1Map_towerI`: inflation commutes with `E[2ⁿ] ⊆ E[2ⁿ⁺¹]`), i.e. a `SelmerLevelIso`.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.GaloisPT.ShaBridge CategoryTheory
  TauCeti.ContCohomology TauCeti ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.TopDegreeDescent

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ)

/-- **Inflation commutes with the inclusions** `E[2ⁿ] ⊆ E[2ⁿ⁺¹]`. -/
theorem inflGQ_H1Map_towerI (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    inflGQ S E (n + 1) (DiscMod.H1Map (towerI S E n) y) =
      explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
        (torsionCoeffMono E (two_pow_dvd_two_pow_add n 1)) continuous_of_discreteTopology
        (inflGQ S E n y) := by
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    rw [DiscMod.H1Map, explicitCoeff1_mk, inflGQ_mk, inflGQ_mk, explicitCoeff1_mk]
    rfl

variable [E.IsElliptic] (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)

/-- **Inflation on the Selmer groups**, given that the local conditions match. -/
def selH1InflEquiv (hcond : ∀ n (y : DiscMod.H1 (towerA S E n)),
      inflGQ S E n y ∈ selmerAt E n ↔ y ∈ SelH1 S E h2 n) (n : ℕ) :
    SelH1 S E h2 n ≃+ selmerAt E n :=
  AddEquiv.ofBijective
    (((inflGQ S E n).comp (SelH1 S E h2 n).subtype).codRestrict _ fun y =>
      (hcond n y.1).mpr y.2)
    ⟨fun y z hyz => Subtype.ext (inflGQ_injective S E hM W hW h2 hgood n
        (congrArg Subtype.val hyz)),
      fun c => by
        obtain ⟨y, hy⟩ := selmerAt_subset_range_inflGQ S E hM W hW h2 hgood n c.2
        exact ⟨⟨y, (hcond n y).mp (hy ▸ c.2)⟩, Subtype.ext hy⟩⟩

theorem coe_selH1InflEquiv (hcond : ∀ n (y : DiscMod.H1 (towerA S E n)),
      inflGQ S E n y ∈ selmerAt E n ↔ y ∈ SelH1 S E h2 n) (n : ℕ) (y : SelH1 S E h2 n) :
    (selH1InflEquiv S E hM W hW h2 hgood hcond n y : H1 (AbsoluteGaloisGroup ℚ)
      (E.TorsionCoeff (2 ^ n))) = inflGQ S E n y := rfl

variable (ep : ∀ n, WeilPairingData S E n)
  (invv : ∀ v : placesS S,
    Abelian.Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Abelian.Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (hWc : WeilTowerCompat S E invv invR ep)

/-- **The level comparison** for the Kummer local conditions, given that the local conditions
match. -/
def selmerLevelIsoKummer (hcond : ∀ n (y : DiscMod.H1 (towerA S E n)),
      inflGQ S E n y ∈ selmerAt E n ↔ y ∈ SelH1 S E h2 n) :
    SelmerLevelIso (kummerConds S E invv invR h2 ep hWc) E where
  Φ n := (selH1Equiv S E h2 ep invv invR hWc n).trans (selH1InflEquiv S E hM W hW h2 hgood hcond n)
  comm n x := by
    apply Subtype.ext
    change inflGQ S E (n + 1) (selH1Equiv S E h2 ep invv invR hWc (n + 1)
        (GSTower.selMap _ n x) : DiscMod.H1 _) =
      explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
        (torsionCoeffMono E (two_pow_dvd_two_pow_add n 1)) continuous_of_discreteTopology
        (inflGQ S E n (selH1Equiv S E h2 ep invv invR hWc n x : DiscMod.H1 _))
    rw [selH1Equiv_selMap, inflGQ_H1Map_towerI]

/-- **The local conditions match** (to be supplied by the local comparisons): an inflated class is
a genuine Selmer class exactly when it satisfies the Kummer conditions at the places of `S` and at
`∞`. -/
def SelmerLocalMatch : Prop :=
  ∀ n (y : DiscMod.H1 (towerA S E n)), inflGQ S E n y ∈ selmerAt E n ↔ y ∈ SelH1 S E h2 n

section Ell

open ZInQ.Contrib.CloudB3RC53

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  [(ellE ℓ h).IsElliptic]
  (hM' : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
  (ep' : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n) (hLvl : WeilLevelCompat _ _ ep')
  (h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS)

/-- The level comparison for the constituent, for every choice of invariant maps. -/
def selmerLevelIsoEll
    (hmatch : SelmerLocalMatch (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U)) :
    ∀ invv invR, SelmerLevelIso (kummerCondsEll hℓ hNp hh U hM' ep' hLvl invv invR) (ellE ℓ h) :=
  fun invv invR => selmerLevelIsoKummer (ellS N h U) (ellE ℓ h) hM' (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) (hgood_ell hℓ hNp hh U) ep' invv invR
    (weilTowerCompat_of_levelCompat _ _ invv invR hM' (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h)
      (two_mem_ellS hNp.ne_zero h U) (hgood_ell hℓ hNp hh U) ep' hLvl) hmatch

/-- **`KummerShaBridge` from corank zero and the local match.** -/
theorem kummerShaBridge_of_match
    (hmatch : SelmerLocalMatch (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U))
    (hcz : CorankZero (Ecurve ℓ) h) : KummerShaBridge hℓ hNp hh U hM' ep' hLvl h1 :=
  kummerShaBridge_of_corankZero hℓ hNp hh U hM' ep' hLvl h1
    (selmerLevelIsoEll hℓ hNp hh U hM' ep' hLvl hmatch) hcz

/-- **`fin₂` from corank zero and the local match.** -/
theorem fin₂_of_match
    (hmatch : SelmerLocalMatch (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U))
    (hcz : CorankZero (Ecurve ℓ) h) :
    ∀ invv invR, Finite ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysSd h1 (μS_fin _)
      (kummerCondsEll hℓ hNp hh U hM' ep' hLvl invv invR)).L :=
  fin₂_of_corankZero hℓ hNp hh U hM' ep' hLvl h1
    (selmerLevelIsoEll hℓ hNp hh U hM' ep' hLvl hmatch) hcz

end Ell

end ZInQ.Contrib.GaloisPT
