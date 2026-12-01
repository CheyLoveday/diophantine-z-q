import ZInQKernel.Contrib.OneProof.GaloisCentralEllFinal
import ZInQKernel.Contrib.OneProof.GaloisCentralFinal
import ZInQKernel.Contrib.OneProof.GaloisConcreteIncl
import ZInQKernel.Contrib.OneProof.GaloisConcreteFacts

/-! # The compact Selmer group is torsion at corank zero

Let `S` be a finite set of primes with `2 ∈ S`, `E/ℚ` elliptic with the hypotheses of Milne's
Proposition 8.1, `A n = E[2ⁿ](K_S)` and `M = lim_n H¹(G_S, A n)` (transitions induced by
multiplication by `2`). Write `m_n ∈ Ext¹(ℤ, A n)` for the components of `m ∈ M`.

**Main theorem** (`compactSelmerTorsion_of_corankZero`). If `corank_{ℤ₂} Sel_{2^∞}(E/ℚ) = 0`, every
`m ∈ M` whose restriction to `v₂ = 2` lies in `K₂` (compatible families of local Kummer classes) is
torsion. The proof:

1. *Each `m_n` is a Selmer class.* At `v₂` this is `mem_K₂`. At a finite `v ≠ v₂` and at `ℝ` the
   components of the compatible family `loc m` are Kummer classes (`comp_mem_kummer`,
   `compR_mem_kummer`: `lim_n H¹_v(n)/K_v(n) = 0`, from Milne's Lemma 3.3 in printed form and
   Remark 3.7). Hence `y_n = ext1Equiv m_n ∈ SelH1 n` (`mem_SelH1_iff`), and its inflation
   `σ_n y_n ∈ H¹(G_ℚ, E[2ⁿ])` is a genuine Selmer class (`inflGQ_mem_selmerAt_iff`).
2. *A uniform multiplier.* `Sel_{2^∞}(E/ℚ)` is finite at corank zero, of order `c₁`, so the image
   of `c₁ σ_n y_n` in `H¹(G_ℚ, E[2^∞])` vanishes. Then the image of `c₁ σ_n y_n` in
   `H¹(G_ℚ, E[2^{k+n}])` vanishes for some `k` (`exists_torsionCoeffMono_eq_zero`: if
   `z(σ) = σT − T` with `2^k T = 0`, the image of `z` is the coboundary of `T`). Inflation commutes
   with the inclusions (`inflGQ_H1Map_towerInclLe`) and is injective, so `c₁ m_n` lies in the kernel
   of `ι_* : Ext¹(ℤ, A n) → Ext¹(ℤ, A (k+n))`.
3. *The kernel bound.* That kernel is the image of the connecting map from `H⁰(G_S, A k)`, whose
   order is at most a bound `B` independent of `k` (`H0_card_bound`), so it is killed by `2^B`
   (`TowerIncl.two_pow_nsmul_eq_zero_of_extMap_ι`).

Hence `(2^B c₁) m_n = 0` for every `n`, i.e. `(2^B c₁) • m = 0`, and `m` is torsion.
`compactSelmerTorsion_ell_of_corankZero` is the statement for the constituent `E_ℓ^{(h)}` with
`CorankZero (Ecurve ℓ) h`.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even WeierstrassCurve
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.GaloisPT.ShaBridge ZInQ.Contrib.CloudB3RC53
  TauCeti TauCeti.ContCohomology

/-- **The printed Lemma 3.3 gives the consumed form `MilneADT_I_3_3`**: a finite-index subgroup
isomorphic to `ℤ_p¹`, with `ℤ_p` a domain of characteristic zero. -/
theorem milneADT_I_3_3_of_printed (p : ℕ) [Fact p.Prime] (hpr : MilneADT_I_3_3_printed p) :
    MilneADT_I_3_3 p := fun W hW => by
  obtain ⟨U, hU, he⟩ := hpr W hW
  exact ⟨U, 1, ℤ_[p], inferInstance, inferInstance, inferInstance, hU, he⟩

/-! ## The kernel of `ι_*` on `H¹` -/

namespace GSTower.TowerIncl

variable {D : GSData} {T : GSTower D} (I : T.TowerIncl) (h1 : D.FiniteCohGS)

include h1 in
/-- **The kernel of `ι_* : H¹(G, A n) → H¹(G, A (k+n))` is killed by `2^B`** when
`|H⁰(G, A j)| ≤ B` for all `j`: by the long exact sequence of `0 → A n → A (k+n) → A k → 0`, the
kernel is the image of the connecting map `δ` from the finite `2`-group `H⁰(G, A k)`, which is
killed by `2^B`. -/
theorem two_pow_nsmul_eq_zero_of_extMap_ι {B : ℕ} (hB : ∀ j, Nat.card (D.H 0 (T.A j)) ≤ B)
    (n k : ℕ) (x : D.H 1 (T.A n)) (hx : extMap (trivialZDisc D.G) 1 (I.ι n k) x = 0) :
    (2 ^ B : ℕ) • x = 0 := by
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (hS := I.shortExact n k) (x₁ := x)
    (hx₁ := hx) (hn₀ := zero_add 1)
  have : Finite (D.H 0 (T.A k)) := h1 _ (T.hA k) 0
  have hk := nsmul_two_pow_eq_zero_of_card_le (E := D.H 0 (T.A k)) (T.ext_kill_G k 0) (hB k) x₃
  have hδ : I.δ n k x₃ = x := (I.δ_apply n k x₃).trans hx₃
  rw [← hδ, ← map_nsmul, hk, map_zero]

end GSTower.TowerIncl

/-! ## The genuine side -/

section Genuine

variable (E : WeierstrassCurve ℚ)

/-- **A class of `H¹(G_ℚ, E[2ⁿ])` that dies in `H¹(G_ℚ, E[2^∞])` dies in some
`H¹(G_ℚ, E[2^{k+n}])`**: if `z(σ) = σT − T` with `T ∈ E[2^∞]` and `2^k T = 0`, then
`T ∈ E[2^{k+n}]` and the image of `z` is the coboundary of `T`. -/
theorem exists_torsionCoeffMono_eq_zero {n : ℕ}
    (x : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)))
    (hx : explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)) (torsionToTwoPower E n)
      continuous_of_discreteTopology x = 0) :
    ∃ k : ℕ, explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
      (torsionCoeffMono E (pow_dvd_pow 2 (Nat.le_add_left n k))) continuous_of_discreteTopology
        x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨T, hT⟩ := hx
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp T.2
    have hTk : 2 ^ (k + n) • (T : E.PointCoeff) = 0 := by
      rw [add_comm, pow_add, mul_smul, hk, smul_zero]
    refine ⟨k, ?_⟩
    rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨⟨(T : E.PointCoeff), AddSubgroup.torsionBy.nsmul_iff.2 hTk⟩, fun σ => Subtype.ext ?_⟩
    have hσ := congrArg (fun S : TwoPowerCoeff E => (S : E.PointCoeff)) (hT σ)
    simp only [AddSubgroup.coe_sub, coe_smul_twoPowerCoeff] at hσ
    simp only [AddSubgroup.coe_sub, WeierstrassCurve.coe_smul_torsionCoeff]
    exact hσ

variable (S : Finset ℕ)

/-- **Inflation commutes with the inclusions** `E[2ⁿ] ⊆ E[2ᵐ]` (`n ≤ m`). -/
theorem inflGQ_H1Map_towerInclLe {n m : ℕ} (h : n ≤ m) (hd : 2 ^ n ∣ 2 ^ m)
    (y : DiscMod.H1 (towerA S E n)) :
    inflGQ S E m (DiscMod.H1Map (towerInclLe S E h) y) =
      explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
        (torsionCoeffMono E hd) continuous_of_discreteTopology (inflGQ S E n y) := by
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    rw [DiscMod.H1Map, explicitCoeff1_mk, inflGQ_mk, inflGQ_mk, explicitCoeff1_mk]
    rfl

end Genuine

/-! ## The main theorem -/

section Main

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (hM : MilneEC2Prop81C E S) (Wm : WeierstrassCurve ℤ)
  (hW : Wm.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (h1 : (gsDataS S invv invR).FiniteCohGS) (hloc : (gsDataS S invv invR).FiniteCohLocal)
  (ep : ∀ n, WeilPairingData S E n)

include hM hW hgood in
/-- **The compact Selmer group is torsion at corank zero.** For `m ∈ M = lim_n H¹(G_S, E[2ⁿ](K_S))`
whose restriction to `v₂ = 2` is a compatible family of local Kummer classes (`∈ K₂`), and
`corank_{ℤ₂} Sel_{2^∞}(E/ℚ) = 0`, `m` is torsion (module docstring). The Weil family enters only
through the self-annihilation `hSA`; the compatibility `_hWc` is not needed. -/
theorem compactSelmerTorsion_of_corankZero (_hWc : WeilTowerCompat S E invv invR ep)
    (hSA : KummerSelfAnnihilating S E h2 ep invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : Z2Corank (selmerTwoPower E) 0) :
    ∀ m, (resv S E invv invR hloc h1 (placeTwo S h2)).lim m ∈ K₂ S E invv invR hloc h2 →
      m ∈ Submodule.torsion ℤ_[2] ((gsTowerS S E invv invR).sysH 1 h1).L := by
  intro m hm
  let mn : ∀ n, Ext.{0} (trivialZDisc (GS S)) (towerA S E n) 1 := fun n =>
    (gsTowerS S E invv invR).ev h1 1 m n
  let y : ∀ n, DiscMod.H1 (towerA S E n) := fun n => ext1Equiv (GS S) (towerA S E n) (mn n)
  have hy : ∀ n, h1Ext (towerA S E n) (y n) = mn n := fun n =>
    (ext1Equiv_symm_apply (towerA S E n) (y n)).symm.trans
      ((ext1Equiv (GS S) (towerA S E n)).symm_apply_apply (mn n))
  -- Step 1: each component is a Selmer class.
  have hL3 : ∀ v : placesS S, MilneADT_I_3_3_odd v.1 := fun v =>
    odd_of_printed v.1 (hpr ⟨v.1, v.2.2⟩)
  have hsel : ∀ n, y n ∈ SelH1 S E h2 n := by
    intro n
    rw [mem_SelH1_iff, hy n]
    refine ⟨fun v => ?_, ?_⟩
    · by_cases hv : v = placeTwo S h2
      · subst hv
        exact (mem_K₂ S E invv invR hloc h2 _).mp hm n
      · exact comp_mem_kummer S E invv invR hloc h2 hM Wm hW hgood ep hSA hL3
          (((gsTowerS S E invv invR).locG h1 hloc (finiteCohReal_S S invv invR)).lim m) n v hv
    · exact compR_mem_kummer S E invv invR hloc h2 hM Wm hW hgood ep hSA (hLR)
        (((gsTowerS S E invv invR).locG h1 hloc (finiteCohReal_S S invv invR)).lim m) n
  have hgen : ∀ n, inflGQ S E n (y n) ∈ selmerAt E n := fun n =>
    (inflGQ_mem_selmerAt_iff S E Wm hW h2 hgood (fun p _ => hpr p) n (y n)).mpr (hsel n)
  -- Step 2: a uniform multiplier from the finiteness of `Sel_{2^∞}`.
  obtain ⟨hfin, -, -⟩ := natCard_selmerTwoPower_of_z2Corank_zero E hcz
  set c₁ := Nat.card (selmerTwoPower E) with hc₁
  have hc₁0 : c₁ ≠ 0 := Nat.card_pos.ne'
  have hker : ∀ n, explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
      (torsionToTwoPower E n) continuous_of_discreteTopology (inflGQ S E n (c₁ • y n)) = 0 := by
    intro n
    rw [map_nsmul, map_nsmul]
    exact congrArg Subtype.val
      (card_nsmul_eq_zero' (G := selmerTwoPower E) (x := selmerAtToTwoPower E n ⟨_, hgen n⟩))
  -- Step 3: the kernel bound.
  obtain ⟨B, hB⟩ := H0_card_bound S invv invR E h2 fun v =>
    milneADT_I_3_3_of_printed v.1 (hpr ⟨v.1, v.2.2⟩)
  have hkill : ∀ n, (2 ^ B : ℕ) • (c₁ • mn n) = 0 := by
    intro n
    obtain ⟨k, hk⟩ := exists_torsionCoeffMono_eq_zero E _ (hker n)
    have h0 : DiscMod.H1Map (towerInclLe S E (Nat.le_add_left n k)) (c₁ • y n) = 0 := by
      apply inflGQ_injective S E hM Wm hW h2 hgood (k + n)
      rw [inflGQ_H1Map_towerInclLe E S (Nat.le_add_left n k)
        (pow_dvd_pow 2 (Nat.le_add_left n k)), hk, map_zero]
    have h0' : extMap (trivialZDisc (GS S)) 1 (towerInclLe S E (Nat.le_add_left n k))
        (c₁ • mn n) = 0 := by
      rw [← hy n, ← map_nsmul, ← h1Ext_naturality, h0, map_zero]
    have e : (towerIncl_S S E invv invR hM Wm hW h2 hgood).ι n k =
        towerInclLe S E (Nat.le_add_left n k) :=
      gsTowerS_upOf_towerI S E invv invR n (k + n) (Nat.le_add_left n k)
    refine (towerIncl_S S E invv invR hM Wm hW h2 hgood).two_pow_nsmul_eq_zero_of_extMap_ι h1 hB
      n k _ ?_
    rw [e]
    exact h0'
  -- Conclusion.
  have hcm : (2 ^ B * c₁) • m = 0 := by
    apply Subtype.ext
    funext n
    change (2 ^ B * c₁) • mn n = 0
    rw [mul_smul]
    exact hkill n
  have hc0 : ((2 ^ B * c₁ : ℕ) : ℤ_[2]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hc₁0)
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨((2 ^ B * c₁ : ℕ) : ℤ_[2]), mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩
  change ((2 ^ B * c₁ : ℕ) : ℤ_[2]) • m = 0
  rw [Nat.cast_smul_eq_nsmul]
  exact hcm

end Main

/-! ## The constituent `E_ℓ^{(h)}` -/

section Ell

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  [(ellE ℓ h).IsElliptic]

include hℓ hh in
/-- **The compact Selmer group of the constituent is torsion at corank zero**: the main theorem
for `E = E_ℓ^{(h)}`, `S = act ∪ U ∪ fix`, with its integral model and `CorankZero (Ecurve ℓ) h`. -/
theorem compactSelmerTorsion_ell_of_corankZero
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (ellS N h U) invv invR).FiniteCohGS)
    (hloc : (gsDataS (ellS N h U) invv invR).FiniteCohLocal)
    (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n)
    (hWc : WeilTowerCompat (ellS N h U) (ellE ℓ h) invv invR ep)
    (hSA : KummerSelfAnnihilating (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep
      invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : CorankZero (Ecurve ℓ) h) :
    ∀ m, (resv (ellS N h U) (ellE ℓ h) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero h U))).lim m ∈
        K₂ (ellS N h U) (ellE ℓ h) invv invR hloc (two_mem_ellS hNp.ne_zero h U) →
      m ∈ Submodule.torsion ℤ_[2] ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysH 1 h1).L :=
  compactSelmerTorsion_of_corankZero (ellS N h U) (ellE ℓ h) hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) (hgood_ell hℓ hNp hh U) invv invR h1 hloc
    ep hWc hSA hpr hLR hcz

end Ell

end ZInQ.Contrib.GaloisPT
