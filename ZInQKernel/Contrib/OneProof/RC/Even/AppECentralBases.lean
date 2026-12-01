import ZInQKernel.Contrib.OneProof.RC.Even.AppECentralRank
import ZInQKernel.Contrib.OneProof.RC.Even.AppECentralHThree
import ZInQKernel.Contrib.OneProof.RC.Even.AppEGlobalEulerChar
import ZInQKernel.Contrib.OneProof.GaloisSixTermHypW
import ZInQKernel.Contrib.OneProof.GaloisTpRealEll

/-! # Bases of the central limits of the constituent `E_ℓ^{(h)}`

For the canonical central length input `C = hS.toHyp.C` of `E = E_ℓ^{(h)}` over `G_S`
(`S = ellS N h U`):

* `M = lim H¹(G_S, E[2ⁿ])` is finitely generated of rank one (`cb_M_rank`), from the Kummer
  sequences (`AppECentralKummer`, `AppECentralRank`), finiteness of `lim H²` (Poitou–Tate data),
  `H³(G_S, E[2ⁿ])` killed by `2` (NSW (8.6.10)(ii), `AppECentralHThree`), the bound on
  `#H⁰(G_S, E[2ⁿ])`, and the global Euler characteristic formula (`GlobalEulerCharQ`, NSW (8.7.4)) with
  `#E[2ⁿ] = 4ⁿ` and `#H⁰(G_ℝ, E[2ⁿ⁺¹]) = 2ⁿ⁺²`;
* `P = H¹(C⁺)` has rank two along `0 → T⁺ → P → ker ρ → 0` when `T⁺ ≅ ℤ_[2]` (`cb_P_rank`);
* hence the bases of the specification (`centralLength_bases_of`): a generator `t₀` of `T⁺`
  (input), `e₁, e₂` spanning `P` modulo torsion with the determinant form `Dv`, and a generator of
  `M` modulo torsion.

The real-place inputs (`T⁺ ≅ ℤ_[2]` with a generator, and `#H⁰(G_ℝ, E[2ⁿ⁺¹]) = 2ⁿ⁺²`) are
hypotheses of `centralLength_bases_of`; the specification-name wrapper `centralLength_bases`
discharges them by `EllSixTermHypW.tp_equiv` and `EllSixTermHypW.natCard_HR0`.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE Submodule

noncomputable section

namespace ZInQ.Contrib.GaloisPT

namespace EllSixTermHyp

variable {ℓ N : ℕ} {hNp : EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory AddCommGrpCat] (H : EllSixTermHyp (h := h) hNp U)

include H in
/-- The primes of `ellS N h U`. -/
lemma cb_ellS_prime : ∀ p ∈ ellS N h U, p.Prime := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    · exact H.hU p hp
  · exact Nat.prime_of_mem_primeFactors hp

/-- The limit-level facts of the concrete tower at the chosen witness. -/
theorem cb_limitFacts : (gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).LimitFacts H.h1' H.hloc'
    (finiteCohReal_S (ellS N h U) H.invv H.invR) (μS_fin _) H.LC :=
  limitFactsE (ellS N h U) H.invv H.invR (ellE ℓ h) H.hM (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h)
    (two_mem_ellS hNp.ne_zero h U) H.hgood H.hM3 H.hWP H.h1' H.hloc' H.joint.1 H.LC H.fin₂

/-- `lim H²(G_S, E[2ⁿ])` is finite (Poitou–Tate data). -/
theorem cb_finite_H2 :
    Finite ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysH 2 H.h1').L := by
  have := gsDataS_compact (ellS N h U) H.invv H.invR
  have := gsDataS_t2 (ellS N h U) H.invv H.invR
  have := gsDataS_td (ellS N h U) H.invv H.invR
  exact PTLimitData.finite_X₃ ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).ptLevels H.h1'
    H.hloc' (finiteCohReal_S (ellS N h U) H.invv H.invR) (μS_fin _) H.LC H.e H.he H.joint.2.1
    ⟨2, two_mem_ellS hNp.ne_zero h U, Nat.prime_two⟩ (H.joint.1 _) H.cb_limitFacts).toLimit

/-- **`M = lim H¹(G_S, E[2ⁿ])` is finitely generated of rank one.** -/
theorem cb_M_rank (hNSW : NSW8610iiZ (ellS N h U)) (hχ : GlobalEulerCharQ (ellS N h U))
    (hR0 : ∀ n, Nat.card ((gsDataS (ellS N h U) H.invv H.invR).HR 0
      ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A (n + 1))) = 2 ^ (n + 2)) :
    Module.Finite ℤ_[2] H.C.M ∧ Module.finrank ℤ_[2] (H.C.M ⧸ torsion ℤ_[2] H.C.M) = 1 := by
  have h2 : 2 ∈ ellS N h U := two_mem_ellS hNp.ne_zero h U
  let I := towerIncl_S (ellS N h U) (ellE ℓ h) H.invv H.invR H.hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) h2 H.hgood
  have hF := H.cb_limitFacts
  have : Finite (torsion ℤ_[2]
    ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysH 1 H.h1').L) := hF.finTors
  have : Finite ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).sysH 2 H.h1').L :=
    H.cb_finite_H2
  obtain ⟨B, hB⟩ := H0_card_bound (ellS N h U) H.invv H.invR (ellE ℓ h) h2 H.hM3
  have hkill3 := towerA_two_nsmul_H3 (ellS N h U) (ellE ℓ h) H.invv H.invR H.hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) h2 H.hgood hNSW
  have hχ' : ∀ k, Nat.card ((gsDataS (ellS N h U) H.invv H.invR).H 1
      ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A (k + 1))) =
      Nat.card ((gsDataS (ellS N h U) H.invv H.invR).H 0
        ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A (k + 1))) *
      Nat.card ((gsDataS (ellS N h U) H.invv H.invR).H 2
        ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A (k + 1))) * 2 ^ k := by
    intro k
    have hx := @hχ H.cb_ellS_prime h2 (gsDataS (ellS N h U) H.invv H.invR).hextR
      ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A (k + 1))
      ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).hA (k + 1))
    have hA := natCard_towerA (ellS N h U) (ellE ℓ h) H.hM (ecurveTwistZ ℓ h)
      (ecurveTwistZ_map ℓ h) h2 H.hgood (k + 1)
    have hR := hR0 k
    change _ * _ * Nat.card (towerA (ellS N h U) (ellE ℓ h) (k + 1)).obj.V = _ * _ at hx
    rw [hA] at hx
    change _ = _ * Nat.card ((gsDataS (ellS N h U) H.invv H.invR).HR 0
      ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A (k + 1))) at hx
    rw [hR] at hx
    have e4 : (4 : ℕ) ^ (k + 1) = 2 ^ k * 2 ^ (k + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [e4, ← mul_assoc] at hx
    exact (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hx).symm
  exact I.cb_finrank_H1_eq_one H.h1' hkill3 hB hχ'

/-- **`P / P_tors` has rank two** when `T⁺ ≅ ℤ_[2]`. -/
theorem cb_P_rank (hNSW : NSW8610iiZ (ellS N h U)) (hχ : GlobalEulerCharQ (ellS N h U))
    (hR0 : ∀ n, Nat.card ((gsDataS (ellS N h U) H.invv H.invR).HR 0
      ((gsTowerS (ellS N h U) (ellE ℓ h) H.invv H.invR).A (n + 1))) = 2 ^ (n + 2))
    (eT : H.C.Tp ≃ₗ[ℤ_[2]] ℤ_[2]) :
    Module.Finite ℤ_[2] H.C.P ∧ Module.finrank ℤ_[2] (H.C.P ⧸ torsion ℤ_[2] H.C.P) = 2 := by
  obtain ⟨hMf, hM1⟩ := H.cb_M_rank hNSW hχ hR0
  have hF := H.cb_limitFacts
  have : Finite H.C.HR1 := hF.finHR
  exact cb_finrank_two H.C.ρ H.C.a H.C.π H.C.exa (LinearMap.exact_iff.mp H.C.exaπ).symm H.C.exπ eT
    hM1

end EllSixTermHyp

variable {ℓ N : ℕ} {hNp : EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory AddCommGrpCat]

/-- **The bases of the central limits** (specification shape), from the real-place inputs: a
generator `t₀` of `T⁺` with `T⁺ ≅ ℤ_[2]`, and `#H⁰(G_ℝ, E[2ⁿ⁺¹]) = 2ⁿ⁺²`; together with
NSW (8.6.10)(ii) and the global Euler characteristic formula (NSW (8.7.4)) for `S = ellS N h U`. -/
theorem centralLength_bases_of (hS : EllSixTermHypW hNp U) (hNSW : NSW8610iiZ (ellS N h U))
    (hχ : GlobalEulerCharQ (ellS N h U))
    (hTp : ∃ t₀ : hS.toHyp.C.Tp, ℤ_[2] ∙ t₀ = ⊤ ∧ ∃ e : hS.toHyp.C.Tp ≃ₗ[ℤ_[2]] ℤ_[2], e t₀ = 1)
    (hR0 : ∀ n, Nat.card ((gsDataS (ellS N h U) hS.toHyp.invv hS.toHyp.invR).HR 0
      ((gsTowerS (ellS N h U) (ellE ℓ h) hS.toHyp.invv hS.toHyp.invR).A (n + 1))) = 2 ^ (n + 2)) :
    let C := hS.toHyp.C
    (∃ t₀ : C.Tp, ℤ_[2] ∙ t₀ = ⊤) ∧
    (∃ e₁ e₂ : C.P, (∀ v : C.P, ∃ c₁ c₂ : ℤ_[2],
        v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P) ∧
      ∃ Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2], (∀ v, Dv v v = 0) ∧
        (∀ v w, v ∈ Submodule.torsion ℤ_[2] C.P → Dv v w = 0) ∧ Dv e₁ e₂ = 1) ∧
    (∃ g : C.M, ∀ y : C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] C.M) := by
  intro C
  obtain ⟨t₀, ht₀, eT, -⟩ := hTp
  obtain ⟨hMf, hM1⟩ := hS.toHyp.cb_M_rank hNSW hχ hR0
  obtain ⟨hPf, hP2⟩ := hS.toHyp.cb_P_rank hNSW hχ hR0 eT
  exact ⟨⟨t₀, ht₀⟩, cb_exists_basis_two hP2, cb_exists_gen hM1⟩

/-- **The bases of the central limits** (specification shape): the real-place inputs come from
`EllSixTermHypW.tp_equiv` and `EllSixTermHypW.natCard_HR0` (under Milne's Proposition 8.1,
`MilneEC2Prop81All`), the remaining inputs are NSW (8.6.10)(ii) and the global Euler
characteristic formula for `S = ellS N h U`. -/
theorem centralLength_bases (hS : EllSixTermHypW (h := h) hNp U) (hM81 : MilneEC2Prop81All)
    (hNSW : NSW8610iiZ (ellS N h U)) (hχ : GlobalEulerCharQ (ellS N h U)) :
    let C := hS.toHyp.C
    (∃ t₀ : C.Tp, ℤ_[2] ∙ t₀ = ⊤) ∧
    (∃ e₁ e₂ : C.P, (∀ v : C.P, ∃ c₁ c₂ : ℤ_[2],
        v - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] C.P) ∧
      ∃ Dv : C.P →ₗ[ℤ_[2]] C.P →ₗ[ℤ_[2]] ℤ_[2], (∀ v, Dv v v = 0) ∧
        (∀ v w, v ∈ Submodule.torsion ℤ_[2] C.P → Dv v w = 0) ∧ Dv e₁ e₂ = 1) ∧
    (∃ g : C.M, ∀ y : C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] C.M) :=
  centralLength_bases_of hS hNSW hχ (hS.tp_equiv hM81) fun n => hS.natCard_HR0 hM81 _ _ n

end ZInQ.Contrib.GaloisPT
