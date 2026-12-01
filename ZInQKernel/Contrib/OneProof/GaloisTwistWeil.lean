import ZInQKernel.Contrib.OneProof.GaloisTpRealFields

/-! # Weil pairing data of the twist from that of `E_ℓ`

For the twist data `T : TwistData S ℓ h` (lane (c)'s `ψ n : E_ℓ[2ⁿ] ≃ E_h[2ⁿ]`, Galois-equivariant up
to the sign of the quadratic character), a Weil pairing datum of `E_ℓ` gives one of `E_h` by
`e_h(x, y) := e(ψ⁻¹ x, ψ⁻¹ y)` (`twistWP`): the sign `±1` cancels in the pairing. Level compatibility
(`twistWP_levelCompat`) and alternation (`twistWP_alternating`) transport, since `ψ` commutes with the
transitions (multiplication by `2`).
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53 TpReal

namespace TpReal.TwistData

variable {S : Finset ℕ} {ℓ : ℕ} {h : ℤ} [(Ecurve ℓ).IsElliptic] [(ellE ℓ h).IsElliptic]
  (T : TwistData S ℓ h)

attribute [local instance 2000] ksDecEq

/-- The pairing of the twist obtained from a pairing of `E_ℓ` through `ψ⁻¹`. -/
def twistPair (n : ℕ) (ep : WeilPairingData S (Ecurve ℓ) n) :
    Lvl S (ellE ℓ h) n →+ Lvl S (ellE ℓ h) n →+ ↑(μS S).obj.V :=
  (ep.1.comp (T.ψ n).symm.toAddMonoidHom).compl₂ (T.ψ n).symm.toAddMonoidHom

theorem twistPair_apply (n : ℕ) (ep : WeilPairingData S (Ecurve ℓ) n) (x y : Lvl S (ellE ℓ h) n) :
    T.twistPair n ep x y = ep.1 ((T.ψ n).symm x) ((T.ψ n).symm y) := rfl

theorem twistPair_bijective (n : ℕ) (ep : WeilPairingData S (Ecurve ℓ) n) :
    Function.Bijective (T.twistPair n ep) := by
  obtain ⟨hinj, hsurj⟩ := ep.2.1
  refine ⟨fun x x' hxx => (T.ψ n).symm.injective
      (hinj (AddMonoidHom.ext fun (a : Lvl S (Ecurve ℓ) n) => ?_)), fun f => ?_⟩
  · have h1 := DFunLike.congr_fun hxx (T.ψ n a)
    rw [twistPair_apply, twistPair_apply, AddEquiv.symm_apply_apply] at h1
    exact h1
  · obtain ⟨a, ha⟩ := hsurj (f.comp (T.ψ n).toAddMonoidHom)
    refine ⟨T.ψ n a, AddMonoidHom.ext fun y => ?_⟩
    have h2 := DFunLike.congr_fun ha ((T.ψ n).symm y)
    rw [twistPair_apply]
    exact (congrArg (fun z => ep.1 z ((T.ψ n).symm y)) ((T.ψ n).symm_apply_apply a)).trans
      (h2.trans (congrArg f ((T.ψ n).apply_symm_apply y)))

theorem ψ_symm_galois_one (n : ℕ) (τ : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ))
    (hτ : quadChar T.s T.hs T.hs0 τ = 1) (x : Lvl S (ellE ℓ h) n) :
    (T.ψ n).symm (ksGalTors S (ellE ℓ h) n (resKS S τ) x) =
      ksGalTors S (Ecurve ℓ) n (resKS S τ) ((T.ψ n).symm x) := by
  have h1 := T.ψ_galois_one n τ hτ ((T.ψ n).symm x)
  rw [AddEquiv.apply_symm_apply] at h1
  rw [h1, AddEquiv.symm_apply_apply]

theorem ψ_symm_galois_neg (n : ℕ) (τ : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ))
    (hτ : quadChar T.s T.hs T.hs0 τ = -1) (x : Lvl S (ellE ℓ h) n) :
    (T.ψ n).symm (ksGalTors S (ellE ℓ h) n (resKS S τ) x) =
      -ksGalTors S (Ecurve ℓ) n (resKS S τ) ((T.ψ n).symm x) := by
  have h1 := T.ψ_galois_neg n τ hτ ((T.ψ n).symm x)
  rw [AddEquiv.apply_symm_apply] at h1
  rw [h1, AddEquiv.symm_apply_apply]

/-- **The Weil pairing data of the twist from that of `E_ℓ`.** -/
def twistWP (n : ℕ) (ep : WeilPairingData S (Ecurve ℓ) n) : WeilPairingData S (ellE ℓ h) n :=
  ⟨T.twistPair n ep, T.twistPair_bijective n ep, fun g x y => by
    obtain ⟨τ, rfl⟩ := surjective_resKS S g
    have key := ep.2.2 (resKS S τ) ((T.ψ n).symm x) ((T.ψ n).symm y)
    rcases Int.units_eq_one_or (quadChar T.s T.hs T.hs0 τ) with hτ | hτ
    · exact (congrArg₂ (fun a b => ep.1 a b) (T.ψ_symm_galois_one n τ hτ x)
        (T.ψ_symm_galois_one n τ hτ y)).trans key
    · exact ((congrArg₂ (fun a b => ep.1 a b) (T.ψ_symm_galois_neg n τ hτ x)
        (T.ψ_symm_galois_neg n τ hτ y)).trans (pair_neg_neg ep.1 _ _)).trans key⟩

theorem twistWP_apply (n : ℕ) (ep : WeilPairingData S (Ecurve ℓ) n) (x y : Lvl S (ellE ℓ h) n) :
    (T.twistWP n ep).1 x y = ep.1 ((T.ψ n).symm x) ((T.ψ n).symm y) := rfl

/-- **Level compatibility transports.** -/
theorem twistWP_levelCompat (n : ℕ) (ep₁ : WeilPairingData S (Ecurve ℓ) (n + 1))
    (ep₀ : WeilPairingData S (Ecurve ℓ) n)
    (hc : ∀ a a' : Lvl S (Ecurve ℓ) (n + 1), 2 • ep₁.1 a a' =
      ep₀.1 (towerMap S (Ecurve ℓ) (towerU S (Ecurve ℓ) n) a)
        (towerMap S (Ecurve ℓ) (towerU S (Ecurve ℓ) n) a'))
    (a a' : Lvl S (ellE ℓ h) (n + 1)) :
    2 • (T.twistWP (n + 1) ep₁).1 a a' =
      (T.twistWP n ep₀).1 (towerMap S (ellE ℓ h) (towerU S (ellE ℓ h) n) a)
        (towerMap S (ellE ℓ h) (towerU S (ellE ℓ h) n) a') := by
  rw [twistWP_apply, twistWP_apply, T.ψ_symm_trans, T.ψ_symm_trans]
  exact hc _ _

/-- **Alternation transports.** -/
theorem twistWP_alternating (n : ℕ) (ep : WeilPairingData S (Ecurve ℓ) n)
    (halt : ∀ a : Lvl S (Ecurve ℓ) n, ep.1 a a = 0) (a : Lvl S (ellE ℓ h) n) :
    (T.twistWP n ep).1 a a = 0 := by
  rw [twistWP_apply]
  exact halt _

end TpReal.TwistData

namespace TpReal

attribute [local instance 2000] ksDecEq

/-- **Alternation from skew-symmetry and level compatibility** (Milne AV Lemma 16.1 and
Prop. 16.6): for `a = 2b`, `e_n(a, a) = 2 • e_{n+1}(b, b)`, and skew-symmetry makes
`e_{n+1}(b, b)` its own negative. -/
theorem alternating_of_skew_levelCompat {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (n : ℕ) (hsurj : Function.Surjective (towerMap S E (towerU S E n)))
    (ep₁ : WeilPairingData S E (n + 1)) (ep₀ : WeilPairingData S E n)
    (hc : ∀ a a' : Lvl S E (n + 1), 2 • ep₁.1 a a' =
      ep₀.1 (towerMap S E (towerU S E n) a) (towerMap S E (towerU S E n) a'))
    (hskew : ∀ a b : Lvl S E (n + 1), ep₁.1 a b = -ep₁.1 b a) (a : Lvl S E n) :
    ep₀.1 a a = 0 := by
  obtain ⟨b, rfl⟩ := hsurj a
  rw [← hc b b, two_nsmul]
  nth_rewrite 2 [hskew b b]
  exact add_neg_cancel _

end TpReal

end ZInQ.Contrib.GaloisPT
