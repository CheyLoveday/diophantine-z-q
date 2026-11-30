import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigmaSq
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9TwistWrap

/-! # The σ₀ identification: `H^{1,2}(P ⊗_{σ₀} ℤ₂) ≃ₗ[ℤ₂]` the six-term limits (E9's `eP`, `eH2`)

For any root `s` of `h_x` (the comparison is at that root; the six-term consumer passes its own root) and any tower model `Mo` of `E_ℓ` (lane (c)'s `TowerModel (ellTowerData …)`, `P = twoTermComplex Mo.DA`) and a constituent
`x`, with `σ₀ = centralSpec x` (`= towCentral x` by definition):

* **`sigmaE1`**: `(baseChangeComplex σ₀ P).homology 1 ≃ₗ[ℤ_[2]] ((gsTowerS S (ellE ℓ (fam.h x)) invv invR).sysQ 0 h1 h3).L`;
* **`sigmaE2`**: `(baseChangeComplex σ₀ P).homology 2 ≃ₗ[ℤ_[2]] ((gsTowerS …).sysQ 1 h1 h3).L`.

These are the six-term lane's `C.P` / `C.H2p` (`EllSixTermHyp.CK_P`, `CK_H2p`) at `S = k16S (ellFamilyM ℓ fam)`, so they
give `CentralAt`'s `eP` / `eH2` (with the witness's `eP`/`eH`). Each is lane (c)'s S (`towSigmaLimH1/2`), then lane (b)'s
coefficient bridge (`towTwLimEquiv`: `T_k(χ_x) ≅ E^{(h_x)}[2^{k+1}]`, index shift), then `sysQPosEquiv` (checkpoint 4).
`ℤ₂`-linearity (`sigmaAdd1_smul`, `sigmaAdd2_smul`) uses lane (c)'s level semilinearity (`towSigmaLimH1Lvl_smul`) and
the 2-power torsion of the levels (`e9ToZModPowValNsmulCongr`).
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.MilneII29Printed

namespace ZInQ.Manuscript.RC.Even.AppE

section Generic

theorem e9ZmodSmulEqValNsmul {m : ℕ} [NeZero m] {M : Type*} [AddCommGroup M] [Module (ZMod m) M]
    (a : ZMod m) (z : M) : a • z = a.val • z := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_zmod_val]

theorem e9NsmulCongrOfPow {M : Type*} [AddCommGroup M] {w : M} {c : ℕ} (hw : c • w = 0) {a b : ℕ}
    (h : (a : ZMod c) = b) : a • w = b • w := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have e : ∀ q : ℕ, (c * q) • w = 0 := fun q => by rw [mul_comm, mul_nsmul', hw, nsmul_zero]
  rw [← Nat.mod_add_div a c, ← Nat.mod_add_div b c, add_nsmul, add_nsmul, e, e, h]

theorem e9ToZModPowValNsmulCongr {M : Type*} [AddCommGroup M] {w : M} {a b : ℕ}
    (ha : (2 ^ a : ℕ) • w = 0) (hb : (2 ^ b : ℕ) • w = 0) (r : ℤ_[2]) :
    (PadicInt.toZModPow a r).val • w = (PadicInt.toZModPow b r).val • w := by
  rcases le_total a b with hab | hab
  · refine e9NsmulCongrOfPow ha ?_
    rw [ZMod.natCast_zmod_val, ZMod.natCast_val, PadicInt.cast_toZModPow a b hab r]
  · refine (e9NsmulCongrOfPow hb ?_).symm
    rw [ZMod.natCast_zmod_val, ZMod.natCast_val, PadicInt.cast_toZModPow b a hab r]


theorem e9TwoPowModuleSmul (G : Type) [AddCommGroup G] (n : ℕ) (h : ∀ x : G, 2 ^ n • x = 0) (r : ℤ_[2]) (x : G) :
    @HSMul.hSMul ℤ_[2] G G (@instHSMul _ _ (twoPowModule G n h).toSMul) r x = (PadicInt.toZModPow n r).val • x := by
  let _ : Module (ZMod (2 ^ n)) G := AddCommGroup.zmodModule h
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  change (PadicInt.toZModPow n r) • x = _
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ n)), ZMod.natCast_zmod_val]

theorem e9FinSysMdSmul (S : FinSys) (n : ℕ) (r : ℤ_[2]) (v : S.X n) :
    @HSMul.hSMul ℤ_[2] (S.X n) (S.X n) (@instHSMul _ _ (S.md n).toSMul) r v =
      (PadicInt.toZModPow (S.k n) r).val • v :=
  e9TwoPowModuleSmul (S.X n) (S.k n) (S.hk n) r v

end Generic

section Sigma

attribute [local instance] gsDataS_compact gsDataS_t2 gsDataS_td

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
  (x : Fin fam.b → ZMod 2) (s : Qbar) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qbar)) (hs0 : s ≠ 0)
  (Mo : TowerModel (ellTowerData ℓ fam hℓ hM W hW hgood)) (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
  (invv : ∀ v : placesS (k16S (ellFamilyM ℓ fam)),
    CategoryTheory.Abelian.Ext.{0} (trivialZDisc (GvS (k16S (ellFamilyM ℓ fam)) v))
      ((pullbackDisc (φvS (k16S (ellFamilyM ℓ fam)) v)).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  (invR : CategoryTheory.Abelian.Ext.{0} (trivialZDisc (HrealS (k16S (ellFamilyM ℓ fam))))
    ((pullbackDisc (subgroupIncl (HrealS (k16S (ellFamilyM ℓ fam))))).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  [(ellE ℓ (fam.h x)).IsElliptic]
  (h1 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohGS)
  (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal)

/-- The additive σ₀ comparison in degree `1`. -/
def sigmaAdd1 := (towSigmaLimH1 (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ)).trans
  (towTwLimEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR 0 h1 h3)


/-- The additive σ₀ comparison in degree `2`. -/
def sigmaAdd2 := (towSigmaLimH2 (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ)).trans
  (towTwLimEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR 1 h1 h3)

theorem sigmaAdd1_smul (c : ℤ_[2]) (y) :
    sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 (c • y) =
      c • sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y := by
  have hsucc : ∀ k, (sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 (c • y)).1 (k + 1) =
      (c • sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1) := fun k => by
    have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hw : (sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1) =
        (towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k 1).hom
          (towTwIntH (ellTowerData ℓ fam hℓ hM W hW hgood) x k 1
            (towSigmaLimH1Lvl (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ) y k)) := by
      rw [← towSigmaLimH1_apply]; rfl
    have hl : (sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 (c • y)).1 (k + 1) =
        (PadicInt.toZModPow (k + 1) c).val • (sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1) := by
      change (towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k 1).hom
        ((towSigmaLimH1 (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ) (c • y)).1 k) = _
      rw [towSigmaLimH1_apply, towSigmaLimH1Lvl_smul, e9ZmodSmulEqValNsmul, map_nsmul, map_nsmul, hw]
      rfl
    have hkill0 : (2 ^ (k + 1) : ℕ) • ((towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k 1).hom
          (towTwIntH (ellTowerData ℓ fam hℓ hM W hW hgood) x k 1
            (towSigmaLimH1Lvl (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ) y k))) = 0 := by
      rw [← map_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (k + 1))), ZMod.natCast_self,
        zero_smul, map_zero, map_zero]
    have hkill : (2 ^ (k + 1) : ℕ) • (sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1) = 0 := by
      rw [hw]; exact hkill0
    rw [hl]
    change _ = @HSMul.hSMul ℤ_[2] _ _ (@instHSMul _ _ ((posSys _ _ 0 h1 h3).md (k + 1)).toSMul) c
      ((sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1))
    rw [e9FinSysMdSmul]
    exact e9ToZModPowValNsmulCongr hkill ((posSys _ _ 0 h1 h3).hk (k + 1) _) c
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    rw [← (sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 (c • y)).2 0,
      ← (c • sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).2 0, hsucc 0]
  | succ k => exact hsucc k
theorem sigmaAdd2_smul (c : ℤ_[2]) (y) :
    sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 (c • y) =
      c • sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y := by
  have hsucc : ∀ k, (sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 (c • y)).1 (k + 1) =
      (c • sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1) := fun k => by
    have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hw : (sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1) =
        (towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k 2).hom
          (towTwIntH (ellTowerData ℓ fam hℓ hM W hW hgood) x k 2
            (towSigmaLimH2Lvl (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ) y k)) := by
      rw [← towSigmaLimH2_apply]; rfl
    have hl : (sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 (c • y)).1 (k + 1) =
        (PadicInt.toZModPow (k + 1) c).val • (sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1) := by
      change (towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k 2).hom
        ((towSigmaLimH2 (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ) (c • y)).1 k) = _
      rw [towSigmaLimH2_apply, towSigmaLimH2Lvl_smul, e9ZmodSmulEqValNsmul, map_nsmul, map_nsmul, hw]
      rfl
    have hkill0 : (2 ^ (k + 1) : ℕ) • ((towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k 2).hom
          (towTwIntH (ellTowerData ℓ fam hℓ hM W hW hgood) x k 2
            (towSigmaLimH2Lvl (ellTowerData ℓ fam hℓ hM W hW hgood) Mo x hN (two_mem_ellS ℓ fam hℓ) y k))) = 0 := by
      rw [← map_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (k + 1))), ZMod.natCast_self,
        zero_smul, map_zero, map_zero]
    have hkill : (2 ^ (k + 1) : ℕ) • (sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1) = 0 := by
      rw [hw]; exact hkill0
    rw [hl]
    change _ = @HSMul.hSMul ℤ_[2] _ _ (@instHSMul _ _ ((posSys _ _ 1 h1 h3).md (k + 1)).toSMul) c
      ((sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).1 (k + 1))
    rw [e9FinSysMdSmul]
    exact e9ToZModPowValNsmulCongr hkill ((posSys _ _ 1 h1 h3).hk (k + 1) _) c
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    rw [← (sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 (c • y)).2 0,
      ← (c • sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y).2 0, hsucc 0]
  | succ k => exact hsucc k

/-- **E9's `eP` at `σ₀`**: `H¹(P ⊗_{centralSpec x} ℤ₂) ≃ₗ[ℤ₂] C.P` (the six-term `sysQ 0` limit). -/
def sigmaE1 :
    (baseChangeComplex (centralSpec x) (twoTermComplex Mo.DA)).homology 1 ≃ₗ[ℤ_[2]]
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysQ 0 h1 h3).L :=
  ({ sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 with
      map_smul' := sigmaAdd1_smul ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 } :
    (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 1 ≃ₗ[ℤ_[2]] _).trans
    (sysQPosEquiv _ (extContNatA _) 0 h1 h3).symm

/-- **E9's `eH2` at `σ₀`**: `H²(P ⊗_{centralSpec x} ℤ₂) ≃ₗ[ℤ₂] C.H2p` (the six-term `sysQ 1` limit). -/
def sigmaE2 :
    (baseChangeComplex (centralSpec x) (twoTermComplex Mo.DA)).homology 2 ≃ₗ[ℤ_[2]]
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysQ 1 h1 h3).L :=
  ({ sigmaAdd2 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 with
      map_smul' := sigmaAdd2_smul ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 } :
    (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 2 ≃ₗ[ℤ_[2]] _).trans
    (sysQPosEquiv _ (extContNatA _) 1 h1 h3).symm

end Sigma

end ZInQ.Manuscript.RC.Even.AppE
