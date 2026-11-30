import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllReal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9TwistCoef
import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohExt
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Hb

/-! # The σ₀ coefficient bridge: lane (c)'s `TowTw` at `E_ℓ` versus the six-term tower of `E^{(h_x)}`

For the tower of `E_ℓ` (`ellTowerData`, `S = k16S (ellFamilyM ℓ fam)`) and a constituent `x`:
* `towTwTwistEquiv x s hs hs0 k : TowTw D (towChiX D x) k ≃ₗ[ℤ] DiscModCarrier (GS S) (towerA S (ellE ℓ (fam.h x)) (k + 1))`
  (`twistTorsEquiv` at the GIVEN root `s` of `h_x`; every statement below is at that root), equivariant for the `χ_x`-twisted action (`towTwTwistEquiv_smul`) and compatible
  with the transitions `ellTau` / `towerU` (`towTwTwistEquiv_tau`);
* **`towTwPosHomologyIso x k i`**: the induced iso of the homology of the positive complexes, lane (c)'s
  `homologyPosComplexCongr` (built on `TauCeti.ofDiscreteModuleIso`); the target, `posComplex` of
  `(discModToTopRep (GS S)).obj (towerA S (ellE ℓ (fam.h x)) (k + 1))` by definition, is the `(k+1)`-st level of the six-term tower of `E^{(h_x)}`
  (`gsTowerS S (ellE ℓ (fam.h x)) …`.A = `towerA S (ellE ℓ (fam.h x))`, by definition): lane (c)'s level `k` is
  the six-term level `n = k + 1`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

section InvLim

open ZInQ.Contrib.TopDegreeDescent

variable {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  (tX : ∀ n, X (n + 1) →+ X n) (tY : ∀ n, Y (n + 1) →+ Y n)

/-- **Dropping the level `0`** of an inverse limit (the level-`0` entry is `t₀` of the level-`1` entry). -/
def invLimTail : invLim X tX ≃+ invLim (fun k => X (k + 1)) (fun k => tX (k + 1)) where
  toFun x := ⟨fun k => x.1 (k + 1), fun k => x.2 (k + 1)⟩
  invFun y := ⟨fun n => Nat.casesOn (motive := fun n => X n) n (tX 0 (y.1 0)) (fun k => y.1 k), fun n => by
    cases n with
    | zero => rfl
    | succ k => exact y.2 k⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact x.2 0
    | succ k => rfl
  right_inv y := rfl
  map_add' x y := rfl

/-- **Transport of an inverse limit along levelwise isomorphisms commuting with the transitions.** -/
def invLimCongr (Φ : ∀ k, X k ≃+ Y k) (hΦ : ∀ k x, Φ k (tX k x) = tY k (Φ (k + 1) x)) :
    invLim X tX ≃+ invLim Y tY where
  toFun x := ⟨fun k => Φ k (x.1 k), fun k => by rw [← hΦ, x.2 k]⟩
  invFun y := ⟨fun k => (Φ k).symm (y.1 k), fun k => by
    apply (Φ k).injective
    rw [hΦ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, y.2 k]⟩
  left_inv x := Subtype.ext (funext fun k => (Φ k).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun k => (Φ k).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun k => map_add (Φ k) _ _)

end InvLim

end ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.MilneII29Printed

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance 2000] ksDecEq

attribute [local instance] TowTw.instAddCommGroup TowTw.instTopologicalSpace TowTw.instDistribMulAction
  instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier instDiscreteTopologyDiscModCarrier
  instDistribMulActionDiscModCarrier ellT.instAddCommGroup ellT.instDistribMulAction
  TowTw.instDiscreteTopology

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
  (x : Fin fam.b → ZMod 2) (s : Qbar) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qbar)) (hs0 : s ≠ 0)

/-- **The coefficient identification** at level `k`: `T_k(χ_x) ≃ E^{(h_x)}[2^{k+1}]`. -/
def towTwTwistEquiv (k : ℕ) :
    TowTw (ellTowerData ℓ fam hℓ hM W hW hgood)
        (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k ≃ₗ[ℤ]
      DiscModCarrier (GS (k16S (ellFamilyM ℓ fam))) (towerA (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)) :=
  (twistTorsEquiv fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs hs0 ℓ (k + 1)).toIntLinearEquiv

theorem towTwTwistEquiv_smul (k : ℕ) (σ : GS (k16S (ellFamilyM ℓ fam)))
    (t : TowTw (ellTowerData ℓ fam hℓ hM W hW hgood)
      (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k) :
    towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k (σ • t) =
      σ • towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k t := by
  rw [TowTw.smul_def, towChiX_ellTowerData]
  exact twistTorsEquiv_smul fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs hs0 ℓ (k + 1) σ t

/-- **Compatibility with the transitions**: `ellTau` on `T` and multiplication by `2` (`towerU`) on the twist. -/
theorem towTwTwistEquiv_tau (k : ℕ)
    (t : TowTw (ellTowerData ℓ fam hℓ hM W hW hgood)
      (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) (k + 1)) :
    towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k (ellTau _ ℓ k t) =
      ((towerU (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)).hom.hom
        (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 (k + 1) t)) :=
  twistTorsEquiv_transition fam (ker_resKS_le_familyChar_k16S fam hℓ) x s hs hs0 ℓ (k + 1) t

/-- **The level comparison of positive-complex homology**: lane (c)'s level `k` (coefficient `T_k(χ_x)`,
over `ℤ`) is the six-term level `k + 1` of `E^{(h_x)}`. -/
noncomputable def towTwPosHomologyIso (k : ℕ) (i : ℤ) :
    (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (TowTw (ellTowerData ℓ fam hℓ hM W hW hgood)
          (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k)) (HrealS (k16S (ellFamilyM ℓ fam)))).homology i ≅
      (posComplex ((discModToTopRep (GS (k16S (ellFamilyM ℓ fam)))).obj
        (towerA (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)))
          (HrealS (k16S (ellFamilyM ℓ fam)))).homology i :=
  homologyPosComplexCongr (HrealS (k16S (ellFamilyM ℓ fam))) (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k)
    (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k) i

/-- `ellTau` on the twisted levels, as a `ℤ`-linear map. -/
def towTwTau (k : ℕ) :
    TowTw (ellTowerData ℓ fam hℓ hM W hW hgood) (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) (k + 1) →ₗ[ℤ]
      TowTw (ellTowerData ℓ fam hℓ hM W hW hgood) (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k :=
  (ellTau (k16S (ellFamilyM ℓ fam)) ℓ k).toIntLinearMap

/-- `ellTau` commutes with the twisted action. -/
theorem towTwTau_smul (k : ℕ) (σ : GS (k16S (ellFamilyM ℓ fam)))
    (t : TowTw (ellTowerData ℓ fam hℓ hM W hW hgood)
      (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) (k + 1)) :
    towTwTau ℓ fam hℓ hM W hW hgood x k (σ • t) = σ • towTwTau ℓ fam hℓ hM W hW hgood x k t := by
  rw [TowTw.smul_def, TowTw.smul_def]
  exact (map_zsmul (ellTau (k16S (ellFamilyM ℓ fam)) ℓ k) _ _).trans
    (congrArg _ (ellTau_gsmul _ ℓ k σ t))

/-- **Naturality of the level comparison** along the transitions: lane (c)'s `ellTau` on `T(χ_x)` against the
six-term transition `posMap H (towerU …)` (`= posLevT`). -/
theorem towTwPosHomologyIso_tau (k : ℕ) (i : ℤ) :
    HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S (ellFamilyM ℓ fam)))
        (TauCeti.ofDiscreteModuleMap (towTwTau ℓ fam hℓ hM W hW hgood x k)
          (towTwTau_smul ℓ fam hℓ hM W hW hgood x k))) i ≫
        (towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k i).hom =
      (towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 (k + 1) i).hom ≫
        HomologicalComplex.homologyMap (posMap (HrealS (k16S (ellFamilyM ℓ fam)))
          (towerU (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1))) i := by
  have key : posCoeffMap (HrealS (k16S (ellFamilyM ℓ fam)))
        (TauCeti.ofDiscreteModuleMap (towTwTau ℓ fam hℓ hM W hW hgood x k)
          (towTwTau_smul ℓ fam hℓ hM W hW hgood x k)) ≫
        (posComplexIsoOfIso (HrealS (k16S (ellFamilyM ℓ fam)))
          (TauCeti.ofDiscreteModuleIso (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k)
            (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k))).hom =
      (posComplexIsoOfIso (HrealS (k16S (ellFamilyM ℓ fam)))
          (TauCeti.ofDiscreteModuleIso (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 (k + 1))
            (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 (k + 1)))).hom ≫
        posMap (HrealS (k16S (ellFamilyM ℓ fam)))
          (towerU (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)) := by
    refine (posCoeffMap_comp _ _ _).symm.trans
      ((congrArg (posCoeffMap _) ?_).trans (posCoeffMap_comp _ _ _))
    ext t
    exact towTwTwistEquiv_tau ℓ fam hℓ hM W hW hgood x s hs hs0 k t
  have h := congrArg (fun f => HomologicalComplex.homologyMap f i) key
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h.trans (HomologicalComplex.homologyMap_comp _ _ i)

section Lim

open ZInQ.Contrib.TopDegreeDescent

attribute [local instance] gsDataS_compact gsDataS_t2 gsDataS_td

variable (invv : ∀ v : placesS (k16S (ellFamilyM ℓ fam)),
    CategoryTheory.Abelian.Ext.{0} (trivialZDisc (GvS (k16S (ellFamilyM ℓ fam)) v))
      ((pullbackDisc (φvS (k16S (ellFamilyM ℓ fam)) v)).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  (invR : CategoryTheory.Abelian.Ext.{0} (trivialZDisc (HrealS (k16S (ellFamilyM ℓ fam))))
    ((pullbackDisc (subgroupIncl (HrealS (k16S (ellFamilyM ℓ fam))))).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  [(ellE ℓ (fam.h x)).IsElliptic]

/-- **The σ₀ coefficient bridge in the limit**: compatible families of lane (c)'s level homology
`H^{q+1}(C⁺(T_k(χ_x)))` (over `ℤ`, transitions `ellTau`) are the inverse limit `posSys … q` of the six-term tower of
`E^{(h_x)}` (levels `n = k + 1`; the level `0` is determined by the level `1`). -/
noncomputable def towTwLimEquiv (q : ℕ) (h1 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohGS)
    (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal) :
    invLim (fun k => ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (TowTw (ellTowerData ℓ fam hℓ hM W hW hgood) (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k))
          (HrealS (k16S (ellFamilyM ℓ fam)))).homology ((q : ℤ) + 1) : Type))
      (fun k => (HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S (ellFamilyM ℓ fam)))
        (TauCeti.ofDiscreteModuleMap (towTwTau ℓ fam hℓ hM W hW hgood x k)
          (towTwTau_smul ℓ fam hℓ hM W hW hgood x k))) ((q : ℤ) + 1)).hom.toAddMonoidHom) ≃+
      (posSys (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR)
        (extContNatA (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).G) q h1 h3).L :=
  (invLimCongr (Y := fun k => (posSys (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR)
      (extContNatA (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).G) q h1 h3).X (k + 1)) _
    (fun k => (posSys (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR)
      (extContNatA (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).G) q h1 h3).t (k + 1))
    (fun k => (towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k ((q : ℤ) + 1)).toLinearEquiv.toAddEquiv)
    (fun k y => CategoryTheory.ConcreteCategory.congr_hom
      (towTwPosHomologyIso_tau ℓ fam hℓ hM W hW hgood x s hs hs0 k ((q : ℤ) + 1)) y)).trans
    (invLimTail (X := (posSys (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR)
      (extContNatA (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).G) q h1 h3).X)
      (posSys (gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR)
        (extContNatA (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).G) q h1 h3).t).symm

end Lim

end ZInQ.Manuscript.RC.Even.AppE
