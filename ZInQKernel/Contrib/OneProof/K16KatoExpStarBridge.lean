import ZInQKernel.Contrib.OneProof.K16KatoSpAct
import ZInQKernel.Contrib.PAdicHodge.ExpStarNatural

/-!
# P2 stage 1, core: the node's `exp*_f` as native `exp*`, and `KatoExpStarEquivariant` as a theorem

For a node `Z : KatoZetaDataLoc W M Pd`, a **bridge** `KatoExpStarBridge Z ψ` packages, for every level `m`:

* a `G_{ℚ₂}`-representation `Vm m` (the induced representation `V(f)(1) ⊗ ℚ₂[(ℤ/m)ˣ]`) with P1's input
  `KatoFormulaInput ψ (Vm m)`;
* the group-ring action `act m g` (`id ⊗ [g]`), a continuous `G_{ℚ₂}`-equivariant endomorphism;
* the domain identification `dom m : katoH1locNatL Z.L m ≃ H¹_cont(G_{ℚ₂}, Vm m)` intertwining the node's
  `katoLocAct` with `H¹(act m g)` (C2's S1–S3 and S5, Tate (2.2), the lattice transport);
* the target identification `cod m : Fil⁰ D_dR(Vm m) ≃ ℚ₂ ⊗ (S(f) ⊗ ℚ(ζ_m))` intertwining `D_dR(act m g)`
  with `σ_g` (`katoCycAct`) (C2's S6, P1's `D_dR(V ⊗ W) ≅ D_dR(V) ⊗ D_dR(W)`, and `cmpF`).

`KatoExpStarBridge.expStarF B m := cod m ∘ exp*_{Vm m} ∘ dom m`, with P1's `expStar` (Kato 9.3's composite).

* **`KatoExpStarBridge.expStarF_equivariant`** (PROVED): `B.expStarF m (katoLocAct g x) = σ_g (B.expStarF m x)`,
  from P1's `expStar_natural` at `act m g` and the two intertwining equations.
* **`katoExpStarEquivariant_of_bridge`** (PROVED): if the node's `expStarF` is the bridge's, then
  `KatoExpStarEquivariant Z` (O1) holds.

Stage 1 then replaces the node field `expStarF` by `B.expStarF` for the bridge built from C2's and P1's
definitions; until those land, the bridge is an explicit input.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  {Pd : KatoPeriodDatum W}

/-- **The stage-1 bridge at a node** (module docstring). -/
structure KatoExpStarBridge (Z : KatoZetaDataLoc W M Pd)
    (ψ : GK 2 ⊥ →* Multiplicative ℚ_[2]) where
  /-- The induced representation at level `m`. -/
  Vm : ℕ → TopRep.{0} ℚ_[2] (GK 2 ⊥)
  /-- P1's input for `exp*`. -/
  hK : ∀ m, KatoFormulaInput ψ (Vm m)
  /-- The group-ring action `id ⊗ [g]`. -/
  act : ∀ (m : ℕ) [NeZero m], (ZMod m)ˣ → (Vm m →ₗ[ℚ_[2]] Vm m)
  act_equiv : ∀ (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) (σ) (x : Vm m),
    act m g ((Vm m).ρ σ x) = (Vm m).ρ σ (act m g x)
  act_cont : ∀ (m : ℕ) [NeZero m] (g : (ZMod m)ˣ), Continuous (act m g)
  /-- The domain identification. -/
  dom : ∀ m : ℕ, katoH1locNatL Z.L (Nat.toPNat' m) ≃ₗ[ℚ_[2]] H1 (Vm m)
  dom_act : ∀ (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) (x : katoH1locNatL Z.L (Nat.toPNat' m)),
    dom m (katoLocAct Z.L (Nat.toPNat' m) (katoUnitsCast m g) x) =
      H1.map (act m g) (act_equiv m g) (act_cont m g) (dom m x)
  /-- The target identification. -/
  cod : ∀ m : ℕ, Fil (Vm m) 0 ≃ₗ[ℚ_[2]] TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ))
  cod_act : ∀ (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) (y : Fil (Vm m) 0),
    cod m (DdR.mapFil0 (act m g) (act_equiv m g) y) = katoCycAct Pd.Sf m g (cod m y)

namespace KatoExpStarBridge

variable {Z : KatoZetaDataLoc W M Pd}
  {ψ : GK 2 ⊥ →* Multiplicative ℚ_[2]}
  (B : KatoExpStarBridge Z ψ)

/-- **`exp*_f` from native `exp*`**: `cod m ∘ exp*_{Vm m} ∘ dom m`. -/
def expStarF (m : ℕ) : katoH1locNatL Z.L (Nat.toPNat' m) →ₗ[ℚ_[2]]
    TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ)) :=
  (B.cod m).toLinearMap ∘ₗ expStar (B.Vm m) (B.hK m) ∘ₗ (B.dom m).toLinearMap

theorem expStarF_apply (m : ℕ) (x : katoH1locNatL Z.L (Nat.toPNat' m)) :
    B.expStarF m x = B.cod m (expStar (B.Vm m) (B.hK m) (B.dom m x)) :=
  rfl

/-- **`exp*_f` is `Gal(ℚ(ζ_m)/ℚ)`-equivariant** (PROVED: P1's `expStar_natural` at `id ⊗ [g]`). -/
theorem expStarF_equivariant (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) (x : katoH1locNatL Z.L (Nat.toPNat' m)) :
    B.expStarF m (katoLocAct Z.L (Nat.toPNat' m) (katoUnitsCast m g) x) =
      katoCycAct Pd.Sf m g (B.expStarF m x) := by
  have h := LinearMap.congr_fun
    (expStar_natural (B.act m g) (B.act_equiv m g) (B.act_cont m g) (B.hK m) (B.hK m)) (B.dom m x)
  calc B.expStarF m (katoLocAct Z.L (Nat.toPNat' m) (katoUnitsCast m g) x)
      = B.cod m (expStar (B.Vm m) (B.hK m)
          (B.dom m (katoLocAct Z.L (Nat.toPNat' m) (katoUnitsCast m g) x))) := rfl
    _ = B.cod m (expStar (B.Vm m) (B.hK m)
          (H1.map (B.act m g) (B.act_equiv m g) (B.act_cont m g) (B.dom m x))) :=
        congrArg (fun y => B.cod m (expStar (B.Vm m) (B.hK m) y)) (B.dom_act m g x)
    _ = B.cod m (DdR.mapFil0 (B.act m g) (B.act_equiv m g) (expStar (B.Vm m) (B.hK m) (B.dom m x))) :=
        congrArg (B.cod m) h.symm
    _ = katoCycAct Pd.Sf m g (B.expStarF m x) := B.cod_act m g _

end KatoExpStarBridge

/-- **O1 from a bridge** (PROVED): a node whose `exp*_f` is the bridge's satisfies `KatoExpStarEquivariant`. -/
theorem katoExpStarEquivariant_of_bridge {Z : KatoZetaDataLoc W M Pd}
    {ψ : GK 2 ⊥ →* Multiplicative ℚ_[2]}
    (B : KatoExpStarBridge Z ψ) (hB : ∀ m, Z.expStarF m = B.expStarF m) : KatoExpStarEquivariant Z := by
  intro m _ g x
  rw [hB]
  exact B.expStarF_equivariant m g x

end ZInQ.Manuscript.RC.KatoSupport
