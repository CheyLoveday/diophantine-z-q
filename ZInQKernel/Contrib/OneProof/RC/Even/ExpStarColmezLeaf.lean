import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarTateAlgCl
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarDeRhamGram
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Leaves

/-! # `V₂(E)` is de Rham, from Colmez's pairing

**The cited statement** (`ColmezPairingLeaf E`): Colmez, *Périodes p-adiques des variétés
abéliennes*, Math. Ann. 292 (1992), 629–644, Théorème 5.2(ii), p. 639: for an abelian
variety `A` over a finite extension `K` of `ℚ_p` there is a nondegenerate `G_K`-equivariant pairing
`H¹_dR(A) × T_p(A) → B_dR⁺`, nondegenerate after extending scalars to `B_dR`. Here it is read for
the elliptic curve `E/ℚ₂` (the base change of the `ℚ`-curve `E`) and stated with values in `B_dR`
(a weakening), in the following form: there are a `ℚ₂`-vector space `D` and a `ℚ₂`-bilinear
pairing `P : D × V → B_dR`, `V = ℚ₂ ⊗_{ℤ₂} T₂E(ℚ̄₂)`, equivariant for `G_{ℚ₂}` (acting trivially on
`D`), with bases of `D` and `V` indexed by `Fin 2` whose Gram matrix has a unit determinant.

Reading steps (for the lenses): `D` is `H¹_dR(E/ℚ₂)` (only its existence is used); the pairing on
`T₂` extends `ℚ₂`-linearly to `V`; over the field `B_dR`, "nondegenerate after extending scalars to
`B_dR`" is exactly "the Gram determinant is a unit"; the world's `BdR p` (built from the tilt and
its generic monoid) is Fontaine's `B_dR` (built from `R` and `Frac`), the ring Colmez uses; Colmez's
`T_p(A)` is formed from `ℂ₂`-points, and `T₂E(ℂ₂) = T₂E(ℚ̄₂)` (the two agree on torsion; here
`ℚ̄₂ = PadicAlgCl 2`), with `G_{ℚ₂}` acting through its action on coordinates.

**The theorem** (`v2DeRhamLeaf_of_colmez`): `ColmezPairingLeaf E → V2DeRhamLeaf E`. The world's
`V₂(E)` is built over `ℚ̄ ∩ ℚ̄₂`; `t2CarrierEquiv` identifies it with the Tate module over `ℚ̄₂`
equivariantly, and `isDeRham_of_gram` turns the pairing into `dim D_dR(V₂(E)) = 2`.
-/

open ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.PAdicHodge TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

attribute [local instance] decEqQ2bar

variable (E : WeierstrassCurve ℚ)

/-- The rational Tate module `ℚ₂ ⊗_{ℤ₂} T₂E(ℚ̄₂)` of `E` over `ℚ̄₂`. -/
abbrev V2bar : Type := ℚ_[2] ⊗[ℤ_[2]] ellTate E (PadicAlgCl 2)

/-- The action of `σ ∈ G_{ℚ₂}` on `ℚ₂ ⊗ T₂E(ℚ̄₂)`, through its action on coordinates. -/
def v2barAct (σ : GK 2 ⊥) : V2bar E →ₗ[ℚ_[2]] V2bar E :=
  (TauCeti.TateModule.mapLinearMap
    (ellPointMap E (PadicAlgCl 2) ((σ : GQp 2).restrictScalars ℚ))).baseChange ℚ_[2]

/-- **Colmez, Théorème 5.2(ii)** (cited statement, values in `B_dR`), for `E/ℚ₂`. -/
def ColmezPairingLeaf [E.IsElliptic] : Prop :=
  ∃ (D : Type) (_ : AddCommGroup D) (_ : Module ℚ_[2] D)
    (P : D →ₗ[ℚ_[2]] V2bar E →ₗ[ℚ_[2]] BdR 2),
    (∀ (σ : GK 2 ⊥) (d : D) (v : V2bar E), P d (v2barAct E σ v) = bdrAct 2 (σ : GQp 2) (P d v)) ∧
    ∃ (bD : Module.Basis (Fin 2) ℚ_[2] D) (bV : Module.Basis (Fin 2) ℚ_[2] (V2bar E)),
      IsUnit (Matrix.of fun i j => P (bD i) (bV j)).det

variable [E.IsElliptic]

/-- `ℚ₂ ⊗ T₂E(ℚ̄ ∩ ℚ̄₂) ≃ ℚ₂ ⊗ T₂E(ℚ̄₂)`. -/
def v2barEquiv : V2Carrier E ≃ₗ[ℚ_[2]] V2bar E :=
  (t2CarrierEquiv E).baseChange ℤ_[2] ℚ_[2] _ _

lemma v2barEquiv_tmul (a : ℚ_[2]) (t : T2Carrier E) :
    v2barEquiv E (a ⊗ₜ t) = a ⊗ₜ t2CarrierEquiv E t := rfl

/-- `t2CarrierEquiv` intertwines `tateRho` with the coordinate action over `ℚ̄₂`. -/
lemma t2CarrierEquiv_tateRho (g : GK 2 ⊥) (t : T2Carrier E) :
    t2CarrierEquiv E (tateRho E g t) =
      TauCeti.TateModule.map (ellPointMap E (PadicAlgCl 2) ((g : GQp 2).restrictScalars ℚ))
        (t2CarrierEquiv E t) := by
  apply TauCeti.TateModule.ext
  intro n
  apply Subtype.ext
  rw [TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]
  exact ellTateProj_t2CarrierEquiv_tateRho E g t n

/-- **Equivariance of `v2barEquiv`.** -/
lemma v2barEquiv_v2Rho (g : GK 2 ⊥) (v : V2Carrier E) :
    v2barEquiv E (v2Rho E g v) = v2barAct E g (v2barEquiv E v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a t =>
    rw [v2Rho_tmul, v2barEquiv_tmul, v2barEquiv_tmul, v2barAct, LinearMap.baseChange_tmul,
      t2CarrierEquiv_tateRho, TauCeti.TateModule.mapLinearMap_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **`V₂(E)` is de Rham, from Colmez's pairing.** -/
theorem v2DeRhamLeaf_of_colmez (h : ColmezPairingLeaf E) : V2DeRhamLeaf E := by
  obtain ⟨D, _, _, P, hP, bD, bV, hdet⟩ := h
  let e : (V2E E) ≃ₗ[ℚ_[2]] V2bar E := v2barEquiv E
  let f : Fin 2 → V2E E →ₗ[ℚ_[2]] BdR 2 := fun i => (P (bD i)).comp e.toLinearMap
  let bV' : Module.Basis (Fin 2) ℚ_[2] (V2E E) := bV.map e.symm
  have hgram : gramMatrix (V2E E) bV' f = Matrix.of fun i j => P (bD i) (bV j) := by
    ext i j
    show P (bD i) (e (bV.map e.symm j)) = P (bD i) (bV j)
    rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  have hf : ∀ i (g : GK 2 ⊥) (v : V2E E), f i ((V2E E).ρ g v) = bdrAct 2 (g : GQp 2) (f i v) := by
    intro i g v
    show P (bD i) (e ((V2E E).ρ g v)) = bdrAct 2 (g : GQp 2) (P (bD i) (e v))
    have he : e ((V2E E).ρ g v) = v2barAct E g (e v) :=
      (congrArg (v2barEquiv E) (V2E_ρ_apply E g v)).trans (v2barEquiv_v2Rho E g v)
    rw [he, hP]
  rw [← hgram] at hdet
  exact isDeRham_of_gram (V2E E) bV' f hdet hf

end ZInQ.Manuscript.RC.Even.ExpStar
