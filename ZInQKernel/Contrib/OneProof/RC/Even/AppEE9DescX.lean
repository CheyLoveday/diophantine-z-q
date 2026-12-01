import ZInQKernel.Contrib.OneProof.RC.Even.AppEX2Tower
import ZInQKernel.Contrib.OneProof.K16CoeffConcrete
import ZInQKernel.Contrib.OneProof.MilneADTII29Printed

/-!
# E9 L1: the descent of the specialized tower to the concrete coefficient system

For lane (c)'s tower data `D` over `G_S` (`S = k16S M`), a character `x` and an elliptic curve `E`, the
specialized module `towMx D x k = T_k ⊗ ℤ/2^{k+1}[Γ_{k+1}]` is a discrete `G_S`-module (`towMxDisc`). Its
inflation to `Gal(ℚ̄/ℚ)` is the level `k + 1` of the concrete coefficient system
`concS E χ hχ` (`M_n = T/2ⁿ(χ) ⊗ ℤ/2ⁿ[Γ_n]`), given the link `E9XLink D E χ x`:
* `φ_k : T_k ≃ E[2^{k+1}]`, equivariant through `resKS`, sending the reduction `τ` to `2 ·`;
* `χ = χ₀ · (-1)^{x·ψ}` and `κ_k = κ_{k+1}^{cyc}` through `resKS` (the inverse deck action).

* `e9XEquiv`: the additive isomorphism `T_k ⊗_{ℤ/2^{k+1}} ℤ/2^{k+1}[Γ_{k+1}] ≃ E[2^{k+1}](χ) ⊗_ℤ P_{k+1}`, equivariant
  (`e9XEquiv_smul`).
* `e9XIso`: `(k16Infl M).obj (towMxDisc D x k) ≅ (concS E χ hχ).mod (k + 1)`.
* `e9XIso_trans`: the transition square against `(concS E χ hχ).trans (k + 1)`.
* `e9XIso_act`: the `ℤ/2^{k+1}[Γ_{k+1}]`-action square against `(concS E χ hχ).act (k + 1)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory TensorProduct ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor
  ZInQ.Manuscript.RC.Even.RealX2

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

variable {M : ℕ} {nb : ℕ}

/-! ### The link -/

/-- **The link of the tower with the concrete coefficient system** at the character `x` (to be
discharged at instantiation, with `MilneEC2Prop81C (Ecurve ℓ) S` for `φ`). -/
structure E9XLink (D : PosTowerData (k16S M) nb) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (χ : Gal(Qb/ℚ) →* ℤˣ) (x : Fin nb → ZMod 2) where
  /-- `T_k = T/2^{k+1} ≅ E[2^{k+1}]`. -/
  φ : ∀ k, D.T k ≃+ ellTorsion E Qb (k + 1)
  φ_equiv : ∀ k (σ : Gal(Qb/ℚ)) (t : D.T k),
    ((φ k (resKS (k16S M) σ • t) : ellTorsion E Qb (k + 1)) : ellPoints E Qb) =
      σ • ((φ k t : ellTorsion E Qb (k + 1)) : ellPoints E Qb)
  φ_τ : ∀ k (t : D.T (k + 1)),
    ((φ k (D.τ k t) : ellTorsion E Qb (k + 1)) : ellPoints E Qb) =
      (2 : ℤ) • ((φ (k + 1) t : ellTorsion E Qb (k + 1 + 1)) : ellPoints E Qb)
  hχ : ∀ σ : Gal(Qb/ℚ), χ σ = D.χ₀ (resKS (k16S M) σ) * sgnChar x (D.ψ (resKS (k16S M) σ))
  hκ : ∀ k (σ : Gal(Qb/ℚ)), D.κ k (resKS (k16S M) σ) = cycCharLevel Qb (k + 1) σ

variable {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ : Gal(Qb/ℚ) →* ℤˣ} {x : Fin nb → ZMod 2}

/-! ### The discrete module -/

variable (D x) in
theorem e9X_towMx_stab_isOpen (k : ℕ) (v : towMx D x k) :
    IsOpen (MulAction.stabilizer (GS (k16S M)) v : Set (GS (k16S M))) :=
  (continuousSMul_iff_stabilizer_isOpen.1 (continuousSMul_towMx D x k)) v

variable (D x) in
/-- **`towMx D x k` as a discrete `G_S`-module.** -/
def towMxDisc (k : ℕ) : DiscreteModCat (GS (k16S M)) :=
  discModOfAction (towMx D x k) (e9X_towMx_stab_isOpen D x k)

variable (D x) in
/-- The transition `towMxMu`, as a morphism of discrete modules. -/
def towMxMuDisc (k : ℕ) : towMxDisc D x (k + 1) ⟶ towMxDisc D x k :=
  discModHomOfEquivariant _ _ (towMxMu D x k) (towMxMu_gsmul D x k)

variable (D x) in
/-- Multiplication by `r ∈ ℤ/2^{k+1}[Γ_{k+1}]`, as an endomorphism of the discrete module. -/
def towMxActDisc (k : ℕ) (r : cycLevel (k + 1)) : towMxDisc D x k ⟶ towMxDisc D x k :=
  discModHomOfEquivariant _ _ (DistribSMul.toAddMonoidHom (towMx D x k) r)
    (fun g v => (smul_comm g r v).symm)

/-! ### The additive isomorphism -/

theorem e9X_zmod_smul_eq_nsmul {N : ℕ} [NeZero N] {V : Type*} [AddCommGroup V] [Module (ZMod N) V]
    (c : ZMod N) (v : V) : c • v = c.val • v := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [Nat.cast_smul_eq_nsmul]

theorem e9X_tmul_nsmul_swap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ) (a : A) (b : B) :
    (n • a) ⊗ₜ[ℤ] b = a ⊗ₜ[ℤ] (n • b) := by
  have h1 : (n • a) ⊗ₜ[ℤ] b = n • (a ⊗ₜ[ℤ] b) := map_nsmul ((TensorProduct.mk ℤ A B).flip b) n a
  have h2 : a ⊗ₜ[ℤ] (n • b) = n • (a ⊗ₜ[ℤ] b) := map_nsmul (TensorProduct.mk ℤ A B a) n b
  rw [h1, h2]

theorem e9X_tmul_zsmul_swap {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (r : ℤ) (a : A) (b : B) : (r • a) ⊗ₜ[R] b = a ⊗ₜ[R] (r • b) := by
  have h1 : (r • a) ⊗ₜ[R] b = r • (a ⊗ₜ[R] b) := map_zsmul ((TensorProduct.mk R A B).flip b) r a
  have h2 : a ⊗ₜ[R] (r • b) = r • (a ⊗ₜ[R] b) := map_zsmul (TensorProduct.mk R A B a) r b
  rw [h1, h2]

variable (L : E9XLink D E χ x)

/-- The point of `E[2^{k+1}](χ)` attached to `t ∈ T_k`. -/
def e9XPt (k : ℕ) (t : D.T k) : ellTorsionTwist E Qb (k + 1) χ := ellTorsionTwist.mk (L.φ k t)

theorem e9XPt_add (k : ℕ) (t u : D.T k) : e9XPt L k (t + u) = e9XPt L k t + e9XPt L k u := by
  unfold e9XPt
  rw [map_add]
  rfl

/-- `e9XPt` as an additive map. -/
def e9XPtHom (k : ℕ) : D.T k →+ ellTorsionTwist E Qb (k + 1) χ where
  toFun := e9XPt L k
  map_zero' := by
    unfold e9XPt
    rw [map_zero]
    rfl
  map_add' := e9XPt_add L k

/-- `cycLevelDeck.mk` as an additive map. -/
def e9XDeckMkHom (n : ℕ) : cycLevel n →+ cycLevelDeck Qb n where
  toFun a := cycLevelDeck.mk a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The forward map `t ⊗ a ↦ φ(t) ⊗ a`. -/
def e9XFwd (k : ℕ) : towMx D x k →+ ellTorsionTwist E Qb (k + 1) χ ⊗[ℤ] cycLevelDeck Qb (k + 1) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun t => ((TensorProduct.mk ℤ _ _ (e9XPtHom L k t)).toAddMonoidHom).comp
        (e9XDeckMkHom (k + 1)))
      (fun t u => AddMonoidHom.ext fun a => by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
          AddMonoidHom.add_apply, map_add, LinearMap.add_apply]))
    (fun c t a => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply]
      rw [e9X_zmod_smul_eq_nsmul c t, e9X_zmod_smul_eq_nsmul c a, map_nsmul (e9XPtHom L k),
        map_nsmul (e9XDeckMkHom (k + 1)), e9X_tmul_nsmul_swap])

theorem e9XFwd_tmul (k : ℕ) (t : D.T k) (a : cycLevel (k + 1)) :
    e9XFwd L k (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) t a) =
      e9XPt L k t ⊗ₜ[ℤ] cycLevelDeck.mk a :=
  TensorProduct.liftAddHom_tmul _ _ _ _

/-- The inverse map `P ⊗ y ↦ φ⁻¹(P) ⊗ y`. -/
def e9XBwd (k : ℕ) : ellTorsionTwist E Qb (k + 1) χ ⊗[ℤ] cycLevelDeck Qb (k + 1) →+ towMx D x k :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun P => AddMonoidHom.mk'
        (fun y => TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) ((L.φ k).symm P.pt) y.val)
        (fun y y' => by
          rw [cycLevelDeck.val_add, TwTensor.tmul_add]))
      (fun P P' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [show (P + P').pt = P.pt + P'.pt from rfl, map_add, TwTensor.add_tmul]))
    (fun r P y => by
      simp only [AddMonoidHom.mk'_apply]
      have h1 : (r • P).pt = r • P.pt := rfl
      have h2 : (r • y).val = r • y.val := rfl
      rw [h1, h2, map_zsmul]
      exact e9X_tmul_zsmul_swap (R := ZMod (2 ^ (k + 1))) r ((L.φ k).symm P.pt) y.val)

theorem e9XBwd_tmul (k : ℕ) (P : ellTorsionTwist E Qb (k + 1) χ) (y : cycLevelDeck Qb (k + 1)) :
    e9XBwd L k (P ⊗ₜ[ℤ] y) =
      TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) ((L.φ k).symm P.pt) y.val :=
  TensorProduct.liftAddHom_tmul _ _ _ _

/-- **The additive isomorphism** `T_k ⊗ ℤ/2^{k+1}[Γ_{k+1}] ≃ E[2^{k+1}](χ) ⊗_ℤ P_{k+1}`. -/
def e9XEquiv (k : ℕ) : towMx D x k ≃+ ellTorsionTwist E Qb (k + 1) χ ⊗[ℤ] cycLevelDeck Qb (k + 1) where
  toFun := e9XFwd L k
  invFun := e9XBwd L k
  left_inv v := by
    induction v using TwTensor.induction with
    | tmul t a =>
      rw [e9XFwd_tmul, e9XBwd_tmul]
      change TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) ((L.φ k).symm (L.φ k t)) a = _
      rw [AddEquiv.symm_apply_apply]
    | add v w hv hw => rw [map_add, map_add, hv, hw]
  right_inv w := by
    induction w using TensorProduct.inductionOn with
    | tmul P y =>
      rw [e9XBwd_tmul, e9XFwd_tmul]
      change ellTorsionTwist.mk (L.φ k ((L.φ k).symm P.pt)) ⊗ₜ[ℤ] cycLevelDeck.mk y.val = P ⊗ₜ[ℤ] y
      rw [AddEquiv.apply_symm_apply]
      rfl
    | add v w hv hw => rw [map_add, map_add, hv, hw]
  map_add' := map_add (e9XFwd L k)

theorem e9XEquiv_tmul (k : ℕ) (t : D.T k) (a : cycLevel (k + 1)) :
    e9XEquiv L k (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) t a) =
      e9XPt L k t ⊗ₜ[ℤ] cycLevelDeck.mk a :=
  e9XFwd_tmul L k t a

/-! ### Equivariance -/

/-- The diagonal action of `σ` on `E[2^{k+1}](χ) ⊗_ℤ P_{k+1}`. -/
abbrev e9XConcRho (k : ℕ) (σ : Gal(Qb/ℚ)) :
    ellTorsionTwist E Qb (k + 1) χ ⊗[ℤ] cycLevelDeck Qb (k + 1) →ₗ[ℤ]
      ellTorsionTwist E Qb (k + 1) χ ⊗[ℤ] cycLevelDeck Qb (k + 1) :=
  TensorProduct.map (DistribSMul.toAddMonoidHom (ellTorsionTwist E Qb (k + 1) χ) σ).toIntLinearMap
    (DistribSMul.toAddMonoidHom (cycLevelDeck Qb (k + 1)) σ).toIntLinearMap

theorem e9XEquiv_smul_tmul (k : ℕ) (σ : Gal(Qb/ℚ)) (t : D.T k) (a : cycLevel (k + 1)) :
    e9XEquiv L k (resKS (k16S M) σ • TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wtx x k) t a) =
      (σ • e9XPt L k t) ⊗ₜ[ℤ] (σ • cycLevelDeck.mk (Qbar := Qb) a) := by
  set u : ℤ := ((D.χ₀ (resKS (k16S M) σ) : ℤˣ) : ℤ) *
    ((sgnChar x (D.ψ (resKS (k16S M) σ)) : ℤˣ) : ℤ) with hu
  have hA : cycLevelDeck.mk (Qbar := Qb) (D.wtx x k (resKS (k16S M) σ) * a) =
      u • (σ • cycLevelDeck.mk (Qbar := Qb) a) := by
    apply cycLevelDeck.ext
    change D.wtx x k (resKS (k16S M) σ) * a =
      u • (MonoidAlgebra.single (cycCharLevel Qb (k + 1) σ)⁻¹ 1 * a)
    rw [PosTowerData.wtx_apply, L.hκ, MonoidAlgebra.of_apply, zsmul_eq_mul, hu, Int.cast_mul]
    ring
  have hB : σ • e9XPt L k t = u • e9XPt L k (resKS (k16S M) σ • t) := by
    apply ellTorsionTwist.ext
    rw [coe_smul_ellTorsionTwist]
    change ((χ σ : ℤˣ) : ℤ) • (σ • ((L.φ k t : ellTorsion E Qb (k + 1)) : ellPoints E Qb)) =
      u • ((L.φ k (resKS (k16S M) σ • t) : ellTorsion E Qb (k + 1)) : ellPoints E Qb)
    rw [L.φ_equiv, L.hχ, Units.val_mul]
  rw [TwTensor.gsmul_tmul, e9XEquiv_tmul, hA, hB, e9X_tmul_zsmul_swap]

/-- **`e9XEquiv` is equivariant**: `resKS σ` on the left, the diagonal action of `σ` on the right. -/
theorem e9XEquiv_smul (k : ℕ) (σ : Gal(Qb/ℚ)) (v : towMx D x k) :
    e9XEquiv L k (resKS (k16S M) σ • v) = e9XConcRho k σ (e9XEquiv L k v) := by
  induction v using TwTensor.induction with
  | tmul t a =>
    rw [e9XEquiv_smul_tmul, e9XEquiv_tmul]
    rfl
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, map_add]

/-! ### The isomorphism and the two squares -/

variable (hχo : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **The descent isomorphism** `(k16Infl M).obj (towMxDisc D x k) ≅ (concS E χ hχ).mod (k + 1)`. -/
def e9XIso (k : ℕ) : (k16Infl M).obj (towMxDisc D x k) ≅ (concS E χ hχo).mod (k + 1) :=
  ObjectProperty.isoMk _ (Action.mkIso (e9XEquiv L k).toAddCommGrpIso (fun σ => by
    ext v
    exact e9XEquiv_smul L k σ v))

theorem e9XIso_hom_apply (k : ℕ) (v : towMx D x k) :
    (e9XIso L hχo k).hom.hom.hom.hom v = e9XEquiv L k v := rfl

theorem e9XEquiv_towMxMu (k : ℕ) (v : towMx D x (k + 1)) :
    e9XEquiv L k (towMxMu D x k v) =
      ((concS E χ hχo).trans (k + 1)).hom.hom.hom (e9XEquiv L (k + 1) v) := by
  induction v using TwTensor.induction with
  | tmul t a =>
    rw [towMxMu_tmul, e9XEquiv_tmul, e9XEquiv_tmul]
    change e9XPt L k (D.τ k t) ⊗ₜ[ℤ] cycLevelDeck.mk (cycTransition (k + 1) a) =
      ellTorsionTwistTransition (k + 1) χ (e9XPt L (k + 1) t) ⊗ₜ[ℤ]
        cycLevelDeckTransition (k + 1) (cycLevelDeck.mk a)
    congr 1
    apply ellTorsionTwist.ext
    exact L.φ_τ k t
  | add v w hv hw =>
    rw [map_add, map_add, hv, hw, map_add (e9XEquiv L (k + 1))]
    exact (AddMonoidHom.map_add (((concS E χ hχo).trans (k + 1)).hom.hom.hom) _ _).symm

/-- **The transition square** against `(concS E χ hχ).trans (k + 1)`. -/
theorem e9XIso_trans (k : ℕ) :
    (k16Infl M).map (towMxMuDisc D x k) ≫ (e9XIso L hχo k).hom =
      (e9XIso L hχo (k + 1)).hom ≫ (concS E χ hχo).trans (k + 1) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext v
  exact e9XEquiv_towMxMu L hχo k v

theorem e9XEquiv_act (k : ℕ) (r : cycLevel (k + 1)) (v : towMx D x k) :
    e9XEquiv L k (r • v) =
      (((concS E χ hχo).act (k + 1) r).asHom).hom.hom.hom (e9XEquiv L k v) := by
  induction v using TwTensor.induction with
  | tmul t a =>
    rw [TwTensor.smul_tmul, e9XEquiv_tmul, e9XEquiv_tmul]
    rfl
  | add v w hv hw =>
    rw [smul_add, map_add, map_add, hv, hw]
    exact (map_add _ _ _).symm

/-- **The action square** against `(concS E χ hχ).act (k + 1)`. -/
theorem e9XIso_act (k : ℕ) (r : cycLevel (k + 1)) :
    (k16Infl M).map (towMxActDisc D x k r) ≫ (e9XIso L hχo k).hom =
      (e9XIso L hχo k).hom ≫ ((concS E χ hχo).act (k + 1) r).asHom := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext v
  exact e9XEquiv_act L hχo k r v

end ZInQ.Manuscript.RC.Even.AppE
