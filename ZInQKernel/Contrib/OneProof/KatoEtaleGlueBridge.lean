import ZInQKernel.Contrib.OneProof.K16IwasawaGlueMod
import ZInQKernel.Contrib.OneProof.K16CoeffConcrete
import ZInQKernel.Contrib.OneProof.KatoEtaleDeltaCohomology

/-! # Bridge: the glue's coefficient sheaves in the `galCoindTensor` coefficient form

The glue's concrete coefficient system (`concS`) has level sheaves
`concX n = η_*(A_n ⊗ ℤ/2ⁿ[Γ_n])`, `A_n = T/2ⁿ(χ)` (`concA`), `P_n = ℤ/2ⁿ[Γ_n]` with the inverse deck
action `g • x = [κ_n g]⁻¹ x` (`concP`). Our coefficient form is
`galoisSheaf (galCoindTensor q₊ A_n)`
for `q₊ = deltaCPi n ∘ katoGBQ n`, with `galCoindTensor q A` the functions `Γ_n → A`,
`(σ f)(x) = σ (f (x q σ))`.

## (G1) Level objects

* `katoGL_q_eq`: `q₊ = cycCharLevel` (the two mod-`2^{n+2}` cyclotomic characters agree).
* `katoGLLevelIso`: `A ⊗ ℤ/2ⁿ[Γ_n] ≅ galCoindTensor q₊ A` for every discrete `A` killed by `2ⁿ`,
  `a ⊗ p ↦ (x ↦ p(x) a)`, inverse `f ↦ ∑ₓ f(x) ⊗ [x]`. Conventions: multiplication by `[γ]` is
  translation by `γ⁻¹` (`katoGLLevelIso_rmul`); the augmentation is `galCoindSum`
  (`katoGLLevelIso_sum`); the projection `deltaCModProj` from the `G_n`-level is
  `f ↦ ∑_g f(g) ⊗ [π₊ g]` (`katoGLLevelIso_proj`); the glue's transition `τA ⊗ τP` is our
  Γ-transition `katoGLTrans` (`τA` on values, then `deltaCModProj` along `Γ_{n+1} → Γ_n`)
  (`katoGLLevelIso_trans`).
* `katoGLSheafIso`: `concX n ≅ katoDCSheaf M (galCoindTensor q₊ A_n)`, compatible with the
  transitions (`katoGLSheafIso_trans`) and the actions (`katoGLSheafIso_act`); `katoGLProjToGlue`
  is `p₊ˢ` read in `concX`.
* `katoGLAct`: the transported `ℤ/2ⁿ[Γ_n]`-action on our sheaves (`[γ]` acts by translation by
  `γ⁻¹`, `katoGLAct_single`; it is the only such action, `katoGLAct_unique`), compatible with our
  transitions (`katoGL_hc`).

## (G2) Diagonal limits

* `katoGLLimEquiv`: isomorphic coefficient systems have `Λ`-isomorphic limits `lim_k H(X k)`.
* `katoGLMj`, `katoGLH2j`, `katoGLMfull`, `katoGLH2full`: `R ⊗ lim_k H^q(Y, j_* concX k)` and
  `R ⊗ lim_k H^q(U, concX k)` are `R ⊗ lim_k` of the same groups for our sheaves; the first K16 maps
  (`k16FNat`, which is `katoK16GlobalNatQ`: `katoGL_FNat_one`, `katoGL_FNat_two`) match
  (`katoGLMj_f₁`, `katoGLH2j_f₂`); so do the cofiber terms and `π₁`, `c₂` at the limit level
  (`katoGLLimHc1`, `katoGLLimHc2`, `katoGLLim_π₁`, `katoGLLim_c₂`).
* `katoGLConeMj`, `katoGLConeH2j`, `katoGLConeMfull`, `katoGLConeH2full`, `katoGLCone_f₁`,
  `katoGLCone_f₂`: the same for the fields of `katoK16ConeDataMod` at `concS` (`katoGLCone`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

universe v

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone

/-- The discrete topology on `Γ_n` (local instance). -/
local instance katoGLTop (n : ℕ) : TopologicalSpace (CycGroup n) := ⊥

/-- `Γ_n` is discrete (local instance). -/
local instance katoGLDiscrete (n : ℕ) : DiscreteTopology (CycGroup n) := ⟨rfl⟩

theorem katoGL_chi_eq (n : ℕ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    deltaCChi n (katoGBQ n σ) = cycCharMod katoGTOmega n σ := by
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (DeltaCField n)
  set ζ := IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (DeltaCField n) with hζdef
  have hι : IsPrimitiveRoot (algebraMap (Kn n) katoGTOmega ζ) (2 ^ (n + 2)) :=
    hζ.map_of_injective (algebraMap (Kn n) katoGTOmega).injective
  have h1 := cycCharMod_spec katoGTOmega n σ hι.pow_eq_one
  have h2 : σ (algebraMap (Kn n) katoGTOmega ζ) =
      algebraMap (Kn n) katoGTOmega ζ ^ ((deltaCChi n (katoGBQ n σ) : ZMod (2 ^ (n + 2)))).val := by
    rw [← AlgEquiv.restrictNormal_commutes, ← map_pow]
    congr 1
    exact deltaCChi_spec n (katoGBQ n σ)
  have h3 := hι.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h2.symm.trans h1)
  exact Units.ext (ZMod.val_injective _ h3)

theorem katoGL_q_eq (n : ℕ) : (deltaCPi n).comp (katoGBQ n) = cycCharLevel katoGTOmega n := by
  ext σ
  change cycProjHom n (deltaCChi n (katoGBQ n σ)) = cycProjHom n (cycCharMod katoGTOmega n σ)
  rw [katoGL_chi_eq]


section Level

/-- `q₊ = deltaCPi n ∘ katoGBQ n : Gal(Ω/ℚ) →* Γ_n`. -/
abbrev katoGLq (n : ℕ) : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* CycGroup n :=
  (deltaCPi n).comp (katoGBQ n)

theorem katoGLq_continuous (n : ℕ) : Continuous (katoGLq n) :=
  deltaC_continuous_comp (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)

/-- Our level coefficient functor `A ↦ A ⊗ ℤ[Γ_n]` (functions `Γ_n → A`) for `q₊`. -/
abbrev katoGLCoind (n : ℕ) :
    DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) ⥤ DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  galCoindTensor (katoGLq n) (katoGLq_continuous n)

theorem katoGL_nsmul_mod {V : Type*} [AddCommGroup V] {N : ℕ} {a : V} (h : N • a = 0) (m : ℕ) :
    (m % N) • a = m • a := by
  conv_rhs => rw [← Nat.mod_add_div m N, add_nsmul, mul_nsmul, h, nsmul_zero, add_zero]

theorem katoGL_val_add_smul {N : ℕ} [NeZero N] {V : Type*} [AddCommGroup V] {a : V}
    (h : N • a = 0) (u v : ZMod N) : (u + v).val • a = u.val • a + v.val • a := by
  rw [ZMod.val_add, katoGL_nsmul_mod h, add_nsmul]

theorem katoGL_val_one_smul {N : ℕ} {V : Type*} [AddCommGroup V] {a : V} (h : N • a = 0) :
    (1 : ZMod N).val • a = a := by
  rw [ZMod.val_one_eq_one_mod, katoGL_nsmul_mod h, one_nsmul]

variable (n : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
  (hA : ∀ a : A.obj.V, (2 ^ n : ℕ) • a = 0)

/-- The pairing `(a, p) ↦ (x ↦ p(x) a)`. -/
def katoGLPsiBil : A.obj.V →+ cycLevelDeck Qb n →+ (CycGroup n → A.obj.V) where
  toFun a :=
    { toFun := fun p x => (p.val.coeff x).val • a
      map_zero' := by
        funext x
        change ((0 : cycLevel n).coeff x).val • a = 0
        rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, ZMod.val_zero, zero_nsmul]
      map_add' := fun p p' => by
        funext x
        change ((p.val + p'.val).coeff x).val • a =
          (p.val.coeff x).val • a + (p'.val.coeff x).val • a
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, katoGL_val_add_smul (hA a)] }
  map_zero' := by
    ext p x
    exact nsmul_zero _
  map_add' a a' := by
    ext p x
    exact nsmul_add _ _ _

/-- `Ψ : A ⊗ ℤ/2ⁿ[Γ_n] → (Γ_n → A)`, `a ⊗ p ↦ (x ↦ p(x) a)`. -/
def katoGLPsi : (A.obj.V ⊗[ℤ] cycLevelDeck Qb n) →+ (CycGroup n → A.obj.V) :=
  TensorProduct.liftAddHom (katoGLPsiBil n A hA) (fun r a p => by
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply])

theorem katoGLPsi_tmul (a : A.obj.V) (p : cycLevelDeck Qb n) (x : CycGroup n) :
    katoGLPsi n A hA (a ⊗ₜ p) x = (p.val.coeff x).val • a := rfl

/-- `Φ : (Γ_n → A) → A ⊗ ℤ/2ⁿ[Γ_n]`, `f ↦ ∑ₓ f(x) ⊗ [x]`. -/
def katoGLPhi : (CycGroup n → A.obj.V) →+ (A.obj.V ⊗[ℤ] cycLevelDeck Qb n) where
  toFun f := ∑ x, f x ⊗ₜ cycLevelDeck.mk (MonoidAlgebra.single x 1)
  map_zero' := by simp only [Pi.zero_apply, TensorProduct.zero_tmul, Finset.sum_const_zero]
  map_add' f f' := by simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]

include hA in
theorem katoGLPsi_phi (f : CycGroup n → A.obj.V) : katoGLPsi n A hA (katoGLPhi n A f) = f := by
  funext y
  change (katoGLPsi n A hA (∑ x, f x ⊗ₜ cycLevelDeck.mk (MonoidAlgebra.single x 1))) y = f y
  rw [map_sum, Finset.sum_apply]
  simp only [katoGLPsi_tmul, cycLevelDeck.val_mk, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single y]
  · rw [ite_eq_left rfl, katoGL_val_one_smul (hA (f y))]
  · intro x _ hx
    rw [ite_eq_right hx, ZMod.val_zero, zero_nsmul]
  · intro h
    exact absurd (Finset.mem_univ y) h

theorem katoGLPhi_psi (t : A.obj.V ⊗[ℤ] cycLevelDeck Qb n) :
    katoGLPhi n A (katoGLPsi n A hA t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
    change ∑ x, katoGLPsi n A hA (a ⊗ₜ p) x ⊗ₜ cycLevelDeck.mk (MonoidAlgebra.single x 1) = a ⊗ₜ p
    simp only [katoGLPsi_tmul]
    have hs : ∀ x : CycGroup n, ((p.val.coeff x).val • a) ⊗ₜ[ℤ]
        (cycLevelDeck.mk (Qbar := Qb) (MonoidAlgebra.single x (1 : ZMod (2 ^ n)))) =
        a ⊗ₜ[ℤ] (cycLevelDeck.mk (MonoidAlgebra.single x (p.val.coeff x))) := by
      intro x
      rw [← natCast_zsmul, TensorProduct.smul_tmul]
      congr 1
      apply cycLevelDeck.ext
      change ((((p.val.coeff x).val : ℕ) : ℤ) •
          (MonoidAlgebra.single x (1 : ZMod (2 ^ n)) : cycLevel n)) =
        MonoidAlgebra.single x (p.val.coeff x)
      rw [MonoidAlgebra.smul_single, natCast_zsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [Finset.sum_congr rfl (fun x _ => hs x), ← TensorProduct.tmul_sum]
    congr 1
    apply cycLevelDeck.ext
    change (∑ x : CycGroup n, MonoidAlgebra.single x (p.val.coeff x) : cycLevel n) = p.val
    apply MonoidAlgebra.ext
    rw [MonoidAlgebra.coeff_sum]
    ext y
    simp only [MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply]
    rw [Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y)]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- **The level identification on Galois modules**: `A ⊗ ℤ/2ⁿ[Γ_n]` (inverse deck action, the
glue's `concP`) is `galCoindTensor q₊ A` (functions `Γ_n → A`, `(σ f)(x) = σ (f (x q₊ σ))`), by
`a ⊗ p ↦ (x ↦ p(x) a)`, with inverse `f ↦ ∑ₓ f(x) ⊗ [x]`. -/
def katoGLLevelIso :
    (show DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) from tensObj A (concP n)) ≅
      (katoGLCoind n).obj A :=
  ObjectProperty.isoMk _ (Action.mkIso
    (AddEquiv.toAddCommGrpIso
      { toFun := katoGLPsi n A hA
        invFun := katoGLPhi n A
        left_inv := katoGLPhi_psi n A hA
        right_inv := katoGLPsi_phi n A hA
        map_add' := map_add _ })
    (fun σ => tens_hom_ext (fun a p => by
      funext x
      change ((MonoidAlgebra.single (cycCharLevel Qb n σ)⁻¹ (1 : ZMod (2 ^ n)) *
          cycLevelDeck.val (Qbar := Qb) p).coeff x).val • (A.obj.ρ σ).asHom.hom a =
        (A.obj.ρ σ).asHom.hom (((cycLevelDeck.val (Qbar := Qb) p).coeff (x * katoGLq n σ)).val • a)
      rw [map_nsmul, MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_inv,
        show katoGLq n σ = cycCharLevel Qb n σ from DFunLike.congr_fun (katoGL_q_eq n) σ,
        mul_comm])))

theorem katoGLLevelIso_hom_tmul (a : A.obj.V) (p : cycLevelDeck Qb n) :
    (katoGLLevelIso n A hA).hom.hom.hom.hom (a ⊗ₜ p) = fun x => (p.val.coeff x).val • a := rfl

theorem katoGLLevelIso_inv_apply (f : CycGroup n → A.obj.V) :
    (katoGLLevelIso n A hA).inv.hom.hom.hom f =
      ∑ x, f x ⊗ₜ cycLevelDeck.mk (MonoidAlgebra.single x 1) := rfl

end Level

section Trans

theorem katoGLq_red (n : ℕ) : (cycGroupReduction n).comp (katoGLq (n + 1)) = katoGLq n := by
  show (cycGroupReduction n).comp ((deltaCPi (n + 1)).comp (katoGBQ (n + 1))) =
    (deltaCPi n).comp (katoGBQ n)
  rw [katoGL_q_eq, katoGL_q_eq]
  ext σ
  exact congrArg Multiplicative.toAdd (cycCharLevel_transition n σ)

/-- `galCoindTensor q = galCoindTensor q'` for `q = q'` (identity on functions). -/
def katoGLCongr {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
    {q q' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Γ} (h : q = q') (hq : Continuous q)
    (hq' : Continuous q') : galCoindTensor q hq ≅ galCoindTensor q' hq' :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun σ => by
    ext f
    funext x
    change (M.obj.ρ σ).asHom.hom (f (x * q σ)) = (M.obj.ρ σ).asHom.hom (f (x * q' σ))
    rw [h]))) (fun _ => rfl)

variable (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (τA : ∀ n, A (n + 1) ⟶ A n)

/-- **Our Γ-transition** `A_{n+1} ⊗ ℤ[Γ_{n+1}] → A_n ⊗ ℤ[Γ_n]`: `τA` on values, then the fibre sum
along `Γ_{n+1} → Γ_n` (`deltaCModProj`). -/
def katoGLTrans (n : ℕ) : (katoGLCoind (n + 1)).obj (A (n + 1)) ⟶ (katoGLCoind n).obj (A n) :=
  (katoGLCoind (n + 1)).map (τA n) ≫
    (deltaCModProj (katoGLq (n + 1)) (cycGroupReduction n) (katoGLq_continuous (n + 1))).app (A n) ≫
      (katoGLCongr (katoGLq_red n) _ (katoGLq_continuous n)).hom.app (A n)

theorem katoGLTrans_apply (n : ℕ) (f : CycGroup (n + 1) → (A (n + 1)).obj.V) (y : CycGroup n) :
    (katoGLTrans A τA n).hom.hom.hom f y =
      ∑ᶠ x, if cycGroupReduction n x = y then (τA n).hom.hom.hom (f x) else 0 := rfl

theorem katoGL_cast_val_smul {n : ℕ} {W : Type*} [AddCommGroup W] {b : W} (hb : (2 ^ n : ℕ) • b = 0)
    (u : ZMod (2 ^ (n + 1))) : (cycCoeffReduction n u).val • b = u.val • b := by
  change (ZMod.cast u : ZMod (2 ^ n)).val • b = u.val • b
  rw [ZMod.cast_eq_val, ZMod.val_natCast, katoGL_nsmul_mod hb]

theorem katoGL_trans_aux {n : ℕ} {V W : Type*} [AddCommGroup V] [AddCommGroup W] (t : V →+ W)
    {a : V} (ha : (2 ^ (n + 1) : ℕ) • a = 0) (hb : (2 ^ n : ℕ) • t a = 0)
    (r : cycLevel (n + 1)) (y : CycGroup n) :
    (∑ᶠ x, if cycGroupReduction n x = y then t ((r.coeff x).val • a) else 0) =
      ((cycTransition n r).coeff y).val • t a := by
  rw [finsum_eq_sum_of_fintype]
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, ZMod.val_zero, zero_nsmul, map_zero,
      ite_self, Finset.sum_const_zero]
  | add r s hr hs =>
    conv_rhs => rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, katoGL_val_add_smul hb]
    rw [← hr, ← hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, katoGL_val_add_smul ha, map_add]
    split_ifs
    · rfl
    · rw [add_zero]
  | single m u =>
    have hT : cycTransition n (MonoidAlgebra.single m u) =
        MonoidAlgebra.single (cycGroupReduction n m) (cycCoeffReduction n u) := by
      simp only [cycTransition, RingHom.coe_comp, Function.comp_apply,
        MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single]
    rw [hT, Finset.sum_eq_single m]
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true, map_nsmul]
      split_ifs
      · rw [katoGL_cast_val_smul hb]
      · rw [ZMod.val_zero, zero_nsmul]
    · intro x _ hx
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hx, ite_false,
        ZMod.val_zero, zero_nsmul, map_zero, ite_self]
    · intro h
      exact absurd (Finset.mem_univ m) h

/-- **The level identification is compatible with the transitions**: the glue's
`τA ⊗ τP` (`GaloisCoeffSystem.ofTensor`) corresponds to our Γ-transition. -/
theorem katoGLLevelIso_trans (hA : ∀ n (a : (A n).obj.V), (2 ^ n : ℕ) • a = 0) (n : ℕ) :
    (katoGLLevelIso (n + 1) (A (n + 1)) (hA (n + 1))).hom ≫ katoGLTrans A τA n =
      (show (show DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) from
          tensObj (A (n + 1)) (concP (n + 1))) ⟶
          (show DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) from tensObj (A n) (concP n)) from
        tensMap (τA n) (concP (n + 1)) ≫ tensMapRight (A n) (concτP n)) ≫
        (katoGLLevelIso n (A n) (hA n)).hom := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  refine tens_hom_ext (fun a p => ?_)
  funext y
  change (∑ᶠ x, if cycGroupReduction n x = y then (τA n).hom.hom.hom
      (((cycLevelDeck.val (Qbar := Qb) p).coeff x).val • a) else 0) =
    ((cycTransition n (cycLevelDeck.val (Qbar := Qb) p)).coeff y).val • (τA n).hom.hom.hom a
  exact katoGL_trans_aux (τA n).hom.hom.hom (hA (n + 1) a) (hA n _) _ y

end Trans

section Conventions

variable (n : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
  (hA : ∀ a : A.obj.V, (2 ^ n : ℕ) • a = 0)

/-- **Conventions**: multiplication by `[γ]` on `ℤ/2ⁿ[Γ_n]` (the glue's `concRG`) is our
translation by `γ⁻¹`, `(f · γ⁻¹)(x) = f (γ⁻¹ x)`. -/
theorem katoGLLevelIso_rmul (γ : CycGroup n) :
    (show (show DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) from tensObj A (concP n)) ⟶
        (show DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) from tensObj A (concP n)) from
      tensMapRight A (concRG n γ)) ≫ (katoGLLevelIso n A hA).hom =
      (katoGLLevelIso n A hA).hom ≫
        (galCoindTensorTranslate (katoGLq n) (katoGLq_continuous n) γ⁻¹).app A := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  refine tens_hom_ext (fun a p => ?_)
  funext x
  change ((MonoidAlgebra.single γ (1 : ZMod (2 ^ n)) *
      cycLevelDeck.val (Qbar := Qb) p).coeff x).val • a =
    ((cycLevelDeck.val (Qbar := Qb) p).coeff (γ⁻¹ * x)).val • a
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]

/-- The augmentation: our `galCoindSum` is `a ⊗ p ↦ ε(p) a`, `ε(p) = ∑ₓ p(x)`. -/
theorem katoGLLevelIso_sum (a : A.obj.V) (p : cycLevelDeck Qb n) :
    ((galCoindSum (katoGLq n) (katoGLq_continuous n)).app A).hom.hom.hom
        ((katoGLLevelIso n A hA).hom.hom.hom.hom (a ⊗ₜ p)) =
      (∑ x, p.val.coeff x).val • a := by
  change ∑ᶠ x, (p.val.coeff x).val • a = _
  rw [finsum_eq_sum_of_fintype]
  let φ : ZMod (2 ^ n) →+ A.obj.V :=
    { toFun := fun u => u.val • a
      map_zero' := by rw [ZMod.val_zero, zero_nsmul]
      map_add' := katoGL_val_add_smul (hA a) }
  exact (map_sum φ _ _).symm

/-- **The coefficient projection** `p₊ = deltaCModProj` from the `G_n`-level, read in the glue's
coordinates: `f ↦ ∑_g f(g) ⊗ [π₊ g]`. -/
theorem katoGLLevelIso_proj (f : katoTowG n → A.obj.V) :
    (katoGLLevelIso n A hA).inv.hom.hom.hom
        (((deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app A).hom.hom.hom f) =
      ∑ g, f g ⊗ₜ cycLevelDeck.mk (MonoidAlgebra.single (deltaCPi n g) 1) := by
  change ∑ x, (∑ᶠ g, if deltaCPi n g = x then f g else 0) ⊗ₜ
      cycLevelDeck.mk (Qbar := Qb) (MonoidAlgebra.single x (1 : ZMod (2 ^ n))) = _
  simp only [finsum_eq_sum_of_fintype, TensorProduct.sum_tmul, TensorProduct.ite_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finset.sum_ite_eq Finset.univ (deltaCPi n g), ite_eq_left (Finset.mem_univ _)]
  rfl

end Conventions

section Sheaf

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- `2ⁿ` kills `A_n = T/2ⁿ(χ)`. -/
theorem katoGL_concA_tors (n : ℕ) (a : (concA E χ hχ n).obj.V) : (2 ^ n : ℕ) • a = 0 := by
  have hP := (Submodule.mem_torsionBy_iff _ _).mp
    (ellTorsionTwist.pt (E := E) (Qbar := Qb) (χ := χ) (n := n) a).2
  apply ellTorsionTwist.ext (χ := χ)
  change (2 ^ n : ℕ) • ((ellTorsionTwist.pt (E := E) (Qbar := Qb) (χ := χ) (n := n) a :
    ellTorsion E Qb n) : ellPoints E Qb) = 0
  rw [← natCast_zsmul]
  exact hP

/-- Inflation along the identity is the identity. -/
def katoGLInflIso (X : DiscreteModCat (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (inflation (K := ℚ) (Ω := katoGTOmega) (MonoidHom.id _) continuous_id).obj X ≅
      (show DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) from X) :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

/-- **(G1) The level objects**: the glue's `concX n = η_*(A_n ⊗ ℤ/2ⁿ[Γ_n])` is
`galoisSheaf (A_n ⊗ ℤ[Γ_n])` in the coefficient form of `katoDCSheaf` (`galCoindTensor q₊`). -/
def katoGLSheafIso (n : ℕ) :
    concX (M := M) E χ hχ n ≅ (katoDCSheaf M).obj ((katoGLCoind n).obj (concA E χ hχ n)) :=
  (galoisSheaf (katoGTEtaQ M) katoGTOmega).mapIso
    (katoGLInflIso ((concS E χ hχ).mod n) ≪≫ katoGLLevelIso n (concA E χ hχ n)
      (katoGL_concA_tors E χ hχ n))

/-- **The coefficient projection on sheaves**: `p₊ˢ = katoDCp` (from the `G_n`-induced sheaf
`π_{n*}π_n^{-1}`-form) followed by the level identification, landing in the glue's `concX n`. -/
def katoGLProjToGlue (n : ℕ) :
    (katoDCSheaf M).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (concA E χ hχ n)) ⟶
      concX (M := M) E χ hχ n :=
  katoDCp n M (concA E χ hχ n) ≫ (katoGLSheafIso M E χ hχ n).inv

/-- `katoGLProjToGlue` is the sheaf map of `f ↦ ∑_g f(g) ⊗ [π₊ g]` (`katoGLLevelIso_proj`). -/
theorem katoGLProjToGlue_eq (n : ℕ) :
    katoGLProjToGlue M E χ hχ n = (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
      ((deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app (concA E χ hχ n) ≫
        (katoGLLevelIso n (concA E χ hχ n) (katoGL_concA_tors E χ hχ n)).inv ≫
          (katoGLInflIso ((concS E χ hχ).mod n)).inv) :=
  ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map_comp _ _).symm

/-- Our coefficient sheaves `galoisSheaf (A_n ⊗ ℤ[Γ_n])` (coefficient form `galCoindTensor q₊`). -/
abbrev katoGLX (n : ℕ) : EtaleAb (katoTowU M) :=
  (katoDCSheaf M).obj ((katoGLCoind n).obj (concA E χ hχ n))

/-- Our transitions: the sheaf maps of the Γ-transitions. -/
abbrev katoGLτ (n : ℕ) : katoGLX M E χ hχ (n + 1) ⟶ katoGLX M E χ hχ n :=
  (katoDCSheaf M).map (katoGLTrans (concA E χ hχ) (concτA E χ hχ) n)

/-- **(G1) compatibility with the transitions**: the glue's `coeffτ` is our Γ-transition. -/
theorem katoGLSheafIso_trans (n : ℕ) :
    (katoGLSheafIso M E χ hχ (n + 1)).hom ≫ katoGLτ M E χ hχ n =
      coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n ≫
        (katoGLSheafIso M E χ hχ n).hom := by
  have h := katoGLLevelIso_trans (concA E χ hχ) (concτA E χ hχ) (katoGL_concA_tors E χ hχ) n
  refine ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map_comp _ _).symm.trans
    (Eq.trans ?_ ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map_comp _ _))
  exact congrArg (galoisSheaf (katoGTEtaQ M) katoGTOmega).map h

/-- **(G1) compatibility with the actions**: `[γ] ∈ ℤ/2ⁿ[Γ_n]` (the glue's `coeffAct`) acts on our
sheaf by translation by `γ⁻¹`. -/
theorem katoGLSheafIso_act (n : ℕ) (γ : CycGroup n) :
    (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n
        (MonoidAlgebra.single γ 1)).asHom ≫ (katoGLSheafIso M E χ hχ n).hom =
      (katoGLSheafIso M E χ hχ n).hom ≫
        (katoDCSheaf M).map
          ((galCoindTensorTranslate (katoGLq n) (katoGLq_continuous n) γ⁻¹).app
            (concA E χ hχ n)) := by
  have h := katoGLLevelIso_rmul n (concA E χ hχ n) (katoGL_concA_tors E χ hχ n) γ
  refine ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map_comp _ _).symm.trans
    (Eq.trans ?_ ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map_comp _ _))
  exact congrArg (galoisSheaf (katoGTEtaQ M) katoGTOmega).map h

/-- Our `ℤ/2ⁿ[Γ_n]`-action on `galoisSheaf (A_n ⊗ ℤ[Γ_n])`, transported along `katoGLSheafIso`
(on group elements it is translation by `γ⁻¹`, `katoGLAct_single`). -/
def katoGLAct (n : ℕ) : cycLevel n →+* End (katoGLX M E χ hχ n) where
  toFun r := (katoGLSheafIso M E χ hχ n).conj
    (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n r)
  map_one' := by rw [map_one, map_one]
  map_mul' r s := by rw [map_mul, map_mul]
  map_zero' := by
    apply End.ext
    rw [Iso.conj_apply_asHom, map_zero]
    change _ ≫ 0 ≫ _ = 0
    rw [zero_comp, comp_zero]
  map_add' r s := by
    apply End.ext
    rw [Iso.conj_apply_asHom, map_add]
    change _ ≫ ((coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n
        r).asHom +
      (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n s).asHom) ≫ _ =
      (((katoGLSheafIso M E χ hχ n).conj
        (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n r)).asHom +
      ((katoGLSheafIso M E χ hχ n).conj
        (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n s)).asHom)
    rw [Iso.conj_apply_asHom, Iso.conj_apply_asHom, Preadditive.add_comp, Preadditive.comp_add]

theorem katoGLAct_asHom (n : ℕ) (r : cycLevel n) :
    (katoGLAct M E χ hχ n r).asHom = (katoGLSheafIso M E χ hχ n).inv ≫
      (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n r).asHom ≫
        (katoGLSheafIso M E χ hχ n).hom :=
  Iso.conj_apply_asHom _ _

/-- **The action in our coefficient form**: `[γ]` acts by translation by `γ⁻¹`. -/
theorem katoGLAct_single (n : ℕ) (γ : CycGroup n) :
    (katoGLAct M E χ hχ n (MonoidAlgebra.single γ 1)).asHom =
      (katoDCSheaf M).map
        ((galCoindTensorTranslate (katoGLq n) (katoGLq_continuous n) γ⁻¹).app
          (concA E χ hχ n)) := by
  rw [katoGLAct_asHom, katoGLSheafIso_act, Iso.inv_hom_id_assoc]

/-- **The action is determined by translations**: any ring action on our sheaves with `[γ]`
acting by translation by `γ⁻¹` is `katoGLAct`. -/
theorem katoGLAct_unique (n : ℕ) (f : cycLevel n →+* End (katoGLX M E χ hχ n))
    (hf : ∀ γ : CycGroup n, (f (MonoidAlgebra.single γ 1)).asHom =
      (katoDCSheaf M).map
        ((galCoindTensorTranslate (katoGLq n) (katoGLq_continuous n) γ⁻¹).app (concA E χ hχ n))) :
    f = katoGLAct M E χ hχ n := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    exact congrArg (fun φ => φ r) (RingHom.ext_zmod (f.comp MonoidAlgebra.singleOneRingHom)
      ((katoGLAct M E χ hχ n).comp MonoidAlgebra.singleOneRingHom))
  · intro γ
    apply End.ext
    rw [hf, katoGLAct_single]

/-- The `ℤ/2ⁿ[Γ_n]`-actions on our sheaves commute with our Γ-transitions. -/
theorem katoGL_hc : IsCompatAction cycTransition (katoGLX M E χ hχ) (katoGLτ M E χ hχ)
    (katoGLAct M E χ hχ) := by
  intro n r
  have hc := conc_hc E χ hχ (M := M) n r
  have ht := katoGLSheafIso_trans M E χ hχ n
  have h2 : katoGLτ M E χ hχ n ≫ (katoGLSheafIso M E χ hχ n).inv =
      (katoGLSheafIso M E χ hχ (n + 1)).inv ≫
        coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n := by
    rw [Iso.comp_inv_eq, Category.assoc, ← ht, Iso.inv_hom_id_assoc]
  rw [katoGLAct_asHom, katoGLAct_asHom, Category.assoc, Category.assoc, ht, ← Category.assoc
    (katoGLτ M E χ hχ n), h2, Category.assoc, reassoc_of% hc]

end Sheaf

section Transport

variable {C : Type*} [Category C] [Preadditive C] {X X' : ℕ → C} {τ : ∀ n, X (n + 1) ⟶ X n}
  {τ' : ∀ n, X' (n + 1) ⟶ X' n} {act : ∀ n, cycLevel n →+* End (X n)}
  {act' : ∀ n, cycLevel n →+* End (X' n)} (e : ∀ n, X n ≅ X' n)
  (hact : ∀ n r, (act' n r).asHom = (e n).inv ≫ (act n r).asHom ≫ (e n).hom)
  (H : C ⥤ AddCommGrpCat.{v}) [H.Additive]

/-- Isomorphic coefficient systems give `Λ`-linearly isomorphic `H(X n)`. -/
def katoGLLamEquiv (n : ℕ) :
    lamObj cycTransition X act H n ≃ₗ[cycIwasawaRing] lamObj cycTransition X' act' H n where
  toAddEquiv := (H.mapIso (e n)).addCommGroupIsoToAddEquiv
  map_smul' l y := by
    have h : H.map (e n).hom ≫ H.map (act' n (seqRingLimProj cycTransition n l)).asHom =
        H.map (act n (seqRingLimProj cycTransition n l)).asHom ≫ H.map (e n).hom := by
      rw [← H.map_comp, ← H.map_comp, hact, Iso.hom_inv_id_assoc]
    exact (congrArg (fun φ => φ.hom y) h).symm

theorem katoGLLamEquiv_apply (n : ℕ) (y : lamObj cycTransition X act H n) :
    katoGLLamEquiv e hact H n y = (H.map (e n).hom).hom y := rfl

variable {e} (hτ : ∀ n, (e (n + 1)).hom ≫ τ' n = τ n ≫ (e n).hom)
  (hc : IsCompatAction cycTransition X τ act) (hc' : IsCompatAction cycTransition X' τ' act')

include hτ in
theorem katoGLLamEquiv_trans (n : ℕ) (x : lamObj cycTransition X act H (n + 1)) :
    katoGLLamEquiv e hact H n (lamTrans H hc n x) =
      lamTrans H hc' n (katoGLLamEquiv e hact H (n + 1) x) := by
  have h := congrArg (fun φ => (H.map φ).hom x) (hτ n)
  simp only [H.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h
  exact h.symm

/-- **The limits agree**: `lim_n H(X n) ≃ lim_n H(X' n)` over `Λ`. -/
def katoGLLimEquiv :
    seqLim (A := fun n => lamObj cycTransition X act H n) (lamTrans H hc) ≃ₗ[cycIwasawaRing]
      seqLim (A := fun n => lamObj cycTransition X' act' H n) (lamTrans H hc') :=
  seqLimEquivOfEquiv (A := fun n => lamObj cycTransition X act H n)
    (B := fun n => lamObj cycTransition X' act' H n) _ _ (katoGLLamEquiv e hact H)
    (katoGLLamEquiv_trans hact H hτ hc hc')

end Transport

section Diagonal

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- The glue's `Λ`-linear tower for `concX` (`katoK16LamTower`, the tower of
`katoK16ConeDataMod`). -/
abbrev katoGLGlueTower : K16Tower cycIwasawaRing :=
  katoK16LamTower ℚ M (conc_hc E χ hχ (M := M))

/-- The same tower for our sheaves `galoisSheaf (A_k ⊗ ℤ[Γ_k])` with our Γ-transitions. -/
abbrev katoGLOurTower : K16Tower cycIwasawaRing :=
  katoK16LamTower ℚ M (katoGL_hc M E χ hχ)

/-- `lim_k H¹(Y, j_* concX k) ≃ lim_k H¹(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))`. -/
def katoGLLimHj1 :
    (katoGLGlueTower M E χ hχ).limHj1 ≃ₗ[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHj1 :=
  katoGLLimEquiv (katoGLAct_asHom M E χ hχ) (k16TermJ (katoFullOpen ℚ M) 1)
    (katoGLSheafIso_trans M E χ hχ) (conc_hc E χ hχ) (katoGL_hc M E χ hχ)

/-- `lim_k H²(Y, j_* concX k) ≃ lim_k H²(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))`. -/
def katoGLLimHj2 :
    (katoGLGlueTower M E χ hχ).limHj2 ≃ₗ[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHj2 :=
  katoGLLimEquiv (katoGLAct_asHom M E χ hχ) (k16TermJ (katoFullOpen ℚ M) 2)
    (katoGLSheafIso_trans M E χ hχ) (conc_hc E χ hχ) (katoGL_hc M E χ hχ)

/-- `lim_k H¹(U, concX k) ≃ lim_k H¹(U, galoisSheaf (A_k ⊗ ℤ[Γ_k]))`. -/
def katoGLLimHf1 :
    (katoGLGlueTower M E χ hχ).limHf1 ≃ₗ[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHf1 :=
  katoGLLimEquiv (katoGLAct_asHom M E χ hχ) (k16TermF (Xs := k16U ℚ M) 1)
    (katoGLSheafIso_trans M E χ hχ) (conc_hc E χ hχ) (katoGL_hc M E χ hχ)

/-- `lim_k H²(U, concX k) ≃ lim_k H²(U, galoisSheaf (A_k ⊗ ℤ[Γ_k]))`. -/
def katoGLLimHf2 :
    (katoGLGlueTower M E χ hχ).limHf2 ≃ₗ[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHf2 :=
  katoGLLimEquiv (katoGLAct_asHom M E χ hχ) (k16TermF (Xs := k16U ℚ M) 2)
    (katoGLSheafIso_trans M E χ hχ) (conc_hc E χ hχ) (katoGL_hc M E χ hχ)

theorem katoGLLim_f₁ (x : (katoGLGlueTower M E χ hχ).limHj1) :
    katoGLLimHf1 M E χ hχ ((katoGLGlueTower M E χ hχ).limF₁ x) =
      (katoGLOurTower M E χ hχ).limF₁ (katoGLLimHj1 M E χ hχ x) := by
  apply Subtype.ext
  funext n
  exact (congrArg (fun φ => φ.hom (x.1 n))
    ((k16FNat (katoFullOpen ℚ M) 1).naturality (katoGLSheafIso M E χ hχ n).hom)).symm

theorem katoGLLim_f₂ (x : (katoGLGlueTower M E χ hχ).limHj2) :
    katoGLLimHf2 M E χ hχ ((katoGLGlueTower M E χ hχ).limF₂ x) =
      (katoGLOurTower M E χ hχ).limF₂ (katoGLLimHj2 M E χ hχ x) := by
  apply Subtype.ext
  funext n
  exact (congrArg (fun φ => φ.hom (x.1 n))
    ((k16FNat (katoFullOpen ℚ M) 2).naturality (katoGLSheafIso M E χ hχ n).hom)).symm

/-- `lim_k H¹(RΓ(Y, B(concX k))) ≃ lim_k H¹(RΓ(Y, B(galoisSheaf (A_k ⊗ ℤ[Γ_k]))))`
(cofiber terms). -/
def katoGLLimHc1 :
    (katoGLGlueTower M E χ hχ).limHc1 ≃ₗ[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHc1 :=
  katoGLLimEquiv (katoGLAct_asHom M E χ hχ) (k16TermC (katoFullOpen ℚ M) 1)
    (katoGLSheafIso_trans M E χ hχ) (conc_hc E χ hχ) (katoGL_hc M E χ hχ)

/-- `lim_k H²(RΓ(Y, B(concX k))) ≃ lim_k H²(RΓ(Y, B(galoisSheaf (A_k ⊗ ℤ[Γ_k]))))`. -/
def katoGLLimHc2 :
    (katoGLGlueTower M E χ hχ).limHc2 ≃ₗ[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHc2 :=
  katoGLLimEquiv (katoGLAct_asHom M E χ hχ) (k16TermC (katoFullOpen ℚ M) 2)
    (katoGLSheafIso_trans M E χ hχ) (conc_hc E χ hχ) (katoGL_hc M E χ hχ)

theorem katoGLLim_π₁ (x : (katoGLGlueTower M E χ hχ).limHf1) :
    katoGLLimHc1 M E χ hχ ((katoGLGlueTower M E χ hχ).limPi₁ x) =
      (katoGLOurTower M E χ hχ).limPi₁ (katoGLLimHf1 M E χ hχ x) := by
  apply Subtype.ext
  funext n
  exact (congrArg (fun φ => φ.hom (x.1 n))
    ((k16PiNat (katoFullOpen ℚ M) 1).naturality (katoGLSheafIso M E χ hχ n).hom)).symm

theorem katoGLLim_c₂ (x : (katoGLGlueTower M E χ hχ).limHf2) :
    katoGLLimHc2 M E χ hχ ((katoGLGlueTower M E χ hχ).limC₂ x) =
      (katoGLOurTower M E χ hχ).limC₂ (katoGLLimHf2 M E χ hχ x) := by
  apply Subtype.ext
  funext n
  exact (congrArg (fun φ => φ.hom (x.1 n))
    ((k16PiNat (katoFullOpen ℚ M) 2).naturality (katoGLSheafIso M E χ hχ n).hom)).symm

omit [NeZero M] in
/-- The glue's first K16 map is `katoK16GlobalNatQ` in degree `1`. -/
theorem katoGL_FNat_one (F : EtaleAb (k16U ℚ M)) :
    (k16FNat (katoFullOpen ℚ M) 1).app F = (katoK16GlobalNatQ ℚ M 1).app F := rfl

omit [NeZero M] in
/-- The glue's first K16 map is `katoK16GlobalNatQ` in degree `2`. -/
theorem katoGL_FNat_two (F : EtaleAb (k16U ℚ M)) :
    (k16FNat (katoFullOpen ℚ M) 2).app F = (katoK16GlobalNatQ ℚ M 2).app F := rfl

variable (R : Type) [CommRing R] [Algebra cycIwasawaRing R]

/-- **(G2), `Mj`**: `R ⊗ lim_k H¹(Y, j_* concX k) ≃
R ⊗ lim_k H¹(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))`. -/
def katoGLMj : R ⊗[cycIwasawaRing] (katoGLGlueTower M E χ hχ).limHj1 ≃ₗ[R]
    R ⊗[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHj1 :=
  LinearEquiv.baseChange cycIwasawaRing R _ _ (katoGLLimHj1 M E χ hχ)

/-- **(G2), `H2j`**: the same for `H²`. -/
def katoGLH2j : R ⊗[cycIwasawaRing] (katoGLGlueTower M E χ hχ).limHj2 ≃ₗ[R]
    R ⊗[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHj2 :=
  LinearEquiv.baseChange cycIwasawaRing R _ _ (katoGLLimHj2 M E χ hχ)

/-- **(G2), `Mfull`**: the same for `H¹(U, -)`. -/
def katoGLMfull : R ⊗[cycIwasawaRing] (katoGLGlueTower M E χ hχ).limHf1 ≃ₗ[R]
    R ⊗[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHf1 :=
  LinearEquiv.baseChange cycIwasawaRing R _ _ (katoGLLimHf1 M E χ hχ)

/-- **(G2), `H2full`**: the same for `H²(U, -)`. -/
def katoGLH2full : R ⊗[cycIwasawaRing] (katoGLGlueTower M E χ hχ).limHf2 ≃ₗ[R]
    R ⊗[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHf2 :=
  LinearEquiv.baseChange cycIwasawaRing R _ _ (katoGLLimHf2 M E χ hχ)

/-- **(G2), the first K16 map in degree `1`** matches under the identifications. -/
theorem katoGLMj_f₁ :
    (katoGLMfull M E χ hχ R).toLinearMap ∘ₗ (katoGLGlueTower M E χ hχ).limF₁.baseChange R =
      (katoGLOurTower M E χ hχ).limF₁.baseChange R ∘ₗ (katoGLMj M E χ hχ R).toLinearMap := by
  change (katoGLLimHf1 M E χ hχ).toLinearMap.baseChange R ∘ₗ _ =
    _ ∘ₗ (katoGLLimHj1 M E χ hχ).toLinearMap.baseChange R
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  congr 1
  exact LinearMap.ext (katoGLLim_f₁ M E χ hχ)

/-- **(G2), the first K16 map in degree `2`** matches under the identifications. -/
theorem katoGLH2j_f₂ :
    (katoGLH2full M E χ hχ R).toLinearMap ∘ₗ (katoGLGlueTower M E χ hχ).limF₂.baseChange R =
      (katoGLOurTower M E χ hχ).limF₂.baseChange R ∘ₗ (katoGLH2j M E χ hχ R).toLinearMap := by
  change (katoGLLimHf2 M E χ hχ).toLinearMap.baseChange R ∘ₗ _ =
    _ ∘ₗ (katoGLLimHj2 M E χ hχ).toLinearMap.baseChange R
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  congr 1
  exact LinearMap.ext (katoGLLim_f₂ M E χ hχ)

end Diagonal

section ConeData

open IsLocalRing ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.TwoAdicCohomology

variable {M : ℕ} [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {Ω : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]
  (T : oddClosedSupport ℚ M → Type) [∀ v, AddCommGroup (T v)] [∀ v, Module ℤ_[2] (T v)]
  [∀ v, Module.Free ℤ_[2] (T v)] [∀ v, Module.Finite ℤ_[2] (T v)]
  [∀ v, DistribMulAction (katoOddPlaceD ℚ v (Ω v) (Ω' v)) (T v)]
  [∀ v, SMulCommClass (katoOddPlaceD ℚ v (Ω v) (Ω' v)) ℤ_[2] (T v)]
  (N : ∀ v, ℕ → DiscMod (katoOddPlaceD ℚ v (Ω v) (Ω' v)))
  (πN : ∀ v n, N v (n + 1) ⟶ N v n)
  (red : ∀ v k, T v →+ (N v k).obj.V)
  (hr : ∀ v k, IsLevelReduction (G := katoOddPlaceI ℚ v (Ω v) (Ω' v)) k (red v k))
  (hπr : ∀ v k t, (πN v k).hom.hom.hom (red v (k + 1) t) = red v k t)
  (hred : ∀ v k t, red v k (k16PlaceFrobLift ℚ v (Ω v) (Ω' v) • t) =
    ((N v k).obj.ρ (k16PlaceFrobLift ℚ v (Ω v) (Ω' v))).asHom.hom (red v k t))
  (ρT : ∀ v, katoOddPlaceD ℚ v (Ω v) (Ω' v) →* AddMonoid.End (T v))
  (hcont : ∀ v, IsTwoAdicContinuous (ρT v))
  (hρ : ∀ v (g : katoOddPlaceD ℚ v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)
variable (Pmod : ∀ v, ℕ → DiscMod (katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v)))
  (πPmod : ∀ v n, Pmod v (n + 1) ⟶ Pmod v n)
  (ePmod : ∀ v n, (Pmod v n).obj.V ≃+ cycLevel n)
  (γ : ∀ v n, katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v) → CycGroup n)
  (hdeck : ∀ v n, IsModDeckAction (Pmod v n) (ePmod v n) (γ v n))
  (hcPmod : ∀ v n p, ePmod v n ((πPmod v n).hom.hom.hom p) = cycTransition n (ePmod v (n + 1) p))
variable (hNtors : ∀ v n (m : (N v n).obj.V), 2 ^ n • m = 0)

variable (rmulMod : ∀ v n, CycGroup n → (Pmod v n ⟶ Pmod v n))
    (hrmulMod : ∀ v n g p, ePmod v n ((rmulMod v n g).hom.hom.hom p) =
      ePmod v n p * MonoidAlgebra.single g 1)
    (hPmod : ∀ v n (p : (Pmod v n).obj.V), ePmod v n (((Pmod v n).obj.ρ
        (k16PlaceFrobLift ℚ v (Ω v) (Ω' v) :
          katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v))).asHom.hom p) =
      seqRingLimProj cycTransition n (((cycFrobUnit (katoK16PlaceQ ℚ v)
          (katoK16PlaceQ_odd ℚ v (Ω v) (Ω' v)))⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        ePmod v n p)
    (ιs : ∀ v n, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).obj (concX (M := M) E χ hχ n) ≅
      levelTwist (katoOddPlaceI ℚ v (Ω v) (Ω' v)) (Pmod v n) (N v n))
    (hτ : ∀ v n, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).map
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n) ≫
          (ιs v n).hom =
      (ιs v (n + 1)).hom ≫ levelTwistMap (katoOddPlaceI ℚ v (Ω v) (Ω' v)) (πN v n) (πPmod v n))
    (hg : ∀ v n g, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).map
        (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n
          (MonoidAlgebra.single g 1)).asHom ≫
        (ιs v n).hom =
      (ιs v n).hom ≫ tensMapRight (N v n)
        ((inflationFunctor (katoOddPlaceI ℚ v (Ω v) (Ω' v))).map (rmulMod v n g)))
    (hNfin : ∀ v n,
      Finite ((katoGapANFunctor ℚ v (Ω v) (Ω' v)).obj (concX (M := M) E χ hχ n)).obj.V)
    (hrk : ∀ v, Module.finrank ℤ_[2] (T v) = 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))

/-- The glue's cone data `katoK16ConeDataMod` for the concrete coefficient system `concS`
(`X = concX`, `τ = coeffτ`, `act = coeffAct`), all other inputs as in `katoK16ConeDataMod`. -/
abbrev katoGLCone : K16ConeData R :=
  katoK16ConeDataMod (K := ℚ) (M := M) (X := concX (M := M) E χ hχ)
    (τ := coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ))
    (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ))
    T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod
    hPmod ιs hτ hg (conc_hc E χ hχ) (conc_htors E χ hχ) hNfin hrk R hR h2

/-- **(G2) for the cone data, `Mj`**: `C.Mj ≃ R ⊗ lim_k H¹(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))`. -/
def katoGLConeMj :
    (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors
      rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ≃ₗ[R]
      R ⊗[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHj1 :=
  katoGLMj M E χ hχ R

/-- **(G2) for the cone data, `H2j`**:
`C.H2j ≃ R ⊗ lim_k H²(Y, j_*(galoisSheaf (A_k ⊗ ℤ[Γ_k])))`. -/
def katoGLConeH2j :
    (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors
      rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ≃ₗ[R]
      R ⊗[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHj2 :=
  katoGLH2j M E χ hχ R

/-- `C.Mfull ≃ R ⊗ lim_k H¹(U, galoisSheaf (A_k ⊗ ℤ[Γ_k]))`. -/
def katoGLConeMfull :
    (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors
      rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mfull ≃ₗ[R]
      R ⊗[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHf1 :=
  katoGLMfull M E χ hχ R

/-- `C.H2full ≃ R ⊗ lim_k H²(U, galoisSheaf (A_k ⊗ ℤ[Γ_k]))`. -/
def katoGLConeH2full :
    (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors
      rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2full ≃ₗ[R]
      R ⊗[cycIwasawaRing] (katoGLOurTower M E χ hχ).limHf2 :=
  katoGLH2full M E χ hχ R

/-- **(G2) for the cone data, `f₁`**: the cone data's `f₁` is our
`R ⊗ lim H¹(katoK16GlobalNatQ 1)`. -/
theorem katoGLCone_f₁ :
    (katoGLConeMfull E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod
        hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).toLinearMap ∘ₗ
      (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors
        rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).f₁ =
      (katoGLOurTower M E χ hχ).limF₁.baseChange R ∘ₗ
        (katoGLConeMj E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod
          hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).toLinearMap :=
  katoGLMj_f₁ M E χ hχ R

/-- **(G2) for the cone data, `f₂`**: the cone data's `f₂` is our
`R ⊗ lim H²(katoK16GlobalNatQ 2)`. -/
theorem katoGLCone_f₂ :
    (katoGLConeH2full E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod
        hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).toLinearMap ∘ₗ
      (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors
        rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).f₂ =
      (katoGLOurTower M E χ hχ).limF₂.baseChange R ∘ₗ
        (katoGLConeH2j E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod
          hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).toLinearMap :=
  katoGLH2j_f₂ M E χ hχ R

end ConeData

end ZInQ.Manuscript.RC.KatoSupport
