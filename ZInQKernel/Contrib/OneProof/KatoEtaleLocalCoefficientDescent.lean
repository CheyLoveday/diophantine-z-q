import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.KatoK16IwasawaPowerSeries

/-! # Matching the local coefficient form with the descent tower at `2`

Conventions (those of the descent tower): `A ⊗ ℤ[Γ]` is realised as functions `Γ → A`
(`galCoindTensor q`), with `(σ • f) x = σ • f (x * q σ)`, translation `T_γ f = (x ↦ f (γ * x))`, and
transitions `f ↦ (x ↦ ∑_{π y = x} r (f y))` (`katoLCPush`). The descent bundle itself is not
imported (its closure needs files outside this build tree); the identification is stated for an
abstract tower of discrete `G₂`-modules `A_n` (`G₂ = Gal(Ω₂/ℚ₂)`), levels `q_n : G₂ →* Γ_n`,
`Γ_n = CycGroup n`, compatible with `cycGroupReduction`, and transitions `a_n : A_{n+1} ⟶ A_n`.

* (D1) `katoLCTensorMod`: `M = A ⊗_{ZMod N} ZMod N[Γ]` with `σ (a ⊗ x) = σ a ⊗ x [q σ]⁻¹`;
  `katoLCTensorIso : M ≅ galCoindTensor q A`, `a ⊗ x ↦ (y ↦ x(y) • a)`; `katoLCTensorIso_mul`:
  multiplication by `[γ]` on `M` is the translation by `γ⁻¹` (the glue convention);
  `katoLCTensorTrans` (transition of the tensor model), `katoLCTensorTrans_single`
  (`a ⊗ [g] c ↦ a_n a ⊗ [π g] (c mod N)`), `katoLCTensorTrans_iso` (compatible with `katoLCPush`),
  `katoLCTensorTrans_mul` (linear over `cycTransition`). `katoLCH2locRaw = lim_n H^k(G₂, M_n)`,
  `katoLCH2locRawEquiv : H2loc_raw ≃+ lim_n H^k(G₂, A_n ⊗ ℤ[Γ_n])`; `katoLCLamAct`: the action of
  `Λ = cycIwasawaRing`; `katoLCH2locRawEquiv_lamOf`: `[γ] ∈ Λ` acts as translation by `γ⁻¹`.
* (D2) `katoLCH2locRawEquiv_limT`: `lim (T_{γ_n} − 1)` is the action of `[γ]⁻¹ − 1`;
  `katoLCLamOf_inv_sub_one`: `[γ]⁻¹ − 1 = (−[γ]⁻¹)([γ] − 1)`; `katoLCLamOf_cycGenerator_sub_one`:
  `[cycGenerator] − 1 = iwasawaEquiv T` (so `cycGenerator ↦ 1 + T`, not its inverse);
  `katoLCH2locRaw_range_limT`: `range (lim (T_γ − 1))` is the image of `T · H2loc_raw`.
* (D3) `katoLCQ2_chi`: `q₂` is the local cyclotomic character; `katoLCQPlus n = π_n ∘ q₂`,
  `katoLCQPlus_trans` (a tower), `katoLCQPlus_eq` (`= cycProjHom ∘ χ_cyc`); `katoLCKatoToRaw`:
  `H^k(L'_n, A) ≅ H^k(G₂, A ⊗ ℤ[G_n]) → H^k(G₂, A ⊗ ℤ[Γ_n]) = X_n`; `katoLCDelta_rel`
  (`d² = 1`, `s p = 2`, `p s = 1 + d` on `H^k`), `katoLCDelta_d_p` (`p₊` kills `δ − 1`),
  `katoLCDelta_plus` (with `2` inverted: `X_n` is the `e₊`-part via `p₊` and `v ∘ s₊`);
  `katoLCDeltaP_push` (`p₊` intertwines the transitions along `G_{n+1} ↠ G_n` and
  `Γ_{n+1} ↠ Γ_n`), `katoLCDeltaP_translate` (translation by `γ` goes to translation by `π_n γ`).
-/

open CategoryTheory CategoryTheory.Limits TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

section Level

variable {G : Type} [Group G] [TopologicalSpace G]
  {Γ : Type} [CommGroup Γ] [Finite Γ] [DecidableEq Γ]
  (N : ℕ) (q : G →* Γ) (A : DiscreteGMod G) [Module (ZMod N) A.obj.V]

/-- `A ⊗_{ZMod N} ZMod N[Γ]`. -/
abbrev katoLCTensorV : Type := A.obj.V ⊗[ZMod N] MonoidAlgebra (ZMod N) Γ

/-- `a ⊗ x ↦ (y ↦ x(y) • a)`. -/
def katoLCTensorPhi : katoLCTensorV (Γ := Γ) N A ≃ₗ[ZMod N] (Γ → A.obj.V) :=
  (LinearEquiv.lTensor A.obj.V (MonoidAlgebra.coeffLinearEquiv (ZMod N))).trans
    ((TensorProduct.finsuppScalarRight (ZMod N) (ZMod N) A.obj.V Γ).trans
      (Finsupp.linearEquivFunOnFinite (ZMod N) A.obj.V Γ))

omit [CommGroup Γ] in
theorem katoLCTensorPhi_tmul (a : A.obj.V) (x : MonoidAlgebra (ZMod N) Γ) (y : Γ) :
    katoLCTensorPhi N A (a ⊗ₜ x) y = x.coeff y • a :=
  TensorProduct.finsuppScalarRight_apply_tmul_apply a x.coeff y

/-- The action `σ (a ⊗ x) = σ a ⊗ x [q σ]⁻¹` on `A ⊗ ZMod N[Γ]`. -/
def katoLCTensorRho (σ : G) : katoLCTensorV (Γ := Γ) N A →ₗ[ZMod N] katoLCTensorV (Γ := Γ) N A :=
  TensorProduct.map ((A.obj.ρ σ).asHom.hom.toZModLinearMap N)
    (LinearMap.mulRight (ZMod N) (MonoidAlgebra.single (q σ)⁻¹ (1 : ZMod N)))

omit [Finite Γ] [DecidableEq Γ] in
theorem katoLCTensorRho_tmul (σ : G) (a : A.obj.V) (x : MonoidAlgebra (ZMod N) Γ) :
    katoLCTensorRho N q A σ (a ⊗ₜ x) =
      (A.obj.ρ σ).asHom.hom a ⊗ₜ (x * MonoidAlgebra.single (q σ)⁻¹ (1 : ZMod N)) :=
  rfl

theorem katoLCTensorPhi_rho (σ : G) (t : katoLCTensorV (Γ := Γ) N A) :
    katoLCTensorPhi N A (katoLCTensorRho N q A σ t) =
      galCoindTensorShift q A.obj σ (katoLCTensorPhi N A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    funext y
    rw [katoLCTensorRho_tmul, katoLCTensorPhi_tmul]
    change _ = (A.obj.ρ σ).asHom.hom (katoLCTensorPhi N A (a ⊗ₜ x) (y * q σ))
    rw [katoLCTensorPhi_tmul, MonoidAlgebra.coeff_mul_single_eq_coeff_mul (y * q σ)
      (fun m _ => ⟨fun h => by rw [← h, inv_mul_cancel_right], fun h => by
        rw [h, mul_inv_cancel_right]⟩), mul_one]
    exact (((A.obj.ρ σ).asHom.hom.toZModLinearMap N).map_smul _ a).symm
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]

omit [Finite Γ] [DecidableEq Γ] [Module (ZMod N) A.obj.V] in
theorem katoLCShift_one (f : Γ → A.obj.V) : galCoindTensorShift q A.obj 1 f = f := by
  funext y
  change (A.obj.ρ 1).asHom.hom (f (y * q 1)) = f y
  rw [map_one q, mul_one, rho_one_apply]

omit [Finite Γ] [DecidableEq Γ] [Module (ZMod N) A.obj.V] in
theorem katoLCShift_mul (σ τ : G) (f : Γ → A.obj.V) :
    galCoindTensorShift q A.obj (σ * τ) f =
      galCoindTensorShift q A.obj σ (galCoindTensorShift q A.obj τ f) := by
  funext y
  change (A.obj.ρ (σ * τ)).asHom.hom (f (y * q (σ * τ))) =
    (A.obj.ρ σ).asHom.hom ((A.obj.ρ τ).asHom.hom (f (y * q σ * q τ)))
  rw [rho_mul_apply, map_mul q, mul_assoc]

/-- The representation of `G` on `A ⊗ ZMod N[Γ]`. -/
def katoLCTensorRep : G →* End (AddCommGrpCat.of (katoLCTensorV (Γ := Γ) N A)) where
  toFun σ := End.of (AddCommGrpCat.ofHom (katoLCTensorRho N q A σ).toAddMonoidHom)
  map_one' := by
    ext1
    ext t
    apply (katoLCTensorPhi N A).injective
    change katoLCTensorPhi N A (katoLCTensorRho N q A 1 t) = katoLCTensorPhi N A t
    rw [katoLCTensorPhi_rho, katoLCShift_one]
  map_mul' σ τ := by
    ext1
    ext t
    apply (katoLCTensorPhi N A).injective
    change katoLCTensorPhi N A (katoLCTensorRho N q A (σ * τ) t) =
      katoLCTensorPhi N A (katoLCTensorRho N q A σ (katoLCTensorRho N q A τ t))
    rw [katoLCTensorPhi_rho, katoLCTensorPhi_rho, katoLCTensorPhi_rho, katoLCShift_mul]

/-- `A ⊗ ZMod N[Γ]` as a `G`-module. -/
def katoLCTensorObj : Action AddCommGrpCat.{0} G :=
  ⟨AddCommGrpCat.of (katoLCTensorV (Γ := Γ) N A), katoLCTensorRep N q A⟩

variable [IsTopologicalGroup G] [TopologicalSpace Γ] [DiscreteTopology Γ] (hq : Continuous q)

include hq in
theorem katoLCTensorObj_isDiscrete : IsDiscreteAction G (katoLCTensorObj N q A) := by
  intro t
  have h := galCoindTensor_isDiscrete q hq A.obj A.property (katoLCTensorPhi N A t)
  convert h using 1
  ext σ
  change katoLCTensorRho N q A σ t = t ↔ galCoindTensorShift q A.obj σ (katoLCTensorPhi N A t) =
    katoLCTensorPhi N A t
  rw [← katoLCTensorPhi_rho N q A σ t]
  exact (katoLCTensorPhi N A).injective.eq_iff.symm

/-- **`A ⊗_{ZMod N} ZMod N[Γ]`** as a discrete `G`-module, `σ (a ⊗ x) = σ a ⊗ x [q σ]⁻¹`. -/
def katoLCTensorMod : DiscreteGMod G :=
  ⟨katoLCTensorObj N q A, katoLCTensorObj_isDiscrete N q A hq⟩

/-- **The explicit isomorphism** `A ⊗_{ZMod N} ZMod N[Γ] ≅ A ⊗ ℤ[Γ]` (the latter as functions
`Γ → A`), `a ⊗ x ↦ (y ↦ x(y) • a)`. -/
def katoLCTensorIso : katoLCTensorMod N q A hq ≅ (galCoindTensor q hq).obj A :=
  ObjectProperty.isoMk _ (Action.mkIso (katoLCTensorPhi N A).toAddEquiv.toAddCommGrpIso
    (fun σ => by
      ext t
      exact katoLCTensorPhi_rho N q A σ t))

theorem katoLCTensorIso_hom_apply (t : katoLCTensorV (Γ := Γ) N A) :
    (katoLCTensorIso N q A hq).hom.hom.hom.hom t = katoLCTensorPhi N A t :=
  rfl

/-- Multiplication by `x ∈ ZMod N[Γ]` on `A ⊗ ZMod N[Γ]`, a morphism of discrete `G`-modules. -/
def katoLCTensorMul (x : MonoidAlgebra (ZMod N) Γ) : katoLCTensorMod N q A hq ⟶ katoLCTensorMod N q A hq :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) x)).toAddMonoidHom
      comm := fun σ => by
        ext t
        change LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) x) (katoLCTensorRho N q A σ t) =
          katoLCTensorRho N q A σ (LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) x) t)
        induction t using TensorProduct.inductionOn with
        | tmul a y =>
          rw [katoLCTensorRho_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
            katoLCTensorRho_tmul, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_assoc]
        | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add] }

theorem katoLCTensorMul_apply (x : MonoidAlgebra (ZMod N) Γ) (t : katoLCTensorV (Γ := Γ) N A) :
    (katoLCTensorMul N q A hq x).hom.hom.hom t =
      LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) x) t :=
  rfl

/-- **Multiplication by `[γ]` is translation by `γ⁻¹`**: under `katoLCTensorIso`, the module
structure of `A ⊗ ZMod N[Γ]` (multiplication by `[γ]`) corresponds to `galCoindTensorTranslate γ⁻¹`. -/
theorem katoLCTensorIso_mul (γ : Γ) :
    katoLCTensorMul N q A hq (MonoidAlgebra.single γ 1) ≫ (katoLCTensorIso N q A hq).hom =
      (katoLCTensorIso N q A hq).hom ≫ (galCoindTensorTranslate q hq γ⁻¹).app A := by
  ext t
  change katoLCTensorPhi N A (LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N)
    (MonoidAlgebra.single γ 1)) t) = fun y => katoLCTensorPhi N A t (γ⁻¹ * y)
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    funext y
    rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, katoLCTensorPhi_tmul, katoLCTensorPhi_tmul,
      MonoidAlgebra.coeff_single_mul_eq_mul_coeff (γ⁻¹ * y)
        (fun m _ => ⟨fun h => by rw [← h, inv_mul_cancel_left], fun h => by
          rw [h, mul_inv_cancel_left]⟩), one_mul]
  | add t t' ht ht' =>
    rw [map_add, map_add, ht, ht', map_add]
    rfl

theorem katoLCTensorMul_one : katoLCTensorMul N q A hq 1 = 𝟙 _ := by
  ext t
  change LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) 1) t = t
  induction t using TensorProduct.inductionOn with
  | tmul a y => rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, one_mul]
  | add t t' ht ht' => rw [map_add, ht, ht']

theorem katoLCTensorMul_mul (x y : MonoidAlgebra (ZMod N) Γ) :
    katoLCTensorMul N q A hq (x * y) = katoLCTensorMul N q A hq y ≫ katoLCTensorMul N q A hq x := by
  ext t
  change LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) (x * y)) t =
    LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) x)
      (LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) y) t)
  induction t using TensorProduct.inductionOn with
  | tmul a z => rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_assoc]
  | add t t' ht ht' => rw [map_add, ht, ht', map_add, map_add]

theorem katoLCTensorMul_sub (x y : MonoidAlgebra (ZMod N) Γ) :
    katoLCTensorMul N q A hq (x - y) = katoLCTensorMul N q A hq x - katoLCTensorMul N q A hq y := by
  ext t
  change LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) (x - y)) t =
    LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) x) t -
      LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) y) t
  induction t using TensorProduct.inductionOn with
  | tmul a z => rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, sub_mul,
      TensorProduct.tmul_sub]
  | add t t' ht ht' => rw [map_add, ht, ht', map_add, map_add, add_sub_add_comm]

end Level

section Push

variable {G : Type} [Group G] [TopologicalSpace G]
  {Γ' Γ : Type} [CommGroup Γ'] [Fintype Γ'] [CommGroup Γ] [DecidableEq Γ]
  (q' : G →* Γ') (q : G →* Γ)
  (π : Γ' →* Γ) (hπ : ∀ σ, π (q' σ) = q σ) {A' A : DiscreteGMod G} (r : A' ⟶ A)

/-- The transition `f ↦ (x ↦ ∑_{π y = x} r (f y))` (the formula of the descent tower). -/
def katoLCPushHom : (Γ' → A'.obj.V) →+ (Γ → A.obj.V) where
  toFun f x := ∑ y ∈ Finset.univ.filter (fun y => π y = x), r.hom.hom.hom (f y)
  map_zero' := by
    funext x
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
  map_add' f f' := by
    funext x
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem katoLCPushHom_apply (f : Γ' → A'.obj.V) (x : Γ) :
    katoLCPushHom π r f x = ∑ y ∈ Finset.univ.filter (fun y => π y = x), r.hom.hom.hom (f y) :=
  rfl

include hπ in
theorem katoLCPushHom_shift (σ : G) (f : Γ' → A'.obj.V) :
    katoLCPushHom π r (galCoindTensorShift q' A'.obj σ f) =
      galCoindTensorShift q A.obj σ (katoLCPushHom π r f) := by
  funext x
  change ∑ y ∈ Finset.univ.filter (fun y => π y = x),
      r.hom.hom.hom ((A'.obj.ρ σ).asHom.hom (f (y * q' σ))) =
    (A.obj.ρ σ).asHom.hom (∑ y ∈ Finset.univ.filter (fun y => π y = x * q σ), r.hom.hom.hom (f y))
  rw [map_sum]
  refine Finset.sum_nbij' (fun y => y * q' σ) (fun z => z * (q' σ)⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [map_mul, hy, hπ]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [map_mul, hz, map_inv, hπ, mul_inv_cancel_right]
  · intro y _
    exact mul_inv_cancel_right y _
  · intro z _
    exact inv_mul_cancel_right z _
  · intro y _
    exact hom_rho_apply r.hom σ (f (y * q' σ))

theorem katoLCPushHom_translate (γ : Γ') (f : Γ' → A'.obj.V) :
    katoLCPushHom π r (fun y => f (γ * y)) = fun x => katoLCPushHom π r f (π γ * x) := by
  funext x
  change ∑ y ∈ Finset.univ.filter (fun y => π y = x), r.hom.hom.hom (f (γ * y)) =
    ∑ y ∈ Finset.univ.filter (fun y => π y = π γ * x), r.hom.hom.hom (f y)
  refine Finset.sum_nbij' (fun y => γ * y) (fun z => γ⁻¹ * z) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [map_mul, hy]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [map_mul, hz, map_inv, inv_mul_cancel_left]
  · intro y _
    exact inv_mul_cancel_left γ y
  · intro z _
    exact mul_inv_cancel_left γ z
  · intro y _
    rfl

variable [IsTopologicalGroup G] [TopologicalSpace Γ'] [DiscreteTopology Γ'] [TopologicalSpace Γ]
  [DiscreteTopology Γ] [Fintype Γ] (hq' : Continuous q') (hq : Continuous q)

/-- **The transition** `A' ⊗ ℤ[Γ'] ⟶ A ⊗ ℤ[Γ]` of the descent tower, a morphism of discrete
`G`-modules. -/
def katoLCPush : (galCoindTensor q' hq').obj A' ⟶ (galCoindTensor q hq).obj A :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (katoLCPushHom π r)
      comm := fun σ => by
        ext f
        exact katoLCPushHom_shift q' q π hπ r σ f }

theorem katoLCPush_apply (f : Γ' → A'.obj.V) :
    (katoLCPush q' q π hπ r hq' hq).hom.hom.hom f = katoLCPushHom π r f :=
  rfl

/-- The transition intertwines translation by `γ'` with translation by `π γ'`. -/
theorem katoLCPush_translate (γ : Γ') :
    (galCoindTensorTranslate q' hq' γ).app A' ≫ katoLCPush q' q π hπ r hq' hq =
      katoLCPush q' q π hπ r hq' hq ≫ (galCoindTensorTranslate q hq (π γ)).app A := by
  ext f
  exact katoLCPushHom_translate π r γ f

end Push

section TensorTransition

/-- Additive maps between modules over `ZMod N'` and `ZMod N` (`N ∣ N'`) are semilinear for the
reduction `ZMod N' → ZMod N`. -/
theorem katoLC_zmod_semilinear {N' N : ℕ} [NeZero N'] (h : N ∣ N') {V' V : Type} [AddCommGroup V']
    [AddCommGroup V] [Module (ZMod N') V'] [Module (ZMod N) V] (f : V' →+ V) (c : ZMod N')
    (a : V') : f (c • a) = ZMod.castHom h (ZMod N) c • f a := by
  have e1 : c • a = c.val • a := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact Nat.cast_smul_eq_nsmul (ZMod N') c.val a
  have e2 : ZMod.castHom h (ZMod N) c = (c.val : ZMod N) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [e1, map_nsmul, e2, Nat.cast_smul_eq_nsmul]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ' Γ : Type} [CommGroup Γ'] [Fintype Γ'] [DecidableEq Γ'] [TopologicalSpace Γ']
  [DiscreteTopology Γ'] [CommGroup Γ] [Fintype Γ] [DecidableEq Γ] [TopologicalSpace Γ]
  [DiscreteTopology Γ]
  (N' N : ℕ) [NeZero N'] (hN : N ∣ N') (q' : G →* Γ') (hq' : Continuous q') (q : G →* Γ) (hq : Continuous q)
  (π : Γ' →* Γ) (hπ : ∀ σ, π (q' σ) = q σ) {A' A : DiscreteGMod G} [Module (ZMod N') A'.obj.V]
  [Module (ZMod N) A.obj.V] (r : A' ⟶ A)

/-- **The transition of the tensor model**, `A' ⊗ ZMod N'[Γ'] ⟶ A ⊗ ZMod N[Γ]`, defined through the
explicit isomorphisms and the transition of the descent tower. -/
def katoLCTensorTrans : katoLCTensorMod N' q' A' hq' ⟶ katoLCTensorMod N q A hq :=
  (katoLCTensorIso N' q' A' hq').hom ≫ katoLCPush q' q π hπ r hq' hq ≫ (katoLCTensorIso N q A hq).inv

omit [NeZero N'] in
/-- **Compatibility with transitions**: under the explicit isomorphisms, the transition of the
tensor model is the transition `f ↦ (x ↦ ∑_{π y = x} r (f y))` of the descent tower. -/
theorem katoLCTensorTrans_iso :
    katoLCTensorTrans N' N q' hq' q hq π hπ r ≫ (katoLCTensorIso N q A hq).hom =
      (katoLCTensorIso N' q' A' hq').hom ≫ katoLCPush q' q π hπ r hq' hq := by
  rw [katoLCTensorTrans, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

include hN in
/-- **The transition on generators**: `a ⊗ [g] c ↦ r a ⊗ [π g] (c mod N)`, i.e. the transition of
the tensor model is `r ⊗ (coefficient reduction, group reduction)`. -/
theorem katoLCTensorTrans_single (a : A'.obj.V) (g : Γ') (c : ZMod N') :
    (katoLCTensorTrans N' N q' hq' q hq π hπ r).hom.hom.hom (a ⊗ₜ MonoidAlgebra.single g c) =
      r.hom.hom.hom a ⊗ₜ MonoidAlgebra.single (π g) (ZMod.castHom hN (ZMod N) c) := by
  apply (katoLCTensorPhi N A).injective
  have h := congrArg (fun φ => φ.hom.hom.hom (a ⊗ₜ MonoidAlgebra.single g c))
    (katoLCTensorTrans_iso N' N q' hq' q hq π hπ r)
  change katoLCTensorPhi N A _ = katoLCPushHom π r (katoLCTensorPhi N' A' _) at h
  refine h.trans ?_
  funext x
  rw [katoLCPushHom_apply, katoLCTensorPhi_tmul]
  by_cases hx : π g = x
  · subst hx
    rw [Finset.sum_eq_single g]
    · rw [katoLCTensorPhi_tmul, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_left rfl, Finsupp.single_apply, ite_eq_left rfl,
        katoLC_zmod_semilinear hN]
    · intro y _ hy
      rw [katoLCTensorPhi_tmul, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (Ne.symm hy), zero_smul, map_zero]
    · intro hg
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ g, rfl⟩ :
        g ∈ Finset.univ.filter (fun y => π y = π g)) hg
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hx, zero_smul]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hy' : π y = x := (Finset.mem_filter.1 hy).2
    have hne : g ≠ y := fun e => hx (e ▸ hy')
    rw [katoLCTensorPhi_tmul, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne,
      zero_smul, map_zero]

/-- `ZMod N'[Γ'] →+* ZMod N[Γ]`: reduce the coefficients and the group. -/
def katoLCTr : MonoidAlgebra (ZMod N') Γ' →+* MonoidAlgebra (ZMod N) Γ :=
  (MonoidAlgebra.mapDomainRingHom (ZMod N) π).comp
    (MonoidAlgebra.mapRingHom Γ' (ZMod.castHom hN (ZMod N)))

omit [NeZero N'] [Fintype Γ'] [DecidableEq Γ'] [TopologicalSpace Γ'] [DiscreteTopology Γ'] [Fintype Γ]
  [DecidableEq Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] in
theorem katoLCTr_single (g : Γ') (c : ZMod N') :
    katoLCTr N' N hN π (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (π g) (ZMod.castHom hN (ZMod N) c) := by
  simp only [katoLCTr, RingHom.coe_comp, Function.comp_apply, MonoidAlgebra.mapRingHom_single,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- The underlying additive map of `katoLCTensorTrans`. -/
def katoLCTensorTransHom : katoLCTensorV (Γ := Γ') N' A' →+ katoLCTensorV (Γ := Γ) N A :=
  (katoLCTensorTrans N' N q' hq' q hq π hπ r).hom.hom.hom

theorem katoLCTensorTransHom_single (a : A'.obj.V) (g : Γ') (c : ZMod N') :
    katoLCTensorTransHom N' N q' hq' q hq π hπ r (a ⊗ₜ MonoidAlgebra.single g c) =
      r.hom.hom.hom a ⊗ₜ MonoidAlgebra.single (π g) (ZMod.castHom hN (ZMod N) c) :=
  katoLCTensorTrans_single N' N hN q' hq' q hq π hπ r a g c

/-- **The transition is linear over the transition of group rings**:
`τ (x · t) = tr(x) · τ t`. -/
theorem katoLCTensorTrans_mul (x : MonoidAlgebra (ZMod N') Γ') :
    katoLCTensorMul N' q' A' hq' x ≫ katoLCTensorTrans N' N q' hq' q hq π hπ r =
      katoLCTensorTrans N' N q' hq' q hq π hπ r ≫
        katoLCTensorMul N q A hq (katoLCTr N' N hN π x) := by
  ext t
  change katoLCTensorTransHom N' N q' hq' q hq π hπ r
      (LinearMap.lTensor A'.obj.V (LinearMap.mulLeft (ZMod N') x) t) =
    LinearMap.lTensor A.obj.V (LinearMap.mulLeft (ZMod N) (katoLCTr N' N hN π x))
      (katoLCTensorTransHom N' N q' hq' q hq π hπ r t)
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
    | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, map_add, hy, hy', map_add, map_add]
    | single h d =>
      rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, katoLCTensorTransHom_single N' N hN,
        LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
      induction x using MonoidAlgebra.induction_linear with
      | zero => rw [zero_mul, TensorProduct.tmul_zero, map_zero, map_zero, zero_mul,
          TensorProduct.tmul_zero]
      | add x x' hx hx' => rw [add_mul, TensorProduct.tmul_add, map_add, hx, hx', map_add, add_mul,
          TensorProduct.tmul_add]
      | single g c =>
        rw [MonoidAlgebra.single_mul_single, katoLCTensorTransHom_single N' N hN, katoLCTr_single,
          MonoidAlgebra.single_mul_single, map_mul, map_mul]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]

end TensorTransition

section Limits

/-- The inverse limit `lim_n X_n` of abelian groups along `t n : X (n+1) → X n`. -/
def katoLCInvLim {X : ℕ → Type} [∀ n, AddCommGroup (X n)] (t : ∀ n, X (n + 1) →+ X n) :
    AddSubgroup (∀ n, X n) where
  carrier := {x | ∀ n, t n (x (n + 1)) = x n}
  zero_mem' n := map_zero (t n)
  add_mem' {x y} hx hy n := by
    change t n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' {x} hx n := by
    change t n (-x (n + 1)) = -x n
    rw [map_neg, hx n]

/-- Levelwise isomorphisms commuting with the transitions give an isomorphism of the limits. -/
def katoLCInvLimEquiv {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
    (tX : ∀ n, X (n + 1) →+ X n) (tY : ∀ n, Y (n + 1) →+ Y n) (e : ∀ n, Y n ≃+ X n)
    (he : ∀ n y, e n (tY n y) = tX n (e (n + 1) y)) : katoLCInvLim tY ≃+ katoLCInvLim tX where
  toFun y := ⟨fun n => e n (y.1 n), fun n => by
    change tX n (e (n + 1) (y.1 (n + 1))) = e n (y.1 n)
    rw [← he, y.2 n]⟩
  invFun x := ⟨fun n => (e n).symm (x.1 n), fun n => by
    change tY n ((e (n + 1)).symm (x.1 (n + 1))) = (e n).symm (x.1 n)
    apply (e n).injective
    rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, x.2 n]⟩
  left_inv y := Subtype.ext (funext fun n => (e n).symm_apply_apply (y.1 n))
  right_inv x := Subtype.ext (funext fun n => (e n).apply_symm_apply (x.1 n))
  map_add' y y' := Subtype.ext (funext fun n => map_add (e n) (y.1 n) (y'.1 n))

theorem katoLCInvLimEquiv_apply {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, AddCommGroup (Y n)] (tX : ∀ n, X (n + 1) →+ X n) (tY : ∀ n, Y (n + 1) →+ Y n)
    (e : ∀ n, Y n ≃+ X n) (he : ∀ n y, e n (tY n y) = tX n (e (n + 1) y))
    (y : katoLCInvLim tY) (n : ℕ) : (katoLCInvLimEquiv tX tY e he y).1 n = e n (y.1 n) :=
  rfl

/-- Levelwise endomorphisms commuting with the transitions act on the limit. -/
def katoLCInvLimMap {X : ℕ → Type} [∀ n, AddCommGroup (X n)] (t : ∀ n, X (n + 1) →+ X n)
    (s : ∀ n, X n →+ X n) (hs : ∀ n x, t n (s (n + 1) x) = s n (t n x)) :
    katoLCInvLim t →+ katoLCInvLim t where
  toFun x := ⟨fun n => s n (x.1 n), fun n => by
    change t n (s (n + 1) (x.1 (n + 1))) = s n (x.1 n)
    rw [hs, x.2 n]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (s n))
  map_add' x y := Subtype.ext (funext fun n => map_add (s n) (x.1 n) (y.1 n))

theorem katoLCInvLimMap_apply {X : ℕ → Type} [∀ n, AddCommGroup (X n)] (t : ∀ n, X (n + 1) →+ X n)
    (s : ∀ n, X n →+ X n) (hs : ∀ n x, t n (s (n + 1) x) = s n (t n x)) (x : katoLCInvLim t)
    (n : ℕ) : (katoLCInvLimMap t s hs x).1 n = s n (x.1 n) :=
  rfl

/-- On limits, `range (lim s₁) = range (lim s₂)` when `s₁ = u ∘ s₂`, `u` commutes with `s₂` and is
invertible (inverse `v`). -/
theorem katoLCInvLimMap_range_eq {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    (t : ∀ n, X (n + 1) →+ X n) (s₁ s₂ u v : ∀ n, X n →+ X n)
    (h₁ : ∀ n x, t n (s₁ (n + 1) x) = s₁ n (t n x)) (h₂ : ∀ n x, t n (s₂ (n + 1) x) = s₂ n (t n x))
    (hu : ∀ n x, t n (u (n + 1) x) = u n (t n x)) (hv : ∀ n x, t n (v (n + 1) x) = v n (t n x))
    (hs : ∀ n x, s₁ n x = u n (s₂ n x)) (hc : ∀ n x, u n (s₂ n x) = s₂ n (u n x))
    (huv : ∀ n x, u n (v n x) = x) :
    (katoLCInvLimMap t s₁ h₁).range = (katoLCInvLimMap t s₂ h₂).range := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨katoLCInvLimMap t u hu x, Subtype.ext (funext fun n => ?_)⟩
    change s₂ n (u n (x.1 n)) = s₁ n (x.1 n)
    rw [hs, hc]
  · rintro ⟨x, rfl⟩
    refine ⟨katoLCInvLimMap t v hv x, Subtype.ext (funext fun n => ?_)⟩
    change s₁ n (v n (x.1 n)) = s₂ n (x.1 n)
    rw [hs, hc, huv]

end Limits

section ExtMap

universe w

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜] (Z : 𝒜) (k : ℕ)

/-- `Ext^k(Z, -)` on morphisms: `e ↦ e ∘ f`. -/
def katoLCExtMap {X Y : 𝒜} (f : X ⟶ Y) : Abelian.Ext Z X k →+ Abelian.Ext Z Y k where
  toFun e := e.comp (Abelian.Ext.mk₀ f) (add_zero k)
  map_zero' := Abelian.Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Abelian.Ext.add_comp _ _ _ _

theorem katoLCExtMap_apply {X Y : 𝒜} (f : X ⟶ Y) (e : Abelian.Ext Z X k) :
    katoLCExtMap Z k f e = e.comp (Abelian.Ext.mk₀ f) (add_zero k) :=
  rfl

theorem katoLCExtMap_comp {X Y W : 𝒜} (f : X ⟶ Y) (g : Y ⟶ W) (e : Abelian.Ext Z X k) :
    katoLCExtMap Z k (f ≫ g) e = katoLCExtMap Z k g (katoLCExtMap Z k f e) := by
  rw [katoLCExtMap_apply, katoLCExtMap_apply, katoLCExtMap_apply,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]

theorem katoLCExtMap_id {X : 𝒜} (e : Abelian.Ext Z X k) : katoLCExtMap Z k (𝟙 X) e = e :=
  Abelian.Ext.comp_mk₀_id e

theorem katoLCExtMap_add {X Y : 𝒜} (f g : X ⟶ Y) (e : Abelian.Ext Z X k) :
    katoLCExtMap Z k (f + g) e = katoLCExtMap Z k f e + katoLCExtMap Z k g e := by
  rw [katoLCExtMap_apply, katoLCExtMap_apply, katoLCExtMap_apply, Abelian.Ext.mk₀_add,
    Abelian.Ext.comp_add]

theorem katoLCExtMap_neg {X Y : 𝒜} (f : X ⟶ Y) (e : Abelian.Ext Z X k) :
    katoLCExtMap Z k (-f) e = -katoLCExtMap Z k f e := by
  have h := katoLCExtMap_add Z k f (-f) e
  rw [add_neg_cancel] at h
  have h0 : katoLCExtMap Z k (0 : X ⟶ Y) e = 0 := by
    rw [katoLCExtMap_apply, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  rw [h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem katoLCExtMap_sub {X Y : 𝒜} (f g : X ⟶ Y) (e : Abelian.Ext Z X k) :
    katoLCExtMap Z k (f - g) e = katoLCExtMap Z k f e - katoLCExtMap Z k g e := by
  rw [sub_eq_add_neg, katoLCExtMap_add, katoLCExtMap_neg, ← sub_eq_add_neg]

theorem katoLCExtIsoRight_eq {X Y : 𝒜} (i : X ≅ Y) (e : Abelian.Ext Z X k) :
    katoLCExtIsoRight i k e = katoLCExtMap Z k i.hom e :=
  rfl

end ExtMap

section Tower

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro

/-- `Ω₂ / ℚ₂` is separable (local instance). -/
local instance katoLCDSeparable : Algebra.IsSeparable ℚ_[2] katoLCOmega2 :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- `G₂ = Gal(Ω₂/ℚ₂)`. -/
abbrev katoLCG2 : Type := katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2

/-- `Ext` groups of discrete `G₂`-modules (local instance). -/
local instance katoLCDHasExt : HasExt.{0} (DiscreteGMod katoLCG2) :=
  IsGrothendieckAbelian.hasExt (DiscreteGMod katoLCG2)

/-- The trivial module `ℤ` of `G₂`. -/
abbrev katoLCZ2 : DiscreteGMod katoLCG2 := trivialZ katoLCG2

variable (k : ℕ) (q : ∀ n, katoLCG2 →* CycGroup n) (hq : ∀ n, Continuous (q n))
  (hqπ : ∀ n σ, cycGroupReduction n (q (n + 1) σ) = q n σ) (A : ℕ → DiscreteGMod katoLCG2)
  [∀ n, Module (ZMod (2 ^ n)) (A n).obj.V] (a : ∀ n, A (n + 1) ⟶ A n)

/-- `X_n = H^k(G₂, A_n ⊗ ℤ[Γ_n])`, with `A_n ⊗ ℤ[Γ_n] = galCoindTensor (q n) (A n)` (the descent
model). -/
abbrev katoLCDescX (n : ℕ) : Type :=
  Abelian.Ext.{0} katoLCZ2 ((galCoindTensor (q n) (hq n)).obj (A n)) k

/-- The transitions of the descent model, `H^k` of `f ↦ (x ↦ ∑_{π y = x} a_n (f y))`. -/
def katoLCDescT (n : ℕ) : katoLCDescX k q hq A (n + 1) →+ katoLCDescX k q hq A n :=
  katoLCExtMap katoLCZ2 k (katoLCPush (q (n + 1)) (q n) (cycGroupReduction n) (hqπ n) (a n)
    (hq (n + 1)) (hq n))

/-- `H^k(G₂, M_n)` with `M_n = A_n ⊗_{ZMod 2ⁿ} ZMod 2ⁿ[Γ_n]` (the tensor model). -/
abbrev katoLCRawY (n : ℕ) : Type :=
  Abelian.Ext.{0} katoLCZ2 (katoLCTensorMod (2 ^ n) (q n) (A n) (hq n)) k

/-- The transitions of the tensor model, `H^k` of `a ⊗ x ↦ a_n a ⊗ cycTransition x`. -/
def katoLCRawT (n : ℕ) : katoLCRawY k q hq A (n + 1) →+ katoLCRawY k q hq A n :=
  katoLCExtMap katoLCZ2 k (katoLCTensorTrans (2 ^ (n + 1)) (2 ^ n) (q (n + 1)) (hq (n + 1)) (q n)
    (hq n) (cycGroupReduction n) (hqπ n) (a n))

/-- **`H2loc_raw = lim_n H^k(G₂, A_n ⊗ ZMod 2ⁿ[Γ_n])`** (for `k = 2`). -/
abbrev katoLCH2locRaw : AddSubgroup (∀ n, katoLCRawY k q hq A n) :=
  katoLCInvLim (katoLCRawT k q hq hqπ A a)

/-- The levelwise isomorphism `H^k(G₂, M_n) ≅ H^k(G₂, A_n ⊗ ℤ[Γ_n])` induced by `katoLCTensorIso`. -/
def katoLCLevelEquiv (n : ℕ) : katoLCRawY k q hq A n ≃+ katoLCDescX k q hq A n :=
  katoLCExtIsoRight (katoLCTensorIso (2 ^ n) (q n) (A n) (hq n)) k

theorem katoLCLevelEquiv_trans (n : ℕ) (y : katoLCRawY k q hq A (n + 1)) :
    katoLCLevelEquiv k q hq A n (katoLCRawT k q hq hqπ A a n y) =
      katoLCDescT k q hq hqπ A a n (katoLCLevelEquiv k q hq A (n + 1) y) := by
  rw [katoLCLevelEquiv, katoLCLevelEquiv, katoLCExtIsoRight_eq, katoLCExtIsoRight_eq, katoLCRawT,
    katoLCDescT, ← katoLCExtMap_comp, ← katoLCExtMap_comp, katoLCTensorTrans_iso]

/-- **(D1) `H2loc_raw ≅ lim_n H^k(G₂, A_n ⊗ ℤ[Γ_n])`**, the limit of the descent model. -/
def katoLCH2locRawEquiv :
    katoLCH2locRaw k q hq hqπ A a ≃+ katoLCInvLim (katoLCDescT k q hq hqπ A a) :=
  katoLCInvLimEquiv _ _ (katoLCLevelEquiv k q hq A) (katoLCLevelEquiv_trans k q hq hqπ A a)

theorem katoLCTr_cyc (n : ℕ) :
    katoLCTr (2 ^ (n + 1)) (2 ^ n) (cyc_dvd n) (cycGroupReduction n) = cycTransition n :=
  rfl

/-- The action of `λ ∈ Λ = lim_n ZMod 2ⁿ[Γ_n]` on `H^k(G₂, M_n)`, by multiplication by `λ_n`. -/
def katoLCLamLevel (l : cycIwasawaRing) (n : ℕ) : katoLCRawY k q hq A n →+ katoLCRawY k q hq A n :=
  katoLCExtMap katoLCZ2 k (katoLCTensorMul (2 ^ n) (q n) (A n) (hq n) (l.1 n))

theorem katoLCLamLevel_trans (l : cycIwasawaRing) (n : ℕ) (y : katoLCRawY k q hq A (n + 1)) :
    katoLCRawT k q hq hqπ A a n (katoLCLamLevel k q hq A l (n + 1) y) =
      katoLCLamLevel k q hq A l n (katoLCRawT k q hq hqπ A a n y) := by
  rw [katoLCRawT, katoLCLamLevel, katoLCLamLevel, ← katoLCExtMap_comp, ← katoLCExtMap_comp,
    katoLCTensorTrans_mul (2 ^ (n + 1)) (2 ^ n) (cyc_dvd n), katoLCTr_cyc, l.2 n]

/-- **The `Λ`-action on `H2loc_raw`** (multiplication on the coefficients `ZMod 2ⁿ[Γ_n]`). -/
def katoLCLamAct (l : cycIwasawaRing) : katoLCH2locRaw k q hq hqπ A a →+ katoLCH2locRaw k q hq hqπ A a :=
  katoLCInvLimMap _ (katoLCLamLevel k q hq A l) (katoLCLamLevel_trans k q hq hqπ A a l)

/-- Translation by `γ_n⁻¹` on the descent model, for a compatible family `γ_n ∈ Γ_n`. -/
def katoLCTranslLevel (γ : ∀ n, CycGroup n) (n : ℕ) : katoLCDescX k q hq A n →+ katoLCDescX k q hq A n :=
  katoLCExtMap katoLCZ2 k ((galCoindTensorTranslate (q n) (hq n) (γ n)⁻¹).app (A n))

omit [∀ n, Module (ZMod (2 ^ n)) (A n).obj.V] in
theorem katoLCTranslLevel_trans (γ : ∀ n, CycGroup n)
    (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) (n : ℕ) (x : katoLCDescX k q hq A (n + 1)) :
    katoLCDescT k q hq hqπ A a n (katoLCTranslLevel k q hq A γ (n + 1) x) =
      katoLCTranslLevel k q hq A γ n (katoLCDescT k q hq hqπ A a n x) := by
  rw [katoLCDescT, katoLCTranslLevel, katoLCTranslLevel, ← katoLCExtMap_comp, ← katoLCExtMap_comp,
    katoLCPush_translate, map_inv, hγ]

/-- The family `([γ_n])_n ∈ Λ` of a compatible family of group elements. -/
def katoLCLamOf (γ : ∀ n, CycGroup n) (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) :
    cycIwasawaRing :=
  ⟨fun n => MonoidAlgebra.single (γ n) 1, fun n => by
    change katoLCTr (2 ^ (n + 1)) (2 ^ n) (cyc_dvd n) (cycGroupReduction n) _ = _
    rw [katoLCTr_single, hγ, map_one]⟩

theorem katoLCLamOf_cycGamma : katoLCLamOf cycGenerator cycGroupReduction_generator = cycGamma :=
  rfl

/-- **(D1) The glue convention.** Under `katoLCH2locRawEquiv`, multiplication by `[γ] = ([γ_n])_n ∈ Λ`
on `H2loc_raw` is the translation by `γ⁻¹` on the descent model. -/
theorem katoLCH2locRawEquiv_lamOf (γ : ∀ n, CycGroup n)
    (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) (y : katoLCH2locRaw k q hq hqπ A a) :
    katoLCH2locRawEquiv k q hq hqπ A a (katoLCLamAct k q hq hqπ A a (katoLCLamOf γ hγ) y) =
      katoLCInvLimMap _ (katoLCTranslLevel k q hq A γ) (katoLCTranslLevel_trans k q hq hqπ A a γ hγ)
        (katoLCH2locRawEquiv k q hq hqπ A a y) := by
  apply Subtype.ext
  funext n
  change katoLCExtIsoRight (katoLCTensorIso (2 ^ n) (q n) (A n) (hq n)) k
      (katoLCExtMap katoLCZ2 k (katoLCTensorMul (2 ^ n) (q n) (A n) (hq n)
        (MonoidAlgebra.single (γ n) 1)) (y.1 n)) =
    katoLCExtMap katoLCZ2 k ((galCoindTensorTranslate (q n) (hq n) (γ n)⁻¹).app (A n))
      (katoLCExtIsoRight (katoLCTensorIso (2 ^ n) (q n) (A n) (hq n)) k (y.1 n))
  rw [katoLCExtIsoRight_eq, katoLCExtIsoRight_eq, ← katoLCExtMap_comp, ← katoLCExtMap_comp,
    katoLCTensorIso_mul]

theorem katoLCLamLevel_mul (l₁ l₂ : cycIwasawaRing) (n : ℕ) (y : katoLCRawY k q hq A n) :
    katoLCLamLevel k q hq A (l₁ * l₂) n y =
      katoLCLamLevel k q hq A l₁ n (katoLCLamLevel k q hq A l₂ n y) := by
  rw [katoLCLamLevel, katoLCLamLevel, katoLCLamLevel, ← katoLCExtMap_comp]
  change katoLCExtMap katoLCZ2 k (katoLCTensorMul (2 ^ n) (q n) (A n) (hq n) (l₁.1 n * l₂.1 n)) y = _
  rw [katoLCTensorMul_mul]

theorem katoLCLamLevel_one (n : ℕ) (y : katoLCRawY k q hq A n) :
    katoLCLamLevel k q hq A 1 n y = y := by
  rw [katoLCLamLevel]
  change katoLCExtMap katoLCZ2 k (katoLCTensorMul (2 ^ n) (q n) (A n) (hq n) 1) y = y
  rw [katoLCTensorMul_one, katoLCExtMap_id]

theorem katoLCLamLevel_sub (l₁ l₂ : cycIwasawaRing) (n : ℕ) (y : katoLCRawY k q hq A n) :
    katoLCLamLevel k q hq A (l₁ - l₂) n y =
      katoLCLamLevel k q hq A l₁ n y - katoLCLamLevel k q hq A l₂ n y := by
  rw [katoLCLamLevel, katoLCLamLevel, katoLCLamLevel]
  change katoLCExtMap katoLCZ2 k (katoLCTensorMul (2 ^ n) (q n) (A n) (hq n) (l₁.1 n - l₂.1 n)) y = _
  rw [katoLCTensorMul_sub, katoLCExtMap_sub]

theorem katoLCLamLevel_comm (l₁ l₂ : cycIwasawaRing) (n : ℕ) (y : katoLCRawY k q hq A n) :
    katoLCLamLevel k q hq A l₁ n (katoLCLamLevel k q hq A l₂ n y) =
      katoLCLamLevel k q hq A l₂ n (katoLCLamLevel k q hq A l₁ n y) := by
  rw [← katoLCLamLevel_mul, ← katoLCLamLevel_mul, mul_comm]

/-- `T_{γ_n} − 1` on the descent model. -/
def katoLCTMinusLevel (γ : ∀ n, CycGroup n) (n : ℕ) : katoLCDescX k q hq A n →+ katoLCDescX k q hq A n :=
  katoLCExtMap katoLCZ2 k ((galCoindTensorTranslate (q n) (hq n) (γ n)).app (A n) - 𝟙 _)

omit [∀ n, Module (ZMod (2 ^ n)) (A n).obj.V] in
theorem katoLCTMinusLevel_trans (γ : ∀ n, CycGroup n)
    (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) (n : ℕ) (x : katoLCDescX k q hq A (n + 1)) :
    katoLCDescT k q hq hqπ A a n (katoLCTMinusLevel k q hq A γ (n + 1) x) =
      katoLCTMinusLevel k q hq A γ n (katoLCDescT k q hq hqπ A a n x) := by
  rw [katoLCDescT, katoLCTMinusLevel, katoLCTMinusLevel, ← katoLCExtMap_comp, ← katoLCExtMap_comp,
    Preadditive.sub_comp, Preadditive.comp_sub, katoLCPush_translate, hγ, Category.id_comp,
    Category.comp_id]

/-- **The limit operator `lim (T_{γ_n} − 1)`** on the descent model (`limT` of the descent tower for
`γ = cycGenerator`). -/
def katoLCLimT (γ : ∀ n, CycGroup n) (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) :
    katoLCInvLim (katoLCDescT k q hq hqπ A a) →+ katoLCInvLim (katoLCDescT k q hq hqπ A a) :=
  katoLCInvLimMap _ (katoLCTMinusLevel k q hq A γ) (katoLCTMinusLevel_trans k q hq hqπ A a γ hγ)

theorem katoLC_inv_compat (γ : ∀ n, CycGroup n) (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n)
    (n : ℕ) : cycGroupReduction n (γ (n + 1))⁻¹ = (γ n)⁻¹ := by
  rw [map_inv, hγ]

/-- **(D2) `T_γ − 1` is multiplication by `[γ]⁻¹ − 1`.** Under `katoLCH2locRawEquiv`, the limit
operator `lim (T_{γ_n} − 1)` of the descent model is the action of `[γ]⁻¹ − 1 ∈ Λ` on `H2loc_raw`. -/
theorem katoLCH2locRawEquiv_limT (γ : ∀ n, CycGroup n)
    (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) (y : katoLCH2locRaw k q hq hqπ A a) :
    katoLCH2locRawEquiv k q hq hqπ A a
        (katoLCLamAct k q hq hqπ A a (katoLCLamOf (fun n => (γ n)⁻¹) (katoLC_inv_compat γ hγ) - 1) y) =
      katoLCLimT k q hq hqπ A a γ hγ (katoLCH2locRawEquiv k q hq hqπ A a y) := by
  apply Subtype.ext
  funext n
  change katoLCExtIsoRight (katoLCTensorIso (2 ^ n) (q n) (A n) (hq n)) k
      (katoLCExtMap katoLCZ2 k (katoLCTensorMul (2 ^ n) (q n) (A n) (hq n)
        (MonoidAlgebra.single (γ n)⁻¹ (1 : ZMod (2 ^ n)) - 1)) (y.1 n)) =
    katoLCExtMap katoLCZ2 k ((galCoindTensorTranslate (q n) (hq n) (γ n)).app (A n) - 𝟙 _)
      (katoLCExtIsoRight (katoLCTensorIso (2 ^ n) (q n) (A n) (hq n)) k (y.1 n))
  rw [katoLCExtIsoRight_eq, katoLCExtIsoRight_eq, ← katoLCExtMap_comp, ← katoLCExtMap_comp,
    katoLCTensorMul_sub, katoLCTensorMul_one, Preadditive.sub_comp, Preadditive.comp_sub,
    katoLCTensorIso_mul, inv_inv, Category.id_comp, Category.comp_id]

/-- `[γ]⁻¹ − 1 = (−[γ]⁻¹) · ([γ] − 1)` in `Λ`. -/
theorem katoLCLamOf_inv_sub_one (γ : ∀ n, CycGroup n)
    (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) :
    katoLCLamOf (fun n => (γ n)⁻¹) (katoLC_inv_compat γ hγ) - 1 =
      (-katoLCLamOf (fun n => (γ n)⁻¹) (katoLC_inv_compat γ hγ)) * (katoLCLamOf γ hγ - 1) := by
  apply Subtype.ext
  funext n
  change MonoidAlgebra.single (γ n)⁻¹ (1 : ZMod (2 ^ n)) - 1 =
    (-MonoidAlgebra.single (γ n)⁻¹ (1 : ZMod (2 ^ n))) *
      (MonoidAlgebra.single (γ n) (1 : ZMod (2 ^ n)) - 1)
  rw [neg_mul, mul_sub, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, mul_one,
    ← MonoidAlgebra.one_def]
  abel

/-- **(D2) `cycGenerator ↦ 1 + T`**: `[γ] − 1` for `γ = cycGenerator` is the image of `T` under
`iwasawaEquiv` (and `[γ]` that of `1 + T`, `iwasawaEquiv_one_add_X`). -/
theorem katoLCLamOf_cycGenerator_sub_one :
    katoLCLamOf cycGenerator cycGroupReduction_generator - 1 = iwasawaEquiv PowerSeries.X := by
  apply Subtype.ext
  funext n
  change MonoidAlgebra.single (cycGenerator n) (1 : ZMod (2 ^ n)) - 1 =
    iwasawaLevelMap n PowerSeries.X
  rw [iwasawaLevelMap_X, iwasawaT]
  rfl

/-- **(D2) The augmentation ideals agree.** Under `katoLCH2locRawEquiv`, the range of the limit
operator `lim (T_{γ_n} − 1)` (`γ = cycGenerator`) is the range of multiplication by
`T = iwasawaEquiv X` on `H2loc_raw`. -/
theorem katoLCH2locRaw_range_limT :
    (katoLCLimT k q hq hqπ A a cycGenerator cycGroupReduction_generator).range =
      ((katoLCLamAct k q hq hqπ A a (iwasawaEquiv PowerSeries.X)).range).map
        (katoLCH2locRawEquiv k q hq hqπ A a).toAddMonoidHom := by
  have hγ := cycGroupReduction_generator
  set u := -katoLCLamOf (fun n => (cycGenerator n)⁻¹) (katoLC_inv_compat cycGenerator hγ)
  set v := -katoLCLamOf cycGenerator hγ
  have huv : u * v = 1 := by
    apply Subtype.ext
    funext n
    change (-MonoidAlgebra.single (cycGenerator n)⁻¹ (1 : ZMod (2 ^ n))) *
      (-MonoidAlgebra.single (cycGenerator n) (1 : ZMod (2 ^ n))) = (1 : cycLevel n)
    rw [neg_mul_neg, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]
  have hrange := katoLCInvLimMap_range_eq _ _ _ (katoLCLamLevel k q hq A u)
    (katoLCLamLevel k q hq A v) (katoLCLamLevel_trans k q hq hqπ A a _)
    (katoLCLamLevel_trans k q hq hqπ A a _) (katoLCLamLevel_trans k q hq hqπ A a u)
    (katoLCLamLevel_trans k q hq hqπ A a v)
    (fun n y => by
      change katoLCLamLevel k q hq A (katoLCLamOf (fun n => (cycGenerator n)⁻¹)
          (katoLC_inv_compat cycGenerator hγ) - 1) n y =
        katoLCLamLevel k q hq A u n (katoLCLamLevel k q hq A (iwasawaEquiv PowerSeries.X) n y)
      rw [katoLCLamOf_inv_sub_one cycGenerator hγ, katoLCLamOf_cycGenerator_sub_one,
        katoLCLamLevel_mul])
    (fun n y => katoLCLamLevel_comm k q hq A u _ n y)
    (fun n y => by rw [← katoLCLamLevel_mul, huv, katoLCLamLevel_one])
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨katoLCLamAct k q hq hqπ A a (katoLCLamOf (fun n => (cycGenerator n)⁻¹)
      (katoLC_inv_compat cycGenerator hγ) - 1) ((katoLCH2locRawEquiv k q hq hqπ A a).symm z), ?_, ?_⟩
    · change _ ∈ (katoLCInvLimMap _ (katoLCLamLevel k q hq A (iwasawaEquiv PowerSeries.X))
        (katoLCLamLevel_trans k q hq hqπ A a _)).range
      rw [← hrange]
      exact ⟨_, rfl⟩
    · change katoLCH2locRawEquiv k q hq hqπ A a _ = _
      rw [katoLCH2locRawEquiv_limT, AddEquiv.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    change y ∈ (katoLCInvLimMap _ (katoLCLamLevel k q hq A (iwasawaEquiv PowerSeries.X))
      (katoLCLamLevel_trans k q hq hqπ A a _)).range at hy
    rw [← hrange] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨katoLCH2locRawEquiv k q hq hqπ A a z,
      (katoLCH2locRawEquiv_limT k q hq hqπ A a cycGenerator hγ z).symm⟩

end Tower

section Sums

variable {Γ'' Γ' Γ Γp : Type} [Fintype Γ''] [Fintype Γ'] [DecidableEq Γ'] [Fintype Γ]
  [DecidableEq Γ] [DecidableEq Γp] {V : Type} [AddCommMonoid V]

theorem katoLC_sum_fib_left (ρ : Γ' → Γp) (π' : Γ'' → Γ') (F : Γ'' → V) (x : Γp) :
    ∑ y ∈ Finset.univ.filter (fun y => ρ y = x), ∑ g, (if π' g = y then F g else 0) =
      ∑ g, if ρ (π' g) = x then F g else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem katoLC_sum_fib_right (π : Γ → Γp) (res : Γ'' → Γ) (F : Γ'' → V) (x : Γp) :
    ∑ h, (if π h = x then ∑ g ∈ Finset.univ.filter (fun g => res g = h), F g else 0) =
      ∑ g, if π (res g) = x then F g else 0 := by
  rw [← Finset.sum_fiberwise Finset.univ res (fun g => if π (res g) = x then F g else 0)]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : π h = x
  · rw [ite_eq_left hh]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg' : res g = h := (Finset.mem_filter.1 hg).2
    rw [hg', ite_eq_left hh]
  · rw [ite_eq_right hh]
    refine (Finset.sum_eq_zero fun g hg => ?_).symm
    have hg' : res g = h := (Finset.mem_filter.1 hg).2
    rw [hg', ite_eq_right hh]

end Sums

section Kato

open ZInQ.Contrib.KatoDeltaComponent ZInQ.Manuscript.RC.IwasawaLimit

/-- `Ω₂ / ℚ₂` is separable (local instance). -/
local instance katoLCDSeparable' : Algebra.IsSeparable ℚ_[2] katoLCOmega2 :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Decidable equality on `G_n` (local instance). -/
local instance katoLCDDecEqG (m : ℕ) : DecidableEq (katoTowG m) := Classical.decEq _

/-- `Ext` groups of discrete `G₂`-modules (local instance). -/
local instance katoLCDHasExt' : HasExt.{0} (DiscreteGMod katoLCG2) :=
  IsGrothendieckAbelian.hasExt (DiscreteGMod katoLCG2)

variable (n : ℕ) (A : DiscreteGMod katoLCG2) (k : ℕ)

/-- The local level map `q_n = π_n ∘ q₂ : G₂ →* Γ_n = G_n/⟨δ⟩` (local cyclotomic character, then
projection to `Γ_n`). -/
abbrev katoLCQPlus : katoLCG2 →* CycGroup n := (deltaCPi n).comp (katoLCQ2 n)

theorem katoLCQPlus_continuous : Continuous (katoLCQPlus n) :=
  deltaC_continuous_comp (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)


/-- `L'_n / ℚ₂` is cyclotomic (local instance). -/
local instance katoLCDLnCyclotomic : IsCyclotomicExtension {2 ^ (n + 2)} ℚ_[2] (katoLCLn n) :=
  (katoLCZeta2_spec n).intermediateField_adjoin_isCyclotomicExtension ℚ_[2]

/-- `L'_n / ℚ₂` is normal (local instance). -/
local instance katoLCDLnNormal : Normal ℚ_[2] (katoLCLn n) :=
  (IsCyclotomicExtension.isGalois {2 ^ (n + 2)} ℚ_[2] (katoLCLn n)).to_normal

theorem katoLC_pow_modEq {R : Type} [CommMonoid R] {z : R} {m : ℕ} (hm : 0 < m)
    (hz : IsPrimitiveRoot z m) {i j : ℕ} (h : z ^ i = z ^ j) : i ≡ j [MOD m] := by
  have hmod : ∀ l : ℕ, z ^ (l % m) = z ^ l := fun l => by
    conv_rhs => rw [← Nat.mod_add_div l m, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  exact hz.pow_inj (Nat.mod_lt i hm) (Nat.mod_lt j hm) ((hmod i).trans (h.trans (hmod j).symm))

/-- `K_n ⟶ L'_n ⟶ Ω₂`. -/
abbrev katoLCE2 : Kn n →+* katoLCOmega2 :=
  (algebraMap (katoLCLn n) katoLCOmega2).comp (katoLCKnHom n).toRingHom

theorem katoLCE2_galois (σ : katoLCG2) (x : Kn n) :
    σ (katoLCE2 n x) = katoLCE2 n (katoLCQ2 n σ x) := by
  have hg := katoLCKnHom_galois n (katoLCQ2 n σ) (katoLCQ2 n σ x)
  have e : (katoLCQ2 n σ)⁻¹ (katoLCQ2 n σ x) = x := (katoLCQ2 n σ).symm_apply_apply x
  rw [e, show katoLCTau n (katoLCQ2 n σ) = σ⁻¹.restrictNormal (katoLCLn n) from katoLCTau_Q2 n σ]
    at hg
  change σ (algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n x)) =
    algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n (katoLCQ2 n σ x))
  rw [hg, AlgEquiv.restrictNormal_commutes]
  exact σ.apply_symm_apply _

/-- **`q₂` is the local cyclotomic character**: `σ z = z ^ χ_n(q₂ σ)` for every primitive
`2^{n+2}`-th root of unity `z ∈ Ω₂`. -/
theorem katoLCQ2_chi (σ : katoLCG2) {z : katoLCOmega2} (hz : IsPrimitiveRoot z (2 ^ (n + 2))) :
    σ z = z ^ ((deltaCChi n (katoLCQ2 n σ) : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))).val := by
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)
  have hw : IsPrimitiveRoot (katoLCE2 n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)))
      (2 ^ (n + 2)) := hζ.map_of_injective (katoLCE2 n).injective
  obtain ⟨i, -, rfl⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  rw [map_pow, katoLCE2_galois, deltaCChi_spec, map_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem katoLCQ2_galRes (σ : katoLCG2) : deltaCGalRes n (katoLCQ2 (n + 1) σ) = katoLCQ2 n σ := by
  apply (deltaCChi n).injective
  rw [deltaCChi_galRes]
  have hz' := katoLCZeta2_spec (n + 1)
  have hz : IsPrimitiveRoot (katoLCZeta2 (n + 1) ^ 2) (2 ^ (n + 2)) :=
    hz'.pow (by positivity) (by ring)
  have h1 := katoLCQ2_chi n σ hz
  have h2 : σ (katoLCZeta2 (n + 1) ^ 2) = (katoLCZeta2 (n + 1) ^ 2) ^
      ((deltaCChi (n + 1) (katoLCQ2 (n + 1) σ) : (ZMod (2 ^ (n + 1 + 2)))ˣ) :
        ZMod (2 ^ (n + 1 + 2))).val := by
    rw [map_pow, katoLCQ2_chi (n + 1) σ hz', ← pow_mul, ← pow_mul, mul_comm]
  have hmod := katoLC_pow_modEq (by positivity) hz (h2.symm.trans h1)
  ext
  change ZMod.castHom (deltaC_two_pow_dvd n) (ZMod (2 ^ (n + 2)))
    ((deltaCChi (n + 1) (katoLCQ2 (n + 1) σ) : (ZMod (2 ^ (n + 1 + 2)))ˣ) :
      ZMod (2 ^ (n + 1 + 2))) = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_zmod_val
    ((deltaCChi n (katoLCQ2 n σ) : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))),
    ZMod.natCast_eq_natCast_iff]
  exact hmod

/-- **The levels `q_n = π_n ∘ q₂` form a tower**: `Γ_{n+1} ↠ Γ_n` carries `q_{n+1}` to `q_n`. -/
theorem katoLCQPlus_trans (σ : katoLCG2) :
    cycGroupReduction n (katoLCQPlus (n + 1) σ) = katoLCQPlus n σ := by
  change cycGroupReduction n (deltaCPi (n + 1) (katoLCQ2 (n + 1) σ)) = deltaCPi n (katoLCQ2 n σ)
  rw [← deltaCPi_galRes, katoLCQ2_galRes]

/-- **`q_n` is the projection of the local cyclotomic character**: if `u ∈ (ℤ/2^{n+2})ˣ` satisfies
`σ z = z ^ u` for one primitive `2^{n+2}`-th root of unity `z ∈ Ω₂`, then
`q_n σ = cycProjHom n u` (`±5^k ↦ k`). -/
theorem katoLCQPlus_eq (σ : katoLCG2) (u : (ZMod (2 ^ (n + 2)))ˣ) {z : katoLCOmega2}
    (hz : IsPrimitiveRoot z (2 ^ (n + 2))) (hu : σ z = z ^ (u : ZMod (2 ^ (n + 2))).val) :
    katoLCQPlus n σ = ZInQ.Manuscript.RC.Even.cycProjHom n u := by
  have hmod := katoLC_pow_modEq (by positivity) hz ((katoLCQ2_chi n σ hz).symm.trans hu)
  have hchi : deltaCChi n (katoLCQ2 n σ) = u := by
    ext
    rw [← ZMod.natCast_zmod_val ((deltaCChi n (katoLCQ2 n σ) : (ZMod (2 ^ (n + 2)))ˣ) :
      ZMod (2 ^ (n + 2))), ← ZMod.natCast_zmod_val ((u : ZMod (2 ^ (n + 2)))),
      ZMod.natCast_eq_natCast_iff]
    exact hmod
  change deltaCPi n (katoLCQ2 n σ) = _
  rw [deltaCPi_apply, hchi]

/-- Complex conjugation acting by translation on `A ⊗ ℤ[G_n]`. -/
abbrev katoLCDeltaD : (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A ⟶
    (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A :=
  (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (deltaCConj n)).app A

/-- `p₊ : A ⊗ ℤ[G_n] ⟶ A ⊗ ℤ[Γ_n]` (sum over the fibres of `G_n ↠ Γ_n`). -/
abbrev katoLCDeltaP : (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A ⟶
    (galCoindTensor (katoLCQPlus n) (katoLCQPlus_continuous n)).obj A :=
  (deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app A

/-- `s₊ : A ⊗ ℤ[Γ_n] ⟶ A ⊗ ℤ[G_n]` (pull back along `G_n ↠ Γ_n`). -/
abbrev katoLCDeltaS : (galCoindTensor (katoLCQPlus n) (katoLCQPlus_continuous n)).obj A ⟶
    (galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A :=
  (deltaCModNorm (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app A

/-- **(D3) The local Kato term to the descent term**:
`H^k(L'_n, A) ≅ H^k(G₂, A ⊗ ℤ[G_n]) → H^k(G₂, A ⊗ ℤ[Γ_n]) = X_n`, the field-level local Shapiro
isomorphism (`katoLCPadicGaloisCoefficient`) followed by `p₊`. -/
def katoLCKatoToRaw :
    Abelian.Ext.{0} (trivialZ (katoLCOmega2 ≃ₐ[katoLCLn n] katoLCOmega2))
        ((katoLCRes ℚ_[2] (katoLCLn n) katoLCOmega2).obj A) k →+
      Abelian.Ext.{0} katoLCZ2 ((galCoindTensor (katoLCQPlus n) (katoLCQPlus_continuous n)).obj A) k :=
  (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)).comp
    (katoLCPadicGaloisCoefficient n A k).toAddMonoidHom

/-- **(D3) The integral relations on `H^k`**: with `d = H^k(δ)`, `p = H^k(p₊)`, `s = H^k(s₊)`,
`d² = 1`, `s ≫ p = 2`, `p ≫ s = 1 + d`. -/
theorem katoLCDelta_rel :
    DeltaCRel (AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaD n A)))
      (AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)))
      (AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaS n A))) := by
  have h := deltaCRel_coind_app (katoLCQ2 n) (katoLCQ2_continuous n) (deltaCSetup_level n) A
  refine ⟨?_, ?_, ?_⟩
  · ext e
    change katoLCExtMap katoLCZ2 k (katoLCDeltaD n A) (katoLCExtMap katoLCZ2 k (katoLCDeltaD n A) e) = e
    rw [← katoLCExtMap_comp, h.dd, katoLCExtMap_id]
  · ext e
    change katoLCExtMap katoLCZ2 k (katoLCDeltaP n A) (katoLCExtMap katoLCZ2 k (katoLCDeltaS n A) e) =
      (2 • (𝟙 _ : AddCommGrpCat.of (Abelian.Ext.{0} katoLCZ2
        ((galCoindTensor (katoLCQPlus n) (katoLCQPlus_continuous n)).obj A) k) ⟶ _)) e
    rw [← katoLCExtMap_comp, h.sp, two_smul, two_smul, katoLCExtMap_add, katoLCExtMap_id]
    rfl
  · ext e
    change katoLCExtMap katoLCZ2 k (katoLCDeltaS n A) (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A) e) =
      (𝟙 (AddCommGrpCat.of (Abelian.Ext.{0} katoLCZ2
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A) k)) +
        AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaD n A))) e
    rw [← katoLCExtMap_comp, h.ps, katoLCExtMap_add, katoLCExtMap_id]
    rfl

/-- **(D3) `p₊` kills `δ − 1` integrally**: `H^k(p₊) ∘ H^k(δ) = H^k(p₊)`. -/
theorem katoLCDelta_d_p (e : Abelian.Ext.{0} katoLCZ2
    ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A) k) :
    katoLCExtMap katoLCZ2 k (katoLCDeltaP n A) (katoLCExtMap katoLCZ2 k (katoLCDeltaD n A) e) =
      katoLCExtMap katoLCZ2 k (katoLCDeltaP n A) e := by
  have h := katoLCDelta_rel n A k
  have h1 : (AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) ≫
      AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaS n A))) ≫
        AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) =
      AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) +
        AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaD n A)) ≫
          AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) := by
    rw [h.ps, Preadditive.add_comp, Category.id_comp]
  have h2 : (AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) ≫
      AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaS n A))) ≫
        AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) =
      AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) +
        AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) := by
    rw [Category.assoc, h.sp, deltaC_comp_two_smul]
  have h3 := add_left_cancel (h1.symm.trans h2)
  exact congrArg (fun φ => φ e) h3

/-- **(D3) The `e₊`-part is the descent term** (after an additive functor inverting `2`, here
expressed by halves `u` of `𝟙` on `H^k(G₂, A ⊗ ℤ[G_n])` and `v` of `𝟙` on `X_n`): with
`sec = v ≫ s`, `sec ≫ p = 𝟙` and `p ≫ sec = e₊ = u ≫ (1 + d)`, so `p₊` restricts to an isomorphism
from the `e₊`-part of `H^k(L'_n, A) ≅ H^k(G₂, A ⊗ ℤ[G_n])` onto `X_n`. -/
theorem katoLCDelta_plus
    (u : AddCommGrpCat.of (Abelian.Ext.{0} katoLCZ2
      ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A) k) ⟶
        AddCommGrpCat.of (Abelian.Ext.{0} katoLCZ2
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj A) k)) (hu : u + u = 𝟙 _)
    (v : AddCommGrpCat.of (Abelian.Ext.{0} katoLCZ2
      ((galCoindTensor (katoLCQPlus n) (katoLCQPlus_continuous n)).obj A) k) ⟶
        AddCommGrpCat.of (Abelian.Ext.{0} katoLCZ2
          ((galCoindTensor (katoLCQPlus n) (katoLCQPlus_continuous n)).obj A) k)) (hv : v + v = 𝟙 _) :
    deltaCSec (AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaS n A))) v ≫
        AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) = 𝟙 _ ∧
      AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaP n A)) ≫
          deltaCSec (AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaS n A))) v =
        deltaCEPlus (AddCommGrpCat.ofHom (katoLCExtMap katoLCZ2 k (katoLCDeltaD n A))) u := by
  have h := (katoLCDelta_rel n A k).toData hu hv
  exact ⟨h.sec_p, h.p_sec⟩

/-- **(D3) `p₊` is compatible with the transitions**: for `r : A' ⟶ A`, the transition along
`G_{n+1} ↠ G_n` followed by `p₊` is `p₊` followed by the descent transition along
`Γ_{n+1} ↠ Γ_n`. -/
theorem katoLCDeltaP_push {A' : DiscreteGMod katoLCG2} (r : A' ⟶ A) :
    katoLCDeltaP (n + 1) A' ≫ katoLCPush (katoLCQPlus (n + 1)) (katoLCQPlus n) (cycGroupReduction n)
        (katoLCQPlus_trans n) r (katoLCQPlus_continuous (n + 1)) (katoLCQPlus_continuous n) =
      katoLCPush (katoLCQ2 (n + 1)) (katoLCQ2 n) (deltaCGalRes n) (katoLCQ2_galRes n) r
          (katoLCQ2_continuous (n + 1)) (katoLCQ2_continuous n) ≫ katoLCDeltaP n A := by
  ext f
  funext x
  change ∑ y ∈ Finset.univ.filter (fun y => cycGroupReduction n y = x),
      r.hom.hom.hom (∑ᶠ g, if deltaCPi (n + 1) g = y then f g else 0) =
    ∑ᶠ h, if deltaCPi n h = x then
      ∑ g ∈ Finset.univ.filter (fun g => deltaCGalRes n g = h), r.hom.hom.hom (f g) else 0
  simp only [finsum_eq_sum_of_fintype, map_sum, apply_ite r.hom.hom.hom, map_zero]
  rw [katoLC_sum_fib_left, katoLC_sum_fib_right]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [deltaCPi_galRes]

/-- **(D3) `p₊` intertwines the translations**: translation by `γ ∈ G_n` on `A ⊗ ℤ[G_n]` goes to
translation by `π_n γ ∈ Γ_n` on `A ⊗ ℤ[Γ_n]`. -/
theorem katoLCDeltaP_translate (γ : katoTowG n) :
    (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ).app A ≫ katoLCDeltaP n A =
      katoLCDeltaP n A ≫
        (galCoindTensorTranslate (katoLCQPlus n) (katoLCQPlus_continuous n) (deltaCPi n γ)).app A := by
  ext f
  funext y
  change (∑ᶠ x, if deltaCPi n x = y then f (γ * x) else 0) =
    ∑ᶠ x, if deltaCPi n x = deltaCPi n γ * y then f x else 0
  conv_rhs => rw [← finsum_comp_equiv (Equiv.mulLeft γ)]
  refine finsum_congr fun x => ?_
  simp only [Equiv.coe_mulLeft, map_mul, mul_right_inj]

end Kato

end ZInQ.Manuscript.RC.KatoSupport
