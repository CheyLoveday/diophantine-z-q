import ZInQKernel.Contrib.OneProof.K16DeletedPlaceSpecialGood

/-!
# K16 deleted odd places, special case S2: active places

Setting as in `K16DeletedPlaceSpecialGood`: inertia `G` (odd part `N`, tame generator `F`), an
`G`-module `T` with `ℤ₂`-linear action, and `W = invNSub N T ⧸ frobRangeSub N F T`.

## What is needed
Only one hypothesis enters the vanishing: **`F` acts by `-1` on `T^N`** (`hF`). Then
`(F - 1) y = -2 y` on `T^N`, so `2 T^N ⊆ (F - 1) T^N` and `2` kills `W`. At an active place this
holds because inertia acts on `T(ε) = T ⊗ ε` through `ε` (`ρT` is trivial on inertia at a good
place) and `ε F = -1` (`F` moves `α = √ϖ`, `quad_neg`). Triviality of `ε` on `N` (`N` has odd
supernatural order and `ε` has open kernel, `eps_eq_one_of_mem_N`) gives in addition `T^N = T`
(`invNSub_eq_top_of_eps`), so `W = T ⧸ 2T` (not needed for the vanishing).

## Results
* **`activeW_two_smul`**: `2 • w = 0` for all `w : W`;
* `activeW_badFree_eq_zero` (`W̄ = 0`), `activeW_torsExp_le_one` (`torsExp W ≤ 1`);
* **`badConeDet_eq_one_of_two_smul`**: for any `W` killed by `2`, any `Fr`, `σ`:
  `badConeDet W Fr σ = 1` (determinant on the zero module); `activeW_badConeDet`.
* Inertia through a character: `eps_eq_one_of_mem_N`, `invNSub_eq_top_of_eps`,
  `neg_of_eps_neg_one`.
* **Curve inputs** (`K16CurveInputs` with `good` and `active`): for an action of inertia on `T`
  of the form `σ • t = ε(σ) ρT(σ) t` and `F ∈ I` moving `α`:
  `K16CurveInputs.active_F_neg` (`F • t = -t`), `K16CurveInputs.active_two_smul`,
  `K16CurveInputs.active_badFree_eq_zero`, `K16CurveInputs.active_torsExp_le_one`,
  **`K16CurveInputs.active_badConeDet`** (`= 1`), and, with `HasTwoAdicFrobenius N F`,
  `K16CurveInputs.active_invNSub_eq_top` (`T^N = T`).
-/

universe u

noncomputable section

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.TwoAdicCohomology

namespace ZInQ.Contrib.K16LocalCone

/-! ### Local factor on a module killed by `2` -/

section Zero

variable (W : Type) [AddCommGroup W] [Module ℤ_[2] W]

theorem badFree_subsingleton_of_two_smul (h : ∀ w : W, (2 : ℤ_[2]) • w = 0) :
    Subsingleton (badFree W) :=
  ⟨fun x y => by rw [badFree_eq_zero_of_two_smul W h x, badFree_eq_zero_of_two_smul W h y]⟩

theorem tensor_subsingleton_of_subsingleton (V : Type) [AddCommGroup V] [Module ℤ_[2] V]
    [Subsingleton V] : Subsingleton (TensorProduct ℤ_[2] cycIwasawaRing V) := by
  have h0 : ∀ z : TensorProduct ℤ_[2] cycIwasawaRing V, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => by rw [h0 x, h0 y]⟩

/-- **The local factor on a module killed by `2` is `1`.** -/
theorem badConeDet_eq_one_of_two_smul (h : ∀ w : W, (2 : ℤ_[2]) • w = 0)
    (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ) : badConeDet W Fr σ = 1 := by
  have := badFree_subsingleton_of_two_smul W h
  have := tensor_subsingleton_of_subsingleton (badFree W)
  exact LinearMap.det_eq_one_of_subsingleton _

end Zero

/-! ### `F` acting by `-1` -/

section Neg

variable {G : Type u} [Group G] {N : Subgroup G} {F : G}
  {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T] [SMulCommClass G ℤ_[2] T]

/-- **`2` kills `W = coker (F - 1 | T^N)`** when `F` acts by `-1` on `T^N`. -/
theorem activeW_two_smul (hF : ∀ t ∈ invN N T, F • t = -t)
    (w : invNSub N T ⧸ frobRangeSub N F T) : (2 : ℤ_[2]) • w = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ w
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨-x, ?_⟩
  have hx : F • (x : T) = -(x : T) := hF x x.2
  rw [Submodule.coe_smul, Submodule.coe_neg, smul_neg, hx, neg_neg, sub_neg_eq_add, two_smul]

theorem activeW_badFree_eq_zero (hF : ∀ t ∈ invN N T, F • t = -t)
    (x : badFree (invNSub N T ⧸ frobRangeSub N F T)) : x = 0 :=
  badFree_eq_zero_of_two_smul _ (activeW_two_smul hF) x

theorem activeW_torsExp_le_one [Module.Finite ℤ_[2] T] (hF : ∀ t ∈ invN N T, F • t = -t) :
    torsExp (invNSub N T ⧸ frobRangeSub N F T) ≤ 1 :=
  torsExp_le_one_of_two_smul _ (activeW_two_smul hF)

/-- **S2, local factor**: `badConeDet W Fr σ = 1` when `F` acts by `-1` on `T^N`. -/
theorem activeW_badConeDet (hF : ∀ t ∈ invN N T, F • t = -t)
    (Fr : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (σ : cycIwasawaRingˣ) : badConeDet _ Fr σ = 1 :=
  badConeDet_eq_one_of_two_smul _ (activeW_two_smul hF) Fr σ

end Neg

/-! ### Inertia acting through a quadratic character -/

section Eps

variable {G : Type u} [Group G] {N : Subgroup G} {F : G}
  {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T] [SMulCommClass G ℤ_[2] T]

/-- A character `G → ℤˣ` with open kernel is trivial on the odd part `N`. -/
theorem eps_eq_one_of_mem_N [TopologicalSpace G] (hq : HasTwoAdicFrobenius N F) (ε : G →* ℤˣ)
    (hεo : IsOpen (ε.ker : Set G)) : ∀ n ∈ N, ε n = 1 := by
  intro n hn
  have hodd := hq.odd_index ε.ker hεo
  have hnorm : (ε.ker.subgroupOf N).Normal := Subgroup.normal_subgroupOf
  have hpow := Subgroup.pow_index_mem (ε.ker.subgroupOf N) ⟨n, hn⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow, MonoidHom.mem_ker, map_pow] at hpow
  obtain ⟨k, hk⟩ := hodd
  rw [hk, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul] at hpow
  exact hpow

theorem invNSub_eq_top_of_eps (ε : G →* ℤˣ) (hε1 : ∀ n ∈ N, ε n = 1)
    (hact : ∀ (g : G) (t : T), g • t = ((ε g : ℤˣ) : ℤ) • t) : invNSub N T = ⊤ := by
  rw [eq_top_iff]
  intro t _ n hn
  rw [hact, hε1 n hn, Units.val_one, one_smul]

omit [Module ℤ_[2] T] [SMulCommClass G ℤ_[2] T] in
theorem neg_of_eps_neg_one (ε : G →* ℤˣ) (hεF : ε F = -1)
    (hact : ∀ (g : G) (t : T), g • t = ((ε g : ℤˣ) : ℤ) • t) : ∀ t ∈ invN N T, F • t = -t := by
  intro t _
  rw [hact, hεF, Units.val_neg, Units.val_one, neg_smul, one_smul]

end Eps

/-! ### The curve inputs -/

section Place

open CategoryTheory NumberField IsLocalRing
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.TwoAdicInertia

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable {v : oddClosedSupport K M}

variable {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

namespace K16CurveInputs

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
  {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- At a good place, the action `σ • t = ε(σ) ρT(σ) t` of inertia on `T(ε)` is through `ε`. -/
theorem active_act_eps (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good)
    [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t) :
    ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = (((ε.comp (katoOddPlaceI K v Ω Ω').subtype) g : ℤˣ) : ℤ) • t := by
  intro g t
  rw [hact, h.inertia_fix hg _ g.2]
  rfl

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **`F` acts by `-1`** on `T(ε)` at a good active place, for `F ∈ I` moving `α = √ϖ`. -/
theorem active_F_neg (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good)
    (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (F : katoOddPlaceI K v Ω Ω')
    (hFα : ((F : katoOddPlaceD K v Ω Ω') : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
      (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠ katoOddPlaceSqrtUniformizer K v Ω Ω') :
    ∀ t : T, F • t = -t := by
  intro t
  have hεF : (ε.comp (katoOddPlaceI K v Ω Ω').subtype) F = -1 := h.quad_neg ha _ F.2 hFα
  rw [h.active_act_eps hg hact, hεF, Units.val_neg, Units.val_one, neg_smul, one_smul]

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **S2 with the curve inputs: `2` kills `W`.** -/
theorem active_two_smul (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good)
    (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (N : Subgroup (katoOddPlaceI K v Ω Ω')) (F : katoOddPlaceI K v Ω Ω')
    (hFα : ((F : katoOddPlaceD K v Ω Ω') : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
      (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠ katoOddPlaceSqrtUniformizer K v Ω Ω')
    (w : invNSub N T ⧸ frobRangeSub N F T) : (2 : ℤ_[2]) • w = 0 :=
  activeW_two_smul (fun t _ => h.active_F_neg hg ha hact F hFα t) w

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **S2 with the curve inputs: `W̄ = 0`.** -/
theorem active_badFree_eq_zero (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (N : Subgroup (katoOddPlaceI K v Ω Ω')) (F : katoOddPlaceI K v Ω Ω')
    (hFα : ((F : katoOddPlaceD K v Ω Ω') : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
      (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠ katoOddPlaceSqrtUniformizer K v Ω Ω')
    (x : badFree (invNSub N T ⧸ frobRangeSub N F T)) : x = 0 :=
  badFree_eq_zero_of_two_smul _ (h.active_two_smul hg ha hact N F hFα) x

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **S2 with the curve inputs: `torsExp W ≤ 1`.** -/
theorem active_torsExp_le_one (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (N : Subgroup (katoOddPlaceI K v Ω Ω')) (F : katoOddPlaceI K v Ω Ω')
    (hFα : ((F : katoOddPlaceD K v Ω Ω') : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
      (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠ katoOddPlaceSqrtUniformizer K v Ω Ω') :
    torsExp (invNSub N T ⧸ frobRangeSub N F T) ≤ 1 :=
  torsExp_le_one_of_two_smul _ (h.active_two_smul hg ha hact N F hFα)

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **S2 with the curve inputs: the local factor is `1`**, for every Frobenius on `W` and every
twist `σ`. -/
theorem active_badConeDet (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (N : Subgroup (katoOddPlaceI K v Ω Ω')) (F : katoOddPlaceI K v Ω Ω')
    (hFα : ((F : katoOddPlaceD K v Ω Ω') : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
      (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠ katoOddPlaceSqrtUniformizer K v Ω Ω')
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (σ : cycIwasawaRingˣ) : badConeDet _ FrW σ = 1 :=
  badConeDet_eq_one_of_two_smul _ (h.active_two_smul hg ha hact N F hFα) FrW σ

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **`T^N = T`** at a good active place (`ε` is trivial on the odd part `N`). -/
theorem active_invNSub_eq_top (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (N : Subgroup (katoOddPlaceI K v Ω Ω')) (F : katoOddPlaceI K v Ω Ω')
    (hq : HasTwoAdicFrobenius N F) : invNSub N T = ⊤ := by
  have hεo : IsOpen ((ε.comp (katoOddPlaceI K v Ω Ω').subtype).ker :
      Set (katoOddPlaceI K v Ω Ω')) :=
    (h.quad_open ha).preimage continuous_subtype_val
  exact invNSub_eq_top_of_eps _ (eps_eq_one_of_mem_N hq _ hεo) (h.active_act_eps hg hact)

end K16CurveInputs

end Place

end ZInQ.Contrib.K16LocalCone
