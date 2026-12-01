import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficientDescent
import ZInQKernel.Contrib.OneProof.LocalTwoDescentTower

/-! # The local coefficient form against the local two-descent at `2`

`KatoEtaleLocalCoefficientDescent` works with an abstract tower of discrete `G₂`-modules; the local
descent modules (`ZInQ.Contrib.LocalTwoDescent`) build the concrete tower `localTwoTower` for
`A_n = E[2ⁿ](χ)`, `χ = quadChar s`, and proves `localTwo_descent_finite`. Here the two are matched.

* (D1) The four identifications, as equalities of the actual definitions:
  `katoLDM_discMod_eq` (`DiscMod G = DiscreteGMod G`), `katoLDM_coindT_eq`
  (`coindT q hq = galCoindTensor q hq`), `katoLDM_coindPush_eq` (`coindPush = katoLCPush`),
  `katoLDM_localCycLevel_eq` (`localCycLevel n = katoLCQPlus n`). Moreover the `Ext` groups of the
  two abelian structures on `DiscreteGMod G₂` (the full-subcategory one of `DiscMod` and the one
  transported from étale sheaves) are the same type (`katoLDM_ext_eq`), and the descent side's
  `Ext` instance is the étale one (`katoLDMHasExtDisc`).
* (D2) `katoLDMEquiv : H2loc_raw ≃+ lim_n X_n` with `X_n = (localTwoTower …).X n` (`katoLDMX`),
  where `H2loc_raw = lim_n H²(G₂, A_n ⊗_{ℤ/2ⁿ} ℤ/2ⁿ[Γ_n])` (`katoLCH2locRaw`, our convention; as a
  type `katoLDMH2T`) carries the `Λ`-action by multiplication on the coefficients
  (`katoLDMLamModule`, `Λ = cycIwasawaRing`). The ι-twist sits on the descent side: `[γ] ∈ Λ`
  acting on `H2loc_raw` becomes the translation by `γ⁻¹` on `lim X_n` (`katoLDMEquiv_lamOf`).
  The descent side's `limT = lim (T_γ − 1)` (`γ = cycGenerator`) is the action of `[γ]⁻¹ − 1 = u · t`
  with the unit `u = −[γ]⁻¹` (inverse `−[γ]`) and `t = [γ] − 1 = iwasawaEquiv X`
  (`katoLDMEquiv_limT`, `katoLDM_limT_unit`), and `range limT = katoLDMEquiv (t · H2loc_raw)`
  (`katoLDM_range_limT`); `t · H2loc_raw = (t) • ⊤` (`katoLDM_tH2_eq`); `([γ]⁻¹ − 1) = (t)`
  (`katoLDM_span_inv_sub_one`), so `(t)` does not see the ι-twist.
* (D3) `katoLDM_quotient_finite`: from `localTwo_descent_finite`, `H2loc_raw ⧸ t·H2loc_raw` is finite,
  of order at most `#E^{(h)}(ℚ₂)[2^∞]` and of `2`-power order; `katoLDM_consumer`: for every
  `cycIwasawaRing`-algebra `R` and `M = R ⊗ H2loc_raw`, some `2^k` kills `M ⧸ (t) • M`
  (`(t) = Ideal.span {t}`; the hypotheses are those of `localTwo_descent_finite`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.K16Shapiro

section Ident

/-- **(D1) `DiscMod = DiscreteGMod`**: the descent side's discrete modules are a type synonym. -/
theorem katoLDM_discMod_eq (G : Type) [Group G] [TopologicalSpace G] :
    DiscMod G = DiscreteGMod G :=
  rfl

/-- **(D1) `coindT = galCoindTensor`**. -/
theorem katoLDM_coindT_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Fintype Γ] (q : G →* Γ)
    (hq : Continuous q) : coindT q hq = galCoindTensor q hq :=
  rfl

/-- **(D1) `coindPush = katoLCPush`**: the two transitions `f ↦ (x ↦ ∑_{π y = x} r (f y))`. -/
theorem katoLDM_coindPush_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ' Γ : Type} [CommGroup Γ'] [Fintype Γ'] [TopologicalSpace Γ'] [DiscreteTopology Γ']
    [CommGroup Γ] [Fintype Γ] [DecidableEq Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (q' : G →* Γ') (hq' : Continuous q') (q : G →* Γ) (hq : Continuous q) (π : Γ' →* Γ)
    (hπ : ∀ σ, π (q' σ) = q σ) {A' A : DiscMod G} (r : A' ⟶ A) :
    coindPush (hq' := hq') (hq := hq) π hπ r = katoLCPush q' q π hπ r hq' hq :=
  rfl

/-- **(D1) `localCycLevel = katoLCQPlus`**: both are the projection to `Γ_n` of the local
cyclotomic character of `G₂ = Gal(Ω₂/ℚ₂)`, `Ω₂ = AlgebraicClosure ℚ_[2]`. -/
theorem katoLDM_localCycLevel_eq (n : ℕ) :
    ZInQ.Contrib.LocalTwoTower.localCycLevel n = katoLCQPlus n := by
  refine MonoidHom.ext fun σ => ?_
  rw [ZInQ.Contrib.LocalTwoTower.localCycLevel_apply]
  exact (katoLCQPlus_eq n σ _ (katoLCZeta2_spec n)
    (ZInQ.Contrib.LocalTwoTower.localCycMod_spec n σ (katoLCZeta2_spec n).pow_eq_one)).symm

/-- `Ω₂ / ℚ₂` is separable (local instance). -/
local instance katoLDMSep : Algebra.IsSeparable ℚ_[2] katoLCOmega2 :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- `Ext` groups of discrete `G₂`-modules (local instance, as in the local coefficient files). -/
local instance katoLDMHasExt : HasExt.{0} (DiscreteGMod katoLCG2) :=
  IsGrothendieckAbelian.hasExt (DiscreteGMod katoLCG2)

/-- The `Ext` instance of the descent side's category `DiscMod G₂`, given by the étale one (not
declared as an instance, to keep the two abelian structures apart during instance search). -/
theorem katoLDMHasExtDisc : HasExt.{0} (DiscMod ZInQ.Contrib.LocalTwoDescent.G₂) :=
  katoLDMHasExt

/-- **(D1) The two `Ext` groups agree**: `Ext^k` in `DiscMod G₂` (full-subcategory abelian structure)
from `trivialZDisc` is literally `Ext^k` in `DiscreteGMod G₂` (étale abelian structure) from
`trivialZ`. -/
theorem katoLDM_ext_eq (M : DiscMod ZInQ.Contrib.LocalTwoDescent.G₂) (k : ℕ) :
    @Abelian.Ext.{0} (DiscMod ZInQ.Contrib.LocalTwoDescent.G₂) _ _ katoLDMHasExtDisc
        (trivialZDisc ZInQ.Contrib.LocalTwoDescent.G₂) M k =
      Abelian.Ext.{0} katoLCZ2 (show DiscreteGMod katoLCG2 from M) k :=
  rfl

end Ident

section Tower

open ZInQ.Contrib.LocalTwoDescent

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (h : ℤ) (s : Qb₂)
  (hs : s ^ 2 = ((h : ℚ) : Qb₂)) (hs0 : s ≠ 0)

/-- The levels `q_n = localCycLevel n : G₂ →* Γ_n`. -/
abbrev katoLDMq (n : ℕ) : katoLCG2 →* CycGroup n := ZInQ.Contrib.LocalTwoTower.localCycLevel n

theorem katoLDMq_continuous (n : ℕ) : Continuous (katoLDMq n) :=
  ZInQ.Contrib.LocalTwoTower.continuous_localCycLevel n

theorem katoLDMq_trans (n : ℕ) (σ : katoLCG2) :
    cycGroupReduction n (katoLDMq (n + 1) σ) = katoLDMq n σ :=
  ZInQ.Contrib.LocalTwoTower.localCycLevel_compat n σ

/-- The coefficients `A_n = E[2ⁿ](χ)`, `χ = quadChar s`, of the descent side. -/
def katoLDMA (n : ℕ) : DiscreteGMod katoLCG2 :=
  coeffA E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n

/-- The transitions `A_{n+1} ⟶ A_n` (multiplication by `2`). -/
def katoLDMa (n : ℕ) : katoLDMA E h s hs hs0 (n + 1) ⟶ katoLDMA E h s hs hs0 n :=
  coeffTrans E (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n

omit [E.IsElliptic] in
theorem katoLDMA_two_pow (n : ℕ) (x : (katoLDMA E h s hs hs0 n).obj.V) : (2 ^ n : ℕ) • x = 0 := by
  obtain ⟨P, hP⟩ := x
  apply Subtype.ext
  change (2 ^ n : ℕ) • P = 0
  rw [← natCast_zsmul]
  exact (Submodule.mem_torsionBy_iff _ _).mp hP

/-- `A_n` as a `ℤ/2ⁿ`-module (it is killed by `2ⁿ`). -/
instance katoLDMModule (n : ℕ) : Module (ZMod (2 ^ n)) (katoLDMA E h s hs hs0 n).obj.V :=
  AddCommGroup.zmodModule (katoLDMA_two_pow E h s hs hs0 n)

/-- The group structure of `H²(G₂, A_n ⊗_{ℤ/2ⁿ} ℤ/2ⁿ[Γ_n])` (that of `Ext`; stated for this
family to keep instance search short). -/
instance (priority := high) katoLDMRawYAddCommGroup (n : ℕ) :
    AddCommGroup (katoLCRawY 2 katoLDMq katoLDMq_continuous (katoLDMA E h s hs hs0) n) :=
  inferInstanceAs (AddCommGroup (Abelian.Ext.{0} katoLCZ2
    (katoLCTensorMod (2 ^ n) (katoLDMq n) (katoLDMA E h s hs hs0 n) (katoLDMq_continuous n)) 2))

/-- **`H2loc_raw = lim_n H²(G₂, A_n ⊗_{ℤ/2ⁿ} ℤ/2ⁿ[Γ_n])`** for the descent side's tower. -/
abbrev katoLDMH2 : AddSubgroup (∀ n, katoLCRawY 2 katoLDMq katoLDMq_continuous
    (katoLDMA E h s hs hs0) n) :=
  katoLCH2locRaw 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
    (katoLDMa E h s hs hs0)

/-- The descent side's `X_n = H²(G₂, A_n ⊗ ℤ[Γ_n])` (`Ext` in `DiscMod G₂`). -/
def katoLDMX (n : ℕ) : Type :=
  @DescentSystem.X G₂ _ _ _ (localTwoTower E h s hs hs0).toDescentSystem katoLDMHasExtDisc n

/-- The group structure of `X_n` (that of `Ext`). -/
instance katoLDMXAddCommGroup (n : ℕ) : AddCommGroup (katoLDMX E h s hs hs0 n) :=
  letI := katoLDMHasExtDisc
  inferInstanceAs (AddCommGroup (DescentSystem.X (localTwoTower E h s hs hs0).toDescentSystem n))

/-- The descent side's transitions of `X`. -/
abbrev katoLDMtX (n : ℕ) : katoLDMX E h s hs hs0 (n + 1) →+ katoLDMX E h s hs hs0 n :=
  @DescentSystem.tX G₂ _ _ _ (localTwoTower E h s hs hs0).toDescentSystem katoLDMHasExtDisc n

/-- The descent side's limit `lim_n X_n`. -/
abbrev katoLDMLim : AddSubgroup (∀ n, katoLDMX E h s hs hs0 n) :=
  invLim (katoLDMX E h s hs hs0) (katoLDMtX E h s hs hs0)

/-- The group structure of `H²(G₂, A_n ⊗ ℤ[Γ_n])` (that of `Ext`; stated for this family to keep
instance search short). -/
instance (priority := high) katoLDMDescXAddCommGroup (n : ℕ) :
    AddCommGroup (katoLCDescX 2 katoLDMq katoLDMq_continuous (katoLDMA E h s hs hs0) n) :=
  inferInstanceAs (AddCommGroup (Abelian.Ext.{0} katoLCZ2
    ((galCoindTensor (katoLDMq n) (katoLDMq_continuous n)).obj (katoLDMA E h s hs hs0 n)) 2))

/-- The two limits of the descent model coincide (same groups, same transitions). -/
def katoLDMLimEquiv :
    katoLCInvLim (katoLCDescT 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
      (katoLDMa E h s hs hs0)) ≃+ katoLDMLim E h s hs hs0 where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `H2loc_raw` as a type (a synonym of the subgroup, carrying its own instances so that instance
search never unfolds the `Ext` groups). -/
def katoLDMH2T : Type := katoLDMH2 E h s hs hs0

/-- The group structure of `H2loc_raw`. -/
instance katoLDMH2TAddCommGroup : AddCommGroup (katoLDMH2T E h s hs hs0) :=
  AddSubgroup.toAddCommGroup (katoLDMH2 E h s hs hs0)

/-- **(D2) `H2loc_raw ≃ lim_n X_n`** (the descent side's limit). -/
def katoLDMEquiv : katoLDMH2T E h s hs hs0 ≃+ katoLDMLim E h s hs hs0 :=
  (katoLCH2locRawEquiv 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
    (katoLDMa E h s hs hs0)).trans (katoLDMLimEquiv E h s hs hs0)

/-- The `Λ`-module structure on the subgroup `H2loc_raw` (`katoLCLamAct`). -/
abbrev katoLDMLamModuleRaw : Module cycIwasawaRing (katoLDMH2 E h s hs hs0) where
  smul l y := katoLCLamAct 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
    (katoLDMa E h s hs hs0) l y
  one_smul y := Subtype.ext (funext fun n =>
    katoLCLamLevel_one 2 katoLDMq katoLDMq_continuous (katoLDMA E h s hs hs0) n (y.1 n))
  mul_smul l₁ l₂ y := Subtype.ext (funext fun n =>
    katoLCLamLevel_mul 2 katoLDMq katoLDMq_continuous (katoLDMA E h s hs hs0) l₁ l₂ n (y.1 n))
  smul_zero l := map_zero _
  smul_add l y z := map_add _ y z
  add_smul l₁ l₂ y := Subtype.ext (funext fun n => by
    have e := katoLCLamLevel_sub 2 katoLDMq katoLDMq_continuous (katoLDMA E h s hs hs0)
      (l₁ + l₂) l₂ n (y.1 n)
    rw [add_sub_cancel_right] at e
    exact (eq_sub_iff_add_eq.mp e).symm)
  zero_smul y := Subtype.ext (funext fun n => by
    have e := katoLCLamLevel_sub 2 katoLDMq katoLDMq_continuous (katoLDMA E h s hs hs0)
      0 0 n (y.1 n)
    rw [sub_self, sub_self] at e
    exact e)

/-- **The `Λ`-module `H2loc_raw`** (`Λ = cycIwasawaRing`, acting by multiplication on the
coefficients `ℤ/2ⁿ[Γ_n]`, `katoLCLamAct`). -/
instance katoLDMLamModule : Module cycIwasawaRing (katoLDMH2T E h s hs hs0) :=
  katoLDMLamModuleRaw E h s hs hs0

omit [E.IsElliptic] in
theorem katoLDM_smul_def (l : cycIwasawaRing) (y : katoLDMH2T E h s hs hs0) :
    l • y = katoLCLamAct 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
      (katoLDMa E h s hs hs0) l y :=
  rfl

/-- `t = [γ] − 1 = iwasawaEquiv X ∈ Λ` (`γ = cycGenerator`, `katoLCLamOf_cycGenerator_sub_one`). -/
abbrev katoLDMt : cycIwasawaRing := iwasawaEquiv PowerSeries.X

/-- Multiplication by `t` on `H2loc_raw`. -/
def katoLDMtMul : katoLDMH2T E h s hs hs0 →+ katoLDMH2T E h s hs hs0 where
  toFun y := katoLDMt • y
  map_zero' := smul_zero _
  map_add' := smul_add _

/-- `t · H2loc_raw` (the range of the action of `t`). -/
abbrev katoLDMtH2 : AddSubgroup (katoLDMH2T E h s hs hs0) :=
  (katoLDMtMul E h s hs hs0).range

omit [E.IsElliptic] in
/-- `t · H2loc_raw` is the submodule `(t) • ⊤`. -/
theorem katoLDM_tH2_eq :
    katoLDMtH2 E h s hs hs0 =
      (Ideal.span {katoLDMt} • (⊤ : Submodule cycIwasawaRing (katoLDMH2T E h s hs hs0))).toAddSubgroup := by
  apply AddSubgroup.ext
  intro x
  have key : x ∈ (Ideal.span {katoLDMt} • (⊤ : Submodule cycIwasawaRing (katoLDMH2T E h s hs hs0))) ↔
      ∃ y, katoLDMt • y = x := by
    constructor
    · intro hx
      refine Submodule.smul_induction_on hx (fun a ha m _ => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
      · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        exact ⟨c • m, by rw [smul_smul, mul_comm]⟩
      · obtain ⟨y₁, rfl⟩ := h₁
        obtain ⟨y₂, rfl⟩ := h₂
        exact ⟨y₁ + y₂, smul_add _ _ _⟩
    · rintro ⟨y, rfl⟩
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
  exact key.symm

/-- The descent side's `limT = lim (T_γ − 1)`, `γ = cycGenerator`. -/
abbrev katoLDMLimT : katoLDMLim E h s hs hs0 →+ katoLDMLim E h s hs hs0 :=
  @CyclicDescentSystem.limT G₂ _ _ _ (localTwoTower E h s hs hs0) katoLDMHasExtDisc

theorem katoLDMLimT_equiv (z : katoLCInvLim (katoLCDescT 2 katoLDMq katoLDMq_continuous
    katoLDMq_trans (katoLDMA E h s hs hs0) (katoLDMa E h s hs hs0))) :
    katoLDMLimT E h s hs hs0 (katoLDMLimEquiv E h s hs hs0 z) =
      katoLDMLimEquiv E h s hs hs0 (katoLCLimT 2 katoLDMq katoLDMq_continuous katoLDMq_trans
        (katoLDMA E h s hs hs0) (katoLDMa E h s hs hs0) cycGenerator cycGroupReduction_generator z) :=
  rfl

/-- **(D2) `limT` is the action of `[γ]⁻¹ − 1`** (`γ = cycGenerator`): under `katoLDMEquiv`, the
descent side's `lim (T_γ − 1)` is multiplication by `[γ]⁻¹ − 1 = (−[γ]⁻¹) · t` on `H2loc_raw`. -/
theorem katoLDMEquiv_limT (y : katoLDMH2T E h s hs hs0) :
    katoLDMEquiv E h s hs hs0
        ((katoLCLamOf (fun n => (cycGenerator n)⁻¹)
          (katoLC_inv_compat cycGenerator cycGroupReduction_generator) - 1) • y) =
      katoLDMLimT E h s hs hs0 (katoLDMEquiv E h s hs hs0 y) :=
  congrArg (katoLDMLimEquiv E h s hs hs0)
    (katoLCH2locRawEquiv_limT 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
      (katoLDMa E h s hs hs0) cycGenerator cycGroupReduction_generator y)

/-- **(D2) `limT` is `t` up to the unit `u = −[γ]⁻¹`**: `[γ]⁻¹ − 1 = u · t`, `u · (−[γ]) = 1`. -/
theorem katoLDM_limT_unit :
    katoLCLamOf (fun n => (cycGenerator n)⁻¹)
        (katoLC_inv_compat cycGenerator cycGroupReduction_generator) - 1 =
      (-katoLCLamOf (fun n => (cycGenerator n)⁻¹)
        (katoLC_inv_compat cycGenerator cycGroupReduction_generator)) * katoLDMt := by
  rw [katoLCLamOf_inv_sub_one cycGenerator cycGroupReduction_generator,
    katoLCLamOf_cycGenerator_sub_one]

/-- `u = −[γ]⁻¹` is a unit of `Λ`, with inverse `−[γ]`. -/
theorem katoLDM_unit_mul :
    (-katoLCLamOf (fun n => (cycGenerator n)⁻¹)
        (katoLC_inv_compat cycGenerator cycGroupReduction_generator)) *
      (-katoLCLamOf cycGenerator cycGroupReduction_generator) = 1 := by
  apply Subtype.ext
  funext n
  change (-MonoidAlgebra.single (cycGenerator n)⁻¹ (1 : ZMod (2 ^ n))) *
    (-MonoidAlgebra.single (cycGenerator n) (1 : ZMod (2 ^ n))) = (1 : cycLevel n)
  rw [neg_mul_neg, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]

/-- **The ideal `(t)` is ι-stable**: `([γ]⁻¹ − 1) = (t)` in `Λ`, so `(t)` is the same ideal whether
`Λ` acts through the identity or through `ι : [γ] ↦ [γ⁻¹]`. -/
theorem katoLDM_span_inv_sub_one :
    Ideal.span {(katoLCLamOf (fun n => (cycGenerator n)⁻¹)
        (katoLC_inv_compat cycGenerator cycGroupReduction_generator) - 1 : cycIwasawaRing)} =
      Ideal.span {katoLDMt} := by
  rw [katoLDM_limT_unit]
  exact Ideal.span_singleton_mul_left_unit (IsUnit.of_mul_eq_one _ katoLDM_unit_mul) _

/-- Translation by `γ_n⁻¹` on the descent side's `X_n` (`Ext` of `transl`). -/
def katoLDMTranslInv (γ : ∀ n, CycGroup n) (n : ℕ) : katoLDMX E h s hs hs0 n →+ katoLDMX E h s hs hs0 n :=
  @extMap (DiscMod G₂) _ _ katoLDMHasExtDisc (trivialZDisc G₂) 2 _ _
    (transl (katoLDMq n) (katoLDMq_continuous n) (katoLDMA E h s hs hs0 n) (γ n)⁻¹)

theorem katoLDMTranslInv_comm (γ : ∀ n, CycGroup n)
    (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) (n : ℕ) (x : katoLDMX E h s hs hs0 (n + 1)) :
    katoLDMtX E h s hs hs0 n (katoLDMTranslInv E h s hs hs0 γ (n + 1) x) =
      katoLDMTranslInv E h s hs hs0 γ n (katoLDMtX E h s hs hs0 n x) :=
  katoLCTranslLevel_trans 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
    (katoLDMa E h s hs hs0) γ hγ n x

/-- `lim (translation by γ_n⁻¹)` on the descent side's `lim X_n`. -/
def katoLDMTranslInvLim (γ : ∀ n, CycGroup n) (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n) :
    katoLDMLim E h s hs hs0 →+ katoLDMLim E h s hs hs0 :=
  invLimMap (katoLDMTranslInv E h s hs hs0 γ) (katoLDMTranslInv_comm E h s hs hs0 γ hγ)

/-- **(D2) The ι-twist is on the descent side**: `[γ] ∈ Λ` acting on `H2loc_raw` becomes the
translation by `γ⁻¹` on the descent side's `lim X_n`. -/
theorem katoLDMEquiv_lamOf (γ : ∀ n, CycGroup n) (hγ : ∀ n, cycGroupReduction n (γ (n + 1)) = γ n)
    (y : katoLDMH2T E h s hs hs0) :
    katoLDMEquiv E h s hs hs0 (katoLCLamOf γ hγ • y) =
      katoLDMTranslInvLim E h s hs hs0 γ hγ (katoLDMEquiv E h s hs hs0 y) :=
  congrArg (katoLDMLimEquiv E h s hs hs0)
    (katoLCH2locRawEquiv_lamOf 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
      (katoLDMa E h s hs hs0) γ hγ y)

/-- **(D2) `range limT = katoLDMEquiv (t · H2loc_raw)`**. -/
theorem katoLDM_range_limT :
    (katoLDMLimT E h s hs hs0).range =
      (katoLDMtH2 E h s hs hs0).map (katoLDMEquiv E h s hs hs0).toAddMonoidHom := by
  have hr := katoLCH2locRaw_range_limT 2 katoLDMq katoLDMq_continuous katoLDMq_trans
    (katoLDMA E h s hs hs0) (katoLDMa E h s hs hs0)
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨z', rfl⟩ := (katoLDMLimEquiv E h s hs hs0).surjective z
    have hz : katoLCLimT 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
        (katoLDMa E h s hs hs0) cycGenerator cycGroupReduction_generator z' ∈
        (katoLCLimT 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
          (katoLDMa E h s hs hs0) cycGenerator cycGroupReduction_generator).range := ⟨z', rfl⟩
    rw [hr] at hz
    obtain ⟨w, ⟨v, hv⟩, hwe⟩ := hz
    refine ⟨w, ⟨v, hv⟩, ?_⟩
    rw [katoLDMLimT_equiv, ← hwe]
    rfl
  · rintro ⟨w, ⟨v, hv⟩, rfl⟩
    have hz : (katoLCH2locRawEquiv 2 katoLDMq katoLDMq_continuous katoLDMq_trans
        (katoLDMA E h s hs hs0) (katoLDMa E h s hs hs0)) w ∈
        (katoLCLimT 2 katoLDMq katoLDMq_continuous katoLDMq_trans (katoLDMA E h s hs hs0)
          (katoLDMa E h s hs hs0) cycGenerator cycGroupReduction_generator).range := by
      rw [hr]
      exact ⟨w, ⟨v, hv⟩, rfl⟩
    obtain ⟨z', hz'⟩ := hz
    refine ⟨katoLDMLimEquiv E h s hs hs0 z', ?_⟩
    rw [katoLDMLimT_equiv, hz']
    rfl

/-- The quotients match: `H2loc_raw ⧸ t·H2loc_raw ≃ lim X_n ⧸ range limT`. -/
def katoLDMQuotEquiv :
    katoLDMH2T E h s hs hs0 ⧸ katoLDMtH2 E h s hs hs0 ≃+
      katoLDMLim E h s hs hs0 ⧸ (katoLDMLimT E h s hs hs0).range :=
  QuotientAddGroup.congr _ _ (katoLDMEquiv E h s hs hs0) (katoLDM_range_limT E h s hs hs0).symm

end Tower

section Descent

open ZInQ.Contrib.LocalTwoDescent

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (h : ℤ) (s : Qb₂)
  (hs : s ^ 2 = ((h : ℚ) : Qb₂)) (hs0 : s ≠ 0)

open Classical in
/-- **(D3) `H2loc_raw ⧸ t·H2loc_raw` is finite, of order at most `#E^{(h)}(ℚ₂)[2^∞]`, and of
`2`-power order**, from `localTwo_descent_finite` under its hypotheses. -/
theorem katoLDM_quotient_finite [HasDerivedCategory.{0} AddCommGrpCat.{0}] (ha₁ : E.a₁ = 0)
    (ha₃ : E.a₃ = 0) (hh : h ≠ 0) (hTop : TopDegreeVanishing G₂) {μ : DiscMod G₂}
    (hTate : LocalTateDualityOrder G₂ μ) (hW : ∀ n, WeilPairing (coeffU E n) μ)
    (hM : MilneADT_I_3_3 2) :
    Finite (katoLDMH2T E h s hs hs0 ⧸ katoLDMtH2 E h s hs hs0) ∧
      Nat.card (katoLDMH2T E h s hs hs0 ⧸ katoLDMtH2 E h s hs hs0) ≤
        Nat.card (AddCommGroup.primaryComponent
          (WeierstrassCurve.Affine.baseChange (twistCurve E h) ℚ_[2]).Point 2) ∧
      ∃ k : ℕ, Nat.card (katoLDMH2T E h s hs hs0 ⧸ katoLDMtH2 E h s hs hs0) = 2 ^ k := by
  obtain ⟨h1, h2, k, h3⟩ := @localTwo_descent_finite E _ h s hs hs0 _ katoLDMHasExtDisc ha₁ ha₃ hh
    hTop μ hTate hW hM
  have e := katoLDMQuotEquiv E h s hs hs0
  have hc : Nat.card (katoLDMH2T E h s hs hs0 ⧸ katoLDMtH2 E h s hs hs0) =
      Nat.card (katoLDMLim E h s hs hs0 ⧸ (katoLDMLimT E h s hs hs0).range) :=
    Nat.card_congr e.toEquiv
  refine ⟨?_, ?_, k, ?_⟩
  · have : Finite (katoLDMLim E h s hs hs0 ⧸ (katoLDMLimT E h s hs hs0).range) := h1
    exact Finite.of_equiv _ e.symm.toEquiv
  · rw [hc]
    exact h2
  · rw [hc]
    exact h3

/-- A generic consumer step: if `2^k x ∈ τ · H` for all `x`, then `2^k` kills
`(R ⊗ H) ⧸ (τ)(R ⊗ H)`. -/
theorem katoLDM_consumer_of {H : Type} [AddCommGroup H] [Module cycIwasawaRing H]
    (τ : cycIwasawaRing) (k : ℕ) (hk : ∀ x : H, ∃ y : H, τ • y = (2 ^ k : ℕ) • x)
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] :
    ∀ m : (R ⊗[cycIwasawaRing] H) ⧸
        (Ideal.span {algebraMap cycIwasawaRing R τ} • ⊤ : Submodule R (R ⊗[cycIwasawaRing] H)),
      (2 : R) ^ k • m = 0 := by
  intro m
  induction m using Submodule.Quotient.induction_on with
  | H z =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      obtain ⟨y, hy⟩ := hk x
      have e : (2 : R) ^ k • (r ⊗ₜ[cycIwasawaRing] x) =
          algebraMap cycIwasawaRing R τ • (r ⊗ₜ[cycIwasawaRing] y) := by
        have e1 : (2 : R) ^ k • (r ⊗ₜ[cycIwasawaRing] x) =
            (2 ^ k : ℕ) • (r ⊗ₜ[cycIwasawaRing] x) := by
          rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, Nat.cast_ofNat]
        have e2 : r ⊗ₜ[cycIwasawaRing] ((2 ^ k : ℕ) • x) = (2 ^ k : ℕ) • (r ⊗ₜ[cycIwasawaRing] x) :=
          map_nsmul (TensorProduct.mk cycIwasawaRing R H r) (2 ^ k) x
        rw [e1, ← e2, ← hy, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
          Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
    | add z w hz hw => rw [smul_add]; exact add_mem hz hw

/-- **(D3) The consumer form**: under the hypotheses of `localTwo_descent_finite`, for every
`cycIwasawaRing`-algebra `R` and `M = R ⊗ H2loc_raw`, some `2^k` kills `M ⧸ (t) M`,
`(t) = Ideal.span {t}`, `t = [γ] − 1 = iwasawaEquiv X`. -/
theorem katoLDM_consumer [HasDerivedCategory.{0} AddCommGrpCat.{0}] (ha₁ : E.a₁ = 0)
    (ha₃ : E.a₃ = 0) (hh : h ≠ 0) (hTop : TopDegreeVanishing G₂) {μ : DiscMod G₂}
    (hTate : LocalTateDualityOrder G₂ μ) (hW : ∀ n, WeilPairing (coeffU E n) μ)
    (hM : MilneADT_I_3_3 2) (R : Type) [CommRing R] [Algebra cycIwasawaRing R] :
    ∃ k : ℕ, ∀ m : (R ⊗[cycIwasawaRing] katoLDMH2T E h s hs hs0) ⧸
        (Ideal.span {algebraMap cycIwasawaRing R katoLDMt} • ⊤ :
          Submodule R (R ⊗[cycIwasawaRing] katoLDMH2T E h s hs hs0)),
      (2 : R) ^ k • m = 0 := by
  obtain ⟨hfin, -, k, hk⟩ := katoLDM_quotient_finite E h s hs hs0 ha₁ ha₃ hh hTop hTate hW hM
  refine ⟨k, katoLDM_consumer_of katoLDMt k (fun x => ?_) R⟩
  have h0 : (2 ^ k : ℕ) • (QuotientAddGroup.mk x : katoLDMH2T E h s hs hs0 ⧸ katoLDMtH2 E h s hs hs0) = 0 := by
    rw [← hk]
    exact card_nsmul_eq_zero'
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
  obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp h0
  exact ⟨y, hy⟩

end Descent

end ZInQ.Manuscript.RC.KatoSupport
