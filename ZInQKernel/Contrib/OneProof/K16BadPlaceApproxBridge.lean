import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxTwist
import ZInQKernel.Contrib.OneProof.K16InvLiftComplete
import ZInQKernel.Contrib.OneProof.K16LevelH1NaturalComparison

/-!
# K16 bad places: the concrete level identification `W(N) ≃+ W ⧸ 2ⁿW` (bridge for A2)

Setting: `D` profinite, `I ⊴ D`, `N : DiscMod D` (the level coefficient `T/2ⁿ`, nontrivial
`I`-action), `T` an `I`-module with a level-`n` reduction `red : T →+ N` (`IsLevelReduction`),
`HasTwoAdicFrobenius N' F` for `I`, and `W = badCoker N' F T = T^{N'} ⧸ (F - 1) T^{N'}`.

* `badConjH1_eq_frobH1Tw`: the conjugation action `conjH1` of `Φ ∈ D` on `H¹_cont(I, N)` is the
  base tree's `frobH1Tw` with `ψ = conjInv I Φ`, `Fr = ρ_N(Φ)`, for any `I`-action.
* **`badLevelCohEquiv`**: `W(N) = subgroupCoh I 1 N ≃+ W ⧸ 2ⁿW`, the composite of
  `(frobComparison I N)⁻¹` and the base tree's `badLevelH1Equiv` (hypothesis `InvLift`);
  **`badLevelCohEquivOfBasis`**: the same with `InvLift` discharged by the sibling sub-lane's
  `invLift_of_hasTwoAdicFrobenius_of_basis` (finite `ℤ₂`-basis of `T`, finite discrete levels).
* `badLevelCokerEquiv_frob`: `levelCokerEquiv` intertwines the map `FrW'` on `W ⧸ 2ⁿW` induced
  by a Frobenius lift `FrT` on `T` (input: `FrW'` is induced by `FrT` on `T^{N'}`) with the base
  tree's `badCokerFrob` on `coker (F - 1 | N^{N'})`.
* **`badLevelCohEquiv_frob`**: the `q`-form `q • e(Φ · w) = FrW' (e w)` (from `badH1Equiv_frob`
  and `frobComparison_conjH1`), under the tame relation for `conjInv I Φ`.
* **`badLevelCohEquiv_trans`**: compatibility with reductions `πN : N_{n+1} ⟶ N_n` over `T`
  (from `badLevelH1Equiv_trans` and `frobComparison_naturality`).
* `pwCongr e n`: `X ⧸ 2ⁿX ≃+ Y ⧸ 2ⁿY` for `e : X ≃+ Y`, with `pwCongr_trans`, `pwCongr_frob`;
  **`badLevelCohZ2Equiv`**: `badLevelCohEquiv` followed by `pwCongr (badCokerZ2Equiv N' F T)`,
  landing in the `ℤ₂`-module `invNSub N' T ⧸ frobRangeSub N' F T` used by A2, with
  `badLevelCohZ2Equiv_frob` (`q`-form, for a `ℤ₂`-linear `FrW` matching `FrW'`) and
  `badLevelCohZ2Equiv_trans`. With `h1Frob_of_qform` these give the hypotheses `hFrob`, `hh1` of
  `badTwistApprox` (with `FrW` replaced by `qinv • FrW`).
-/

universe u v

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.TwoAdicCohomology

namespace ZInQ.Contrib.K16LocalCone

section PwCongr

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

theorem pw_map_addEquiv (e : X ≃+ Y) (n : ℕ) : (pw X n).map e.toAddMonoidHom = pw Y n := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, map_nsmul e.toAddMonoidHom _ _⟩
  · rintro ⟨y', rfl⟩
    refine ⟨2 ^ n • e.symm y', ⟨e.symm y', rfl⟩, ?_⟩
    change e (2 ^ n • e.symm y') = _
    rw [map_nsmul, e.apply_symm_apply]

/-- `X ⧸ 2ⁿX ≃+ Y ⧸ 2ⁿY` for `e : X ≃+ Y`. -/
def pwCongr (e : X ≃+ Y) (n : ℕ) : X ⧸ pw X n ≃+ Y ⧸ pw Y n :=
  QuotientAddGroup.congr _ _ e (pw_map_addEquiv e n)

theorem pwCongr_mk (e : X ≃+ Y) (n : ℕ) (x : X) :
    pwCongr e n (QuotientAddGroup.mk x) = QuotientAddGroup.mk (e x) := rfl

theorem pwCongr_trans (e : X ≃+ Y) (n : ℕ) (z : X ⧸ pw X (n + 1)) :
    pwCongr e n (pwTrans X n z) = pwTrans Y n (pwCongr e (n + 1) z) := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

theorem pwCongr_frob (e : X ≃+ Y) (g : X →+ X) (g' : Y →+ Y) (hg : ∀ x, e (g x) = g' (e x))
    (n : ℕ) (z : X ⧸ pw X n) : pwCongr e n (pwEndo g n z) = pwEndo g' n (pwCongr e n z) := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    change QuotientAddGroup.mk (e (g x)) = QuotientAddGroup.mk (g' (e x))
    rw [hg]

end PwCongr

section LevelFrob

variable {G : Type u} [Group G] [TopologicalSpace G] {N' : Subgroup G} {F : G}
  {T : Type v} [AddCommGroup T] [DistribMulAction G T]
  {Mn : Type u} [AddCommGroup Mn] [DistribMulAction G Mn]

/-- **`levelCokerEquiv` is Frobenius-equivariant**: if `FrW'` on `W = badCoker N' F T` is induced
by `FrT : T →+ T` and `red ∘ FrT = FrM ∘ red`, then `levelCokerEquiv` intertwines the map induced
by `FrW'` on `W ⧸ 2ⁿW` with `badCokerFrob` on `coker (F - 1 | Mₙ^{N'})`. -/
theorem badLevelCokerEquiv_frob {n : ℕ} {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red)
    (hN : N'.Normal) (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift : InvLift N' red)
    (hdisc : IsDiscreteAction G Mn) {ψ : G →* G} (hψN : ∀ m ∈ N', ψ m ∈ N')
    (FrM : Mn →+ Mn) (hFrM : ∀ (g : G) (m : Mn), FrM (ψ g • m) = g • FrM m) (q : ℕ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N' ⊔ U)
    (FrT : T →+ T) (hFrT : ∀ x ∈ invN N' T, FrT x ∈ invN N' T)
    (FrW' : badCoker N' F T →+ badCoker N' F T)
    (hFrW' : ∀ x : invN N' T, FrW' (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨FrT x, hFrT x x.2⟩)
    (hred : ∀ t, red (FrT t) = FrM (red t)) (z : badCoker N' F T ⧸ pw (badCoker N' F T) n) :
    levelCokerEquiv (F := F) hr hN h2 hlift (pwEndo FrW' n z) =
      badCokerFrob hN hdisc hψN FrM hFrM q htame (levelCokerEquiv (F := F) hr hN h2 hlift z) := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
  rw [pwEndo_mk, hFrW', levelCokerEquiv_mk, levelCokerEquiv_mk]
  change _ = QuotientAddGroup.mk (invNFrob hψN FrM hFrM (invNMap (N := N') red hr.equivariant x))
  congr 1
  apply Subtype.ext
  exact hred x

end LevelFrob

section Concrete

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]

omit [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D]
  [T2Space D] in
theorem conjInv_rho (M : Action AddCommGrpCat.{u} D) (Φ : D) (g : I) (m : M.V) :
    (M.ρ Φ).asHom.hom (conjInv I Φ g • m) = g • (M.ρ Φ).asHom.hom m := by
  rw [subgroup_smul_def, subgroup_smul_def, conjInv_coe, ← rho_mul_apply, ← rho_mul_apply]
  congr 2
  group

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- The conjugation action on `H¹_cont(I, M)` is `frobH1Tw` (no triviality hypothesis). -/
theorem badConjH1_eq_frobH1Tw (M : Action AddCommGrpCat.{u} D) (Φ : D) (x : contH1 I M.V) :
    conjH1 I M Φ x = frobH1Tw (conjInv I Φ) (continuous_conjInv I Φ) (M.ρ Φ).asHom.hom
      (conjInv_rho I M Φ) x := by
  induction x using QuotientAddGroup.induction_on with
  | H f => rfl

variable {N' : Subgroup I} {F : I} {T : Type v} [AddCommGroup T] [DistribMulAction I T]

/-- **`W(N) ≃+ W ⧸ 2ⁿW` at an old bad prime**: `(frobComparison I N)⁻¹` followed by
`badLevelH1Equiv` (hypothesis `InvLift`). -/
def badLevelCohEquiv (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : InvLift N' red) :
    (subgroupCoh I 1 N).obj.V ≃+ badCoker N' F T ⧸ pw (badCoker N' F T) n :=
  (frobComparison I N).symm.trans (badLevelH1Equiv hq hr hdisc h2 hlift)

/-- **`badLevelCohEquiv` with `InvLift` discharged** (finite `ℤ₂`-basis of `T`, finite discrete
levels `M k` realising `T/2ᵏ`), by the sibling sub-lane's
`invLift_of_hasTwoAdicFrobenius_of_basis`. -/
def badLevelCohEquivOfBasis [Module ℤ_[2] T] (hq : HasTwoAdicFrobenius N' F) {ι : Type*}
    [Finite ι] (b : Module.Basis ι ℤ_[2] T) (M : ℕ → Type u) [∀ k, AddCommGroup (M k)]
    [∀ k, DistribMulAction I (M k)] [∀ k, Finite (M k)] (redk : ∀ k : ℕ, T →+ M k)
    (hrk : ∀ k : ℕ, IsLevelReduction (G := I) k (redk k))
    (hdisck : ∀ k : ℕ, IsDiscreteAction I (M k)) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0) :
    (subgroupCoh I 1 N).obj.V ≃+ badCoker N' F T ⧸ pw (badCoker N' F T) n :=
  badLevelCohEquiv I hq N hr hdisc h2
    (invLift_of_hasTwoAdicFrobenius_of_basis hq b M redk hrk hdisck hr)

theorem badLevelCohEquivOfBasis_eq [Module ℤ_[2] T] (hq : HasTwoAdicFrobenius N' F) {ι : Type*}
    [Finite ι] (b : Module.Basis ι ℤ_[2] T) (M : ℕ → Type u) [∀ k, AddCommGroup (M k)]
    [∀ k, DistribMulAction I (M k)] [∀ k, Finite (M k)] (redk : ∀ k : ℕ, T →+ M k)
    (hrk : ∀ k : ℕ, IsLevelReduction (G := I) k (redk k))
    (hdisck : ∀ k : ℕ, IsDiscreteAction I (M k)) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0) :
    badLevelCohEquivOfBasis I hq b M redk hrk hdisck N hr hdisc h2 =
      badLevelCohEquiv I hq N hr hdisc h2
        (invLift_of_hasTwoAdicFrobenius_of_basis hq b M redk hrk hdisck hr) := rfl

/-- **Frobenius, `q`-form**: `q • e(Φ · w) = FrW' (e w)` for `e = badLevelCohEquiv`, where `FrW'`
on `W` is induced by a Frobenius lift `FrT` on `T` with `red ∘ FrT = ρ_N(Φ) ∘ red`. -/
theorem badLevelCohEquiv_frob (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : InvLift N' red) (Φ : D) (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →+ T) (hFrT : ∀ x ∈ invN N' T, FrT x ∈ invN N' T)
    (FrW' : badCoker N' F T →+ badCoker N' F T)
    (hFrW' : ∀ x : invN N' T, FrW' (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨FrT x, hFrT x x.2⟩)
    (hred : ∀ t, red (FrT t) = (N.obj.ρ Φ).asHom.hom (red t))
    (w : (subgroupCoh I 1 N).obj.V) :
    q • badLevelCohEquiv I hq N hr hdisc h2 hlift
        (((subgroupCoh I 1 N).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
      pwEndo FrW' n (badLevelCohEquiv I hq N hr hdisc h2 hlift w) := by
  obtain ⟨x, rfl⟩ := (frobComparison I N).surjective w
  rw [← frobComparison_conjH1, badConjH1_eq_frobH1Tw]
  simp only [badLevelCohEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, badLevelH1Equiv]
  rw [← map_nsmul, badH1Equiv_frob hq hdisc hr.twoPrimary (continuous_conjInv I Φ) hψN _
    (conjInv_rho I N.obj Φ) q htame x]
  apply (levelCokerEquiv (F := F) hr hq.normal h2 hlift).injective
  rw [AddEquiv.apply_symm_apply, badLevelCokerEquiv_frob hr hq.normal h2 hlift hdisc hψN _
    (conjInv_rho I N.obj Φ) q htame FrT hFrT FrW' hFrW' hred, AddEquiv.apply_symm_apply]

/-- **Transitions**: for `πN : N_{n+1} ⟶ N_n` with `πN ∘ red' = red`, `badLevelCohEquiv`
intertwines `W(πN)` with `pwTrans`. -/
theorem badLevelCohEquiv_trans (hq : HasTwoAdicFrobenius N' F) {N Nn : DiscMod D} (πN : Nn ⟶ N)
    {n : ℕ} {red' : T →+ Nn.obj.V} {red : T →+ N.obj.V}
    (hr' : IsLevelReduction (G := I) (n + 1) red') (hr : IsLevelReduction (G := I) n red)
    (hdisc' : IsDiscreteAction I Nn.obj.V) (hdisc : IsDiscreteAction I N.obj.V)
    (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift' : InvLift N' red') (hlift : InvLift N' red)
    (hπr : ∀ t, πN.hom.hom.hom (red' t) = red t) (w : (subgroupCoh I 1 Nn).obj.V) :
    badLevelCohEquiv I hq N hr hdisc h2 hlift (((subgroupCohFunctor I 1).map πN).hom.hom.hom w) =
      pwTrans _ n (badLevelCohEquiv I hq Nn hr' hdisc' h2 hlift' w) := by
  obtain ⟨x, rfl⟩ := (frobComparison I Nn).surjective w
  have hπ : ∀ (g : I) (m : Nn.obj.V), πN.hom.hom.hom (g • m) = g • πN.hom.hom.hom m :=
    fun g m => hom_ρ_apply πN.hom (g : D) m
  have hmap : contH1Map ((resFunctor I).map πN).hom x = contH1MapAdd πN.hom.hom.hom hπ x := by
    induction x using QuotientAddGroup.induction_on with
    | H f => rfl
  rw [← frobComparison_naturality, hmap]
  simp only [badLevelCohEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact badLevelH1Equiv_trans hq hr' hr hdisc' hdisc h2 hlift' hlift πN.hom.hom.hom hπ hπr x

variable [Module ℤ_[2] T] [SMulCommClass I ℤ_[2] T]

/-- **The concrete `h1` for A2**: `W(N) ≃+ W ⧸ 2ⁿW` with `W = invNSub N' T ⧸ frobRangeSub N' F T`
(a `ℤ₂`-module, finitely generated when `T` is). -/
def badLevelCohZ2Equiv (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : InvLift N' red) :
    (subgroupCoh I 1 N).obj.V ≃+
      (invNSub N' T ⧸ frobRangeSub N' F T) ⧸ pw (invNSub N' T ⧸ frobRangeSub N' F T) n :=
  (badLevelCohEquiv I hq N hr hdisc h2 hlift).trans (pwCongr (badCokerZ2Equiv N' F T) n)

/-- **Frobenius of the concrete `h1`, `q`-form**, for a `ℤ₂`-linear `FrW` on `W` matching `FrW'`. -/
theorem badLevelCohZ2Equiv_frob (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : InvLift N' red) (Φ : D) (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →+ T) (hFrT : ∀ x ∈ invN N' T, FrT x ∈ invN N' T)
    (FrW' : badCoker N' F T →+ badCoker N' F T)
    (hFrW' : ∀ x : invN N' T, FrW' (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨FrT x, hFrT x x.2⟩)
    (hred : ∀ t, red (FrT t) = (N.obj.ρ Φ).asHom.hom (red t))
    (FrW : (invNSub N' T ⧸ frobRangeSub N' F T) →ₗ[ℤ_[2]] (invNSub N' T ⧸ frobRangeSub N' F T))
    (hFrW : ∀ x, badCokerZ2Equiv N' F T (FrW' x) = FrW (badCokerZ2Equiv N' F T x))
    (w : (subgroupCoh I 1 N).obj.V) :
    q • badLevelCohZ2Equiv I hq N hr hdisc h2 hlift
        (((subgroupCoh I 1 N).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
      pwEndo FrW.toAddMonoidHom n (badLevelCohZ2Equiv I hq N hr hdisc h2 hlift w) := by
  simp only [badLevelCohZ2Equiv, AddEquiv.trans_apply]
  rw [← map_nsmul, badLevelCohEquiv_frob I hq N hr hdisc h2 hlift Φ hψN q htame FrT hFrT FrW'
    hFrW' hred w]
  exact pwCongr_frob _ FrW' FrW.toAddMonoidHom hFrW n _

/-- **Transitions of the concrete `h1`.** -/
theorem badLevelCohZ2Equiv_trans (hq : HasTwoAdicFrobenius N' F) {N Nn : DiscMod D}
    (πN : Nn ⟶ N) {n : ℕ} {red' : T →+ Nn.obj.V} {red : T →+ N.obj.V}
    (hr' : IsLevelReduction (G := I) (n + 1) red') (hr : IsLevelReduction (G := I) n red)
    (hdisc' : IsDiscreteAction I Nn.obj.V) (hdisc : IsDiscreteAction I N.obj.V)
    (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift' : InvLift N' red') (hlift : InvLift N' red)
    (hπr : ∀ t, πN.hom.hom.hom (red' t) = red t) (w : (subgroupCoh I 1 Nn).obj.V) :
    badLevelCohZ2Equiv I hq N hr hdisc h2 hlift
        (((subgroupCohFunctor I 1).map πN).hom.hom.hom w) =
      pwTrans _ n (badLevelCohZ2Equiv I hq Nn hr' hdisc' h2 hlift' w) := by
  simp only [badLevelCohZ2Equiv, AddEquiv.trans_apply]
  rw [badLevelCohEquiv_trans I hq πN hr' hr hdisc' hdisc h2 hlift' hlift hπr w, pwCongr_trans]

end Concrete

end ZInQ.Contrib.K16LocalCone
