import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxBridge
import ZInQKernel.Contrib.OneProof.K16BadPlaceFrobT

/-!
# K16 bad places: the `T`-level Frobenius discharges the Frobenius hypotheses of the bridge

Continuation of `K16BadPlaceFrobT` (the map `badCokerFrobT` on `W = badCoker N' F T`, its
`ℤ₂`-linear form `badCokerFrobZ2`).

* `badLevelCokerEquiv_frobT`: through `levelCokerEquiv`, the map induced by `badCokerFrobT` on
  `W ⧸ 2ⁿW` is the base tree's level Frobenius `badCokerFrob`.
* **`badLevelCohEquiv_frobT`**, **`badLevelCohZ2Equiv_frobT`**: the `q`-forms
  `q • e(Φ · w) = Fr̄(e w)` of `badLevelCohEquiv_frob` / `badLevelCohZ2Equiv_frob` with
  `FrW' = badCokerFrobT`, `FrW = badCokerFrobZ2` (hypotheses `hFrT`, `hFrW'`, `hFrW` discharged).
* `isUnit_natCast_padicInt_two_of_odd`, `qinvZ2`: an odd `q` is a unit of `ℤ₂`;
  `exists_nat_qinv`: a natural inverse of `q` modulo `2ⁿ` (the `hqinv` of `h1Frob_of_qform`).
* `h1Frob_of_qform_unit`: the `q`-form gives the exact form with `qi • FrW` for `q * qi = 1` in
  `ℤ₂` (one `FrW` for all levels).
* **`badFrobW`** `= qinvZ2 q • badCokerFrobZ2`, and **`badLevelCohZ2Equiv_frobW`**: the exact
  Frobenius compatibility `e(Φ · w) = FrW(e w)` of the concrete `h1 = badLevelCohZ2Equiv`;
  **`badLevelCohZ2Equiv_hFrob`**: the hypothesis `hFrob` of `badTwistApprox` for the tower
  `h1 k = badLevelCohZ2Equiv (N k)`, and `badLevelCohZ2Equiv_hh1` its `hh1`.
* **`badTwistApproxT`**: `badTwistApprox` instantiated with these (`FrW = badFrobW`).

* `conjInv_smul_frobT`, `frobTOfAction`: for a `D`-module `T`, `t ↦ Φ • t` is such an `FrT`.

Remaining hypotheses are external: the tame relation for `conjInv I Φ`, `conjInv I Φ N' ≤ N'`,
a `ℤ₂`-linear `FrT` on `T` with `FrT (Φ⁻¹ g Φ • t) = g • FrT t` lifting `ρ_{N k}(Φ)` along the
level reductions, `2`-adic discreteness of `T`, and the level data.
-/

universe u v

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.TwoAdicCohomology ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section LevelCoker

variable {G : Type u} [Group G] [TopologicalSpace G] {T : Type v} [AddCommGroup T]
  [DistribMulAction G T] {N : Subgroup G} {F : G}

/-- **Level compatibility through `levelCokerEquiv`**: on `W ⧸ 2ⁿ W`, the map induced by
`badCokerFrobT` corresponds to `badCokerFrob` on `coker (F - 1 | Mₙ^N)`. -/
theorem badLevelCokerEquiv_frobT {Mn : Type u} [AddCommGroup Mn] [DistribMulAction G Mn] {n : ℕ}
    {red : T →+ Mn} (hr : IsLevelReduction (G := G) n red) (hN : N.Normal)
    (h2 : ∀ t : T, 2 • t = 0 → t = 0) (hlift : InvLift N red) (hT : IsTwoAdicDiscrete G T)
    (hdisc : IsDiscreteAction G Mn) {ψ : G →* G} (hψN : ∀ m ∈ N, ψ m ∈ N)
    (FrT : T →+ T) (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t)
    (FrM : Mn →+ Mn) (hFrM : ∀ (g : G) (m : Mn), FrM (ψ g • m) = g • FrM m) (q : ℕ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U)
    (hred : ∀ t, red (FrT t) = FrM (red t)) (z : badCoker N F T ⧸ pw (badCoker N F T) n) :
    levelCokerEquiv (F := F) hr hN h2 hlift
        (pwEndo (badCokerFrobT hN hT hψN FrT hFr q htame) n z) =
      badCokerFrob hN hdisc hψN FrM hFrM q htame (levelCokerEquiv (F := F) hr hN h2 hlift z) :=
  badLevelCokerEquiv_frob hr hN h2 hlift hdisc hψN FrM hFrM q htame FrT
    (fun _ hx => frob_mem_invN hψN hFr hx) _ (fun _ => rfl) hred z

end LevelCoker

section Units

/-- An odd natural number is a unit of `ℤ₂`. -/
theorem isUnit_natCast_padicInt_two_of_odd {q : ℕ} (hq : Odd q) : IsUnit (q : ℤ_[2]) := by
  by_contra h
  have hm : (q : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := h
  rw [← span_two_eq_maximalIdeal_padicInt] at hm
  obtain ⟨m, rfl⟩ := hq
  have h2 : ((2 * m : ℕ) : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2])} :=
    Ideal.mem_span_singleton'.mpr ⟨(m : ℤ_[2]), by push_cast; ring⟩
  have h1 : (1 : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2])} := by
    have e := Ideal.sub_mem _ hm h2
    have e' : ((2 * m + 1 : ℕ) : ℤ_[2]) - ((2 * m : ℕ) : ℤ_[2]) = 1 := by push_cast; ring
    rwa [e'] at e
  rw [span_two_eq_maximalIdeal_padicInt] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- The inverse of an odd `q` in `ℤ₂`. -/
def qinvZ2 (q : ℕ) (hq : Odd q) : ℤ_[2] :=
  ↑(isUnit_natCast_padicInt_two_of_odd hq).unit⁻¹

theorem natCast_mul_qinvZ2 (q : ℕ) (hq : Odd q) : (q : ℤ_[2]) * qinvZ2 q hq = 1 :=
  (isUnit_natCast_padicInt_two_of_odd hq).mul_val_inv

/-- A natural inverse of an odd `q` modulo `2ⁿ`, acting on `W ⧸ 2ⁿW` (the hypothesis `hqinv` of
`h1Frob_of_qform`). -/
theorem exists_nat_qinv (W : Type*) [AddCommGroup W] [Module ℤ_[2] W] (q : ℕ) (hq : Odd q)
    (n : ℕ) : ∃ m : ℕ, ∀ z : W ⧸ pw W n, (m * q) • z = z := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n (qinvZ2 q hq))
  refine ⟨PadicInt.appr (qinvZ2 q hq) n, fun z => ?_⟩
  set m := PadicInt.appr (qinvZ2 q hq) n
  have hqi := natCast_mul_qinvZ2 q hq
  have key : (1 : ℤ_[2]) - ((m * q : ℕ) : ℤ_[2]) = 2 ^ n * (c * q) := by
    push_cast at hc ⊢
    linear_combination (-1 : ℤ_[2]) * hqi - (q : ℤ_[2]) * hc
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
  refine ⟨(c * q) • y, ?_⟩
  calc -((m * q) • y) + y = ((1 : ℤ_[2]) - ((m * q : ℕ) : ℤ_[2])) • y := by
        rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul]
        abel
    _ = ((2 : ℤ_[2]) ^ n * (c * q)) • y := by rw [key]
    _ = 2 ^ n • ((c * q) • y) := by rw [mul_smul, two_pow_smul_eq_nsmul]

/-- **The `q`-form gives the exact form**, with `qi • FrW` for an inverse `qi` of `q` in `ℤ₂`. -/
theorem h1Frob_of_qform_unit {W : Type*} [AddCommGroup W] [Module ℤ_[2] W] {X : Type*}
    [AddCommGroup X] {n : ℕ} (h1 : X ≃+ W ⧸ pw W n) (ρ : X →+ X) (FrW : W →ₗ[ℤ_[2]] W) (q : ℕ)
    (qi : ℤ_[2]) (hqi : (q : ℤ_[2]) * qi = 1)
    (hq : ∀ w, q • h1 (ρ w) = pwEndo FrW.toAddMonoidHom n (h1 w)) (w : X) :
    h1 (ρ w) = pwEndo (qi • FrW).toAddMonoidHom n (h1 w) := by
  have e := hq w
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (h1 (ρ w))
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (h1 w)
  rw [← hx, ← hy, pwEndo_mk, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at e
  obtain ⟨u, hu⟩ := e
  rw [← hx, ← hy, pwEndo_mk, QuotientAddGroup.eq]
  refine ⟨qi • u, ?_⟩
  have hFy : FrW y = q • x + 2 ^ n • u := by
    change FrW.toAddMonoidHom y = _
    rw [← hu]
    abel
  change -x + qi • FrW y = _
  rw [hFy, smul_add, smul_comm qi (2 ^ n) u, ← Nat.cast_smul_eq_nsmul ℤ_[2] q x, smul_smul,
    mul_comm qi, hqi, one_smul]
  abel

end Units

section OfAction

variable {D : Type u} [Group D] (I : Subgroup D) [I.Normal] {T : Type v} [AddCommGroup T]
  [DistribMulAction D T]

/-- For a `D`-module `T` (with `I` acting by restriction), `t ↦ Φ • t` satisfies the twisted
equivariance `Φ • (Φ⁻¹ g Φ • t) = g • Φ • t` required of `FrT`. -/
theorem conjInv_smul_frobT (Φ : D) (g : I) (t : T) :
    Φ • (conjInv I Φ g • t) = g • (Φ • t) := by
  rw [Subgroup.smul_def, Subgroup.smul_def, conjInv_coe, smul_smul, smul_smul]
  congr 1
  group

variable [Module ℤ_[2] T] [SMulCommClass D ℤ_[2] T]

/-- The `ℤ₂`-linear Frobenius lift `t ↦ Φ • t` of a `D`-module `T`. -/
def frobTOfAction (Φ : D) : T →ₗ[ℤ_[2]] T where
  toFun t := Φ • t
  map_add' := smul_add Φ
  map_smul' c t := smul_comm Φ c t

theorem frobTOfAction_equivariant (Φ : D) (g : I) (t : T) :
    frobTOfAction (T := T) Φ (conjInv I Φ g • t) = g • frobTOfAction (T := T) Φ t :=
  conjInv_smul_frobT I Φ g t

end OfAction

section Concrete

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {N' : Subgroup I} {F : I} {T : Type v} [AddCommGroup T] [DistribMulAction I T]

/-- **Frobenius of `badLevelCohEquiv`, `q`-form, with `FrW' = badCokerFrobT`.** -/
theorem badLevelCohEquiv_frobT (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : InvLift N' red) (hT : IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →+ T) (hFr : ∀ (g : I) (t : T), FrT (conjInv I Φ g • t) = g • FrT t)
    (hred : ∀ t, red (FrT t) = (N.obj.ρ Φ).asHom.hom (red t))
    (w : (subgroupCoh I 1 N).obj.V) :
    q • badLevelCohEquiv I hq N hr hdisc h2 hlift
        (((subgroupCoh I 1 N).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
      pwEndo (badCokerFrobT hq.normal hT hψN FrT hFr q htame) n
        (badLevelCohEquiv I hq N hr hdisc h2 hlift w) :=
  badLevelCohEquiv_frob I hq N hr hdisc h2 hlift Φ hψN q htame FrT
    (fun _ hx => frob_mem_invN hψN hFr hx) _ (fun _ => rfl) hred w

variable [Module ℤ_[2] T] [SMulCommClass I ℤ_[2] T]

/-- **Frobenius of `badLevelCohZ2Equiv`, `q`-form, with `FrW = badCokerFrobZ2`.** -/
theorem badLevelCohZ2Equiv_frobT (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : InvLift N' red) (hT : IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →ₗ[ℤ_[2]] T) (hFr : ∀ (g : I) (t : T), FrT (conjInv I Φ g • t) = g • FrT t)
    (hred : ∀ t, red (FrT t) = (N.obj.ρ Φ).asHom.hom (red t))
    (w : (subgroupCoh I 1 N).obj.V) :
    q • badLevelCohZ2Equiv I hq N hr hdisc h2 hlift
        (((subgroupCoh I 1 N).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
      pwEndo (badCokerFrobZ2 hq.normal hT hψN FrT hFr q htame).toAddMonoidHom n
        (badLevelCohZ2Equiv I hq N hr hdisc h2 hlift w) :=
  badLevelCohZ2Equiv_frob I hq N hr hdisc h2 hlift Φ hψN q htame FrT.toAddMonoidHom
    (fun _ hx => frob_mem_invN (Fr := FrT.toAddMonoidHom) hψN hFr hx) _ (fun _ => rfl) hred _
    (badCokerZ2Equiv_frobT hq.normal hT hψN FrT hFr q htame) w

/-- **The `ℤ₂`-linear Frobenius on `W`**: `FrW = q⁻¹ • Fr̄` (convention of `badH1Equiv_frob`). -/
def badFrobW (hq : HasTwoAdicFrobenius N' F) (hT : IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →ₗ[ℤ_[2]] T) (hFr : ∀ (g : I) (t : T), FrT (conjInv I Φ g • t) = g • FrT t) :
    (invNSub N' T ⧸ frobRangeSub N' F T) →ₗ[ℤ_[2]] (invNSub N' T ⧸ frobRangeSub N' F T) :=
  qinvZ2 q hodd • badCokerFrobZ2 hq.normal hT hψN FrT hFr q htame

/-- **Exact Frobenius compatibility of the concrete `h1`**: `e(Φ · w) = FrW(e w)` mod `2ⁿ`. -/
theorem badLevelCohZ2Equiv_frobW (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) {n : ℕ}
    {red : T →+ N.obj.V} (hr : IsLevelReduction (G := I) n red)
    (hdisc : IsDiscreteAction I N.obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : InvLift N' red) (hT : IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →ₗ[ℤ_[2]] T) (hFr : ∀ (g : I) (t : T), FrT (conjInv I Φ g • t) = g • FrT t)
    (hred : ∀ t, red (FrT t) = (N.obj.ρ Φ).asHom.hom (red t))
    (w : (subgroupCoh I 1 N).obj.V) :
    badLevelCohZ2Equiv I hq N hr hdisc h2 hlift
        (((subgroupCoh I 1 N).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
      pwEndo (badFrobW I hq hT Φ hψN q hodd htame FrT hFr).toAddMonoidHom n
        (badLevelCohZ2Equiv I hq N hr hdisc h2 hlift w) :=
  h1Frob_of_qform_unit _ _ _ q _ (natCast_mul_qinvZ2 q hodd)
    (fun w => badLevelCohZ2Equiv_frobT I hq N hr hdisc h2 hlift hT Φ hψN q htame FrT hFr hred w) w

end Concrete

section Tower

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {N' : Subgroup I} {F : I} {T : Type} [AddCommGroup T] [DistribMulAction I T]
  [Module ℤ_[2] T] [SMulCommClass I ℤ_[2] T]

/-- **The hypothesis `hFrob` of `badTwistApprox`** for the tower `h1 k = badLevelCohZ2Equiv`,
with `FrW = badFrobW`. -/
theorem badLevelCohZ2Equiv_hFrob (hq : HasTwoAdicFrobenius N' F) (N : ℕ → DiscMod D)
    (red : ∀ k, T →+ (N k).obj.V) (hr : ∀ k, IsLevelReduction (G := I) k (red k))
    (hdisc : ∀ k, IsDiscreteAction I (N k).obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : ∀ k, InvLift N' (red k)) (hT : IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →ₗ[ℤ_[2]] T) (hFr : ∀ (g : I) (t : T), FrT (conjInv I Φ g • t) = g • FrT t)
    (hred : ∀ k t, red k (FrT t) = ((N k).obj.ρ Φ).asHom.hom (red k t)) :
    ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
      badLevelCohZ2Equiv I hq (N k) (hr k) (hdisc k) h2 (hlift k)
          (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo (badFrobW I hq hT Φ hψN q hodd htame FrT hFr).toAddMonoidHom k
          (badLevelCohZ2Equiv I hq (N k) (hr k) (hdisc k) h2 (hlift k) w) :=
  fun k w => badLevelCohZ2Equiv_frobW I hq (N k) (hr k) (hdisc k) h2 (hlift k) hT Φ hψN q hodd
    htame FrT hFr (hred k) w

/-- **The hypothesis `hh1` of `badTwistApprox`** for the tower `h1 k = badLevelCohZ2Equiv`. -/
theorem badLevelCohZ2Equiv_hh1 (hq : HasTwoAdicFrobenius N' F) (N : ℕ → DiscMod D)
    (πN : ∀ k, N (k + 1) ⟶ N k) (red : ∀ k, T →+ (N k).obj.V)
    (hr : ∀ k, IsLevelReduction (G := I) k (red k))
    (hdisc : ∀ k, IsDiscreteAction I (N k).obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : ∀ k, InvLift N' (red k))
    (hπr : ∀ k t, (πN k).hom.hom.hom (red (k + 1) t) = red k t) :
    ∀ k w, badLevelCohZ2Equiv I hq (N k) (hr k) (hdisc k) h2 (hlift k)
        (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans _ k (badLevelCohZ2Equiv I hq (N (k + 1)) (hr (k + 1)) (hdisc (k + 1)) h2
        (hlift (k + 1)) w) :=
  fun k w => badLevelCohZ2Equiv_trans I hq (πN k) (hr (k + 1)) (hr k) (hdisc (k + 1)) (hdisc k)
    h2 (hlift (k + 1)) (hlift k) (hπr k) w

variable (P : ℕ → DiscMod (D ⧸ I)) [∀ k, Module.Free ℤ (P k).obj.V]
  [∀ k, Module.Finite ℤ (P k).obj.V] [Module.Finite ℤ_[2] T]

/-- **`badTwistApprox` for the concrete tower**, with `h1 k = badLevelCohZ2Equiv (N k)` and
`FrW = badFrobW` (Frobenius and transition hypotheses discharged). -/
def badTwistApproxT (hq : HasTwoAdicFrobenius N' F) (N : ℕ → DiscMod D)
    (πN : ∀ k, N (k + 1) ⟶ N k) (πP : ∀ k, P (k + 1) ⟶ P k) (red : ∀ k, T →+ (N k).obj.V)
    (hr : ∀ k, IsLevelReduction (G := I) k (red k))
    (hdisc : ∀ k, IsDiscreteAction I (N k).obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : ∀ k, InvLift N' (red k))
    (hπr : ∀ k t, (πN k).hom.hom.hom (red (k + 1) t) = red k t)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (hT : IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →ₗ[ℤ_[2]] T) (hFr : ∀ (g : I) (t : T), FrT (conjInv I Φ g • t) = g • FrT t)
    (hred : ∀ k t, red k (FrT t) = ((N k).obj.ρ Φ).asHom.hom (red k t))
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :=
  badTwistApprox I P N πN πP (invNSub N' T ⧸ frobRangeSub N' F T)
    (fun k => badLevelCohZ2Equiv I hq (N k) (hr k) (hdisc k) h2 (hlift k)) eP Φ
    (badFrobW I hq hT Φ hψN q hodd htame FrT hFr) σ
    (badLevelCohZ2Equiv_hFrob I hq N red hr hdisc h2 hlift hT Φ hψN q hodd htame FrT hFr hred) hP
    (badLevelCohZ2Equiv_hh1 I hq N πN red hr hdisc h2 hlift hπr) hcP

end Tower

end ZInQ.Contrib.K16LocalCone
