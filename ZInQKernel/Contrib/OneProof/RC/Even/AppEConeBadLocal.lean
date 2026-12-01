import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeBadAug

/-!
# Appendix E: nonvanishing of `det (1 - Fr)` on bad-place coinvariants

PROVED:
* `modK` — the elements of an inertia group acting trivially modulo `2 ^ k`: a normal subgroup,
  open for a continuous action;
* `triv_of_fixed` — the odd-order argument: if the subgroup `N'` fixes a nonzero vector, it acts
  trivially;
* `triv_I`, `tame_mat` — consequences of the tame quotient structure once `N'` acts trivially;
* `det_one_sub_badFrob_ne_zero` — `det (1 - Fr) ≠ 0` on the torsion-free coinvariants, given
  `det F = 1`, `det Φ = q` and the absence of nonzero vectors fixed by inertia and Frobenius.
-/

namespace ZInQ.Manuscript.RC.Even.ConeBad

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.TwoAdicCohomology ZInQ.Manuscript.RC.IwasawaLimit

open scoped Matrix

attribute [local instance] Nat.fact_prime_two

universe u

section Local

variable {D : Type u} [Group D]

/-- `pw T k` is stable under `ℤ_[2]`-scalars (PROVED). -/
theorem smul_mem_pw {T : Type} [AddCommGroup T] [Module ℤ_[2] T] (c : ℤ_[2]) {x : T} {k : ℕ}
    (hx : x ∈ pw T k) : c • x ∈ pw T k := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨c • y, smul_comm c (2 ^ k) y⟩

/-- `pw T k` is stable under a distributive action (PROVED). -/
theorem smul_mem_pw_of_group {T : Type} [AddCommGroup T] [DistribMulAction D T] (g : D) {x : T}
    {k : ℕ} (hx : x ∈ pw T k) : g • x ∈ pw T k := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨g • y, smul_comm g (2 ^ k) y⟩

/-- The elements of `I` acting trivially modulo `2 ^ k`. -/
def modK (I : Subgroup D) (T : Type) [AddCommGroup T] [DistribMulAction D T] (k : ℕ) :
    Subgroup I where
  carrier := {σ | ∀ t : T, (σ : D) • t - t ∈ pw T k}
  mul_mem' := by
    intro a b ha hb t
    have h : ((a * b : I) : D) • t - t = (a : D) • ((b : D) • t - t) + ((a : D) • t - t) := by
      rw [Subgroup.coe_mul, mul_smul, smul_sub]
      abel
    rw [h]
    exact add_mem (smul_mem_pw_of_group _ (hb t)) (ha t)
  one_mem' := by
    intro t
    rw [Subgroup.coe_one, one_smul, sub_self]
    exact zero_mem _
  inv_mem' := by
    intro a ha t
    have h := ha (((a⁻¹ : I) : D) • t)
    have h' : ((a⁻¹ : I) : D) • t - t =
        -((a : D) • (((a⁻¹ : I) : D) • t) - ((a⁻¹ : I) : D) • t) := by
      simp only [Subgroup.coe_inv, smul_inv_smul, neg_sub]
    rw [h']
    exact neg_mem h

/-- `modK` is normal (PROVED). -/
theorem modK_normal (I : Subgroup D) (T : Type) [AddCommGroup T] [DistribMulAction D T]
    (k : ℕ) : (modK I T k).Normal := by
  refine ⟨fun n hn g t => ?_⟩
  have h := hn (((g⁻¹ : I) : D) • t)
  have h' : ((g * n * g⁻¹ : I) : D) • t - t =
      (g : D) • ((n : D) • (((g⁻¹ : I) : D) • t) - ((g⁻¹ : I) : D) • t) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_sub, smul_inv_smul]
  rw [h']
  exact smul_mem_pw_of_group _ h

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction D T]
  [SMulCommClass D ℤ_[2] T]

/-- `modK` is open for a continuous action (PROVED). -/
theorem modK_isOpen [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
    (hT : IsTwoAdicDiscrete I T) (b : Module.Basis (Fin 2) ℤ_[2] T) (k : ℕ) :
    IsOpen ((modK I T k : Subgroup I) : Set I) := by
  obtain ⟨U₀, hU₀o, hU₀⟩ := hT.open_mod (b 0) k
  obtain ⟨U₁, hU₁o, hU₁⟩ := hT.open_mod (b 1) k
  refine Subgroup.isOpen_mono (H₁ := U₀ ⊓ U₁) ?_ ?_
  · intro σ hσ t
    have e : (σ : D) • t - t = b.repr t 0 • ((σ : D) • b 0 - b 0) +
        b.repr t 1 • ((σ : D) • b 1 - b 1) := by
      conv_lhs => rw [← b.sum_repr t]
      rw [Fin.sum_univ_two, smul_add, smul_comm (σ : D) (b.repr t 0),
        smul_comm (σ : D) (b.repr t 1), smul_sub, smul_sub]
      abel
    rw [e]
    exact add_mem (smul_mem_pw _ (hU₀ σ hσ.1)) (smul_mem_pw _ (hU₁ σ hσ.2))
  · rw [Subgroup.coe_inf]
    exact hU₀o.inter hU₁o

/-- The matrix of the action of `g` in a basis. -/
noncomputable def actMat (b : Module.Basis (Fin 2) ℤ_[2] T) (g : D) :
    Matrix (Fin 2) (Fin 2) ℤ_[2] :=
  LinearMap.toMatrix b b (frobTOfAction g)

/-- The matrix computes the action in coordinates (PROVED). -/
theorem actMat_mulVec (b : Module.Basis (Fin 2) ℤ_[2] T) (g : D) (t : T) :
    actMat b g *ᵥ b.equivFun t = b.equivFun (g • t) := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr b b (frobTOfAction g) t

/-- The action of a product (PROVED). -/
theorem frobTOfAction_mul (g h : D) :
    (frobTOfAction (g * h) : T →ₗ[ℤ_[2]] T) = frobTOfAction g ∘ₗ frobTOfAction h :=
  LinearMap.ext fun t => mul_smul g h t

/-- The matrix of a product (PROVED). -/
theorem actMat_mul (b : Module.Basis (Fin 2) ℤ_[2] T) (g h : D) :
    actMat b (g * h) = actMat b g * actMat b h := by
  rw [actMat, frobTOfAction_mul, LinearMap.toMatrix_comp b b b]
  rfl

/-- The matrix of the identity (PROVED). -/
theorem actMat_one (b : Module.Basis (Fin 2) ℤ_[2] T) : actMat b (1 : D) = 1 := by
  rw [actMat, show (frobTOfAction (1 : D) : T →ₗ[ℤ_[2]] T) = LinearMap.id from
    LinearMap.ext fun t => one_smul D t, LinearMap.toMatrix_id]

/-- The matrix of a power (PROVED). -/
theorem actMat_pow (b : Module.Basis (Fin 2) ℤ_[2] T) (g : D) (m : ℕ) :
    actMat b (g ^ m) = actMat b g ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, actMat_one]
  | succ m ih => rw [pow_succ, pow_succ, actMat_mul, ih]

/-- The determinant of the matrix (PROVED). -/
theorem det_actMat (b : Module.Basis (Fin 2) ℤ_[2] T) (g : D) :
    (actMat b g).det = LinearMap.det (frobTOfAction g : T →ₗ[ℤ_[2]] T) :=
  LinearMap.det_toMatrix b _

/-- Trivial matrix, trivial action (PROVED). -/
theorem act_eq_of_actMat_eq_one (b : Module.Basis (Fin 2) ℤ_[2] T) {g : D}
    (h : actMat b g = 1) (t : T) : g • t = t := by
  apply b.equivFun.injective
  rw [← actMat_mulVec, h, Matrix.one_mulVec]

/-- Trivial action, trivial matrix (PROVED). -/
theorem actMat_eq_one_of_act (b : Module.Basis (Fin 2) ℤ_[2] T) {g : D}
    (h : ∀ t : T, g • t = t) : actMat b g = 1 := by
  rw [actMat, show (frobTOfAction g : T →ₗ[ℤ_[2]] T) = LinearMap.id from LinearMap.ext h,
    LinearMap.toMatrix_id]

/-- An action trivial modulo `2 ^ k` has matrix congruent to `1` modulo `2 ^ k` (PROVED). -/
theorem actMat_map_eq_one (b : Module.Basis (Fin 2) ℤ_[2] T) {g : D} {k : ℕ}
    (h : ∀ t : T, g • t - t ∈ pw T k) : (actMat b g).map (PadicInt.toZModPow k) = 1 := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨y, hy⟩ := h (b j)
  have hij : actMat b g i j = b.repr (b j) i + 2 ^ k * b.repr y i := by
    rw [actMat, LinearMap.toMatrix_apply]
    have e : g • b j = b j + 2 ^ k • y := by
      rw [← hy]
      abel
    show b.repr (g • b j) i = _
    rw [e, map_add, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have h2 : PadicInt.toZModPow k ((2 : ℤ_[2]) ^ k) = 0 := by
    rw [map_pow, map_ofNat]
    exact_mod_cast ZMod.natCast_self (2 ^ k)
  rw [Matrix.map_apply, hij, map_add, map_mul, h2, zero_mul, add_zero, Matrix.one_apply,
    b.repr_self, Finsupp.single_apply]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji, Ne.symm hji]

/-- **The odd-order argument** (PROVED). If `N'` fixes a nonzero vector, it acts trivially. -/
theorem triv_of_fixed [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
    (N' : Subgroup I) (F : I) (hq : HasTwoAdicFrobenius N' F) (hT : IsTwoAdicDiscrete I T)
    (b : Module.Basis (Fin 2) ℤ_[2] T) {l : T} (hl0 : l ≠ 0)
    (hl : ∀ n ∈ N', ((n : I) : D) • l = l) :
    ∀ n ∈ N', ∀ t : T, ((n : I) : D) • t = t := by
  intro n hn
  refine act_eq_of_actMat_eq_one b ?_
  refine matrix_eq_one_of_fix_of_pow_odd _ (l := b.equivFun l) ?_ ?_ ?_
  · intro h
    exact hl0 (b.equivFun.injective (h.trans (map_zero _).symm))
  · rw [actMat_mulVec, hl n hn]
  · intro k
    refine ⟨((modK I T k).subgroupOf N').index, hq.odd_index _ (modK_isOpen I hT b k), ?_⟩
    have : ((modK I T k).subgroupOf N').Normal := (modK_normal I T k).subgroupOf N'
    have hmem := Subgroup.pow_index_mem ((modK I T k).subgroupOf N') ⟨n, hn⟩
    rw [Subgroup.mem_subgroupOf] at hmem
    rw [← actMat_pow]
    refine actMat_map_eq_one b fun t => ?_
    have h := hmem t
    rwa [Subgroup.coe_pow, Subgroup.coe_pow] at h

/-- Once `N'` and `F` act trivially, all of `I` does (PROVED). -/
theorem triv_I [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) (N' : Subgroup I)
    (F : I) (hq : HasTwoAdicFrobenius N' F) (hT : IsTwoAdicDiscrete I T)
    (b : Module.Basis (Fin 2) ℤ_[2] T) (htriv : ∀ n ∈ N', ∀ t : T, ((n : I) : D) • t = t)
    (hF : ∀ t : T, ((F : I) : D) • t = t) : ∀ σ : I, ∀ t : T, (σ : D) • t = t := by
  intro σ t
  refine sub_eq_zero.mp (hT.haus _ fun k => ?_)
  obtain ⟨V, -, -, hVU, -, -, hcov⟩ := hq.quot (modK I T k) (modK_isOpen I hT b k) 0
  obtain ⟨j, hj⟩ := hcov σ
  have hN : N' ≤ modK I T k := fun n hn t => by
    rw [htriv n hn t, sub_self]
    exact zero_mem _
  have h1 : (F ^ j)⁻¹ * σ ∈ modK I T k := sup_le hN hVU hj
  have hFk : F ∈ modK I T k := fun t => by
    rw [hF t, sub_self]
    exact zero_mem _
  have h3 := Subgroup.mul_mem _ (Subgroup.pow_mem _ hFk j) h1
  rw [mul_inv_cancel_left] at h3
  exact h3 t

/-- Once `N'` acts trivially, the tame relation holds on the nose (PROVED). -/
theorem tame_mat [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]
    (N' : Subgroup I) (F : I) (hT : IsTwoAdicDiscrete I T) (b : Module.Basis (Fin 2) ℤ_[2] T)
    (htriv : ∀ n ∈ N', ∀ t : T, ((n : I) : D) • t = t) (Φ : D) (q : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U) :
    actMat b ((F : I) : D) ^ q * actMat b Φ = actMat b Φ * actMat b ((F : I) : D) := by
  have hN : ∀ k, N' ≤ modK I T k := fun k n hn t => by
    rw [htriv n hn t, sub_self]
    exact zero_mem _
  have hact : ∀ t : T, ((F⁻¹ * conjInv I Φ F ^ q : I) : D) • t = t := by
    intro t
    refine sub_eq_zero.mp (hT.haus _ fun k => ?_)
    exact sup_le (hN k) le_rfl (htame _ (modK_isOpen I hT b k)) t
  have hM := actMat_eq_one_of_act b hact
  have hcoe : ((F⁻¹ * conjInv I Φ F ^ q : I) : D) =
      ((F : I) : D)⁻¹ * (Φ⁻¹ * ((F : I) : D) ^ q * Φ) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
    congr 1
    show (Φ⁻¹ * ((F : I) : D) * Φ) ^ q = _
    rw [show Φ⁻¹ * ((F : I) : D) * Φ = Φ⁻¹ * ((F : I) : D) * Φ⁻¹⁻¹ by rw [inv_inv], conj_pow,
      inv_inv]
  rw [hcoe, actMat_mul, actMat_mul, actMat_mul, actMat_pow] at hM
  have hinvF : actMat b ((F : I) : D) * actMat b ((F : I) : D)⁻¹ = 1 := by
    rw [← actMat_mul, mul_inv_cancel, actMat_one]
  have hinvΦ : actMat b Φ * actMat b Φ⁻¹ = 1 := by
    rw [← actMat_mul, mul_inv_cancel, actMat_one]
  have hX : actMat b Φ⁻¹ * actMat b ((F : I) : D) ^ q * actMat b Φ = actMat b ((F : I) : D) := by
    have h := congrArg (actMat b ((F : I) : D) * ·) hM
    simp only [mul_one] at h
    rw [← mul_assoc, hinvF, one_mul] at h
    exact h
  calc actMat b ((F : I) : D) ^ q * actMat b Φ
      = actMat b Φ * (actMat b Φ⁻¹ * actMat b ((F : I) : D) ^ q * actMat b Φ) := by
        rw [← mul_assoc, ← mul_assoc, hinvΦ, one_mul]
    _ = actMat b Φ * actMat b ((F : I) : D) := by rw [hX]

/-- `q · q⁻¹ = 1` in `ℤ_[2]` (PROVED). -/
theorem natCast_mul_qinvZ2 (q : ℕ) (hodd : Odd q) : (q : ℤ_[2]) * qinvZ2 q hodd = 1 := by
  unfold qinvZ2
  exact IsUnit.mul_val_inv _

end Local

section Local2

/-- **Nonvanishing of `det (1 - Fr)` on the torsion-free coinvariants** (PROVED). Let the
decomposition group act on a free `ℤ_[2]`-module of rank two, continuously, with `N'` of odd
index, tame generator `F` of determinant one, Frobenius `Φ` of determinant `q ≠ 1`, and no
nonzero vector fixed by inertia and Frobenius. Then `1 - Fr` has nonzero determinant on the
torsion-free quotient of the coinvariants. The action and its compatibility with scalars are
implicit arguments, so that the statement unifies against a concrete local cone. -/
theorem det_one_sub_badFrob_ne_zero {D : Type u} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    {J : DistribMulAction D T} {s : SMulCommClass D ℤ_[2] T}
    (I : Subgroup D) {hIn : I.Normal} (N' : Subgroup I) (F : I)
    [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] (hrank : Module.finrank ℤ_[2] T = 2)
    (hq : HasTwoAdicFrobenius N' F) (hT : IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q) (hq1 : q ≠ 1)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hFr : ∀ (g : I) (t : T), frobTOfAction Φ (conjInv I Φ g • t) = g • frobTOfAction Φ t)
    (hdetF : LinearMap.det (frobTOfAction ((F : I) : D) : T →ₗ[ℤ_[2]] T) = 1)
    (hdetΦ : LinearMap.det (frobTOfAction Φ : T →ₗ[ℤ_[2]] T) = q)
    (hfix : ∀ t : T, (∀ σ : I, (σ : D) • t = t) → Φ • t = t → t = 0) :
    LinearMap.det (LinearMap.id - badFreeFr (↥(invNSub N' T) ⧸ frobRangeSub N' F T)
      (badFrobW I hq hT Φ hψN q hodd htame (frobTOfAction Φ) hFr)) ≠ 0 := by
  classical
  let b : Module.Basis (Fin 2) ℤ_[2] T := Module.finBasisOfFinrankEq ℤ_[2] T hrank
  have hNT : IsNoetherian ℤ_[2] T := isNoetherian_of_isNoetherianRing_of_finite ℤ_[2] T
  have hfin1 : Module.Finite ℤ_[2] ↥(invNSub N' T) := Module.IsNoetherian.finite ℤ_[2] _
  have hfinW : Module.Finite ℤ_[2] (↥(invNSub N' T) ⧸ frobRangeSub N' F T) := inferInstance
  have := badFree_free (↥(invNSub N' T) ⧸ frobRangeSub N' F T)
  have := badFree_finite (↥(invNSub N' T) ⧸ frobRangeSub N' F T)
  set W := ↥(invNSub N' T) ⧸ frobRangeSub N' F T with hW
  set Fr := badFrobW I hq hT Φ hψN q hodd htame (frobTOfAction Φ) hFr with hFrdef
  set bW := badFreeBasis W
  intro hdet0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    ((LinearMap.det_toMatrix bW (LinearMap.id - badFreeFr W Fr)).trans hdet0)
  set wb := bW.equivFun.symm v with hwb
  have hwb0 : wb ≠ 0 := by
    intro h
    apply hv0
    have h' := congrArg bW.equivFun h
    rwa [hwb, LinearEquiv.apply_symm_apply, map_zero] at h'
  have hwbfix : ((LinearMap.id - badFreeFr W Fr : badFree W →ₗ[ℤ_[2]] badFree W)) wb = 0 := by
    apply bW.equivFun.injective
    rw [map_zero, Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr bW bW,
      ← Module.Basis.equivFun_apply, hwb, LinearEquiv.apply_symm_apply]
    exact hv
  clear_value wb
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (badTors W) wb
  obtain ⟨t', rfl⟩ := Submodule.Quotient.mk_surjective (frobRangeSub N' F T) w
  obtain ⟨u, hFrmk, hu⟩ : ∃ u : ↥(invNSub N' T),
      Fr (Submodule.Quotient.mk t') = qinvZ2 q hodd • Submodule.Quotient.mk u ∧
        (u : T) = Φ • (t' : T) :=
    ⟨_, rfl, rfl⟩
  rw [LinearMap.sub_apply, LinearMap.id_apply, badFreeFr_mk, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero, hFrmk, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub] at hwbfix
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hwbfix
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
  obtain ⟨y, hy⟩ := ha
  set c : ℤ_[2] := (a : ℤ_[2]) with hcdef
  have hc : c ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have hy' : c • ((t' : T) - qinvZ2 q hodd • (Φ • (t' : T))) =
      ((F : I) : D) • (y : T) - (y : T) := by
    rw [← hu]
    exact hy
  have hnt : ∀ c' : ℤ_[2], c' ≠ 0 → ∀ y₁ : ↥(invNSub N' T),
      c' • (t' : T) ≠ ((F : I) : D) • (y₁ : T) - (y₁ : T) := by
    intro c' hc' y₁ h
    apply hwb0
    rw [Submodule.Quotient.mk_eq_zero]
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨c', mem_nonZeroDivisors_of_ne_zero hc'⟩, ?_⟩
    rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨y₁, h⟩
  have ht'0 : (t' : T) ≠ 0 := by
    intro h
    refine hnt 1 one_ne_zero 0 ?_
    rw [h, smul_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero]
  have htriv := triv_of_fixed I N' F hq hT b ht'0 (fun n hn => t'.2 n hn)
  have hqinv := natCast_mul_qinvZ2 q hodd
  refine main_matrix (actMat b ((F : I) : D)) (actMat b Φ) q hq1 hodd ?_ ?_ ?_ ?_
    (b.equivFun t') c hc (b.equivFun ((q : ℤ_[2]) • (y : T))) ?_ ?_
  · rw [det_actMat]
    exact hdetF
  · rw [det_actMat]
    exact hdetΦ
  · exact tame_mat I N' F hT b htriv Φ q htame
  · intro hf1 s hs
    have hF : ∀ t : T, ((F : I) : D) • t = t := act_eq_of_actMat_eq_one b hf1
    have hI := triv_I I N' F hq hT b htriv hF
    have h0 := hfix (b.equivFun.symm s) (fun σ => hI σ _) (by
      apply b.equivFun.injective
      rw [← actMat_mulVec, LinearEquiv.apply_symm_apply]
      exact hs)
    rw [← LinearEquiv.apply_symm_apply b.equivFun s, h0, map_zero]
  · have hA0 : c • (b.equivFun t' - qinvZ2 q hodd • (actMat b Φ *ᵥ b.equivFun t')) =
        actMat b ((F : I) : D) *ᵥ b.equivFun y - b.equivFun y := by
      have h := congrArg b.equivFun hy'
      rwa [map_smul, map_sub, map_smul, ← actMat_mulVec, map_sub, ← actMat_mulVec] at h
    rw [map_smul, Matrix.mulVec_smul]
    funext i
    have hi := congrFun hA0 i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    linear_combination (q : ℤ_[2]) * hi + c * (actMat b Φ *ᵥ b.equivFun t') i * hqinv
  · intro c' hc' y' h
    refine hnt c' hc' ⟨b.equivFun.symm y', fun n hn => htriv n hn _⟩ ?_
    apply b.equivFun.injective
    rw [map_smul, map_sub, ← actMat_mulVec]
    simp only [LinearEquiv.apply_symm_apply]
    exact h

end Local2

end ZInQ.Manuscript.RC.Even.ConeBad
