import ZInQKernel.Contrib.OneProof.PrimRegular.Witness

/-!
# The cohomology of the witness Selmer complex

For the witness `witnessSel k v₁ v₂` of `Witness.lean` (over a field `k` of characteristic zero,
`v₁ ≠ v₂`), the cohomology `ker d / im d` of its Selmer complex is computed degree by degree:

* `witnessH_neg`, `witnessH_zero`, `witnessH_ge_three`: `Hⁿ = 0` for `n < 0`, `n = 0`, `n ≥ 3`;
* `witnessH_one`: `H¹ ≅ k`, detected by the difference of the local values at `v₁` and `v₂`
  (`H⁰` of the two local groups modulo the diagonal image of `H⁰` of `G_{ℚ,S}`);
* `witnessH_two`: `H² ≅ k`, detected by the coordinate of the local condition at `v₂`.

The inputs are the exactness of the continuous cochain complexes of the profinite groups
`G_{ℚ,S}` and `G_{ℚ_v}` with trivial discrete coefficients in positive degrees
(`contCochains_exact`), the vanishing of their differential in degree zero
(`contCochains_d_zero`), and the generic Selmer lemma `selD_exists_of_snd_eq_zero`.

Kinds: all declarations are genuine definitions or PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.PrimRegular

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

section Generic

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

/-- Continuous `0`-cochains are determined by their value. Kind: PROVED. -/
theorem cochain_zero_ext {c c' : (contCochains k G M).X 0} (x : Fin 0 → G)
    (h : cEval k G M c x = cEval k G M c' x) : c = c' := by
  apply Subtype.ext
  funext y
  rw [Subsingleton.elim y x]
  exact h

theorem natX_subsingleton (K : CochainComplex (ModuleCat.{0} k) ℕ) (j : ℤ) (hj : j < 0) :
    Subsingleton (natX K j) := by
  rcases j with p | p
  · simp only [Int.ofNat_eq_natCast] at hj
    omega
  · exact inferInstanceAs (Subsingleton PUnit)

end Generic

section Cohomology

variable (k : Type) [Field k] (v₁ v₂ : HeightOneSpectrum (𝓞 ℚ))

/-- The cohomology of the witness Selmer complex in degree `n`, as `ker d / im d`. -/
abbrev witnessH (n : ℤ) : Type :=
  subquotientOf ((selCx (witnessSel k v₁ v₂)).d (n - 1) n (by omega))
    ((selCx (witnessSel k v₁ v₂)).d n (n + 1) rfl)

/-- The place `v₁` as an element of `S`. -/
def w₁ : Places ℚ (wS v₁ v₂) := ⟨v₁, Set.mem_insert _ _⟩

/-- The place `v₂` as an element of `S`. -/
def w₂ : Places ℚ (wS v₁ v₂) := ⟨v₂, Set.mem_insert_of_mem _ rfl⟩

theorem witness_U_subsingleton (n : ℤ) (hn : n ≠ 2) :
    Subsingleton ((witnessSel k v₁ v₂).U.X n) := by
  change Subsingleton (∀ v : Places ℚ (wS v₁ v₂), Fin (wRank v₁ v₂ v n) → k)
  have : ∀ v : Places ℚ (wS v₁ v₂), IsEmpty (Fin (wRank v₁ v₂ v n)) := fun v => by
    rw [wRank_of_ne v hn]
    infer_instance
  infer_instance

theorem witness_L_subsingleton (n : ℤ) (hn : n < 0) :
    Subsingleton ((witnessSel k v₁ v₂).L.X n) := by
  change Subsingleton (∀ v : Places ℚ (wS v₁ v₂), natX (WLoc k v₁ v₂ v) n)
  have := fun v => natX_subsingleton (WLoc k v₁ v₂ v) n hn
  infer_instance

theorem witness_G_subsingleton (n : ℤ) (hn : n < 0) :
    Subsingleton ((witnessSel k v₁ v₂).G.X n) :=
  natX_subsingleton (WGlob k v₁ v₂) n hn

variable [CharZero k]

theorem witness_hG (j : ℤ) (hj : 0 < j) (a : (witnessSel k v₁ v₂).G.X j)
    (ha : (witnessSel k v₁ v₂).G.d j (j + 1) rfl a = 0) :
    ∃ a' : (witnessSel k v₁ v₂).G.X (j - 1), (witnessSel k v₁ v₂).G.d (j - 1) j (by omega) a' = a :=
  natCx_exact (K := WGlob k v₁ v₂) (fun p z hz => contCochains_exact (wTrivGlob k v₁ v₂) p z hz)
    (j - 1) j (j + 1) (by omega) rfl hj a ha

theorem witness_hL (j : ℤ) (hj : 0 < j - 1) (t : ℤ) (ht : j - 1 + 1 = t)
    (x : (witnessSel k v₁ v₂).L.X (j - 1)) (hx : (witnessSel k v₁ v₂).L.d (j - 1) t ht x = 0) :
    ∃ w : (witnessSel k v₁ v₂).L.X (j - 1 - 1),
      (witnessSel k v₁ v₂).L.d (j - 1 - 1) (j - 1) (by omega) w = x :=
  piCx_exact (fun v => natCx (WLoc k v₁ v₂ v)) (j - 1 - 1) (j - 1) t (by omega) ht
    (fun v z hz => natCx_exact (K := WLoc k v₁ v₂ v)
      (fun p z hz => contCochains_exact (wTriv k v₁ v₂ v) p z hz) _ _ _ _ ht hj z hz) x hx

omit [CharZero k] in
/-- `Hⁿ = 0` for `n < 0`. Kind: PROVED. -/
theorem witnessH_neg (n : ℤ) (hn : n < 0) : Subsingleton (witnessH k v₁ v₂ n) := by
  apply subquotientOf_subsingleton
  intro z _
  have := witness_G_subsingleton k v₁ v₂ n hn
  have := witness_U_subsingleton k v₁ v₂ n (by omega)
  have := witness_L_subsingleton k v₁ v₂ (n - 1) (by omega)
  have : Subsingleton ((selCx (witnessSel k v₁ v₂)).X n) :=
    inferInstanceAs (Subsingleton (selT (witnessSel k v₁ v₂) n))
  exact ⟨0, Subsingleton.elim _ _⟩

/-- `Hⁿ = 0` for `n ≥ 3`. Kind: PROVED. -/
theorem witnessH_ge_three (n : ℤ) (hn : 3 ≤ n) : Subsingleton (witnessH k v₁ v₂ n) := by
  apply subquotientOf_subsingleton
  intro z hz
  have hu : z.2.1 = 0 := (witness_U_subsingleton k v₁ v₂ n (by omega)).elim _ _
  exact selD_exists_of_snd_eq_zero (witnessSel k v₁ v₂) n (witness_hG k v₁ v₂ n (by omega))
    (witness_hL k v₁ v₂ n (by omega)) z hz hu

omit [CharZero k] in
/-- `H⁰ = 0`: a `0`-cocycle `(a, 0, 0)` has `res a = 0`, so `a = 0`. Kind: PROVED. -/
theorem witnessH_zero : Subsingleton (witnessH k v₁ v₂ 0) := by
  apply subquotientOf_subsingleton
  intro z hz
  refine ⟨0, ?_⟩
  rw [map_zero]
  obtain ⟨a, u, x⟩ := z
  have hu : u = 0 := (witness_U_subsingleton k v₁ v₂ 0 (by decide)).elim _ _
  have hx : x = 0 := (witness_L_subsingleton k v₁ v₂ (0 - 1) (by decide)).elim _ _
  subst hu hx
  have h3 := congrArg (fun c : selT (witnessSel k v₁ v₂) (0 + 1) => c.2.2) hz
  change (witnessSel k v₁ v₂).res.f 0 (0 + 1 - 1) _ a - (witnessSel k v₁ v₂).ι.f 0 (0 + 1 - 1) _ 0 -
    (witnessSel k v₁ v₂).L.d (0 - 1) (0 + 1 - 1) _ 0 = 0 at h3
  rw [map_zero, map_zero, sub_zero, sub_zero] at h3
  have h4 := congrArg (fun c => c (w₁ v₁ v₂)) h3
  have h5 := congrArg (fun c : (WLoc k v₁ v₂ (w₁ v₁ v₂)).X 0 =>
    cEval k (Gloc ℚ v₁) (ResMod (locMap ℚ (wS v₁ v₂) v₁) (TrivMod k)) c Fin.elim0) h4
  change cEval k _ _ (a : (WGlob k v₁ v₂).X 0) (locMap ℚ (wS v₁ v₂) v₁ ∘ Fin.elim0) = 0 at h5
  show (0 : selT (witnessSel k v₁ v₂) 0) = (a, 0, 0)
  refine Prod.ext ?_ rfl
  exact (cochain_zero_ext (locMap ℚ (wS v₁ v₂) v₁ ∘ Fin.elim0) h5).symm

/-! #### Degree two -/

/-- The local-condition component of a Selmer cochain of the witness. -/
def uAt {n : ℤ} (z : selT (witnessSel k v₁ v₂) n) (v : Places ℚ (wS v₁ v₂)) :
    Fin (wRank v₁ v₂ v n) → k :=
  z.2.1 v

/-- The degree-two functional: the coordinate of the local-condition component at `v₂`. -/
def witnessPhi2 : selT (witnessSel k v₁ v₂) 2 →ₗ[k] k where
  toFun z := ∑ i, uAt k v₁ v₂ z (w₂ v₁ v₂) i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum _ _ _).symm

/-- The degree-two cocycle `(0, 1_{v₂}, −c₁ at v₂)`. -/
def witnessZ2 : selT (witnessSel k v₁ v₂) 2 :=
  (0, (fun _ _ => (1 : k) : ∀ v : Places ℚ (wS v₁ v₂), Fin (wRank v₁ v₂ v 2) → k),
    (fun v => (-(wRank v₁ v₂ v 2 : k)) • wC1 k v₁ v₂ v : ∀ v, (WLoc k v₁ v₂ v).X 1))

omit [CharZero k] in
theorem witnessZ2_cocycle :
    (selCx (witnessSel k v₁ v₂)).d 2 (2 + 1) rfl (witnessZ2 k v₁ v₂) = 0 := by
  refine Prod.ext (map_zero _) (Prod.ext ?_ ?_)
  · funext v
    change Matrix.toLin' (0 : Matrix (Fin (wRank v₁ v₂ v 3)) (Fin (wRank v₁ v₂ v 2)) k)
      (fun _ => 1) = 0
    rw [Matrix.toLin'_apply, Matrix.zero_mulVec]
  · funext v
    change (show (WLoc k v₁ v₂ v).X 2 from
      ((witnessSel k v₁ v₂).res.f 2 (2 + 1 - 1) (by omega) 0) v) -
      (show (WLoc k v₁ v₂ v).X 2 from wIMap k v₁ v₂ v 2 (fun _ => 1)) -
        ((WLoc k v₁ v₂ v).d 1 2).hom ((-(wRank v₁ v₂ v 2 : k)) • wC1 k v₁ v₂ v) = 0
    dsimp only
    rw [map_zero, wIMap_two, map_smul, d_wC1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, neg_smul, sub_neg_eq_add]
    change (0 : (WLoc k v₁ v₂ v).X 2) - _ + _ = 0
    rw [sub_add_cancel]

/-- **`H² ≅ k`.** Kind: PROVED. -/
theorem witnessH_two :
    FiniteDimensional k (witnessH k v₁ v₂ 2) ∧ Module.finrank k (witnessH k v₁ v₂ 2) = 1 := by
  refine subquotientOf_finrank_eq_one _ _ (witnessPhi2 k v₁ v₂) ?_ ?_
    ⟨witnessZ2 k v₁ v₂, witnessZ2_cocycle k v₁ v₂, ?_⟩
  · intro y
    change selT (witnessSel k v₁ v₂) (2 - 1) at y
    change ∑ i, Matrix.toLin' (0 : Matrix (Fin (wRank v₁ v₂ (w₂ v₁ v₂) 2))
      (Fin (wRank v₁ v₂ (w₂ v₁ v₂) (2 - 1))) k) (uAt k v₁ v₂ y (w₂ v₁ v₂)) i = 0
    rw [Matrix.toLin'_apply, Matrix.zero_mulVec]
    exact Finset.sum_const_zero
  · intro z hz hφ
    change selT (witnessSel k v₁ v₂) 2 at z
    refine selD_exists_of_snd_eq_zero (witnessSel k v₁ v₂) 2 (witness_hG k v₁ v₂ 2 (by omega))
      (witness_hL k v₁ v₂ 2 (by omega)) z hz ?_
    funext v i
    by_cases hv : v.1 = v₂
    · obtain rfl : v = w₂ v₁ v₂ := Subtype.ext hv
      change ∑ i, uAt k v₁ v₂ z (w₂ v₁ v₂) i = 0 at hφ
      rw [Fintype.sum_subsingleton _ i] at hφ
      exact hφ
    · have : IsEmpty (Fin (wRank v₁ v₂ v 2)) := by
        rw [wRank_two_of_ne v hv]
        infer_instance
      exact isEmptyElim i
  · change ∑ _i : Fin (wRank v₁ v₂ (w₂ v₁ v₂) 2), (1 : k) ≠ 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      wRank_two_self (w₂ v₁ v₂) rfl]
    simp

/-! #### Degree one -/

/-- Reading a value of the restricted trivial module in `k`. -/
def toK {w : Places ℚ (wS v₁ v₂)} (m : ResMod (locMap ℚ (wS v₁ v₂) w.1) (TrivMod k)) : k := m

/-- Reading a value of the trivial module in `k`. -/
def trivToK (m : TrivMod k) : k := m

/-- The value at the place `w` of a local `0`-cochain family. -/
def witnessF (w : Places ℚ (wS v₁ v₂)) : (witnessSel k v₁ v₂).L.X (1 - 1) →ₗ[k] k where
  toFun x := toK k v₁ v₂ (cEval k (Gloc ℚ w.1) (ResMod (locMap ℚ (wS v₁ v₂) w.1) (TrivMod k))
    (x w : (WLoc k v₁ v₂ w).X 0) Fin.elim0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The degree-one functional: the difference of the local values at `v₁` and `v₂`. -/
def witnessPhi1 : selT (witnessSel k v₁ v₂) 1 →ₗ[k] k :=
  (witnessF k v₁ v₂ (w₁ v₁ v₂) - witnessF k v₁ v₂ (w₂ v₁ v₂)) ∘ₗ
    ((LinearMap.snd k _ _) ∘ₗ (LinearMap.snd k _ _))

open Classical in
/-- The local `0`-cochain family `(1, 0)` at `(v₁, v₂)`. -/
def witnessX1 : (witnessSel k v₁ v₂).L.X (1 - 1) :=
  (fun w => constCochain k _ 0 (show ResMod (locMap ℚ (wS v₁ v₂) w.1) (TrivMod k) from
    TrivMod.of k (if w.1 = v₁ then 1 else 0)) : ∀ w, (WLoc k v₁ v₂ w).X 0)

theorem witness_mem_places (w : Places ℚ (wS v₁ v₂)) : w = w₁ v₁ v₂ ∨ w = w₂ v₁ v₂ := by
  rcases w with ⟨w, hw⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

open Classical in
/-- **`H¹ ≅ k`.** Kind: PROVED. -/
theorem witnessH_one (hv : v₁ ≠ v₂) :
    FiniteDimensional k (witnessH k v₁ v₂ 1) ∧ Module.finrank k (witnessH k v₁ v₂ 1) = 1 := by
  refine subquotientOf_finrank_eq_one _ _ (witnessPhi1 k v₁ v₂) ?_ ?_
    ⟨(0, 0, witnessX1 k v₁ v₂), ?_, ?_⟩
  · intro y
    change selT (witnessSel k v₁ v₂) (1 - 1) at y
    obtain ⟨a0, u0, x0⟩ := y
    obtain rfl : u0 = 0 := (witness_U_subsingleton k v₁ v₂ (1 - 1) (by decide)).elim _ _
    obtain rfl : x0 = 0 := (witness_L_subsingleton k v₁ v₂ (1 - 1 - 1) (by decide)).elim _ _
    have e3 : (selD (witnessSel k v₁ v₂) (1 - 1) 1 (by omega) (a0, 0, 0)).2.2 =
        (witnessSel k v₁ v₂).res.f (1 - 1) (1 - 1) rfl a0 := by
      change (witnessSel k v₁ v₂).res.f (1 - 1) (1 - 1) _ a0 -
        (witnessSel k v₁ v₂).ι.f (1 - 1) (1 - 1) _ 0 -
          (witnessSel k v₁ v₂).L.d (1 - 1 - 1) (1 - 1) _ 0 = _
      rw [map_zero, map_zero, sub_zero, sub_zero]
    change (witnessF k v₁ v₂ (w₁ v₁ v₂) - witnessF k v₁ v₂ (w₂ v₁ v₂))
      (selD (witnessSel k v₁ v₂) (1 - 1) 1 (by omega) (a0, 0, 0)).2.2 = 0
    rw [e3, LinearMap.sub_apply]
    change trivToK k (cEval k (GKS ℚ (wS v₁ v₂)) (TrivMod k) a0
        (locMap ℚ (wS v₁ v₂) v₁ ∘ Fin.elim0)) -
      trivToK k (cEval k (GKS ℚ (wS v₁ v₂)) (TrivMod k) a0
        (locMap ℚ (wS v₁ v₂) v₂ ∘ Fin.elim0)) = 0
    rw [Subsingleton.elim (locMap ℚ (wS v₁ v₂) v₁ ∘ Fin.elim0)
      (locMap ℚ (wS v₁ v₂) v₂ ∘ Fin.elim0)]
    exact sub_self _
  · intro z hz hφ
    change selT (witnessSel k v₁ v₂) 1 at z
    obtain ⟨a, u, x⟩ := z
    have hz1 : (witnessSel k v₁ v₂).G.d 1 (1 + 1) rfl a = 0 := congrArg Prod.fst hz
    obtain ⟨a0, ha0⟩ := witness_hG k v₁ v₂ 1 (by decide) a hz1
    have ha : a = 0 := by
      rw [← ha0]
      exact contCochains_d_zero (wTrivGlob k v₁ v₂) a0
    obtain rfl : u = 0 := (witness_U_subsingleton k v₁ v₂ 1 (by decide)).elim _ _
    subst ha
    refine ⟨(constCochain k (GKS ℚ (wS v₁ v₂)) 0 (TrivMod.of k (witnessF k v₁ v₂ (w₁ v₁ v₂) x)),
      0, 0), Prod.ext ?_ (Prod.ext (map_zero _) ?_)⟩
    · exact contCochains_d_zero (wTrivGlob k v₁ v₂) _
    · change (witnessSel k v₁ v₂).res.f (1 - 1) (1 - 1) _ _ -
        (witnessSel k v₁ v₂).ι.f (1 - 1) (1 - 1) _ 0 -
          (witnessSel k v₁ v₂).L.d (1 - 1 - 1) (1 - 1) _ 0 = x
      rw [map_zero, map_zero, sub_zero, sub_zero]
      have hφ' : witnessF k v₁ v₂ (w₁ v₁ v₂) x - witnessF k v₁ v₂ (w₂ v₁ v₂) x = 0 := hφ
      funext w
      refine cochain_zero_ext (Fin.elim0) ?_
      change witnessF k v₁ v₂ (w₁ v₁ v₂) x = witnessF k v₁ v₂ w x
      rcases witness_mem_places v₁ v₂ w with rfl | rfl
      · rfl
      · exact sub_eq_zero.mp hφ'
  · refine Prod.ext (map_zero _) (Prod.ext (map_zero _) ?_)
    change (witnessSel k v₁ v₂).res.f 1 (1 + 1 - 1) _ 0 -
      (witnessSel k v₁ v₂).ι.f 1 (1 + 1 - 1) _ 0 -
        (witnessSel k v₁ v₂).L.d (1 - 1) (1 + 1 - 1) _ (witnessX1 k v₁ v₂) = 0
    rw [map_zero, map_zero, sub_zero, zero_sub, neg_eq_zero]
    funext w
    exact contCochains_d_zero (wTriv k v₁ v₂ w) _
  · change witnessF k v₁ v₂ (w₁ v₁ v₂) (witnessX1 k v₁ v₂) -
      witnessF k v₁ v₂ (w₂ v₁ v₂) (witnessX1 k v₁ v₂) ≠ 0
    change (if v₁ = v₁ then (1 : k) else 0) - (if v₂ = v₁ then (1 : k) else 0) ≠ 0
    simp [Ne.symm hv]

end Cohomology

end ZInQ.Manuscript.RC.PrimRegular
