import ZInQKernel.Contrib.OneProof.RC.Wiring.GenuineSwitchLeaf
import ZInQKernel.Contrib.OneProof.PrimRegular.ContVanishing
import ZInQKernel.Contrib.OneProof.PrimRegular.SelmerExact

/-!
# A genuine Galois Selmer datum with cohomology `0, k, k, 0`

Over a field `k` of characteristic zero this file constructs genuine Galois Selmer data
(`IsGaloisSelData`) whose Selmer complex has cohomology `k` in degrees one and two and `0`
elsewhere:

* `K = ℚ`, `S = {v₁, v₂}` two distinct finite primes (`exists_two_places`);
* `M = k` with the discrete topology and the trivial action (`TrivMod k`);
* at `v₁` the zero local condition, at `v₂` the line `k · c₂` in degree two, where `c₂` is the
  constant continuous `2`-cochain `1` (a cocycle; `witnessCond`). The local maps are injective
  (`witnessCond_injective`).

PROVED here: the data are genuine (`witness_isGaloisSelData`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.PrimRegular

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

/-! ### The discrete module with trivial action -/

section Triv

variable (k : Type) [Field k]

/-- `k` with the discrete topology, on which every group acts trivially. -/
def TrivMod : Type := k

instance : AddCommGroup (TrivMod k) := inferInstanceAs (AddCommGroup k)

instance : Module k (TrivMod k) := inferInstanceAs (Module k k)

instance : TopologicalSpace (TrivMod k) := ⊥

instance : DiscreteTopology (TrivMod k) := ⟨rfl⟩

instance : ContinuousAdd (TrivMod k) := ⟨continuous_of_discreteTopology⟩

instance (G : Type) [Group G] : DistribMulAction G (TrivMod k) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem TrivMod.smul_def {G : Type} [Group G] (g : G) (m : TrivMod k) : g • m = m :=
  rfl

instance (G : Type) [Group G] : SMulCommClass G k (TrivMod k) := ⟨fun _ _ _ => rfl⟩

instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G (TrivMod k) :=
  ⟨continuous_snd⟩

/-- The element of `TrivMod k` given by an element of `k`. -/
def TrivMod.of (c : k) : TrivMod k := c

end Triv

/-! ### Two distinct finite primes of `ℚ` -/

/-- The finite prime of `ℚ` above a rational prime `p`. -/
def ratPlace (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(p : ℤ)})
  isPrime := by
    have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast
      hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
    exact Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    have hmem : Rat.ringOfIntegersEquiv.symm (p : ℤ) ∈
        Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      exact Ideal.mem_span_singleton_self _
    rw [h, Ideal.mem_bot, RingEquiv.map_eq_zero_iff] at hmem
    exact hp.ne_zero (by exact_mod_cast hmem)

theorem ratPlace_two_ne_three : ratPlace 2 Nat.prime_two ≠ ratPlace 3 Nat.prime_three := by
  intro h
  have hmem : Rat.ringOfIntegersEquiv.symm (2 : ℤ) ∈ (ratPlace 2 Nat.prime_two).asIdeal := by
    change _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact Ideal.mem_span_singleton_self _
  rw [h] at hmem
  change _ ∈ Ideal.comap _ _ at hmem
  rw [Ideal.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply,
    Ideal.mem_span_singleton] at hmem
  norm_num at hmem

/-- `ℚ` has two distinct finite primes. Kind: PROVED. -/
theorem exists_two_places : ∃ v₁ v₂ : HeightOneSpectrum (𝓞 ℚ), v₁ ≠ v₂ :=
  ⟨_, _, ratPlace_two_ne_three⟩

/-! ### Compactness and total disconnectedness of the Galois groups -/

theorem isGalois_unramifiedOutside (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : IsGalois K (unramifiedOutside K S) :=
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

instance (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) :
    CompactSpace (GKS K S) :=
  haveI := isGalois_unramifiedOutside K S
  inferInstanceAs (CompactSpace (GaloisGroupS K S))

instance (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) :
    TotallyDisconnectedSpace (GKS K S) :=
  inferInstanceAs (TotallyDisconnectedSpace (GaloisGroupS K S))

instance (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    CompactSpace (Gloc K v) :=
  inferInstanceAs (CompactSpace (Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K))))

instance (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    TotallyDisconnectedSpace (Gloc K v) :=
  inferInstanceAs
    (TotallyDisconnectedSpace (Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K))))

/-! ### Constant cochains -/

section Const

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

variable (k G M) in
/-- Evaluation of a continuous `n`-cochain at a point of `Gⁿ`. -/
def cEval {n : ℕ} (c : (contCochains k G M).X n) (x : Fin n → G) : M :=
  asFun k G M (((contSubCx k G M).el c : contCochain k G M n) :
    (groupCohomology.inhomogeneousCochains (rep k G M)).X n) x

variable (k G) in
/-- The constant continuous `n`-cochain with value `m`. -/
def constCochain (n : ℕ) (m : M) : (contCochains k G M).X n :=
  (contSubCx k G M).ofSub ⟨(fun _ => m : (Fin n → G) → M), continuous_const⟩

theorem constCochain_apply (n : ℕ) (m : M) (x : Fin n → G) :
    asFun k G M ((contSubCx k G M).el (constCochain k G n m) : contCochain k G M n) x = m :=
  rfl

/-- For a trivial action, `d` of the constant `1`-cochain `m` is the constant `2`-cochain `m`.
Kind: PROVED. -/
theorem d_constCochain_one (htriv : ∀ (g : G) (y : M), g • y = y) (m : M) :
    ((contCochains k G M).d 1 2).hom (constCochain k G 1 m) = constCochain k G 2 m := by
  apply Subtype.ext
  funext x
  refine (contCochains_d_apply (k := k) (G := G) (M := M) 1 (constCochain k G 1 m) x).trans ?_
  show _ = m
  simp only [constCochain_apply, htriv]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp

/-- For a trivial action, the constant `2`-cochain `m` is a cocycle. Kind: PROVED. -/
theorem d_constCochain_two (htriv : ∀ (g : G) (y : M), g • y = y) (m : M) :
    ((contCochains k G M).d 2 3).hom (constCochain k G 2 m) = 0 := by
  apply Subtype.ext
  funext x
  refine (contCochains_d_apply (k := k) (G := G) (M := M) 2 (constCochain k G 2 m) x).trans ?_
  show _ = 0
  simp only [constCochain_apply, htriv]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.val_succ, zero_add]
  norm_num

end Const

/-! ### The local conditions -/

section Cond

variable (k : Type) [Field k] (v₁ v₂ : HeightOneSpectrum (𝓞 ℚ))

/-- The set `S = {v₁, v₂}`. -/
abbrev wS : Set (HeightOneSpectrum (𝓞 ℚ)) := {v₁, v₂}

/-- The local continuous cochain complex `C^•_cont(G_{ℚ_v}, k)` at a place `v ∈ S`. -/
abbrev WLoc (v : Places ℚ (wS v₁ v₂)) : CochainComplex (ModuleCat.{0} k) ℕ :=
  contCochains k (Gloc ℚ v.1) (ResMod (locMap ℚ (wS v₁ v₂) v.1) (TrivMod k))

/-- The global continuous cochain complex `C^•_cont(G_{ℚ,S}, k)`. -/
abbrev WGlob : CochainComplex (ModuleCat.{0} k) ℕ :=
  contCochains k (GKS ℚ (wS v₁ v₂)) (TrivMod k)

open Classical in
/-- The ranks of the local conditions: `1` at `(v₂, 2)`, `0` otherwise. -/
def wRank (v : Places ℚ (wS v₁ v₂)) (n : ℤ) : ℕ := if v.1 = v₂ ∧ n = 2 then 1 else 0

variable {v₁ v₂}

theorem wRank_le_one (v : Places ℚ (wS v₁ v₂)) (n : ℤ) : wRank v₁ v₂ v n ≤ 1 := by
  unfold wRank
  split_ifs <;> omega

theorem wRank_of_ne (v : Places ℚ (wS v₁ v₂)) {n : ℤ} (hn : n ≠ 2) : wRank v₁ v₂ v n = 0 := by
  unfold wRank
  split_ifs with h
  · exact absurd h.2 hn
  · rfl

theorem wRank_two_of_ne (v : Places ℚ (wS v₁ v₂)) (hv : v.1 ≠ v₂) : wRank v₁ v₂ v 2 = 0 := by
  unfold wRank
  split_ifs with h
  · exact absurd h.1 hv
  · rfl

theorem wRank_two_self (v : Places ℚ (wS v₁ v₂)) (hv : v.1 = v₂) : wRank v₁ v₂ v 2 = 1 := by
  unfold wRank
  split_ifs with h
  · rfl
  · exact absurd ⟨hv, rfl⟩ h

instance (v : Places ℚ (wS v₁ v₂)) (n : ℤ) : Subsingleton (Fin (wRank v₁ v₂ v n)) :=
  Fin.subsingleton_iff_le_one.mpr (wRank_le_one v n)

variable (v₁ v₂)

/-- The local condition complexes: `k` in degree two at `v₂`, zero otherwise. -/
def wU (v : Places ℚ (wS v₁ v₂)) : GCx k :=
  matCx (wRank v₁ v₂ v) (fun _ _ _ => 0) (fun _ _ _ _ _ => Matrix.zero_mul _)

/-- The sum of the coordinates. -/
def sumLin (r : ℕ) : (Fin r → k) →ₗ[k] k where
  toFun e := ∑ i, e i
  map_add' e e' := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum]

/-- The constant `2`-cochain `1` at a place of `S`. -/
def wC2 (v : Places ℚ (wS v₁ v₂)) : (WLoc k v₁ v₂ v).X 2 :=
  constCochain k _ 2 (show ResMod (locMap ℚ (wS v₁ v₂) v.1) (TrivMod k) from TrivMod.of k 1)

/-- The constant `1`-cochain `1` at a place of `S` (`d` of it is `wC2`). -/
def wC1 (v : Places ℚ (wS v₁ v₂)) : (WLoc k v₁ v₂ v).X 1 :=
  constCochain k _ 1 (show ResMod (locMap ℚ (wS v₁ v₂) v.1) (TrivMod k) from TrivMod.of k 1)

theorem wTriv (v : Places ℚ (wS v₁ v₂)) (g : Gloc ℚ v.1)
    (y : ResMod (locMap ℚ (wS v₁ v₂) v.1) (TrivMod k)) : g • y = y :=
  rfl

theorem wTrivGlob (g : GKS ℚ (wS v₁ v₂)) (y : TrivMod k) : g • y = y :=
  rfl

theorem d_wC1 (v : Places ℚ (wS v₁ v₂)) :
    ((WLoc k v₁ v₂ v).d 1 2).hom (wC1 k v₁ v₂ v) = wC2 k v₁ v₂ v :=
  d_constCochain_one (wTriv k v₁ v₂ v) _

theorem d_wC2 (v : Places ℚ (wS v₁ v₂)) :
    ((WLoc k v₁ v₂ v).d 2 3).hom (wC2 k v₁ v₂ v) = 0 :=
  d_constCochain_two (wTriv k v₁ v₂ v) _

/-- The local maps `U_v → C^•_cont(G_{ℚ_v}, k)`: in degree two, `e ↦ (Σ e) · c₂`. -/
def wIMap (v : Places ℚ (wS v₁ v₂)) (n : ℤ) :
    (Fin (wRank v₁ v₂ v n) → k) →ₗ[k] natX (WLoc k v₁ v₂ v) n :=
  if h : n = 2 then by subst h; exact (sumLin k _).smulRight (wC2 k v₁ v₂ v) else 0

theorem wIMap_two (v : Places ℚ (wS v₁ v₂)) (e : Fin (wRank v₁ v₂ v 2) → k) :
    wIMap k v₁ v₂ v 2 e = (∑ i, e i) • wC2 k v₁ v₂ v := by
  unfold wIMap
  rw [dite_eq_left_of_eq_true (eq_self 2)]
  rfl

theorem wIMap_of_ne (v : Places ℚ (wS v₁ v₂)) {n : ℤ} (hn : n ≠ 2)
    (e : Fin (wRank v₁ v₂ v n) → k) : wIMap k v₁ v₂ v n e = 0 := by
  unfold wIMap
  rw [dite_eq_right_of_eq_false (eq_false hn)]
  rfl

/-- The local maps as chain maps. -/
def wIHom (v : Places ℚ (wS v₁ v₂)) :
    GHom (wU k v₁ v₂ v) (localCx k (GKS ℚ (wS v₁ v₂)) (fun w : Places ℚ (wS v₁ v₂) => Gloc ℚ w.1)
      (fun w => locMap ℚ (wS v₁ v₂) w.1) (TrivMod k) v) where
  f i j h := by subst h; exact wIMap k v₁ v₂ v i
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    change Fin (wRank v₁ v₂ v i) → k at x
    have h0 : Matrix.toLin' (0 : Matrix (Fin (wRank v₁ v₂ v i₁)) (Fin (wRank v₁ v₂ v i)) k)
        x = 0 := by
      rw [Matrix.toLin'_apply, Matrix.zero_mulVec]
    change wIMap k v₁ v₂ v i₁ (Matrix.toLin'
        (0 : Matrix (Fin (wRank v₁ v₂ v i₁)) (Fin (wRank v₁ v₂ v i)) k)
        x) = natD (WLoc k v₁ v₂ v) i i₁ h₂ (wIMap k v₁ v₂ v i x)
    rw [h0, map_zero]
    by_cases hi : i = 2
    · subst hi
      subst h₁
      rw [wIMap_two]
      change 0 = ((WLoc k v₁ v₂ v).d 2 3).hom ((∑ i, x i) • wC2 k v₁ v₂ v)
      rw [map_smul, d_wC2, smul_zero]
    · rw [wIMap_of_ne k v₁ v₂ v hi, map_zero]

/-- **The local conditions of the witness**: zero at `v₁`, the line `k · c₂` in degree two at
`v₂`. -/
def witnessCond : GaloisLocalConditions ℚ (wS v₁ v₂) k (TrivMod k) :=
  ⟨wU k v₁ v₂, wIHom k v₁ v₂⟩

/-- The local maps of the witness are injective in every degree. Kind: PROVED. -/
theorem witnessCond_injective (v : Places ℚ (wS v₁ v₂)) (n : ℤ) :
    Function.Injective (((witnessCond k v₁ v₂).i v).f n n rfl) := by
  change Function.Injective (wIMap k v₁ v₂ v n)
  intro e e' h
  by_cases hn : n = 2
  · subst hn
    rw [wIMap_two, wIMap_two] at h
    have h' := congrArg (fun c : (WLoc k v₁ v₂ v).X 2 => cEval k (Gloc ℚ v.1)
      (ResMod (locMap ℚ (wS v₁ v₂) v.1) (TrivMod k)) c (fun _ => 1)) h
    change (∑ i, e i) * 1 = (∑ i, e' i) * 1 at h'
    funext i
    rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i, mul_one, mul_one] at h'
    exact h'
  · have : IsEmpty (Fin (wRank v₁ v₂ v n)) := by
      rw [wRank_of_ne v hn]
      infer_instance
    exact Subsingleton.elim e e'

/-- The witness Selmer datum `C^•(G_{ℚ,S}, k) → ⊕_{v ∈ S} C^•(G_{ℚ_v}, k) ← ⊕_v U_v`. -/
abbrev witnessSel : SelData k :=
  galoisSelData ℚ (wS v₁ v₂) k (TrivMod k) (witnessCond k v₁ v₂)

/-- **The witness is genuine Galois Selmer data.** Kind: PROVED. -/
theorem witness_isGaloisSelData : IsGaloisSelData (witnessSel k v₁ v₂) :=
  ⟨ℚ, inferInstance, inferInstance, wS v₁ v₂, TrivMod k, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    witnessCond k v₁ v₂, (Set.finite_singleton v₂).insert v₁, witnessCond_injective k v₁ v₂, rfl⟩

end Cond

end ZInQ.Manuscript.RC.PrimRegular
