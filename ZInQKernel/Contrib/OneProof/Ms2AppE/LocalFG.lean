import ZInQKernel.Contrib.OneProof.Ms2AppE.L2Cyclic

/-!
# Finite generation of `H¹(ℚ₂, T₂B_τ)` over `ℤ₂` (the leaf `LocLimFG`)

Manuscript App. E, proof of Proposition `ex:app-central-calibration`, tex 7638–7640:
`L₂ = H¹(ℚ₂, T_h)/H¹_f(ℚ₂, T_h)` is free of rank one. The cyclicity of `L₂` is proved in
`L2Cyclic.lean` (`l2_cyclic`) from the finite generation of `LocLim E τ = lim_i H¹(G_{ℚ₂}, B_τ[2^i])`
(`LocLimFG`). This file proves `LocLimFG E τ` from a single printed leaf, Tate's local finiteness
theorem in degree one (`MilneADT_I_2_1_H1`), following the standard argument:

1. `exists_cohMap_eq_of_exact` — for a short exact sequence `0 → A → B → C → 0` of discrete
   modules over a topological group, `H^n(A) → H^n(B) → H^n(C)` is exact in the middle (the
   long exact sequence of the short exact sequence of continuous cochain complexes; continuous
   cochains lift along a surjection of discrete modules). PROVED.
2. `exists_eq_two_nsmul` — if `c ∈ LocLim E τ` has zero component at level one, then `c = 2 d`
   for some `d ∈ LocLim E τ`: from the sequences `0 → B[2^i] → B[2^{i+1}] →(2^i) B[2] → 0`, each
   level gives a nonempty finite set of halves of `c_i`, and these form an inverse system along
   `P ↦ 2P`, which has a section (König's lemma, Mathlib's
   `nonempty_sections_of_finite_inverse_system`). PROVED from the leaf.
3. `locLim_finite_of_cover` — topological Nakayama for this inverse limit: if finitely many
   `s ∈ S` satisfy `LocLim = S + 2·LocLim`, then `S` generates over `ℤ₂` (successive approximation:
   `x = ∑_{m<k} 2^m s_m + 2^k x_k`, and the coefficients converge in `ℤ₂`; the level-`i` component
   of `2^k x_k` vanishes for `k ≥ i`). PROVED.
4. `finite_locH1_of_one` — finiteness of `H¹(G_{ℚ₂}, B_τ[2])` gives finiteness of every level
   `H¹(G_{ℚ₂}, B_τ[2^i])`. PROVED.
5. `locLimFG_of_finite_one` — `LocLimFG E τ` from the finiteness of the single group
   `H¹(G_{ℚ₂}, B_τ[2])`, since `LocLim/2·LocLim` embeds in it. PROVED.
6. `locLimFG_proof` — `LocLimFG E τ`. PROVED from the leaf (used only at `M = B_τ(ℚ̄₂)[2]`).
7. `l2_cyclic_of_tate` — `L₂` is cyclic for any injective `ℤ₂`-linear `ex : L₂ → ℚ₂` (clause R2).
   PROVED from the leaf.

## Leaf

* `MilneADT_I_2_1_H1 v` — Tate's local finiteness theorem in degree one, in printed form: for every
  finite discrete `G_{ℚ_v}`-module `M`, `H¹(G_{ℚ_v}, M)` is finite. See its docstring.

Sources: Kato, Astérisque 295 (2004), §14.13, p. 242 (the rank-one quotient); Milne, *Arithmetic
Duality Theorems*, 2nd ed. (2006), Ch. I, Thm. 2.1 (local finiteness).
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.AppEK1

/-! ### The leaf: Tate's local finiteness in degree one -/

/-- **Leaf (printed form) — Tate's local finiteness theorem, degree one.**

Printed source: Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Ch. I, Thm. 2.1: for a
nonarchimedean local field `K` of characteristic zero and a finite `G_K`-module `M`, the groups
`H^r(K, M)` are finite for all `r`. Page reading: UNREAD for the finiteness clause.

Here `K = ℚ_v`, `r = 1`, and `H¹` is the tree's continuous cochain cohomology `contCohomology` of
`G_{ℚ_v} = Gloc ℚ v` with coefficients in a finite discrete module. -/
def MilneADT_I_2_1_H1 (v : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [DistribMulAction (Gloc ℚ v) M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (Gloc ℚ v) M] [Finite M],
    Finite (contCohomology ℤ (Gloc ℚ v) M 1)

/-! ### Exactness in the middle of the cohomology sequence -/

section Exact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Type} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousAdd A] [ContinuousSMul G A]
  [AddCommGroup B] [DistribMulAction G B] [TopologicalSpace B] [DiscreteTopology B]
  [ContinuousAdd B] [ContinuousSMul G B]
  [AddCommGroup C] [DistribMulAction G C] [TopologicalSpace C] [DiscreteTopology C]
  [ContinuousAdd C] [ContinuousSMul G C]

/-- **`H^n(A) → H^n(B) → H^n(C)` is exact in the middle** for a short exact sequence
`0 → A →f B →g C → 0` of discrete `G`-modules: the continuous cochain complexes form a short exact
sequence (a continuous cochain with values in `C` lifts through any set-theoretic section of `g`,
the modules being discrete), and Mathlib's homology sequence applies. PROVED. -/
theorem exists_cohMap_eq_of_exact (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C)
    (hf : ∀ (x : G) (a : A), f (x • a) = x • f a) (hg : ∀ (x : G) (b : B), g (x • b) = x • g b)
    (hfi : Function.Injective f) (hgs : Function.Surjective g)
    (hfg : ∀ b, g b = 0 ↔ ∃ a, f a = b) (n : ℕ) (y : contCohomology ℤ G B n)
    (hy : (contCohomologyMap (ContinuousMonoidHom.id G) g continuous_of_discreteTopology hg n).hom
      y = 0) :
    ∃ x : contCohomology ℤ G A n,
      (contCohomologyMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf n).hom x
        = y := by
  let S : ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk (contCochainsMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf)
      (contCochainsMap (ContinuousMonoidHom.id G) g continuous_of_discreteTopology hg) (by
        ext m c
        apply Subtype.ext
        funext σ
        exact (hfg _).mpr ⟨_, rfl⟩)
  have hS : S.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact S fun m => ?_
    have hm : Mono (S.map (HomologicalComplex.eval _ _ m)).f := by
      rw [ModuleCat.mono_iff_injective]
      intro a b hab
      apply Subtype.ext
      funext σ
      exact hfi (congrFun (congrArg Subtype.val hab) σ)
    have he : Epi (S.map (HomologicalComplex.eval _ _ m)).g := by
      rw [ModuleCat.epi_iff_surjective]
      intro c
      let c' : contCochain ℤ G C m := c
      refine ⟨⟨fun σ => Function.surjInv hgs (asFun ℤ G C c'.1 σ),
        (continuous_of_discreteTopology (f := Function.surjInv hgs)).comp c'.2⟩, ?_⟩
      apply Subtype.ext
      funext σ
      exact Function.surjInv_eq hgs _
    refine ShortComplex.ShortExact.mk' ?_ hm he
    rw [ShortComplex.moduleCat_exact_iff]
    intro b hb
    let b' : contCochain ℤ G B m := b
    have hb' : ∀ σ, g (asFun ℤ G B b'.1 σ) = 0 := fun σ => congrFun (congrArg Subtype.val hb) σ
    refine ⟨⟨Function.invFun f ∘ asFun ℤ G B b'.1,
      (continuous_of_discreteTopology (f := Function.invFun f)).comp b'.2⟩, ?_⟩
    apply Subtype.ext
    funext σ
    exact Function.invFun_eq ((hfg _).mp (hb' σ))
  have hex := (hS.homology_exact₂ n)
  rw [ShortComplex.moduleCat_exact_iff] at hex
  exact hex y hy

end Exact

/-! ### König's lemma for sequences of finite sets -/

/-- **An inverse sequence of nonempty finite sets has a compatible family** (Mathlib's
`nonempty_sections_of_finite_inverse_system`). PROVED. -/
theorem exists_compatible_seq {X : ℕ → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (t : ∀ i, X (i + 1) → X i) : ∃ x : ∀ i, X i, ∀ i, t i (x (i + 1)) = x i := by
  let F : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (X := X) (fun i => TypeCat.ofHom (t i))
  have hF : ∀ i, Finite (F.obj (Opposite.op i)) := fun i => inferInstanceAs (Finite (X i))
  have hN : ∀ i, Nonempty (F.obj (Opposite.op i)) := fun i => inferInstanceAs (Nonempty (X i))
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun i => u (Opposite.op i), fun i => ?_⟩
  have := hu (homOfLE (Nat.le_succ i)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

/-! ### `2`-adic limits of compatible natural numbers -/

/-- **A sequence of naturals compatible modulo `2^k` has a `2`-adic limit**: if
`b (k+1) ≡ b k (mod 2^k)` for all `k`, some `A ∈ ℤ₂` has `A ≡ b i (mod 2^i)` for all `i`. PROVED
(the sequence is Cauchy, and `ℤ₂` is complete). -/
theorem exists_padicInt_of_compat (b : ℕ → ℕ) (hb : ∀ k, b (k + 1) % 2 ^ k = b k % 2 ^ k) :
    ∃ A : ℤ_[2], ∀ i, PadicInt.toZModPow i A = (b i : ZMod (2 ^ i)) := by
  have hb' : ∀ i k, i ≤ k → b k % 2 ^ i = b i % 2 ^ i := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hik ih =>
      rw [← ih, ← Nat.mod_mod_of_dvd (b (k + 1)) (pow_dvd_pow 2 hik), hb k,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hik)]
  have hnorm : ∀ i k, i ≤ k → ‖((b k : ℤ_[2]) - b i)‖ ≤ (2 : ℝ) ^ (-(i : ℤ)) := by
    intro i k hik
    have hd : ((2 : ℤ) ^ i) ∣ ((b k : ℤ) - b i) := by
      have := (Nat.modEq_iff_dvd.mp (hb' i k hik).symm)
      exact_mod_cast this
    have := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := (b k : ℤ) - b i) (n := i)).mpr
      (by exact_mod_cast hd)
    simpa using this
  set u : ℕ → ℤ_[2] := fun k => (b k : ℤ_[2])
  have hcau : CauchySeq u := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    have := hnorm n (n + 1) (Nat.le_succ n)
    calc ‖u (n + 1) - u n‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := this
      _ = 1 * (1 / 2) ^ n := by rw [zpow_neg, zpow_natCast, one_mul, one_div, inv_pow]
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨A, fun i => ?_⟩
  have hle : ‖A - u i‖ ≤ (2 : ℝ) ^ (-(i : ℤ)) := by
    refine le_of_tendsto ((hA.sub_const (u i)).norm) ?_
    filter_upwards [Filter.eventually_ge_atTop i] with k hk
    exact hnorm i k hk
  have hmem : A - u i ∈ Ideal.span {(2 : ℤ_[2]) ^ i} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp (by exact_mod_cast hle)
  have h0 : PadicInt.toZModPow i (A - u i) = 0 := by
    refine RingHom.mem_ker.mp ?_
    rw [PadicInt.ker_toZModPow]
    simpa using hmem
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  simp [u]

/-! ### The torsion maps `B[2^i] → B[2^{i+1}] →(2^i) B[2]` -/

section TorsMaps

variable {F : Type} [Field F] (B : WeierstrassCurve F)

theorem two_pow_succ_nsmul {X : Type} [AddCommGroup X] (i : ℕ) (x : X) :
    (2 ^ (i + 1) : ℕ) • x = 2 • ((2 ^ i : ℕ) • x) := by
  rw [← mul_nsmul', pow_succ, mul_comm]

/-- The inclusion `B[2^i] → B[2^{i+1}]`. -/
def incTors (i : ℕ) : TorsAlg F B (2 ^ i) →ₗ[ℤ] TorsAlg F B (2 ^ (i + 1)) where
  toFun t := ⟨(t : PtAlg F B), by
    rw [mem_torsAlg_iff, two_pow_succ_nsmul, (mem_torsAlg_iff _).mp t.2, nsmul_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_incTors (i : ℕ) (t : TorsAlg F B (2 ^ i)) :
    (incTors B i t : PtAlg F B) = (t : PtAlg F B) :=
  rfl

/-- Multiplication by `2^i`, `B[2^{i+1}] → B[2]`. -/
def powTors (i : ℕ) : TorsAlg F B (2 ^ (i + 1)) →ₗ[ℤ] TorsAlg F B (2 ^ 1) where
  toFun t := ⟨(2 ^ i : ℕ) • (t : PtAlg F B), by
    rw [mem_torsAlg_iff, pow_one, ← two_pow_succ_nsmul]
    exact (mem_torsAlg_iff _).mp t.2⟩
  map_add' a b := Subtype.ext (by
    change (2 ^ i : ℕ) • ((a : PtAlg F B) + b) =
      (2 ^ i : ℕ) • (a : PtAlg F B) + (2 ^ i : ℕ) • (b : PtAlg F B)
    exact nsmul_add _ _ _)
  map_smul' z a := Subtype.ext (by
    change (2 ^ i : ℕ) • (z • (a : PtAlg F B)) = z • ((2 ^ i : ℕ) • (a : PtAlg F B))
    exact smul_comm _ z (a : PtAlg F B))

theorem coe_powTors (i : ℕ) (t : TorsAlg F B (2 ^ (i + 1))) :
    (powTors B i t : PtAlg F B) = (2 ^ i : ℕ) • (t : PtAlg F B) :=
  rfl

theorem incTors_smul (i : ℕ) (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B (2 ^ i)) :
    incTors B i (σ • t) = σ • incTors B i t :=
  Subtype.ext (by rw [coe_incTors, coe_smul_torsAlg, coe_smul_torsAlg, coe_incTors])

theorem powTors_smul (i : ℕ) (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B (2 ^ (i + 1))) :
    powTors B i (σ • t) = σ • powTors B i t := by
  apply Subtype.ext
  rw [coe_powTors, coe_smul_torsAlg, coe_smul_torsAlg, coe_powTors, smul_comm]

theorem incTors_injective (i : ℕ) : Function.Injective (incTors B i) :=
  fun _ _ h => Subtype.ext (by have := congrArg Subtype.val h; exact this)

theorem powTors_surjective [CharZero F] [B.IsElliptic] (i : ℕ) :
    Function.Surjective (powTors B i) := by
  intro t
  obtain ⟨R, hR⟩ := exists_nsmul_eq (F := F) (B := B) (2 ^ i) (t : PtAlg F B)
  refine ⟨⟨R, ?_⟩, Subtype.ext hR⟩
  rw [mem_torsAlg_iff, two_pow_succ_nsmul, hR]
  exact (congrArg (fun n : ℕ => n • (t : PtAlg F B)) (pow_one 2)).symm.trans
    ((mem_torsAlg_iff _).mp t.2)

theorem powTors_eq_zero_iff (i : ℕ) (t : TorsAlg F B (2 ^ (i + 1))) :
    powTors B i t = 0 ↔ ∃ a, incTors B i a = t := by
  constructor
  · intro h
    exact ⟨⟨(t : PtAlg F B), (mem_torsAlg_iff _).mpr (congrArg Subtype.val h)⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Subtype.ext ((mem_torsAlg_iff _).mp a.2)

theorem powTors_zero : powTors B 0 = LinearMap.id :=
  LinearMap.ext fun t => Subtype.ext (by rw [coe_powTors, pow_zero, one_nsmul]; rfl)

theorem powTors_succ (i : ℕ) : powTors B (i + 1) = powTors B i ∘ₗ twoMulTors B (i + 1) :=
  LinearMap.ext fun t => Subtype.ext (by
    rw [LinearMap.comp_apply, coe_powTors, coe_powTors, coe_twoMulTors, ← mul_nsmul', pow_succ])

theorem twoMulTors_comp_incTors (i : ℕ) :
    twoMulTors B i ∘ₗ incTors B i = (2 : ℕ) • LinearMap.id :=
  LinearMap.ext fun _ => rfl

end TorsMaps

/-! ### Halving in the inverse limit -/

section Halving

variable (E : WeierstrassCurve ℚ) (τ : LocType2)

/-- `H¹(G_{ℚ₂}, B_τ[2^{i+1}]) → H¹(G_{ℚ₂}, B_τ[2])`, induced by `P ↦ 2^i P`. -/
abbrev powH1 (i : ℕ) : LocH1 E τ (i + 1) ⟶ LocH1 E τ 1 :=
  contCohomologyMap (ContinuousMonoidHom.id _) (powTors (locCurve E τ) i)
    continuous_of_discreteTopology (powTors_smul (locCurve E τ) i) 1

/-- The composite of the transition maps from level `i + 1` to level `1` is `(2^i)_*`. PROVED. -/
theorem powH1_locLim (c : LocLim E τ) (i : ℕ) :
    (powH1 E τ i).hom ((c : ∀ j, LocH1 E τ j) (i + 1)) = (c : ∀ j, LocH1 E τ j) 1 := by
  induction i with
  | zero =>
    rw [powH1, cohMap_congr (powTors_zero _) _ (fun _ _ => rfl), cohMap_id]
    rfl
  | succ i ih =>
    rw [powH1, cohMap_congr (powTors_succ _ i) _
      (fun x m => by rw [LinearMap.comp_apply, twoMulTors_smul, powTors_smul]; rfl),
      ← cohMap_comp, ModuleCat.comp_apply]
    change (powH1 E τ i).hom ((locTrans E τ (i + 1)).hom ((c : ∀ j, LocH1 E τ j) (i + 1 + 1))) = _
    rw [c.2 (i + 1), ih]

/-- **A group with finite image and kernel contained in the image of a finite group is finite**:
for `X →ι Y →φ Z` exact at `Y` with `X`, `Z` finite, `Y` is finite. PROVED. -/
theorem finite_of_exact {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Finite X] [Finite Z] (ι : X →+ Y) (φ : Y →+ Z) (h : ∀ y, φ y = 0 → ∃ x, ι x = y) :
    Finite Y := by
  classical
  have hk : (φ.ker : Set Y).Finite := (Set.finite_range ι).subset fun y hy => h y hy
  have : Finite φ.ker := hk.to_subtype
  let s : Set.range φ → Y := fun z => z.2.choose
  have hs : ∀ z, φ (s z) = z := fun z => z.2.choose_spec
  let F : Y → Set.range φ × φ.ker := fun y =>
    (⟨φ y, y, rfl⟩, ⟨y - s ⟨φ y, y, rfl⟩, by rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
  refine Finite.of_injective F fun y y' hyy => ?_
  have h1 : φ y = φ y' := congrArg Subtype.val (congrArg Prod.fst hyy)
  have h2 : y - s ⟨φ y, y, rfl⟩ = y' - s ⟨φ y', y', rfl⟩ :=
    congrArg Subtype.val (congrArg Prod.snd hyy)
  have h3 : s ⟨φ y, y, rfl⟩ = s ⟨φ y', y', rfl⟩ := congrArg s (Subtype.ext h1)
  rw [h3] at h2
  exact sub_left_injective h2

/-- **Finiteness propagates from level one**: if `H¹(G_{ℚ₂}, B_τ[2])` is finite, so is every
`H¹(G_{ℚ₂}, B_τ[2^i])` (level `0` is killed by `2^0 = 1`; level `i + 1` sits in the exact sequence
`H¹(B[2^i]) → H¹(B[2^{i+1}]) → H¹(B[2])`). PROVED. -/
theorem finite_locH1_of_one [E.IsElliptic] (h1 : Finite (LocH1 E τ 1)) :
    ∀ i, Finite (LocH1 E τ i)
  | 0 => by
    have : Subsingleton (LocH1 E τ 0) := ⟨fun x y => by
      have hx : (1 : ℕ) • x = 0 := two_pow_nsmul_locH1 E τ 0 x
      have hy : (1 : ℕ) • y = 0 := two_pow_nsmul_locH1 E τ 0 y
      rw [one_nsmul] at hx hy
      rw [hx, hy]⟩
    infer_instance
  | i + 1 => by
    have := finite_locH1_of_one h1 i
    exact finite_of_exact
      (contCohomologyMap (ContinuousMonoidHom.id _) (incTors (locCurve E τ) i)
        continuous_of_discreteTopology (incTors_smul (locCurve E τ) i) 1).hom.toAddMonoidHom
      (powH1 E τ i).hom.toAddMonoidHom fun y hy =>
        exists_cohMap_eq_of_exact (incTors (locCurve E τ) i) (powTors (locCurve E τ) i)
          (incTors_smul _ i) (powTors_smul _ i) (incTors_injective _ i) (powTors_surjective _ i)
          (powTors_eq_zero_iff _ i) 1 y hy

/-- **Halving**: if `c ∈ lim_i H¹(G_{ℚ₂}, B_τ[2^i])` has zero component at level one, then
`c = 2 d` in the limit, provided every level is finite (`finite_locH1_of_one`). PROVED, from the
exact sequences `H¹(B[2^i]) → H¹(B[2^{i+1}]) → H¹(B[2])` and König's lemma. -/
theorem exists_eq_two_nsmul [E.IsElliptic] (hfin : ∀ i, Finite (LocH1 E τ i)) (c : LocLim E τ)
    (hc : (c : ∀ j, LocH1 E τ j) 1 = 0) : ∃ d : LocLim E τ, c = (2 : ℕ) • d := by
  have hne : ∀ i, ∃ e : LocH1 E τ i, (2 : ℕ) • e = (c : ∀ j, LocH1 E τ j) i := by
    intro i
    obtain ⟨e, he⟩ := exists_cohMap_eq_of_exact (incTors (locCurve E τ) i)
      (powTors (locCurve E τ) i) (incTors_smul _ i) (powTors_smul _ i)
      (incTors_injective _ i) (powTors_surjective _ i) (powTors_eq_zero_iff _ i) 1
      ((c : ∀ j, LocH1 E τ j) (i + 1)) ((powH1_locLim E τ c i).trans hc)
    refine ⟨e, ?_⟩
    rw [← c.2 i, ← he]
    have h2 := cohMap_comp_eq (incTors (locCurve E τ) i) (twoMulTors (locCurve E τ) i)
      ((2 : ℕ) • LinearMap.id) LinearMap.id (incTors_smul _ i) (twoMulTors_smul _ i)
      (nsmulId_compat 2) (fun _ _ => rfl)
      (by rw [twoMulTors_comp_incTors, LinearMap.id_comp]) 1
    rw [cohMap_id, Category.comp_id, cohMap_nsmulId] at h2
    have h3 := congrArg (fun φ => φ.hom e) h2
    simp only [ModuleCat.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply,
      LinearMap.id_apply] at h3
    exact h3.symm
  let X : ℕ → Type := fun i => {e : LocH1 E τ i // (2 : ℕ) • e = (c : ∀ j, LocH1 E τ j) i}
  have hXf : ∀ i, Finite (X i) := fun i => Subtype.finite
  have hXn : ∀ i, Nonempty (X i) := fun i => by
    obtain ⟨e, he⟩ := hne i
    exact ⟨⟨e, he⟩⟩
  let t : ∀ i, X (i + 1) → X i := fun i e => ⟨(locTrans E τ i).hom e.1, by
    rw [← map_nsmul, e.2, c.2 i]⟩
  obtain ⟨x, hx⟩ := exists_compatible_seq t
  refine ⟨⟨fun i => (x i).1, fun i => congrArg Subtype.val (hx i)⟩, ?_⟩
  apply Subtype.ext
  funext i
  exact (x i).2.symm

end Halving

/-! ### Topological Nakayama for the inverse limit -/

section Nakayama

variable (E : WeierstrassCurve ℚ) (τ : LocType2)

theorem locLim_coe_sum {ι : Type} (s : Finset ι) (f : ι → LocLim E τ) (i : ℕ) :
    ((∑ j ∈ s, f j : LocLim E τ) : ∀ k, LocH1 E τ k) i = ∑ j ∈ s, (f j : ∀ k, LocH1 E τ k) i := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]

/-- **Topological Nakayama for `lim_i H¹`**: if a finite set `S` satisfies `x ∈ S + 2·LocLim` for
every `x`, then `S` generates `LocLim E τ` over `ℤ₂`. PROVED (successive approximation; the
coefficients are `2`-adic limits, and `2^k` kills the components at levels `≤ k`). -/
theorem locLim_finite_of_cover (S : Finset (LocLim E τ))
    (hS : ∀ x : LocLim E τ, ∃ s ∈ S, ∃ y : LocLim E τ, x = s + (2 : ℕ) • y) :
    Module.Finite ℤ_[2] (LocLim E τ) := by
  classical
  choose sf hsf yf hyf using hS
  refine ⟨⟨S, eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨xs, hxs0, hxsS⟩ : ∃ xs : ℕ → LocLim E τ, xs 0 = x ∧ ∀ k, xs (k + 1) = yf (xs k) :=
    ⟨fun k => yf^[k] x, rfl, fun k => Function.iterate_succ_apply' yf k x⟩
  obtain ⟨b, hb0, hbS⟩ : ∃ b : ℕ → LocLim E τ → ℕ, (∀ g, b 0 g = 0) ∧
      ∀ k g, b (k + 1) g = b k g + if sf (xs k) = g then 2 ^ k else 0 :=
    ⟨fun k g => ∑ m ∈ Finset.range k, if sf (xs m) = g then 2 ^ m else 0,
      fun g => Finset.sum_range_zero _, fun k g => Finset.sum_range_succ _ k⟩
  have hsum : ∀ k, x = (∑ g ∈ S, b k g • g) + (2 ^ k : ℕ) • xs k := by
    intro k
    induction k with
    | zero => simp [hb0, hxs0]
    | succ k ih =>
      have hstep : ∑ g ∈ S, b (k + 1) g • g = ∑ g ∈ S, b k g • g + (2 ^ k : ℕ) • sf (xs k) := by
        simp only [hbS, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq, hsf, ↓reduceIte]
      rw [hstep, hxsS k]
      conv_lhs => rw [ih, hyf (xs k)]
      rw [smul_add, smul_smul, ← pow_succ]
      abel
  have hcompat : ∀ g k, b (k + 1) g % 2 ^ k = b k g % 2 ^ k := by
    intro g k
    rw [hbS]
    split_ifs
    · exact Nat.add_mod_right _ _
    · rw [add_zero]
  choose A hA using fun g => exists_padicInt_of_compat (fun k => b k g) (hcompat g)
  have hx : x = ∑ g ∈ S, A g • g := by
    apply Subtype.ext
    funext i
    rw [locLim_coe_sum]
    have hg : ∀ g : LocLim E τ, ((A g • g : LocLim E τ) : ∀ k, LocH1 E τ k) i =
        b i g • (g : ∀ k, LocH1 E τ k) i := by
      intro g
      rw [padic_smul_apply]
      refine nsmul_congr_of_two_pow (locLim_two_pow E τ g i) ?_
      rw [padicRepTwo, hA, ZMod.val_natCast, Nat.mod_mod]
    simp_rw [hg]
    have hsumi : ((∑ g ∈ S, b i g • g : LocLim E τ) : ∀ k, LocH1 E τ k) i =
        ∑ g ∈ S, b i g • (g : ∀ k, LocH1 E τ k) i := by
      rw [locLim_coe_sum]
      rfl
    rw [← hsumi]
    conv_lhs => rw [hsum i]
    change (∑ g ∈ S, b i g • g : LocLim E τ).1 i + (2 ^ i : ℕ) • (xs i).1 i = _
    rw [locLim_two_pow, add_zero]
  rw [hx]
  exact Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.subset_span hg)

end Nakayama

/-! ### `LocLimFG` and the cyclicity of `L₂` -/

section Main

variable (E : WeierstrassCurve ℚ) (τ : LocType2)

/-- **`LocLimFG` from finiteness at level one and halving.** If `H¹(G_{ℚ₂}, B_τ[2])` is finite and
every class with zero level-one component is divisible by `2` in the limit, then `LocLim E τ` is a
finitely generated `ℤ₂`-module (`LocLim/2·LocLim` embeds in `H¹(G_{ℚ₂}, B_τ[2])`). PROVED. -/
theorem locLimFG_of_halving (hfin : Finite (LocH1 E τ 1))
    (hhalf : ∀ c : LocLim E τ, (c : ∀ j, LocH1 E τ j) 1 = 0 → ∃ d : LocLim E τ, c = (2 : ℕ) • d) :
    LocLimFG E τ := by
  classical
  let π : LocLim E τ →+ LocH1 E τ 1 :=
    { toFun := fun c => (c : ∀ j, LocH1 E τ j) 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let sec : Set.range π → LocLim E τ := fun h => h.2.choose
  have hsec : ∀ h, π (sec h) = h := fun h => h.2.choose_spec
  let S : Finset (LocLim E τ) := (Set.finite_range sec).toFinset
  refine locLim_finite_of_cover E τ S fun x => ⟨sec ⟨π x, x, rfl⟩, by simp [S], ?_⟩
  obtain ⟨d, hd⟩ := hhalf (x - sec ⟨π x, x, rfl⟩) (by
    change π (x - sec ⟨π x, x, rfl⟩) = 0
    rw [map_sub, hsec, sub_self])
  exact ⟨d, by rw [← hd]; abel⟩

/-- **Reduction of `LocLimFG` to one finite group**: if `H¹(G_{ℚ₂}, B_τ[2])` is finite, then
`LocLim E τ` is a finitely generated `ℤ₂`-module. PROVED. -/
theorem locLimFG_of_finite_one [E.IsElliptic] (h1 : Finite (LocH1 E τ 1)) : LocLimFG E τ :=
  locLimFG_of_halving E τ h1 fun c hc =>
    exists_eq_two_nsmul E τ (finite_locH1_of_one E τ h1) c hc

/-- **`LocLimFG E τ`: `H¹(ℚ₂, T₂B_τ) = lim_i H¹(G_{ℚ₂}, B_τ[2^i])` is a finitely generated
`ℤ₂`-module.** PROVED from the printed leaf `MilneADT_I_2_1_H1 placeTwo` (Tate's local finiteness
in degree one; Milne, ADT, I, Thm. 2.1, UNREAD). -/
theorem locLimFG_proof [E.IsElliptic] (hT : MilneADT_I_2_1_H1 placeTwo) : LocLimFG E τ :=
  locLimFG_of_finite_one E τ (hT _)

/-- **`L₂` is cyclic** (tex 7638–7640: the rank-one quotient `H¹(ℚ₂, T_h)/H¹_f`) for any injective
`ℤ₂`-linear `ex : L₂ → ℚ₂` (clause R2; Kato, Astérisque 295, §14.13, p. 242). PROVED from the
printed leaf `MilneADT_I_2_1_H1 placeTwo`, combining `locLimFG_proof` with `l2_cyclic`. -/
theorem l2_cyclic_of_tate [E.IsElliptic] (hT : MilneADT_I_2_1_H1 placeTwo)
    {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) :
    ∃ g : L2 E τ, Submodule.span ℤ_[2] {g} = ⊤ :=
  l2_cyclic (locLimFG_proof E τ hT) hex

end Main

end ZInQ.Manuscript.Ms2AppE
