import ZInQKernel.Contrib.OneProof.AppEK1.KatoReciprocityCyc
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Kummer
import ZInQKernel.Contrib.CloudB3RC53.Basic

/-!
# The local quotient `L2 τ = H¹(ℚ₂, T_τ) ⧸ H¹_f` at the local types at two

Local input for the central clause (R2) of Kato's reciprocity law on the retained classes
(manuscript `diophantine_zq.tex`, App. E, paragraph 6, tex 7108–7204; the statement (K3) at
tex 6876–6888).

## The objects

* `placeTwo`: the height-one prime of `𝓞 ℚ` above `2`; `QTwo = ℚ₂` is its completion
  (`placeTwo.adicCompletion ℚ`, the field of the local Kummer API `kummerAt`) and
  `GTwo = G_{ℚ₂}` its absolute Galois group, which maps to `G_{ℚ,S}` by `locMap`.
* `LocType2 = (ℤ/8)ˣ`: the local types at two of the odd squarefree parameters `h` (an odd `h`
  lies in the square class of `h mod 8` in `ℚ₂ˣ ⧸ ℚ₂ˣ²`). For a type `τ` with representative
  `r_τ ∈ {1, 3, 5, 7}`, `locCurve E τ` is the quadratic twist `qtwist E r_τ` (the repository's
  twist `y² = x³ + r b₂/4 x² + r² b₄/2 x + r³ b₆/4`) over `ℚ₂`.
* `LocH1 E τ i = H¹_cont(G_{ℚ₂}, B_τ(ℚ̄₂)[2^i])` (genuine continuous cohomology of the genuine
  local Galois group, coefficients the genuine torsion points `TorsAlg`), with the transition
  maps induced by `P ↦ 2P` (`locTrans`), and `LocLim E τ = lim_i LocH1 E τ i = H¹(ℚ₂, T₂B_τ)`.
  `LocLim` is a `ℤ₂`-module (`a • c` has level-`i` component `(a mod 2^i) • c_i`).
* `kumImage E τ i ⊆ LocH1 E τ i`: the Kummer image of `B_τ(ℚ₂)` at level `i`, the classes of the
  Kummer cocycles `kummerCocycle` (`σ ↦ σQ - Q`, `2^i Q = P`) of the repository's local Kummer
  API (module `ZInQKernel.Contrib.OneProof.RC.CoefModules.Kummer`).
* `H1f E τ ⊆ LocLim E τ`: the **saturated Kummer image**, the classes `c` with `2^k c` in the
  Kummer image at every level for some `k`; `L2 E τ = LocLim E τ ⧸ H1f E τ`, a `ℤ₂`-module.

## Sources

* Bloch–Kato, *L-functions and Tamagawa numbers of motives* (Grothendieck Festschrift I, 1990),
  §3, Example 3.11: for an abelian variety `A` over a finite extension `K` of `ℚ_p`, `H¹_f(K, T_pA)`
  is the image of the Kummer map `A(K) ⊗ ℤ_p → H¹(K, T_pA)`. **Page reading: UNREAD** (the book
  is not open access; the numbering is recalled, not checked). It is used here only as the
  definition of `H¹_f` (saturated Kummer image); nothing below depends on it.
* Kato, *`p`-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §14.12–14.13, p. 242 (**READ**, Numdam scan, volume page = scan index + 116):
  `dim H¹(ℚ_p, V)/H¹_f(ℚ_p, V) = 1`, and the dual exponential factors through
  `H¹(ℚ_p, V)/H¹_f(ℚ_p, V)` ("exp* kills `H¹_f`", citing Bloch–Kato §3).

## Departures

1. The text's `T_τ` is `T₂E ⊗ χ_h` restricted to `G_{ℚ₂}`; here the local coefficients are the
   Tate module of the twist `B_τ = E^{(r_τ)}`, which is isomorphic to it over `G_{ℚ₂}` when `τ`
   is the square class of `h`. The isomorphism is not built here: the central clause takes it as
   explicit data (`CentralComparison`), quantified universally.
2. `H¹_f` is the saturated Kummer image (Bloch–Kato Ex. 3.11, UNREAD), not Fontaine's
   `ker(H¹ → H¹(B_cris ⊗ V))`, which the repository does not have.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53 (qtwist)

/-! ### The place above two -/

theorem two_not_isUnit_ratInt : ¬ IsUnit (2 : 𝓞 ℚ) := by
  intro h
  have h' := h.map Rat.ringOfIntegersEquiv
  rw [map_ofNat, Int.isUnit_iff] at h'
  omega

theorem exists_placeTwo : ∃ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal := by
  obtain ⟨M, hM, h2⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 ℚ)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact two_not_isUnit_ratInt)
  have hmem : (2 : 𝓞 ℚ) ∈ M := h2 (Ideal.subset_span rfl)
  refine ⟨⟨M, hM.isPrime, ?_⟩, hmem⟩
  intro hb
  rw [hb, Ideal.mem_bot] at hmem
  exact two_ne_zero hmem

/-- The height-one prime of `𝓞 ℚ` above `2`. -/
def placeTwo : HeightOneSpectrum (𝓞 ℚ) := exists_placeTwo.choose

theorem two_mem_placeTwo : (2 : 𝓞 ℚ) ∈ placeTwo.asIdeal := exists_placeTwo.choose_spec

/-- `ℚ₂`, the completion of `ℚ` at `placeTwo`. -/
abbrev QTwo : Type := placeTwo.adicCompletion ℚ

/-- `G_{ℚ₂}`. -/
abbrev GTwo : Type := Gloc ℚ placeTwo

/-! ### Local types at two and the local twists -/

/-- The local types at two of odd parameters: the classes modulo `8`. -/
abbrev LocType2 : Type := (ZMod 8)ˣ

/-- The representative `r_τ ∈ {1, 3, 5, 7}` of a local type. -/
def locRep (τ : LocType2) : ℚ := ((τ : ZMod 8).val : ℚ)

theorem locRep_ne_zero (τ : LocType2) : locRep τ ≠ 0 := by
  have : Fact (1 < 8) := ⟨by norm_num⟩
  rw [locRep, Nat.cast_ne_zero, Ne, ZMod.val_eq_zero]
  exact τ.ne_zero

theorem qtwist_Δ (E : WeierstrassCurve ℚ) (d : ℚ) : (qtwist E d).Δ = d ^ 6 * E.Δ := by
  simp only [qtwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem qtwist_isElliptic (E : WeierstrassCurve ℚ) [E.IsElliptic] {d : ℚ} (hd : d ≠ 0) :
    (qtwist E d).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, qtwist_Δ]
  exact (IsUnit.mk0 _ (pow_ne_zero 6 hd)).mul E.isUnit_Δ

instance (E : WeierstrassCurve ℚ) [E.IsElliptic] (τ : LocType2) :
    (qtwist E (locRep τ)).IsElliptic :=
  qtwist_isElliptic E (locRep_ne_zero τ)

/-- **The local twist `B_τ = E^{(r_τ)}` over `ℚ₂`.** -/
abbrev locCurve (E : WeierstrassCurve ℚ) (τ : LocType2) : WeierstrassCurve QTwo :=
  (qtwist E (locRep τ)).baseChange QTwo

/-! ### `H¹(ℚ₂, B_τ[2^i])` and its inverse limit -/

section Local

variable (E : WeierstrassCurve ℚ) (τ : LocType2)

theorem mem_torsAlg_iff {F : Type} [Field F] {B : WeierstrassCurve F} {m : ℕ} (x : PtAlg F B) :
    x ∈ AddSubgroup.torsionBy (PtAlg F B) (m : ℤ) ↔ m • x = 0 := by
  change x ∈ Submodule.torsionBy ℤ _ _ ↔ _
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul]

/-- `B[2^{i+1}] → B[2^i]`, `P ↦ 2P`. -/
def twoMulTors {F : Type} [Field F] (B : WeierstrassCurve F) (i : ℕ) :
    TorsAlg F B (2 ^ (i + 1)) →ₗ[ℤ] TorsAlg F B (2 ^ i) where
  toFun t := ⟨2 • (t : PtAlg F B), by
    rw [mem_torsAlg_iff, ← mul_nsmul, ← pow_succ']
    exact (mem_torsAlg_iff _).mp t.2⟩
  map_add' a b := Subtype.ext (by
    change 2 • ((a : PtAlg F B) + b) = 2 • (a : PtAlg F B) + 2 • (b : PtAlg F B)
    exact nsmul_add _ _ 2)
  map_smul' z a := Subtype.ext (by
    change 2 • (z • (a : PtAlg F B)) = z • (2 • (a : PtAlg F B))
    exact smul_comm 2 z (a : PtAlg F B))

theorem coe_twoMulTors {F : Type} [Field F] (B : WeierstrassCurve F) (i : ℕ)
    (t : TorsAlg F B (2 ^ (i + 1))) : (twoMulTors B i t : PtAlg F B) = 2 • (t : PtAlg F B) :=
  rfl

theorem twoMulTors_smul {F : Type} [Field F] (B : WeierstrassCurve F) (i : ℕ)
    (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B (2 ^ (i + 1))) :
    twoMulTors B i (σ • t) = σ • twoMulTors B i t := by
  apply Subtype.ext
  rw [coe_twoMulTors, coe_smul_torsAlg, coe_smul_torsAlg, coe_twoMulTors, smul_comm]

/-- **`H¹_cont(G_{ℚ₂}, B_τ(ℚ̄₂)[2^i])`.** -/
abbrev LocH1 (i : ℕ) : ModuleCat ℤ :=
  contCohomology ℤ GTwo (TorsAlg QTwo (locCurve E τ) (2 ^ i)) 1

/-- The transition `H¹(G_{ℚ₂}, B_τ[2^{i+1}]) → H¹(G_{ℚ₂}, B_τ[2^i])` induced by `P ↦ 2P`. -/
abbrev locTrans (i : ℕ) : LocH1 E τ (i + 1) ⟶ LocH1 E τ i :=
  contCohomologyMap (ContinuousMonoidHom.id _) (twoMulTors (locCurve E τ) i)
    continuous_of_discreteTopology (twoMulTors_smul (locCurve E τ) i) 1

/-- **`H¹(ℚ₂, T₂B_τ) = lim_i H¹(G_{ℚ₂}, B_τ[2^i])`**, as compatible families. -/
def LocLim : AddSubgroup (∀ i : ℕ, LocH1 E τ i) where
  carrier := {c | ∀ i, (locTrans E τ i).hom (c (i + 1)) = c i}
  add_mem' {c d} hc hd i := by simp only [Pi.add_apply, map_add, hc i, hd i]
  zero_mem' i := map_zero _
  neg_mem' {c} hc i := by simp only [Pi.neg_apply, map_neg, hc i]

end Local

/-! ### Torsion of the finite levels -/

section Torsion

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] in
theorem nsmulId_compat (n : ℕ) :
    ∀ (x : G) (m : M), (n • LinearMap.id : M →ₗ[ℤ] M) (x • m) =
      x • (n • LinearMap.id : M →ₗ[ℤ] M) m := by
  intro x m
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  exact (smul_comm x n m).symm

/-- Multiplication by `n` on the coefficients induces multiplication by `n` on cohomology. -/
theorem cohMap_nsmulId (n k : ℕ) :
    contCohomologyMap (ContinuousMonoidHom.id G) (n • LinearMap.id : M →ₗ[ℤ] M)
        continuous_of_discreteTopology (nsmulId_compat n) k = n • 𝟙 _ := by
  induction n with
  | zero =>
    have h0 : ∀ (x : G) (m : M), (0 : M →ₗ[ℤ] M) (x • m) = x • (0 : M →ₗ[ℤ] M) m := by
      intro x m
      simp
    rw [cohMap_congr (zero_smul ℕ (LinearMap.id : M →ₗ[ℤ] M)) (nsmulId_compat 0) h0 k,
      cohMap_zero h0 k, zero_smul]
  | succ n ih =>
    have hid : ∀ (x : G) (m : M), (LinearMap.id : M →ₗ[ℤ] M) (x • m) =
        x • (LinearMap.id : M →ₗ[ℤ] M) m :=
      fun _ _ => rfl
    rw [cohMap_congr (succ_nsmul (LinearMap.id : M →ₗ[ℤ] M) n) (nsmulId_compat (n + 1))
      (addCompat (nsmulId_compat n) hid) k, cohMap_add _ _ (nsmulId_compat n) hid k, ih,
      cohMap_id, succ_nsmul]

/-- If `n` kills the coefficients, it kills the cohomology. -/
theorem nsmul_eq_zero_of_coef {n : ℕ} (hn : ∀ m : M, n • m = 0) (k : ℕ)
    (x : contCohomology ℤ G M k) : n • x = 0 := by
  have h0 : ∀ (x : G) (m : M), (0 : M →ₗ[ℤ] M) (x • m) = x • (0 : M →ₗ[ℤ] M) m := by
    intro x m
    simp
  have hlin : (n • LinearMap.id : M →ₗ[ℤ] M) = 0 := by
    ext m
    simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply]
    exact hn m
  have h := cohMap_nsmulId (G := G) (M := M) n k
  rw [cohMap_congr hlin (nsmulId_compat n) h0 k, cohMap_zero] at h
  have hx := congrArg (fun f => (ModuleCat.Hom.hom f) x) h
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_nsmul, LinearMap.smul_apply,
    ModuleCat.hom_id, LinearMap.id_apply] at hx
  exact hx.symm

end Torsion

section Module

variable (E : WeierstrassCurve ℚ) (τ : LocType2)

theorem two_pow_nsmul_locH1 (i : ℕ) (x : LocH1 E τ i) : (2 ^ i : ℕ) • x = 0 :=
  nsmul_eq_zero_of_coef (fun t => Subtype.ext ((mem_torsAlg_iff _).mp t.2)) 1 x

theorem nsmul_congr_of_two_pow {A : Type*} [AddCommGroup A] {i : ℕ} {x : A}
    (hx : (2 ^ i : ℕ) • x = 0) {m n : ℕ} (h : m % 2 ^ i = n % 2 ^ i) : m • x = n • x := by
  have key : ∀ k : ℕ, k • x = (k % 2 ^ i) • x := fun k => by
    conv_lhs => rw [← Nat.mod_add_div k (2 ^ i)]
    rw [add_nsmul, mul_nsmul, hx, nsmul_zero, add_zero]
  rw [key m, key n, h]

/-- The natural representative of `a mod 2^i`. -/
def padicRepTwo (i : ℕ) (a : ℤ_[2]) : ℕ := (PadicInt.toZModPow i a).val

theorem padicRepTwo_succ_mod (i : ℕ) (a : ℤ_[2]) :
    padicRepTwo (i + 1) a % 2 ^ i = padicRepTwo i a := by
  have h := congrArg (fun f : ℤ_[2] →+* ZMod (2 ^ i) => f a)
    (PadicInt.zmod_cast_comp_toZModPow (p := 2) i (i + 1) (Nat.le_succ i))
  simp only [RingHom.comp_apply, ZMod.castHom_apply] at h
  rw [padicRepTwo, padicRepTwo, ← h, ZMod.cast_eq_val, ZMod.val_natCast]

theorem padicRepTwo_mod (i : ℕ) (a : ℤ_[2]) : padicRepTwo i a % 2 ^ i = padicRepTwo i a :=
  Nat.mod_eq_of_lt (ZMod.val_lt _)

theorem padicRepTwo_add (i : ℕ) (a b : ℤ_[2]) :
    padicRepTwo i (a + b) % 2 ^ i = (padicRepTwo i a + padicRepTwo i b) % 2 ^ i := by
  rw [padicRepTwo_mod, padicRepTwo, map_add, ZMod.val_add]
  rfl

theorem padicRepTwo_mul (i : ℕ) (a b : ℤ_[2]) :
    padicRepTwo i (a * b) % 2 ^ i = (padicRepTwo i a * padicRepTwo i b) % 2 ^ i := by
  rw [padicRepTwo_mod, padicRepTwo, map_mul, ZMod.val_mul]
  rfl

theorem padicRepTwo_one (i : ℕ) : padicRepTwo i 1 % 2 ^ i = 1 % 2 ^ i := by
  rw [padicRepTwo_mod, padicRepTwo, map_one, ZMod.val_one_eq_one_mod]

theorem padicRepTwo_zero (i : ℕ) : padicRepTwo i 0 = 0 := by
  rw [padicRepTwo, map_zero, ZMod.val_zero]

theorem locLim_two_pow (c : LocLim E τ) (i : ℕ) : (2 ^ i : ℕ) • (c : ∀ j, LocH1 E τ j) i = 0 :=
  two_pow_nsmul_locH1 E τ i _

/-- The `ℤ₂`-action on `lim_i H¹`: at level `i`, `a` acts by `a mod 2^i`. -/
instance : SMul ℤ_[2] (LocLim E τ) where
  smul a c := ⟨fun i => padicRepTwo i a • (c : ∀ j, LocH1 E τ j) i, fun i => by
    change (locTrans E τ i).hom (padicRepTwo (i + 1) a • (c : ∀ j, LocH1 E τ j) (i + 1)) =
      padicRepTwo i a • (c : ∀ j, LocH1 E τ j) i
    rw [map_nsmul, c.2 i]
    exact nsmul_congr_of_two_pow (locLim_two_pow E τ c i)
      ((padicRepTwo_succ_mod i a).trans (padicRepTwo_mod i a).symm)⟩

theorem padic_smul_apply (a : ℤ_[2]) (c : LocLim E τ) (i : ℕ) :
    ((a • c : LocLim E τ) : ∀ j, LocH1 E τ j) i = padicRepTwo i a • (c : ∀ j, LocH1 E τ j) i :=
  rfl

instance : Module ℤ_[2] (LocLim E τ) where
  one_smul c := Subtype.ext (funext fun i => by
    rw [padic_smul_apply, nsmul_congr_of_two_pow (locLim_two_pow E τ c i) (padicRepTwo_one i),
      one_nsmul])
  mul_smul a b c := Subtype.ext (funext fun i => by
    rw [padic_smul_apply, padic_smul_apply, padic_smul_apply, ← mul_nsmul',
      nsmul_congr_of_two_pow (locLim_two_pow E τ c i) (padicRepTwo_mul i a b)])
  smul_zero a := Subtype.ext (funext fun i => by
    rw [padic_smul_apply]
    exact nsmul_zero _)
  smul_add a c d := Subtype.ext (funext fun i => by
    rw [padic_smul_apply]
    exact nsmul_add _ _ _)
  add_smul a b c := Subtype.ext (funext fun i => by
    change padicRepTwo i (a + b) • (c : ∀ j, LocH1 E τ j) i =
      padicRepTwo i a • (c : ∀ j, LocH1 E τ j) i + padicRepTwo i b • (c : ∀ j, LocH1 E τ j) i
    rw [← add_nsmul]
    exact nsmul_congr_of_two_pow (locLim_two_pow E τ c i) (padicRepTwo_add i a b))
  zero_smul c := Subtype.ext (funext fun i => by
    rw [padic_smul_apply, padicRepTwo_zero, zero_nsmul]
    rfl)

/-! ### The Kummer image and `H¹_f` -/

variable [E.IsElliptic]

open Classical in
/-- **The Kummer classes of `B_τ(ℚ₂)` at level `i`**: the cohomology classes of the Kummer cocycles
`κ_P = kummerCocycle` (`σ ↦ σQ - Q`, `2^i Q = P`) of the local Kummer API. -/
def kumSet (i : ℕ) : Set (LocH1 E τ i) :=
  {c | ∃ (P : (locCurve E τ).toAffine.Point)
      (z : (contCochains ℤ GTwo (TorsAlg QTwo (locCurve E τ) (2 ^ i))).cycles 1),
      ((contCochains ℤ GTwo (TorsAlg QTwo (locCurve E τ) (2 ^ i))).iCycles 1).hom z =
        (kummerCocycle QTwo (locCurve E τ) (2 ^ i) P : contCochain ℤ GTwo _ 1) ∧
      ((contCochains ℤ GTwo (TorsAlg QTwo (locCurve E τ) (2 ^ i))).homologyπ 1).hom z = c}

/-- **The Kummer image** `κ(B_τ(ℚ₂)/2^i) ⊆ H¹(G_{ℚ₂}, B_τ[2^i])` (the subgroup generated by the
Kummer classes; they already form a subgroup, by `kummerCocycle_add`). -/
def kumImage (i : ℕ) : AddSubgroup (LocH1 E τ i) := AddSubgroup.closure (kumSet E τ i)

/-- **`H¹_f(ℚ₂, T₂B_τ)`: the saturated Kummer image**, the classes `c ∈ lim_i H¹` with
`2^k c` in the Kummer image at every level, for some `k` (Bloch–Kato, §3, Ex. 3.11: `H¹_f` of an
abelian variety is the Kummer image; page reading UNREAD). -/
def H1f : Submodule ℤ_[2] (LocLim E τ) where
  carrier := {c | ∃ k : ℕ, ∀ i, (((2 ^ k : ℕ) • c : LocLim E τ) : ∀ j, LocH1 E τ j) i ∈
    kumImage E τ i}
  add_mem' {c d} := by
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, fun i => ?_⟩
    have e : ((2 ^ (k + l) : ℕ) • (c + d) : LocLim E τ) =
        (2 ^ l : ℕ) • ((2 ^ k : ℕ) • c) + (2 ^ k : ℕ) • ((2 ^ l : ℕ) • d) := by
      rw [smul_add, smul_smul, smul_smul, pow_add, mul_comm (2 ^ l)]
    rw [e, AddSubgroup.coe_add, Pi.add_apply, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul,
      Pi.smul_apply, Pi.smul_apply]
    exact add_mem (nsmul_mem (hk i) _) (nsmul_mem (hl i) _)
  zero_mem' := ⟨0, fun i => by
    rw [smul_zero]
    exact zero_mem _⟩
  smul_mem' a c := by
    rintro ⟨k, hk⟩
    refine ⟨k, fun i => ?_⟩
    rw [smul_comm, padic_smul_apply]
    exact nsmul_mem (hk i) _

/-- **`L2 τ = H¹(ℚ₂, T_τ) ⧸ H¹_f`.** -/
abbrev L2 : Type := LocLim E τ ⧸ H1f E τ

/-- The projection `H¹(ℚ₂, T_τ) → L2 τ`. -/
abbrev L2.mk : LocLim E τ →ₗ[ℤ_[2]] L2 E τ := (H1f E τ).mkQ

theorem L2.mk_eq_zero_iff (c : LocLim E τ) : L2.mk E τ c = 0 ↔ c ∈ H1f E τ :=
  Submodule.Quotient.mk_eq_zero _

end Module

end ZInQ.Manuscript.AppEK1
