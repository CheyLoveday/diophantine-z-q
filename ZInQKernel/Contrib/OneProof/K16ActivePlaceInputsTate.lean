import ZInQKernel.Contrib.OneProof.K16ActivePlaceErrorShape

/-! # The coefficient `N_n = T/2ⁿT` of the active-place error modules

Let `D` be a topological group and `T` an abelian group with an action
`ρT : D →* AddMonoid.End T` (for instance a `2`-adic Tate module with its Galois action). The
only assumption on the action is that it is continuous for the `2`-adic topology of `T`:

`IsTwoAdicContinuous ρT : ∀ n x, IsOpen {g | ρT g x - x ∈ 2ⁿT}`.

Then:

* `tateLevel ρT hT n : DiscMod D` is `T/2ⁿT` (`twoPowSub T n = 2ⁿT`) with the induced action
  (`tateLevel_ρ_mk`), killed by `2ⁿ` (`tateLevel_two_pow_nsmul`);
* `tateRed ρT hT n : tateLevel ρT hT (n + 1) ⟶ tateLevel ρT hT n`, the reduction
  `T/2ⁿ⁺¹T → T/2ⁿT` as a morphism of discrete modules (`tateRed_mk`);
* `tateLevel_trivial`: a subgroup `I` with `ρT σ x - x ∈ 2ⁿT` for `σ ∈ I` acts trivially on
  `T/2ⁿT`.
-/

open CategoryTheory ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

noncomputable section

universe u

namespace ZInQ.Contrib.K16LocalCone

section TwoPow

variable (T : Type) [AddCommGroup T]

/-- `2ⁿT ⊆ T`. -/
def twoPowSub (n : ℕ) : AddSubgroup T := (nsmulAddMonoidHom (α := T) (2 ^ n)).range

variable {T}

lemma mem_twoPowSub {n : ℕ} {x : T} : x ∈ twoPowSub T n ↔ ∃ y : T, 2 ^ n • y = x := by
  rw [twoPowSub, AddMonoidHom.mem_range]
  rfl

lemma two_pow_nsmul_mem_twoPowSub (n : ℕ) (y : T) : 2 ^ n • y ∈ twoPowSub T n :=
  mem_twoPowSub.mpr ⟨y, rfl⟩

lemma twoPowSub_succ_le (n : ℕ) : twoPowSub T (n + 1) ≤ twoPowSub T n := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_twoPowSub.mp hx
  refine mem_twoPowSub.mpr ⟨2 • y, ?_⟩
  rw [← mul_nsmul, ← pow_succ']

lemma map_mem_twoPowSub (f : T →+ T) {n : ℕ} {x : T} (hx : x ∈ twoPowSub T n) :
    f x ∈ twoPowSub T n := by
  obtain ⟨y, rfl⟩ := mem_twoPowSub.mp hx
  rw [map_nsmul]
  exact two_pow_nsmul_mem_twoPowSub n (f y)

lemma twoPowSub_le_comap (f : T →+ T) (n : ℕ) :
    twoPowSub T n ≤ (twoPowSub T n).comap f := fun _ hx => map_mem_twoPowSub f hx

end TwoPow

section Tate

variable {D : Type} [Group D] {T : Type} [AddCommGroup T] (ρT : D →* AddMonoid.End T)

lemma quot_two_pow_nsmul (n : ℕ) (x : T ⧸ twoPowSub T n) : 2 ^ n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact two_pow_nsmul_mem_twoPowSub n y

variable [TopologicalSpace D]

/-- **Continuity of the action for the `2`-adic topology of `T`**: for every `n` and `x`, the
`g` with `g x ≡ x (mod 2ⁿ)` form an open set. -/
def IsTwoAdicContinuous : Prop :=
  ∀ (n : ℕ) (x : T), IsOpen {g : D | ρT g x - x ∈ twoPowSub T n}

omit [TopologicalSpace D] in
/-- The induced endomorphism of `T/2ⁿT`. -/
def tateLevelMap (n : ℕ) (g : D) : T ⧸ twoPowSub T n →+ T ⧸ twoPowSub T n :=
  QuotientAddGroup.map _ _ (ρT g) (twoPowSub_le_comap (ρT g) n)

omit [TopologicalSpace D] in
lemma tateLevelMap_mk (n : ℕ) (g : D) (x : T) :
    tateLevelMap ρT n g (x : T ⧸ twoPowSub T n) = ((ρT g x : T) : T ⧸ twoPowSub T n) := rfl

omit [TopologicalSpace D] in
/-- `T/2ⁿT` as a `D`-module. -/
def tateLevelAction (n : ℕ) : Action AddCommGrpCat.{0} D where
  V := AddCommGrpCat.of (T ⧸ twoPowSub T n)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (tateLevelMap ρT n g))
      map_one' := by
        refine End.ext (AddCommGrpCat.ext fun (x : T ⧸ twoPowSub T n) => ?_)
        induction x using QuotientAddGroup.induction_on with
        | H y =>
          change ((ρT 1 y : T) : T ⧸ twoPowSub T n) = (y : T ⧸ twoPowSub T n)
          rw [map_one, AddMonoid.End.coe_one, id]
      map_mul' := fun g h => by
        refine End.ext (AddCommGrpCat.ext fun (x : T ⧸ twoPowSub T n) => ?_)
        induction x using QuotientAddGroup.induction_on with
        | H y =>
          change ((ρT (g * h) y : T) : T ⧸ twoPowSub T n) =
            ((ρT g (ρT h y) : T) : T ⧸ twoPowSub T n)
          rw [map_mul]
          rfl }

theorem tateLevelAction_isDiscrete (hT : IsTwoAdicContinuous ρT) (n : ℕ) :
    IsDiscreteAction D (tateLevelAction ρT n) := by
  intro (x : T ⧸ twoPowSub T n)
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    convert hT n y using 1
    ext g
    change ((ρT g y : T) : T ⧸ twoPowSub T n) = (y : T ⧸ twoPowSub T n) ↔ _
    exact QuotientAddGroup.eq_iff_sub_mem

variable (hT : IsTwoAdicContinuous ρT)

/-- **The coefficient `N_n = T/2ⁿT` as a discrete `D`-module.** -/
def tateLevel (n : ℕ) : DiscMod D :=
  DiscMod.mk (tateLevelAction ρT n) (tateLevelAction_isDiscrete ρT hT n)

lemma tateLevel_V (n : ℕ) : (tateLevel ρT hT n).obj.V = AddCommGrpCat.of (T ⧸ twoPowSub T n) :=
  rfl

lemma tateLevel_ρ_mk (n : ℕ) (g : D) (x : T) :
    ((tateLevel ρT hT n).obj.ρ g).asHom.hom (x : T ⧸ twoPowSub T n) =
      ((ρT g x : T) : T ⧸ twoPowSub T n) := rfl

/-- `T/2ⁿT` is killed by `2ⁿ`. -/
theorem tateLevel_two_pow_nsmul (n : ℕ) (x : (tateLevel ρT hT n).obj.V) : 2 ^ n • x = 0 :=
  quot_two_pow_nsmul n (x : T ⧸ twoPowSub T n)

/-- A subgroup `I` with `σ x ≡ x (mod 2ⁿ)` for all `σ ∈ I` acts trivially on `T/2ⁿT`. -/
theorem tateLevel_trivial (I : Subgroup D) (n : ℕ)
    (hI : ∀ σ ∈ I, ∀ x : T, ρT σ x - x ∈ twoPowSub T n) :
    ∀ σ ∈ I, ∀ y : (tateLevel ρT hT n).obj.V, ((tateLevel ρT hT n).obj.ρ σ).asHom.hom y = y := by
  intro σ hσ (y : T ⧸ twoPowSub T n)
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    change ((ρT σ x : T) : T ⧸ twoPowSub T n) = (x : T ⧸ twoPowSub T n)
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (hI σ hσ x)

/-- The reduction `T/2ⁿ⁺¹T → T/2ⁿT` as an additive map. -/
def tateRedHom (n : ℕ) : T ⧸ twoPowSub T (n + 1) →+ T ⧸ twoPowSub T n :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id T) (twoPowSub_succ_le n)

/-- **`rN`: the reduction `T/2ⁿ⁺¹T ⟶ T/2ⁿT`** as a morphism of discrete `D`-modules. -/
def tateRed (n : ℕ) : tateLevel ρT hT (n + 1) ⟶ tateLevel ρT hT n :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (tateRedHom n)
      comm := fun g => AddCommGrpCat.ext fun (x : T ⧸ twoPowSub T (n + 1)) => by
        induction x using QuotientAddGroup.induction_on with
        | H y => rfl }

lemma tateRed_mk (n : ℕ) (x : T) :
    (tateRed ρT hT n).hom.hom.hom (x : T ⧸ twoPowSub T (n + 1)) = (x : T ⧸ twoPowSub T n) :=
  rfl

end Tate

end ZInQ.Contrib.K16LocalCone
