import ZInQKernel.Contrib.OneProof.GaloisTowerSetting
import ZInQKernel.Contrib.OneProof.GaloisMaxUnramified
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevels

/-! # The concrete data over `G_S = Gal(K_S/ℚ)` and the `2`-power torsion tower

Let `S` be a finite set of rational primes, `K_S ⊆ ℚ̄` the maximal subextension unramified outside
`S` and `G_S = Gal(K_S/ℚ)` (Krull topology).

* **Places.** `placesS S` is the finite set of primes `p ∈ S`; the local group at `p` is
  `G_p = Gal(ℚ̄_p/ℚ_p)` and `φvS S v : G_p →ₜ* G_S` is the continuous local map `locMap`.
* **Real place.** `HrealS S` is the image of `Gal(ℂ/ℝ)` in `G_S`. It is finite and discrete, and
  of order `2` when `2 ∈ S` (`natCard_hrealS`): `#Gal(ℂ/ℝ) = 2` and complex conjugation has
  nontrivial image.
* **Coefficients.** `μS S` is the group `μ_{2^∞}(K_S)` of `2`-power roots of unity of `K_S`,
  written additively, with the Galois action; stabilizers are open since `K_S/ℚ` is algebraic.
  Its `2^k`-torsion is finite (`μS_fin`): it consists of roots of `X^{2^k} - 1`.
* **The tower.** For an elliptic curve `E/ℚ`, `towerA E S n = E[2ⁿ](K_S)` with
  `σ • (x, y) = (σ x, σ y)`. Under the hypotheses of Milne's Proposition 8.1 (constrained form
  `MilneEC2Prop81C`, an integral model with good reduction outside `S`, `2 ∈ S`) all
  coordinates of all `2ⁿ`-torsion points of `E(ℚ̄)` lie in `K_S`, so inclusion gives
  `E[2ⁿ](K_S) ≃ E[2ⁿ](ℚ̄)` (`ksTorsEquiv`), whence `#E[2ⁿ](K_S) = 4ⁿ`. The transition maps are
  `towerU n : E[2ⁿ⁺¹] → E[2ⁿ]`, `P ↦ 2P`, and `towerI n : E[2ⁿ] → E[2ⁿ⁺¹]`, the inclusion.
  For the composites `uIter n k : A (k+n) → A k` (`n` steps of `towerU`, i.e. `P ↦ 2ⁿP`) and
  `iIter n k : A k → A (k+n)` (`n` steps of `towerI`, the inclusion):
  `iIter` is injective, `uIter` is surjective with kernel the image of `A n`, the two families
  commute, and `iIter ∘ uIter` is multiplication by `2ⁿ`.
* **The data.** `gsDataS S invv invR : GSData` packages all of the above, given local invariant
  maps `invv`, `invR` into `Λ₂ = ℚ₂/ℤ₂`; `gsTowerS` is the tower over it.
-/

open CategoryTheory WeierstrassCurve ZInQ.Manuscript.RC.Even ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent Abelian

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-! ## The finite places -/

/-- The finite places of `S`: the primes `p ∈ S`. -/
def placesS (S : Finset ℕ) : Type := {p : ℕ // p ∈ S ∧ p.Prime}

/-- The set of finite places of `S` is finite. -/
instance placesS_fintype (S : Finset ℕ) : Fintype (placesS S) :=
  Fintype.subtype (S.filter Nat.Prime) (fun p => by simp [Finset.mem_filter])

/-- The prime underlying a place is prime. -/
scoped instance placesS_fact (S : Finset ℕ) (v : placesS S) : Fact v.1.Prime := ⟨v.2.2⟩

/-- The local Galois group `G_p = Gal(ℚ̄_p/ℚ_p)` at a place `v = p`. -/
abbrev GvS (S : Finset ℕ) (v : placesS S) : Type := Gp v.1

/-- The continuous local map `G_p →ₜ* G_S`. -/
def φvS (S : Finset ℕ) (v : placesS S) : GvS S v →ₜ* GS S :=
  { toMonoidHom := locMap S v.1, continuous_toFun := continuous_locMap S v.1 }

theorem φvS_apply (S : Finset ℕ) (v : placesS S) (σ : GvS S v) :
    φvS S v σ = locMap S v.1 σ := rfl

/-! ## The real place -/

/-- The image of `Gal(ℂ/ℝ)` in `G_S`: a decomposition group at the real place. -/
def HrealS (S : Finset ℕ) : Subgroup (GS S) := (locMapR S).range

/-- `Gal(ℂ/ℝ)` has order `2`. -/
theorem natCard_GR : Nat.card GR = 2 := by
  have : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  have : Normal ℝ ℂ := IsAlgClosure.normal ℝ ℂ
  have : IsGalois ℝ ℂ := ⟨⟩
  rw [IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]

/-- The real decomposition group is finite. -/
instance hrealS_finite (S : Finset ℕ) : Finite (HrealS S) :=
  Finite.of_surjective (locMapR S).rangeRestrict (locMapR S).rangeRestrict_surjective

/-- **The real decomposition group has order `2` when `2 ∈ S`**: it is a quotient of the group
`Gal(ℂ/ℝ)` of order `2` and contains the nontrivial image of complex conjugation. -/
theorem natCard_hrealS (S : Finset ℕ) (h2 : 2 ∈ S) : Nat.card (HrealS S) = 2 := by
  apply le_antisymm
  · calc Nat.card (HrealS S) ≤ Nat.card GR :=
          Nat.card_le_card_of_surjective _ (locMapR S).rangeRestrict_surjective
      _ = 2 := natCard_GR
  · have : Nontrivial (HrealS S) :=
      ⟨⟨⟨locMapR S Complex.conjAe, Complex.conjAe, rfl⟩, 1, fun h =>
        locMapR_conj_ne_one S h2 (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr this

/-- `locMapR` is injective when `2 ∈ S`. -/
theorem locMapR_injective (S : Finset ℕ) (h2 : 2 ∈ S) : Function.Injective (locMapR S) := by
  have hbij : Function.Bijective (locMapR S).rangeRestrict :=
    (locMapR S).rangeRestrict_surjective.bijective_of_nat_card_le (by
      rw [natCard_GR]; exact (natCard_hrealS S h2).ge)
  intro a b hab
  exact hbij.1 (Subtype.ext hab)

/-- The real decomposition group is discrete (a finite subgroup of a Hausdorff group). -/
instance hrealS_discreteTopology (S : Finset ℕ) : DiscreteTopology (HrealS S) := by
  have : T2Space (GS S) := GS_t2Space S
  have : T1Space (GS S) := T2Space.t1Space
  have : T1Space (HrealS S) := Subtype.t1Space
  exact Finite.instDiscreteTopology

/-! ## The coefficient module `μ_{2^∞}(K_S)` -/

section Mu

variable (L : Type*) [Field L]

/-- The `2`-power roots of unity of a field, as a subgroup of its units. -/
def twoPowUnits : Subgroup Lˣ where
  carrier := {ζ | ∃ k : ℕ, ζ ^ 2 ^ k = 1}
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hk, one_pow, one_mul, mul_comm, pow_mul, hl, one_pow]
  one_mem' := ⟨0, one_pow _⟩
  inv_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

variable {L}

theorem mem_twoPowUnits (ζ : Lˣ) : ζ ∈ twoPowUnits L ↔ ∃ k : ℕ, ζ ^ 2 ^ k = 1 := Iff.rfl

end Mu

variable (S : Finset ℕ)

/-- The Galois action of `σ ∈ G_S` on `μ_{2^∞}(K_S)`. -/
def muSMul (σ : GS S) : twoPowUnits (KS S) →* twoPowUnits (KS S) where
  toFun ζ := ⟨Units.map σ.toRingEquiv.toMonoidHom ζ.1, by
    obtain ⟨k, hk⟩ := (mem_twoPowUnits _).mp ζ.2
    exact (mem_twoPowUnits _).mpr ⟨k, by rw [← map_pow, hk, map_one]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

theorem coe_muSMul (σ : GS S) (ζ : twoPowUnits (KS S)) :
    (((muSMul S σ ζ : twoPowUnits (KS S)) : (KS S)ˣ) : KS S) = σ ((ζ : (KS S)ˣ) : KS S) := rfl

theorem muSMul_ext {a b : twoPowUnits (KS S)}
    (h : ((a : (KS S)ˣ) : KS S) = ((b : (KS S)ˣ) : KS S)) : a = b :=
  Subtype.ext (Units.ext h)

/-- The Galois action on `μ_{2^∞}(K_S)`, additively. -/
def muSMap (σ : GS S) : Additive (twoPowUnits (KS S)) →+ Additive (twoPowUnits (KS S)) :=
  MonoidHom.toAdditive (muSMul S σ)

/-- `μ_{2^∞}(K_S)` as a `G_S`-module, written additively. -/
def muSAction : Action AddCommGrpCat.{0} (GS S) where
  V := AddCommGrpCat.of (Additive (twoPowUnits (KS S)))
  ρ :=
    { toFun := fun σ => End.of (AddCommGrpCat.ofHom (muSMap S σ))
      map_one' := by
        have : muSMap S 1 = AddMonoidHom.id _ := AddMonoidHom.ext fun ζ =>
          Additive.toMul.injective (muSMul_ext S (coe_muSMul S 1 (Additive.toMul ζ)))
        rw [this]
        rfl
      map_mul' := fun σ τ => by
        have : muSMap S (σ * τ) = (muSMap S σ).comp (muSMap S τ) := AddMonoidHom.ext fun ζ =>
          Additive.toMul.injective (muSMul_ext S (coe_muSMul S (σ * τ) (Additive.toMul ζ)))
        rw [this]
        rfl }

/-- The action on `μ_{2^∞}(K_S)` is discrete: the stabilizer of `ζ` is the stabilizer of the
element `ζ ∈ K_S`, open since `K_S/ℚ` is algebraic. -/
theorem muSAction_isDiscrete : IsDiscreteAction (GS S) (muSAction S) := by
  intro (ζ : Additive (twoPowUnits (KS S)))
  have h := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := KS S)
    (((Additive.toMul ζ : twoPowUnits (KS S)) : (KS S)ˣ) : KS S)
  convert h using 1
  ext σ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  constructor
  · intro hσ
    exact congrArg (fun ξ : Additive (twoPowUnits (KS S)) =>
      (((Additive.toMul ξ : twoPowUnits (KS S)) : (KS S)ˣ) : KS S)) hσ
  · intro hσ
    exact Additive.toMul.injective (muSMul_ext S hσ)

/-- **`μ = μ_{2^∞}(K_S)` as a discrete `G_S`-module.** -/
def μS : DiscMod (GS S) := DiscMod.mk (muSAction S) (muSAction_isDiscrete S)

theorem μS_ρ_apply (σ : GS S) (ζ : Additive (twoPowUnits (KS S))) :
    ((μS S).obj.ρ σ).asHom.hom ζ = muSMap S σ ζ := rfl

/-- **The `2^k`-torsion of `μS` is finite**: it embeds into the group of `2^k`-th roots of unity
of `K_S`, which has at most `2^k` elements. -/
theorem μS_fin (k : ℕ) : Finite {x : (μS S).obj.V // (2 ^ k : ℕ) • x = 0} := by
  let f : {x : (μS S).obj.V // (2 ^ k : ℕ) • x = 0} → rootsOfUnity (2 ^ k) (KS S) :=
    fun x => ⟨((Additive.toMul (x.1 : Additive (twoPowUnits (KS S))) : twoPowUnits (KS S)) :
      (KS S)ˣ), by
        rw [mem_rootsOfUnity]
        have h0 : (2 ^ k : ℕ) • (x.1 : Additive (twoPowUnits (KS S))) = 0 := x.2
        calc _ = ((Additive.toMul ((2 ^ k : ℕ) • (x.1 : Additive (twoPowUnits (KS S)))) :
              twoPowUnits (KS S)) : (KS S)ˣ) := rfl
          _ = 1 := by rw [h0]; rfl⟩
  refine Finite.of_injective f fun x y hxy => ?_
  apply Subtype.ext
  apply Additive.toMul.injective
  have h := congrArg (fun r : rootsOfUnity (2 ^ k) (KS S) => (r : (KS S)ˣ)) hxy
  exact Subtype.ext h

/-! ## The `2`-power torsion tower `E[2ⁿ](K_S)` -/

/-- Decidable equality on `K_S` (classical; used only locally, for the group law of `E(K_S)`). -/
@[instance_reducible]
def ksDecEq : DecidableEq (KS S) := Classical.decEq _

section Tower

attribute [local instance] ksDecEq

variable (E : WeierstrassCurve ℚ)

lemma ksPointMap_mem_torsion (n : ℕ) (σ : GS S) (P : ellTorsion E (KS S) n) :
    ellPointMap E (KS S) σ (P : ellPoints E (KS S)) ∈ ellTorsion E (KS S) n := by
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2,
    map_zero]

/-- The Galois action of `σ ∈ G_S` on `E[2ⁿ](K_S)` (on coordinates), as an additive map. -/
def ksGalTors (n : ℕ) (σ : GS S) : ellTorsion E (KS S) n →+ ellTorsion E (KS S) n where
  toFun P := ⟨ellPointMap E (KS S) σ (P : ellPoints E (KS S)), ksPointMap_mem_torsion S E n σ P⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add (ellPointMap E (KS S) σ) (P : ellPoints E (KS S)) Q)

lemma coe_ksGalTors (n : ℕ) (σ : GS S) (P : ellTorsion E (KS S) n) :
    (ksGalTors S E n σ P : ellPoints E (KS S)) = σ • (P : ellPoints E (KS S)) := rfl

lemma ksGalTors_one' (n : ℕ) : ksGalTors S E n 1 = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun P => Subtype.ext (by
    change (1 : GS S) • (P : ellPoints E (KS S)) = _
    exact one_smul _ _)

lemma ksGalTors_mul' (n : ℕ) (σ τ : GS S) :
    ksGalTors S E n (σ * τ) = (ksGalTors S E n σ).comp (ksGalTors S E n τ) :=
  AddMonoidHom.ext fun P => Subtype.ext (by
    change (σ * τ) • (P : ellPoints E (KS S)) = σ • (τ • (P : ellPoints E (KS S)))
    exact mul_smul σ τ (P : ellPoints E (KS S)))

/-- `E[2ⁿ](K_S)` as a `G_S`-module. -/
def ksTorsAction (n : ℕ) : Action AddCommGrpCat.{0} (GS S) where
  V := AddCommGrpCat.of (ellTorsion E (KS S) n)
  ρ :=
    { toFun := fun σ => End.of (AddCommGrpCat.ofHom (ksGalTors S E n σ))
      map_one' := by
        rw [ksGalTors_one']
        rfl
      map_mul' := fun σ τ => by
        rw [ksGalTors_mul']
        rfl }

lemma ksTorsAction_ρ_apply (n : ℕ) (σ : GS S) (P : ellTorsion E (KS S) n) :
    ((ksTorsAction S E n).ρ σ).asHom.hom P = ksGalTors S E n σ P := rfl

/-- The stabilizer in `G_S` of a point of `E(K_S)` is open: it contains the intersection of the
(open) stabilizers of its two coordinates. -/
theorem isOpen_stabilizer_ksPoint (P : ellPoints E (KS S)) :
    IsOpen (MulAction.stabilizer (GS S) P : Set (GS S)) := by
  rcases P with _ | ⟨x, y, h⟩
  · have htop : MulAction.stabilizer (GS S)
        (WeierstrassCurve.Affine.Point.zero : ellPoints E (KS S)) = ⊤ :=
      Subgroup.eq_top_iff' _ |>.2 fun σ => ell_smul_zero_point E (KS S) σ
    rw [htop, Subgroup.coe_top]
    exact isOpen_univ
  · have hxy : IsOpen ((MulAction.stabilizer (GS S) x ⊓ MulAction.stabilizer (GS S) y :
        Subgroup (GS S)) : Set (GS S)) := by
      rw [Subgroup.coe_inf]
      exact (stabilizer_isOpen_of_isIntegral (K := ℚ) x).inter
        (stabilizer_isOpen_of_isIntegral (K := ℚ) y)
    refine Subgroup.isOpen_mono (fun σ hσ => ?_) hxy
    obtain ⟨hx, hy⟩ := Subgroup.mem_inf.mp hσ
    rw [MulAction.mem_stabilizer_iff] at hx hy
    obtain ⟨h', hσP⟩ := ell_smul_some E (KS S) σ h
    rw [MulAction.mem_stabilizer_iff, hσP, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

theorem ksTorsAction_isDiscrete (n : ℕ) : IsDiscreteAction (GS S) (ksTorsAction S E n) := by
  intro (P : ellTorsion E (KS S) n)
  refine ZInQ.Contrib.DiscreteTensor.isOpen_stab_of_exists (M := ksTorsAction S E n) P
    ⟨MulAction.stabilizer (GS S) (P : ellPoints E (KS S)), isOpen_stabilizer_ksPoint S E _,
      fun σ hσ => Subtype.ext (MulAction.mem_stabilizer_iff.mp hσ)⟩

/-- **`A n = E[2ⁿ](K_S)`** as a discrete `G_S`-module. -/
def towerA (n : ℕ) : DiscMod (GS S) := DiscMod.mk (ksTorsAction S E n) (ksTorsAction_isDiscrete S E n)

lemma towerA_ρ_apply (n : ℕ) (σ : GS S) (P : ellTorsion E (KS S) n) :
    ((towerA S E n).obj.ρ σ).asHom.hom P = ksGalTors S E n σ P := rfl

/-- A `G_S`-equivariant additive map between levels gives a morphism of discrete modules. -/
def towerHom {m m' : ℕ} (f : ellTorsion E (KS S) m →+ ellTorsion E (KS S) m')
    (hf : ∀ (σ : GS S) (P : ellTorsion E (KS S) m),
      (f (ksGalTors S E m σ P) : ellPoints E (KS S)) = σ • (f P : ellPoints E (KS S))) :
    towerA S E m ⟶ towerA S E m' :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom f
      comm := fun σ => by
        ext (P : ellTorsion E (KS S) m) : 2
        exact Subtype.ext (hf σ P) }

lemma towerHom_apply {m m' : ℕ} (f : ellTorsion E (KS S) m →+ ellTorsion E (KS S) m') hf
    (P : ellTorsion E (KS S) m) :
    (show ellTorsion E (KS S) m' from (towerHom S E f hf).hom.hom.hom P) = f P := rfl

/-- The inclusion `E[2^m] ⊆ E[2^{m'}]` for `m ≤ m'`, as an additive map. -/
def inclLe {m m' : ℕ} (h : m ≤ m') : ellTorsion E (KS S) m →+ ellTorsion E (KS S) m' :=
  (Submodule.inclusion (Submodule.torsionBy_le_torsionBy_of_dvd _ _
    (by exact_mod_cast pow_dvd_pow 2 h))).toAddMonoidHom

lemma coe_inclLe {m m' : ℕ} (h : m ≤ m') (P : ellTorsion E (KS S) m) :
    (inclLe S E h P : ellPoints E (KS S)) = P := rfl

/-- The inclusion `A m ⟶ A m'` for `m ≤ m'`. -/
def towerInclLe {m m' : ℕ} (h : m ≤ m') : towerA S E m ⟶ towerA S E m' :=
  towerHom S E (inclLe S E h) fun _ _ => rfl

/-- **`towerI n : A n ⟶ A (n+1)`**, the inclusion `E[2ⁿ] ⊆ E[2ⁿ⁺¹]`. -/
def towerI (n : ℕ) : towerA S E n ⟶ towerA S E (n + 1) := towerInclLe S E (Nat.le_succ n)

/-- **`towerU n : A (n+1) ⟶ A n`**, multiplication by `2`. -/
def towerU (n : ℕ) : towerA S E (n + 1) ⟶ towerA S E n :=
  towerHom S E (ellTorsionTransition E (KS S) n) fun σ P => by
    change (2 : ℤ) • (σ • (P : ellPoints E (KS S))) = σ • ((2 : ℤ) • (P : ellPoints E (KS S)))
    exact (map_zsmul (ellPointMap E (KS S) σ) (2 : ℤ) (P : ellPoints E (KS S))).symm

/-- The underlying additive map of a morphism of levels. -/
abbrev towerMap {m m' : ℕ} (f : towerA S E m ⟶ towerA S E m') :
    ellTorsion E (KS S) m →+ ellTorsion E (KS S) m' :=
  f.hom.hom.hom

lemma coe_towerI_apply (n : ℕ) (P : ellTorsion E (KS S) n) :
    (towerMap S E (towerI S E n) P : ellPoints E (KS S)) = P := rfl

lemma coe_towerU_apply (n : ℕ) (P : ellTorsion E (KS S) (n + 1)) :
    (towerMap S E (towerU S E n) P : ellPoints E (KS S)) = (2 : ℤ) • (P : ellPoints E (KS S)) :=
  rfl

lemma coe_towerInclLe_apply {m m' : ℕ} (h : m ≤ m') (P : ellTorsion E (KS S) m) :
    (towerMap S E (towerInclLe S E h) P : ellPoints E (KS S)) = P := rfl

lemma towerMap_comp {m m' m'' : ℕ} (f : towerA S E m ⟶ towerA S E m')
    (g : towerA S E m' ⟶ towerA S E m'') (P : ellTorsion E (KS S) m) :
    towerMap S E (f ≫ g) P = towerMap S E g (towerMap S E f P) := rfl

lemma towerMap_id (m : ℕ) (P : ellTorsion E (KS S) m) :
    towerMap S E (𝟙 (towerA S E m)) P = P := rfl

/-- Two morphisms of levels with equal underlying maps are equal. -/
lemma tower_hom_ext {m m' : ℕ} {f g : towerA S E m ⟶ towerA S E m'}
    (h : ∀ P : ellTorsion E (KS S) m,
      (towerMap S E f P : ellPoints E (KS S)) = towerMap S E g P) : f = g := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact AddCommGrpCat.ext fun P => Subtype.ext (h P)

/-- `n` steps of `towerU`: `A (k+n) ⟶ A k`. -/
def uIter : (n k : ℕ) → (towerA S E (k + n) ⟶ towerA S E k)
  | 0, _ => 𝟙 _
  | n + 1, k => towerU S E (k + n) ≫ uIter n k

/-- `n` steps of `towerI`: `A k ⟶ A (k+n)`. -/
def iIter : (n k : ℕ) → (towerA S E k ⟶ towerA S E (k + n))
  | 0, _ => 𝟙 _
  | n + 1, k => iIter n k ≫ towerI S E (k + n)

/-- `uIter n k` is multiplication by `2ⁿ`. -/
theorem coe_uIter_apply (n k : ℕ) (P : ellTorsion E (KS S) (k + n)) :
    (towerMap S E (uIter S E n k) P : ellPoints E (KS S)) =
      ((2 ^ n : ℕ) : ℤ) • (P : ellPoints E (KS S)) := by
  induction n with
  | zero => simp [uIter, towerMap_id]
  | succ n ih =>
    rw [uIter, towerMap_comp, ih, coe_towerU_apply, smul_smul]
    congr 1

/-- `iIter n k` is the inclusion. -/
theorem coe_iIter_apply (n k : ℕ) (P : ellTorsion E (KS S) k) :
    (towerMap S E (iIter S E n k) P : ellPoints E (KS S)) = P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iIter, towerMap_comp, coe_towerI_apply, ih]

/-- `iIter n k` is the direct inclusion `towerInclLe`. -/
theorem iIter_eq_towerInclLe (n k : ℕ) :
    iIter S E n k = towerInclLe S E (Nat.le_add_right k n) :=
  tower_hom_ext S E fun P => by rw [coe_iIter_apply, coe_towerInclLe_apply]

/-- **The composite of `towerI`'s is injective.** -/
theorem iIter_injective (n k : ℕ) : Function.Injective (towerMap S E (iIter S E n k)) :=
  fun _ _ h => Subtype.ext (by
    have := congrArg (fun R : ellTorsion E (KS S) (k + n) => (R : ellPoints E (KS S))) h
    simpa only [coe_iIter_apply] using this)

/-- Every direct inclusion is injective. -/
theorem towerInclLe_injective {m m' : ℕ} (h : m ≤ m') :
    Function.Injective (towerMap S E (towerInclLe S E h)) :=
  fun P Q hPQ => by
    have h := congrArg Subtype.val hPQ
    exact Subtype.ext h

/-- **`towerI` and `towerU` commute**: both composites `A (n+1) ⟶ A (n+1)` are `P ↦ 2P`. -/
theorem towerU_towerI_comm (n : ℕ) :
    towerU S E n ≫ towerI S E n = towerI S E (n + 1) ≫ towerU S E (n + 1) :=
  tower_hom_ext S E fun _ => rfl

/-- **`iIter ∘ uIter` is multiplication by `2ⁿ`** on `A (k+n)`. -/
theorem coe_uIter_iIter_apply (n k : ℕ) (P : ellTorsion E (KS S) (k + n)) :
    (towerMap S E (uIter S E n k ≫ iIter S E n k) P : ellPoints E (KS S)) =
      ((2 ^ n : ℕ) : ℤ) • (P : ellPoints E (KS S)) := by
  rw [towerMap_comp, coe_iIter_apply, coe_uIter_apply]

/-- `uIter ∘ iIter` is multiplication by `2ⁿ` on `A k`. -/
theorem coe_iIter_uIter_apply (n k : ℕ) (P : ellTorsion E (KS S) k) :
    (towerMap S E (iIter S E n k ≫ uIter S E n k) P : ellPoints E (KS S)) =
      ((2 ^ n : ℕ) : ℤ) • (P : ellPoints E (KS S)) := by
  rw [towerMap_comp, coe_uIter_apply, coe_iIter_apply]

/-- **The kernel of `uIter n k : A (k+n) → A k` is the image of `A n`** (under the inclusion). -/
theorem ker_uIter (n k : ℕ) :
    (towerMap S E (uIter S E n k)).ker =
      (towerMap S E (towerInclLe S E (Nat.le_add_left n k))).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP
    have h0 := congrArg (fun R : ellTorsion E (KS S) k => (R : ellPoints E (KS S))) hP
    simp only [coe_uIter_apply, ZeroMemClass.coe_zero] at h0
    exact ⟨⟨(P : ellPoints E (KS S)), (Submodule.mem_torsionBy_iff _ _).mpr h0⟩, rfl⟩
  · rintro ⟨Q, rfl⟩
    apply Subtype.ext
    rw [coe_uIter_apply, coe_towerInclLe_apply, ZeroMemClass.coe_zero]
    exact (Submodule.mem_torsionBy_iff _ _).mp Q.2

/-! ### Comparison with `E[2ⁿ](ℚ̄)` -/

/-- The inclusion `E(K_S) → E(ℚ̄)`. -/
def ksPtMap : ellPoints E (KS S) →+ ellPoints E Qbar :=
  WeierstrassCurve.Affine.Point.map (W' := E) (KS S).val

lemma ksPtMap_injective : Function.Injective (ksPtMap S E) :=
  WeierstrassCurve.Affine.Point.map_injective _

lemma ksPtMap_smul (n : ℤ) (P : ellPoints E (KS S)) :
    ksPtMap S E (n • P) = n • ksPtMap S E P := map_zsmul _ n P

/-- The inclusion `E[2ⁿ](K_S) → E[2ⁿ](ℚ̄)`. -/
def ksTorsMap (n : ℕ) : ellTorsion E (KS S) n →+ ellTorsion E Qbar n where
  toFun P := ⟨ksPtMap S E P, by
    rw [Submodule.mem_torsionBy_iff, ← ksPtMap_smul, (Submodule.mem_torsionBy_iff _ _).mp P.2,
      map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ _ _)

lemma ksTorsMap_injective (n : ℕ) : Function.Injective (ksTorsMap S E n) :=
  fun _ _ h => Subtype.ext (ksPtMap_injective S E (congrArg Subtype.val h))

variable [E.IsElliptic]

/-- `E[2ⁿ](K_S)` is finite. -/
instance ksTors_finite (n : ℕ) : Finite (ellTorsion E (KS S) n) :=
  Finite.of_injective _ (ksTorsMap_injective S E n)

/-- Under the hypotheses of Milne's Proposition 8.1, **every `2ⁿ`-torsion point of `E(ℚ̄)` comes
from `E(K_S)`**: its coordinates lie in `K_S`. -/
theorem ksTorsMap_surjective (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    Function.Surjective (ksTorsMap S E n) := by
  rintro ⟨Q, hQ⟩
  rcases Q with _ | ⟨x, y, h⟩
  · exact ⟨0, Subtype.ext (map_zero (ksPtMap S E))⟩
  · have hx : x ∈ KS S :=
      ellTorsion_coord_mem_KS E S hM W hW h2 hgood n ⟨_, hQ⟩ (Set.mem_insert _ _)
    have hy : y ∈ KS S :=
      ellTorsion_coord_mem_KS E S hM W hW h2 hgood n ⟨_, hQ⟩ (Set.mem_insert_of_mem _ rfl)
    have h' : (E.baseChange (KS S)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := E.toAffine) (f := (KS S).val)
        Subtype.val_injective ⟨x, hx⟩ ⟨y, hy⟩).mp h
    have himg : ksPtMap S E (WeierstrassCurve.Affine.Point.some _ _ h') =
        WeierstrassCurve.Affine.Point.some x y h :=
      WeierstrassCurve.Affine.Point.map_some _ _
    refine ⟨⟨WeierstrassCurve.Affine.Point.some _ _ h', ?_⟩, Subtype.ext himg⟩
    rw [Submodule.mem_torsionBy_iff]
    apply ksPtMap_injective S E
    rw [ksPtMap_smul, himg, map_zero]
    exact (Submodule.mem_torsionBy_iff _ _).mp hQ

/-- **`E[2ⁿ](K_S) ≃ E[2ⁿ](ℚ̄)`** (under the hypotheses of Milne's Proposition 8.1). -/
def ksTorsEquiv (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    ellTorsion E (KS S) n ≃+ ellTorsion E Qbar n :=
  AddEquiv.ofBijective (ksTorsMap S E n)
    ⟨ksTorsMap_injective S E n, ksTorsMap_surjective S E hM W hW h2 hgood n⟩

/-- `A n = E[2ⁿ](K_S)` is finite and killed by `2ⁿ`. -/
theorem towerA_isFinTwo (n : ℕ) : IsFinTwo (towerA S E n) := by
  refine ⟨inferInstanceAs (Finite (ellTorsion E (KS S) n)), n,
    fun (P : ellTorsion E (KS S) n) => ?_⟩
  apply Subtype.ext
  change (2 ^ n : ℕ) • (P : ellPoints E (KS S)) = 0
  rw [← natCast_zsmul]
  exact (Submodule.mem_torsionBy_iff _ _).mp P.2

section Hyp

variable (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
include hM hW h2 hgood

/-- **`#A n = 4ⁿ`.** -/
theorem natCard_towerA (n : ℕ) : Nat.card (towerA S E n).obj.V = 4 ^ n := by
  change Nat.card (ellTorsion E (KS S) n) = 4 ^ n
  rw [Nat.card_congr (ksTorsEquiv S E hM W hW h2 hgood n).toEquiv, natCard_ellTorsion]

/-- **`towerU n` is surjective**: multiplication by `2` maps `E[2ⁿ⁺¹](K_S)` onto `E[2ⁿ](K_S)`
(transported from `ℚ̄`). -/
theorem towerU_surjective (n : ℕ) : Function.Surjective (towerMap S E (towerU S E n)) := by
  intro P
  obtain ⟨Q, hQ⟩ := ellTorsion_two_smul_surjective E Qbar n (ksTorsMap S E n P)
  obtain ⟨Q', rfl⟩ := ksTorsMap_surjective S E hM W hW h2 hgood (n + 1) Q
  refine ⟨Q', ksTorsMap_injective S E n (Subtype.ext ?_)⟩
  rw [← hQ]
  change ksPtMap S E ((2 : ℤ) • (Q' : ellPoints E (KS S))) =
    (2 : ℤ) • ksPtMap S E (Q' : ellPoints E (KS S))
  exact ksPtMap_smul S E 2 _

/-- **The composite of `n` `towerU`'s, `A (k+n) → A k`, is surjective.** -/
theorem uIter_surjective (n k : ℕ) : Function.Surjective (towerMap S E (uIter S E n k)) := by
  induction n with
  | zero => exact Function.surjective_id
  | succ n ih =>
    change Function.Surjective ((towerMap S E (uIter S E n k)) ∘
      (towerMap S E (towerU S E (k + n))))
    exact ih.comp (towerU_surjective S E hM W hW h2 hgood (k + n))

end Hyp

end Tower

/-! ## The data `GSData` and the tower over it -/

/-- `Ext` groups in `DiscMod (GS S)`. -/
instance gS_hasExt : HasExt.{0} (DiscMod (GS S)) := hasExt_discMod (GS S)

/-- `Ext` groups in `DiscMod (GvS S v)`. -/
instance gvS_hasExt (v : placesS S) : HasExt.{0} (DiscMod (GvS S v)) := hasExt_discMod (GvS S v)

/-- `Ext` groups in `DiscMod (HrealS S)`. -/
instance hrealS_hasExt : HasExt.{0} (DiscMod (HrealS S)) := hasExt_discMod (HrealS S)

/-- **The concrete Poitou–Tate data over `G_S`**: `G = G_S`, the finite places `p ∈ S` with
`G_p → G_S`, the real decomposition group `HrealS S`, and `μ = μ_{2^∞}(K_S)`, given local
invariant maps `invv`, `invR` into `Λ₂ = ℚ₂/ℤ₂`. -/
def gsDataS
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) : GSData where
  G := GS S
  hext := gS_hasExt S
  ι := placesS S
  Gv := GvS S
  hextv := gvS_hasExt S
  φv := φvS S
  Hreal := HrealS S
  hextR := hrealS_hasExt S
  μ := μS S
  invv := invv
  invR := invR

section TowerData

attribute [local instance] ksDecEq

/-- **The tower `n ↦ E[2ⁿ](K_S)`** over `gsDataS`, with transition maps multiplication by `2`. -/
def gsTowerS (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) :
    GSTower (gsDataS S invv invR) where
  A := towerA S E
  hA := towerA_isFinTwo S E
  u := towerU S E

theorem gsTowerS_A (E : WeierstrassCurve ℚ) [E.IsElliptic] invv invR (n : ℕ) :
    (gsTowerS S E invv invR).A n = towerA S E n := rfl

theorem gsTowerS_u (E : WeierstrassCurve ℚ) [E.IsElliptic] invv invR (n : ℕ) :
    (gsTowerS S E invv invR).u n = towerU S E n := rfl

end TowerData

theorem gsDataS_G invv invR : (gsDataS S invv invR).G = GS S := rfl

theorem gsDataS_Hreal invv invR : (gsDataS S invv invR).Hreal = HrealS S := rfl

theorem gsDataS_μ invv invR : (gsDataS S invv invR).μ = μS S := rfl

end ZInQ.Contrib.GaloisPT
