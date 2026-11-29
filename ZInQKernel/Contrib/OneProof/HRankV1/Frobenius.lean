import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# hRank V1, package L2b (P-Gal): arithmetic Frobenius elements exist

Proofs of the two P-Gal interface statements `LocalFrobeniusExists` and `FrobeniusExists` of
`HRankV1.Interfaces`.

* `localFrobeniusExists_holds`: `G_{ℚ_p} = Gal(ℚ̄_p/ℚ_p)` contains an element inducing `x ↦ x^p` on
  the residue field of `ℚ̄_p`. The decomposition group of the valuation ring `𝒪 = {‖x‖ ≤ 1}` of
  `ℚ̄_p` (all of `G_{ℚ_p}`) maps onto the automorphisms of the residue field `𝒪/𝔪` over `𝔽_p`
  (Serre, *Corps locaux*, Ch. I §7, Prop. 20, for a finite Galois extension; the profinite form
  is Mathlib's `Ideal.Quotient.stabilizerHom_surjective_of_profinite`), and `x ↦ x^p` is such an
  automorphism (`𝒪/𝔪` is perfect: every element of `𝒪` has a `p`-th root in `𝒪`).
* `frobeniusExists_holds`: for the embedding `ι : ℚ̄ → ℚ̄_p` along which `PkgI4.decomp p`
  restricts, `decomp p σ` of a local arithmetic Frobenius `σ` is an arithmetic Frobenius
  (`PkgI4.IsArithFrob`) at the place `ι⁻¹(𝒪)` of `ℚ̄`, which lies over `p`.

No hypothesis carries data beyond the instance arguments of the general lifting lemma
`FrobeniusExistence.exists_smul_sub_pow_mem`, which `localFrobeniusExists_holds` instantiates
concretely (`A = ℤ_p`, `B = 𝒪`, `G = G_{ℚ_p}`, `q = p`).
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond ZInQ.Manuscript.PoleS12.HRankTwist.Local
open scoped Pointwise

namespace FrobeniusExistence

/-! ## A Frobenius lifting lemma for profinite groups -/

/-- **Frobenius lifting through a profinite group.** Let a profinite group `G` (compact, totally
disconnected, topological) act on a commutative ring `B` by ring automorphisms commuting with an
`A`-algebra structure, continuously for the discrete topology on `B`, with invariants `A`
(`Algebra.IsInvariant A B G`). Let `Q` be a maximal ideal of `B` and `q` a prime with
* `hq`: `q` is prime;
* `hqQ`: `q ∈ Q` (so `B/Q` has characteristic `q`);
* `hA`: `a^q − a ∈ Q ∩ A` for every `a ∈ A` (`x ↦ x^q` is the identity on `A/(Q ∩ A)`);
* `hB`: every `b ∈ B` is congruent mod `Q` to a `q`-th power (so `x ↦ x^q` is onto `B/Q`).

Then some `g ∈ G` satisfies `g • b ≡ b^q (mod Q)` for every `b ∈ B`. Proof: `x ↦ x^q` is an
`A/(Q ∩ A)`-automorphism of the field `B/Q`, and the decomposition group of `Q` maps onto these
automorphisms (Serre, *Corps locaux*, Ch. I §7, Prop. 20, finite level; Mathlib's
`Ideal.Quotient.stabilizerHom_surjective_of_profinite` for profinite `G`). -/
theorem exists_smul_sub_pow_mem {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B] [TopologicalSpace G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] [TopologicalSpace B]
    [DiscreteTopology B] [ContinuousSMul G B] [Algebra.IsInvariant A B G] (Q : Ideal B)
    [Q.IsMaximal] (q : ℕ) (hq : q.Prime) (hqQ : (q : B) ∈ Q)
    (hA : ∀ a : A, a ^ q - a ∈ Q.under A) (hB : ∀ b : B, ∃ c : B, c ^ q - b ∈ Q) :
    ∃ g : G, ∀ b : B, g • b - b ^ q ∈ Q := by
  have : Fact q.Prime := ⟨hq⟩
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : CharP (B ⧸ Q) q := (CharP.charP_iff_prime_eq_zero hq).2 (by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact hqQ)
  have : ExpChar (B ⧸ Q) q := ExpChar.prime hq
  let F : (B ⧸ Q) →+* (B ⧸ Q) := frobenius (B ⧸ Q) q
  have hF : ∀ x, F x = x ^ q := fun x => frobenius_def q x
  let φ' : (B ⧸ Q) →ₐ[A ⧸ Q.under A] (B ⧸ Q) :=
    { F with
      commutes' := by
        intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        have h1 : (Ideal.Quotient.mk (Q.under A) a) ^ q = Ideal.Quotient.mk (Q.under A) a := by
          rw [← map_pow]
          exact Ideal.Quotient.eq.2 (hA a)
        exact (hF _).trans (by rw [← map_pow, h1]) }
  have hinj : Function.Injective φ' := F.injective
  have hsurj : Function.Surjective φ' := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hB b
    refine ⟨Ideal.Quotient.mk Q c, ?_⟩
    change F (Ideal.Quotient.mk Q c) = Ideal.Quotient.mk Q b
    rw [hF, ← map_pow]
    exact Ideal.Quotient.eq.2 hc
  let φ : (B ⧸ Q) ≃ₐ[A ⧸ Q.under A] (B ⧸ Q) := AlgEquiv.ofBijective φ' ⟨hinj, hsurj⟩
  obtain ⟨g, hg⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (Q.under A) Q φ
  refine ⟨(g : G), fun b => ?_⟩
  have h2 : Ideal.Quotient.mk Q (g • b) = Ideal.Quotient.mk Q (b ^ q) := by
    have h3 := Ideal.Quotient.stabilizerHom_apply Q (Q.under A) G g b
    rw [hg] at h3
    rw [← h3, map_pow]
    exact hF _
  exact Ideal.Quotient.eq.1 h2

/-! ## The valuation ring of `ℚ̄_p` -/

variable (p : ℕ) [Fact p.Prime]

/-- The valuation ring `𝒪 = {x ∈ ℚ̄_p | ‖x‖ ≤ 1}` of `ℚ̄_p = PadicAlgCl p` (Mathlib's valuation
`Valued.v x = ‖x‖₊`, `PadicAlgCl.valuation_def`), as a valuation subring. -/
def unitBall : ValuationSubring (PadicAlgCl p) :=
  (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring

/-- Membership in `unitBall p` is `‖x‖ ≤ 1` (for every `x ∈ ℚ̄_p`; `p` prime). -/
theorem mem_unitBall {x : PadicAlgCl p} : x ∈ unitBall p ↔ ‖x‖ ≤ 1 := by
  rw [unitBall, Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def,
    ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

/-- The non-units of `unitBall p` (its maximal ideal `𝔪`) are the `x` with `‖x‖ < 1` (for every
`x ∈ ℚ̄_p`; `p` prime). -/
theorem mem_nonunits_unitBall {x : PadicAlgCl p} :
    x ∈ (unitBall p).nonunits ↔ ‖x‖ < 1 := by
  rw [ValuationSubring.mem_nonunits_iff_or, mem_unitBall]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_inv, not_le, one_lt_inv₀ h0]
    simp [hx]

/-- Elements of `G_{ℚ_p}` preserve the norm of `ℚ̄_p` (for every `σ ∈ G_{ℚ_p}` and `x ∈ ℚ̄_p`; `p`
prime): the norm is the spectral norm (`PadicAlgCl.spectralNorm_eq`), which is invariant under
`Gal(ℚ̄_p/ℚ_p)` (`spectralNorm_eq_of_equiv`). -/
theorem norm_apply (σ : GQp p) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv σ x).symm

/-- The action of `G_{ℚ_p}` on `unitBall p` by restriction (well defined by `norm_apply`; `p`
prime). -/
@[instance_reducible]
def ballAction : MulSemiringAction (GQp p) (unitBall p) where
  smul σ x := ⟨σ x, (mem_unitBall p).2 ((norm_apply p σ x).trans_le ((mem_unitBall p).1 x.2))⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ x y := Subtype.ext (map_add σ (x : PadicAlgCl p) y)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ x y := Subtype.ext (map_mul σ (x : PadicAlgCl p) y)

/-- The inclusion `ℤ_p → 𝒪` (`‖x‖ ≤ 1` on `ℤ_p`, `PadicAlgCl.norm_extends`; `p` prime). -/
def zpToBall : ℤ_[p] →+* unitBall p :=
  ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).codRestrict (unitBall p)
    fun x => (mem_unitBall p).2 (by
      rw [RingHom.comp_apply, PadicAlgCl.norm_extends, PadicInt.Coe.ringHom_apply]
      exact x.norm_le_one)

/-- An element of `ℚ̄_p` fixed by every `σ ∈ G_{ℚ_p}` (hypothesis `h`) lies in `ℚ_p`: the fixed
field of the full Galois group of the Galois extension `ℚ̄_p/ℚ_p` is `ℚ_p` (Krull's infinite
Galois theory; Mathlib's `InfiniteGalois.fixedField_fixingSubgroup` at `⊥`). (`p` prime.) -/
theorem exists_eq_algebraMap_of_fixed (b : PadicAlgCl p) (h : ∀ σ : GQp p, σ b = b) :
    ∃ c : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) c = b := by
  have hb : b ∈ IntermediateField.fixedField
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_bot]
    exact (IntermediateField.mem_fixedField_iff _ _).2 fun σ _ => h σ
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hb
  exact IntermediateField.mem_bot.1 hb

/-- For `b, c ∈ ℚ̄_p` the set `{σ ∈ G_{ℚ_p} | σ b = c}` is open in the Krull topology: with
`σ₀` in it, it contains `σ₀ · Gal(ℚ̄_p/ℚ_p(b))`, an open coset (`ℚ_p(b)/ℚ_p` is finite,
`IntermediateField.fixingSubgroup_isOpen`). (`p` prime.) -/
theorem isOpen_setOf_apply_eq (b c : PadicAlgCl p) : IsOpen {σ : GQp p | σ b = c} := by
  rw [isOpen_iff_forall_mem_open]
  intro σ₀ hσ₀
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {b}) :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) b).isIntegral
  refine ⟨(fun σ => σ₀⁻¹ * σ) ⁻¹'
      ((IntermediateField.adjoin ℚ_[p] {b}).fixingSubgroup : Set (GQp p)), ?_, ?_, ?_⟩
  · intro σ hσ
    have hfix : (σ₀⁻¹ * σ) b = b :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ b
        (IntermediateField.mem_adjoin_simple_self ℚ_[p] b)
    calc σ b = σ₀ ((σ₀⁻¹ * σ) b) := by simp
      _ = σ₀ b := by rw [hfix]
      _ = c := hσ₀
  · exact (IntermediateField.fixingSubgroup_isOpen _).preimage
      (continuous_const.mul continuous_id)
  · show σ₀⁻¹ * σ₀ ∈ (IntermediateField.adjoin ℚ_[p] {b}).fixingSubgroup
    rw [inv_mul_cancel]
    exact one_mem _

end FrobeniusExistence

open FrobeniusExistence

/-- **`LocalFrobeniusExists`** (P-Gal). For every prime `p` there is `σ ∈ G_{ℚ_p}` with
`‖σ x − x^p‖ < 1` for all `‖x‖ ≤ 1` (`IsLocalArithFrob`): a lift of the Frobenius `x ↦ x^p` of
the residue field `𝔽̄_p` of `ℚ̄_p` along `G_{ℚ_p} → Gal(𝔽̄_p/𝔽_p)` (Darmon–Diamond–Taylor, p. 50;
surjectivity: Serre, *Corps locaux*, Ch. I §7, Prop. 20, and its profinite limit). Proof:
`exists_smul_sub_pow_mem` with `A = ℤ_p`, `B = 𝒪` (discrete), `G = G_{ℚ_p}` (Krull topology),
`Q = 𝔪`, `q = p`; the invariants of `𝒪` are `ℤ_p` (`exists_eq_algebraMap_of_fixed`), the action is
continuous (`isOpen_setOf_apply_eq`), `a^p ≡ a (mod p)` on `ℤ_p` (`PadicInt.toZMod`), and every
`b ∈ 𝒪` is a `p`-th power in `𝒪` (`ℚ̄_p` is algebraically closed). -/
theorem localFrobeniusExists_holds : LocalFrobeniusExists := by
  intro p _
  let _ : MulSemiringAction (GQp p) (unitBall p) := ballAction p
  let _ : Algebra ℤ_[p] (unitBall p) := (zpToBall p).toAlgebra
  let _ : TopologicalSpace (unitBall p) := ⊥
  have : DiscreteTopology (unitBall p) := ⟨rfl⟩
  have : SMulCommClass (GQp p) ℤ_[p] (unitBall p) := ⟨fun σ a b => Subtype.ext (by
    show σ (algebraMap ℚ_[p] (PadicAlgCl p) a * b) = algebraMap ℚ_[p] (PadicAlgCl p) a * σ b
    rw [map_mul, AlgEquiv.commutes])⟩
  have : ContinuousSMul (GQp p) (unitBall p) := ⟨continuous_prod_of_discrete_right.2 fun b =>
    continuous_discrete_rng.2 fun c => by
      have : (fun σ : GQp p => σ • b) ⁻¹' {c} = {σ : GQp p | σ (b : PadicAlgCl p) = c} :=
        Set.ext fun σ => Subtype.ext_iff
      rw [this]
      exact isOpen_setOf_apply_eq p b c⟩
  have : Algebra.IsInvariant ℤ_[p] (unitBall p) (GQp p) := ⟨fun b hb => by
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_fixed p b fun σ => congrArg Subtype.val (hb σ)
    have hc1 : ‖c‖ ≤ 1 := by
      rw [← PadicAlgCl.norm_extends p c, hc]
      exact (mem_unitBall p).1 b.2
    exact ⟨⟨c, hc1⟩, Subtype.ext hc⟩⟩
  have hpQ : ((p : ℕ) : unitBall p) ∈ IsLocalRing.maximalIdeal (unitBall p) := by
    rw [← ValuationSubring.coe_mem_nonunits_iff, mem_nonunits_unitBall]
    have : ((p : unitBall p) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) p := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hA : ∀ a : ℤ_[p], a ^ p - a ∈ (IsLocalRing.maximalIdeal (unitBall p)).under ℤ_[p] := by
    intro a
    change algebraMap ℤ_[p] (unitBall p) (a ^ p - a) ∈ IsLocalRing.maximalIdeal (unitBall p)
    rw [← ValuationSubring.coe_mem_nonunits_iff, mem_nonunits_unitBall]
    change ‖algebraMap ℚ_[p] (PadicAlgCl p) ((a ^ p - a : ℤ_[p]) : ℚ_[p])‖ < 1
    rw [PadicAlgCl.norm_extends]
    have hm : a ^ p - a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
    exact PadicInt.mem_nonunits.1 hm
  have hB : ∀ b : unitBall p, ∃ c : unitBall p,
      c ^ p - b ∈ IsLocalRing.maximalIdeal (unitBall p) := by
    intro b
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b : PadicAlgCl p) (Fact.out : p.Prime).pos
    have hz1 : ‖z‖ ≤ 1 := by
      have h1 : ‖z‖ ^ p ≤ 1 := by
        rw [← norm_pow, hz]
        exact (mem_unitBall p).1 b.2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg z) (Fact.out : p.Prime).ne_zero).1 h1
    refine ⟨⟨z, (mem_unitBall p).2 hz1⟩, ?_⟩
    have h0 : (⟨z, (mem_unitBall p).2 hz1⟩ : unitBall p) ^ p - b = 0 :=
      Subtype.ext (by
        show z ^ p - (b : PadicAlgCl p) = 0
        rw [hz, sub_self])
    rw [h0]
    exact zero_mem _
  obtain ⟨g, hg⟩ := exists_smul_sub_pow_mem (A := ℤ_[p]) (B := unitBall p) (G := GQp p)
    (IsLocalRing.maximalIdeal (unitBall p)) p Fact.out hpQ hA hB
  refine ⟨g, fun x hx => ?_⟩
  have h := hg ⟨x, (mem_unitBall p).2 hx⟩
  rw [← ValuationSubring.coe_mem_nonunits_iff, mem_nonunits_unitBall] at h
  exact h

namespace FrobeniusExistence

variable (p : ℕ) [Fact p.Prime]

/-- `PkgI4.decomp p` is restriction along an embedding `ι : ℚ̄ → ℚ̄_p`: `ι (decomp p σ x) = σ (ι x)`
for every `σ ∈ G_{ℚ_p}` and `x ∈ ℚ̄` (`p` prime). The embedding is Mathlib's `IsAlgClosed.lift`
for the `ℚ`-algebra structures that `Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[p])` uses,
and the identity is `AlgEquiv.restrictNormal_commutes`. -/
theorem exists_embedding_decomp :
    ∃ ι : Qbar →+* PadicAlgCl p, ∀ (σ : GQp p) (x : Qbar), ι (decomp p σ x) = σ (ι x) := by
  let fA : Algebra ℚ ℚ_[p] := (algebraMap ℚ ℚ_[p]).toAlgebra
  let i1 : Algebra ℚ (AlgebraicClosure ℚ) := @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)
  let i2 : Algebra ℚ (AlgebraicClosure ℚ_[p]) := @AlgebraicClosure.instAlgebra ℚ_[p] _ ℚ _ fA
  let lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
    @IsAlgClosed.lift (AlgebraicClosure ℚ_[p]) _ _ ℚ _ _ (AlgebraicClosure ℚ)
      (AlgebraicClosure.instCommRing ℚ) _ i1 i2 _ _ _
  let _ : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℚ_[p]) := lift.toRingHom.toAlgebra
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun x => (lift.commutes x).symm
  refine ⟨lift.toRingHom, fun σ x => ?_⟩
  exact AlgEquiv.restrictNormal_commutes ((AlgEquiv.restrictScalarsHom ℚ) σ) (AlgebraicClosure ℚ) x

/-- An embedding `ℚ̄ → ℚ̄_p` along which `PkgI4.decomp p` restricts (`exists_embedding_decomp`;
`p` prime). -/
def decompEmbedding : Qbar →+* PadicAlgCl p :=
  Classical.choose (exists_embedding_decomp p)

/-- `decompEmbedding p (decomp p σ x) = σ (decompEmbedding p x)` for every `σ ∈ G_{ℚ_p}` and
`x ∈ ℚ̄` (`p` prime). -/
theorem decompEmbedding_decomp (σ : GQp p) (x : Qbar) :
    decompEmbedding p (decomp p σ x) = σ (decompEmbedding p x) :=
  Classical.choose_spec (exists_embedding_decomp p) σ x

/-- The place of `ℚ̄` induced by `decompEmbedding p : ℚ̄ → ℚ̄_p`: the valuation subring
`{x | ‖ι x‖ ≤ 1}`, the pull-back of `unitBall p` (`p` prime). -/
def decompPlace : ValuationSubring Qbar :=
  (unitBall p).comap (decompEmbedding p)

/-- For a field embedding `ι : K → L` and a valuation subring `A` of `L`, `x ∈ K` is a non-unit
of the pulled-back valuation subring `A.comap ι` iff `ι x` is a non-unit of `A`. -/
theorem mem_nonunits_comap {K L : Type*} [Field K] [Field L] (A : ValuationSubring L)
    (ι : K →+* L) (x : K) : x ∈ (A.comap ι).nonunits ↔ ι x ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

/-- `x ∈ decompPlace p` iff `‖ι x‖ ≤ 1` for `ι = decompEmbedding p` (every `x ∈ ℚ̄`; `p`
prime). -/
theorem mem_decompPlace {x : Qbar} : x ∈ decompPlace p ↔ ‖decompEmbedding p x‖ ≤ 1 := by
  rw [decompPlace, ValuationSubring.mem_comap, mem_unitBall]

/-- `x` is a non-unit of `decompPlace p` iff `‖ι x‖ < 1` for `ι = decompEmbedding p` (every
`x ∈ ℚ̄`; `p` prime). -/
theorem mem_nonunits_decompPlace {x : Qbar} :
    x ∈ (decompPlace p).nonunits ↔ ‖decompEmbedding p x‖ < 1 := by
  rw [decompPlace, mem_nonunits_comap, mem_nonunits_unitBall]

/-- The place `decompPlace p` lies over `p` (`p` prime): `‖p‖ = p⁻¹ < 1` in `ℚ̄_p`
(`Padic.norm_p_lt_one`, `PadicAlgCl.norm_extends`). -/
theorem liesOver_decompPlace : LiesOver (decompPlace p) p := by
  show (p : Qbar) ∈ (decompPlace p).nonunits
  rw [mem_nonunits_decompPlace, map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
    PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

/-- **Local to global.** For `σ ∈ G_{ℚ_p}` with `IsLocalArithFrob p σ` (hypothesis `hσ`; `p`
prime), `decomp p σ` is an arithmetic Frobenius (`PkgI4.IsArithFrob`) at the place
`decompPlace p`: it stabilizes the place (`σ` preserves norms, `norm_apply`) and
`decomp p σ x − x^p` is a non-unit for every `x` in the place (`decompEmbedding_decomp`).
(Neukirch, *Algebraic Number Theory*, Ch. II §9, decomposition groups of valuations.) -/
theorem isArithFrob_decomp {σ : GQp p} (hσ : IsLocalArithFrob p σ) :
    IsArithFrob (decomp p σ) (decompPlace p) p := by
  refine ⟨?_, fun x hx => ?_⟩
  · show decomp p σ • decompPlace p = decompPlace p
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, mem_decompPlace, mem_decompPlace,
      AlgEquiv.smul_def, ← map_inv, decompEmbedding_decomp, norm_apply]
  · rw [mem_decompPlace] at hx
    rw [mem_nonunits_decompPlace, map_sub, map_pow, decompEmbedding_decomp]
    exact hσ _ hx

end FrobeniusExistence

/-- **`FrobeniusExists`** (P-Gal). Every prime `p` (hypothesis `p.Prime`) has an arithmetic
Frobenius at some place of `ℚ̄` above it: `decomp p σ` at `decompPlace p` for a local arithmetic
Frobenius `σ ∈ G_{ℚ_p}` (`localFrobeniusExists_holds`, `liesOver_decompPlace`,
`isArithFrob_decomp`). (Neukirch, *Algebraic Number Theory*, Ch. I §9 and Ch. II §9.) -/
theorem frobeniusExists_holds : FrobeniusExists := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hσ⟩ := localFrobeniusExists_holds p
  exact ⟨decompPlace p, decomp p σ, liesOver_decompPlace p, isArithFrob_decomp p hσ⟩

end ZInQ.Manuscript.PoleS12.HRankV1
