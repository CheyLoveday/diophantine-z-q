import ZInQKernel.Contrib.CloudB3E1RingClass.CurveDataExact
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeStaged
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.CompanionInputs

/-!
# The moving primes split in `K`, from the genuine data

Manuscript `diophantine_zq.tex`, tex 3566 ("for split `r`"), 3677 ("Then `r` splits in `K`"),
4066, and the support of tex 4470–4472.

`staged_hh` takes `MovingPrimesSplit Ψ` (every moving prime has at least two places in `K`).
For the genuine moving character over `K = ℚ(s)`, `s² = k`, this follows from the data:

* the moving prime `r_i` is good for the stage inputs (`GoodPrime E s Sexc r_i`): an arithmetic
  Frobenius at `r_i` fixes `s`, and `r_i ∉ Sexc`;
* the excluded set of the genuine construction contains every prime dividing the discriminant of
  `K` (`GenuineDiscExcluded`; the field `hSdisc` of the complete moving data), so `r_i` is
  unramified in `K`;
* a good unramified prime splits (the tree's `exists_split_of_good`), giving two distinct places
  above `r_i`.

Results:

* `two_le_placesOf_of_good` (PROVED): a good prime not dividing the discriminant has at least two
  places in `ℚ(s)`;
* **`movingPrimesSplit_genuine`** (PROVED): `2 ≤ #places above G.r i` for every stage, for a genuine
  moving character with `sqrtD = s` and `GenuineDiscExcluded`;
* **`exists_genuineFamilyMovingCharacter_exactSr_disc`** (PROVED): the curve-specific genuine
  moving character of `exists_genuineFamilyMovingCharacter_exactSr` (same construction) also
  satisfies `GenuineDiscExcluded`;
* **`staged_hh_genuine`**, **`exists_staged_st0_of_pinned_genuine`** (PROVED): `hh` and the starting
  states for a staged presentation over `C = (ℚ(s), S, e)` with `Ψ = G.toFamily`, with the split
  hypothesis discharged.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.WitnessSpec (FrobeniusPlace)
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.ChebFD.C10 (Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel SplitsIn)
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open scoped nonZeroDivisors

/-! ### Good unramified primes have two places -/

/-- **A good prime not dividing the discriminant has at least two places in `ℚ(s)`** (tex 3566).
Kind: PROVED (the tree's `exists_split_of_good`). -/
theorem two_le_placesOf_of_good (s : Qbar) (hK : Module.finrank ℚ (quadField s) = 2)
    {E : WeierstrassCurve ℚ} {Sexc : Finset ℕ} {r : ℕ} (hgood : GoodPrime E s Sexc r)
    (hdisc : ¬ (r : ℤ) ∣ discr (quadField s)) :
    2 ≤ (placesOf (quadField s) (r : ℤ)).ncard := by
  have hr : Fact r.Prime := ⟨hgood.1⟩
  obtain ⟨g, hg, -⟩ := hgood.2.2.2.2
  have v : kummerPlaces r := ⟨g, FrobeniusPlace.ofIsFrobAt hg⟩
  obtain ⟨Q, hne, hmul⟩ := exists_split_of_good s hK hgood hdisc v
  have hmemP : ((r : ℤ) : 𝓞 (quadField s)) ∈ (placeRestrict s v).asIdeal := by
    have : ((r : ℤ) : 𝓞 (quadField s)) ∈ (placeRestrict s v).asIdeal * Q.asIdeal := by
      rw [← hmul]; exact Ideal.mem_span_singleton_self _
    exact (Ideal.mul_le_left : (placeRestrict s v).asIdeal * Q.asIdeal ≤
      (placeRestrict s v).asIdeal) this
  have hmemQ : ((r : ℤ) : 𝓞 (quadField s)) ∈ Q.asIdeal := by
    have : ((r : ℤ) : 𝓞 (quadField s)) ∈ (placeRestrict s v).asIdeal * Q.asIdeal := by
      rw [← hmul]; exact Ideal.mem_span_singleton_self _
    exact (Ideal.mul_le_right : (placeRestrict s v).asIdeal * Q.asIdeal ≤ Q.asIdeal) this
  have hfin : (placesOf (quadField s) (r : ℤ)).Finite := by
    have := finite_setOf_natCast_mem (K := quadField s) hgood.1.ne_zero
    simpa [placesOf] using this
  have hsub : ({placeRestrict s v, Q} : Set (HeightOneSpectrum (𝓞 (quadField s)))) ⊆
      placesOf (quadField s) (r : ℤ) := by
    intro w hw
    rcases hw with rfl | rfl
    · exact hmemP
    · exact hmemQ
  calc 2 = ({placeRestrict s v, Q} : Set (HeightOneSpectrum (𝓞 (quadField s)))).ncard :=
        (Set.ncard_pair (Ne.symm hne)).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

/-- A good prime avoids the primes dividing the discriminant when they are all excluded.
Kind: PROVED. -/
theorem not_dvd_discr_of_good {s : Qbar} {E : WeierstrassCurve ℚ} {Sexc : Finset ℕ} {r : ℕ}
    (hgood : GoodPrime E s Sexc r)
    (hex : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr (quadField s) → q ∈ Sexc) :
    ¬ (r : ℤ) ∣ discr (quadField s) := fun h => hgood.2.2.2.1 (hex r hgood.1 h)

/-- **The excluded primes of the genuine data contain the primes dividing the discriminant**
(tex 3500–3702: the good primes are taken outside the discriminant). Kind: definition (a
proposition about the data). -/
def GenuineDiscExcluded {ℓ : ℕ} {Q : Finset ℕ} (s : Qbar)
    (G : GenuineFamilyMovingCharacter (quadField s) ℓ Q) : Prop :=
  ∀ i (q : ℕ), q.Prime → (q : ℤ) ∣ discr (quadField s) → q ∈ (G.I i).Sexc

/-- **The genuine moving primes split** (tex 3566, 3677): for a genuine moving character over
`ℚ(s)` with stage inputs over `s` whose excluded primes contain the primes dividing the
discriminant, every moving prime has at least two places. Kind: PROVED. -/
theorem movingPrimesSplit_genuine {ℓ : ℕ} {Q : Finset ℕ} (s : Qbar)
    (hK : Module.finrank ℚ (quadField s) = 2) (G : GenuineFamilyMovingCharacter (quadField s) ℓ Q)
    (hsq : ∀ i, (G.I i).sqrtD = s) (hex : GenuineDiscExcluded s G) (i : ℕ) :
    2 ≤ (placesOf (quadField s) ((G.r i : ℕ) : ℤ)).ncard := by
  have hgood : GoodPrime (Ecurve ℓ) s (G.I i).Sexc (G.r i) := by
    have := G.r_good i
    rw [hsq i] at this
    exact this
  exact two_le_placesOf_of_good s hK hgood (not_dvd_discr_of_good hgood (hex i))

/-! ### The genuine construction excludes the discriminant -/

/-- **The curve-specific genuine moving character excludes the discriminant**: the construction of
`exists_genuineFamilyMovingCharacter_exactSr`, from the companion fact alone (no other field of
the steps), with the further conclusion `GenuineDiscExcluded s G` (from the complete moving data's
`hSdisc`). Kind: PROVED. -/
theorem exists_genuineFamilyMovingCharacter_exactSr_disc {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFact D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin) {Q : Finset ℕ} (hQ : Q ⊆ F.Q)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ (s : Qbar) (_ : s ^ 2 = algebraMap ℚ Qbar D.kfin)
      (G : GenuineFamilyMovingCharacter (quadField s) ℓ Q),
      (∀ i, (G.I i).sqrtD = s ∧ (G.I i).D = D.kfin) ∧
      (∀ r, G.C.Sr r = {v | ((max r 1 : ℕ) : 𝓞 (quadField s)) ∈ v.asIdeal}) ∧
      (∀ i, G.C.Sr (G.r i) = placesOf (quadField s) (G.r i : ℤ)) ∧
      GenuineDiscExcluded s G := by
  classical
  obtain ⟨hk0, hksq, hk1, hk3, hkS, hk4, hk2N, -, -⟩ := hcomp
  set N := newformLevel (Ecurve ℓ)
  have hN := twoN_ne_zero hS2N
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qbar D.kfin) (by norm_num : 0 < 2)
  set K := quadField s
  let T2N : Finset ℕ := (2 * N).primeFactors
  let U : Finset ℕ := T2N ∪ F.Q
  have h2T : 2 ∈ T2N := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 N, hN⟩
  have h2U : 2 ∈ U := Finset.mem_union_left _ h2T
  -- every prime of `U` splits in `K`
  have hsplit : ∀ p ∈ U, p.Prime ∧ SplitsIn K p := by
    intro p hpU
    rcases Finset.mem_union.mp hpU with hpT | hpQ
    · obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.mp hpT
      exact ⟨hp, splitsIn_of_squareAt hs hk0 hksq hk4 hp (hk2N p hp hpd)⟩
    · obtain ⟨hp, hp2, hpS, hj, -⟩ := hF p hpQ
      exact ⟨hp, splitsIn_of_squareAt hs hk0 hksq hk4 hp
        (squareAt_of_jacobiSym hp hp2 (fun hd => hpS (hkS p hp hd)) hj)⟩
  have hpair : ∀ x : U, ∃ P Q : HeightOneSpectrum (𝓞 K), P ≠ Q ∧
      P.asIdeal * Q.asIdeal = Ideal.span {((((x : ℕ) : ℤ)) : 𝓞 K)} := fun x =>
    exists_pair_of_splitsIn (hsplit x x.2).1 (hsplit x x.2).2
  choose Pc Qc hneC hmulC using hpair
  let e : U ≃ Fin U.card := U.equivFin
  let p₀ : Fin U.card → ℕ := fun j => (e.symm j : ℕ)
  let P₀ : Fin U.card → HeightOneSpectrum (𝓞 K) := fun j => Pc (e.symm j)
  let Q₀ : Fin U.card → HeightOneSpectrum (𝓞 K) := fun j => Qc (e.symm j)
  have hp₀ : ∀ j, (p₀ j).Prime := fun j => (hsplit _ (e.symm j).2).1
  have hinj₀ : Function.Injective p₀ := fun a b h =>
    e.symm.injective (Subtype.ext h)
  let act₀ : Fin U.card → Prop := fun j => p₀ j ∈ F.Q
  let over2N₀ : Fin U.card → Prop := fun j => p₀ j ∈ T2N
  have hdis : ∀ j, act₀ j → ¬ over2N₀ j := by
    intro j hQj hTj
    obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.mp hTj
    exact (hF _ hQj).2.2.1 (hS2N _ hp hpd)
  have hodd2 : ∀ j, act₀ j → p₀ j ≠ 2 := fun j hj => (hF _ hj).2.1
  have hsD : s ^ 2 = algebraMap ℚ Qbar ((D.kfin : ℤ) : ℚ) := hs
  obtain ⟨S₁, C, I0, hpre, -, hlab, -, -, hDk, hSr⟩ :=
    exists_genuineMovingComplete_Sr (Ecurve ℓ) 0 hsD (by exact_mod_cast hk0)
      (no_sqrt_neg_one_k hs hk0 hksq hk1) (no_cube_root_k hs hk0 hksq hk3) P₀ Q₀ p₀ hp₀ hinj₀
      (fun j => hneC _) (fun j => hmulC _) act₀ over2N₀ hdis hodd2 ∅ ∅ ∅ (Pc ⟨2, h2U⟩)
  let I : ∀ i, GenuineMovingInputs (Ecurve ℓ) (2 * i) C := fun i => (I0.changeN (2 * i)).toInputs
  have hIact : ∀ i j, (I i).act j ↔ I0.act j := fun _ _ => Iff.rfl
  have hIover : ∀ i j, (I i).over2N j ↔ I0.over2N j := fun _ _ => Iff.rfl
  let idx : ℕ → Fin U.card := fun q => if h : q ∈ U then e ⟨q, h⟩ else e ⟨2, h2U⟩
  have hidx : ∀ q (h : q ∈ U), p₀ (idx q) = q := by
    intro q h
    simp only [idx, h, ↓reduceDIte, p₀, Equiv.symm_apply_apply]
  let o : ℕ → Fin (U.card + S₁) := fun q => Fin.castAdd S₁ (idx q)
  have hQU : ∀ q ∈ Q, q ∈ U := fun q hq => Finset.mem_union_right _ (hQ hq)
  have act_o : ∀ i, ∀ q ∈ Q, (I i).act (o q) := by
    intro i q hq
    rw [hIact]
    refine ((hlab (idx q)).1).mpr ?_
    change p₀ (idx q) ∈ F.Q
    rw [hidx q (hQU q hq)]
    exact hQ hq
  have p_o : ∀ q ∈ Q, C.p (o q) = q := by
    intro q hq
    rw [(hpre (idx q)).2.2, hidx q (hQU q hq)]
  have over2N : ∀ i, ∀ v ∈ placesTwoN K ℓ, ∃ j, (I i).over2N j ∧ (v = C.𝔭 j ∨ v = C.𝔭bar j) := by
    intro i v hv
    obtain ⟨p, hp, hpd, hpv⟩ := exists_prime_dvd_of_mem v hN hv
    have hpT : p ∈ T2N := Nat.mem_primeFactors.mpr ⟨hp, hpd, hN⟩
    have hpU : p ∈ U := Finset.mem_union_left _ hpT
    refine ⟨Fin.castAdd S₁ (idx p), ?_, ?_⟩
    · rw [hIover]
      refine ((hlab (idx p)).2).mpr ?_
      change p₀ (idx p) ∈ T2N
      rw [hidx p hpU]; exact hpT
    · rw [(hpre (idx p)).1, (hpre (idx p)).2.1]
      have hw : (((p₀ (idx p) : ℤ)) : 𝓞 K) ∈ v.asIdeal := by
        rw [hidx p hpU, Int.cast_natCast]; exact hpv
      exact eq_or_eq_of_mem_split (hmulC _) hw
  have Sr_finite : ∀ r, (C.Sr r).Finite := by
    intro r
    rw [hSr r, Set.empty_union]
    exact finite_setOf_natCast_mem (by omega)
  refine ⟨s, hs, GenuineFamilyMovingCharacter.ofInputs C I o act_o p_o over2N Sr_finite hS hcm hℓ
    hT, fun i => ⟨rfl, hDk⟩, fun r => by
      change C.Sr r = _
      rw [hSr r, Set.empty_union], fun i => ?_, fun i q hq hqd => I0.hSdisc q hq hqd⟩
  change C.Sr _ = _
  set G := GenuineFamilyMovingCharacter.ofInputs C I o act_o p_o over2N Sr_finite hS hcm hℓ hT
  have hr1 : max (G.r i) 1 = G.r i := max_eq_left (G.r_prime i).one_lt.le
  rw [hSr, Set.empty_union, hr1]
  ext v
  simp only [placesOf, Set.mem_ofPred_eq, Int.cast_natCast]


/-! ### The shape input `hh` for the genuine moving character -/

section Staged

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {D : RCData ℓ} {Fam : Family} {x : Addr Fam.b}
  {s : Qbar} {S : Set (HeightOneSpectrum (𝓞 (quadField s)))}
  {e : AlgebraicClosure (quadField s) ≃ₐ[ℚ] ZInQ.Manuscript.RC.PrintsArith.Qbar}
  [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion (quadField s) S
    ((Ecurve ℓ).baseChange (quadField s))]
  (G : GenuineFamilyMovingCharacter (quadField s) ℓ Fam.Q)
  (P : StagedPresentation (TateCoef.mk (quadField s) S e) D Fam x G.toFamily)

omit [(Ecurve ℓ).IsElliptic] in
include P in
/-- **The moving primes of the genuine character split** (`MovingPrimesSplit G.toFamily`).
Kind: PROVED. -/
theorem movingPrimesSplit_toFamily (hk0 : D.kfin < 0) (hsq : ∀ i, (G.I i).sqrtD = s)
    (hex : GenuineDiscExcluded s G) :
    MovingPrimesSplit (C := TateCoef.mk (quadField s) S e) G.toFamily :=
  fun i => movingPrimesSplit_genuine s (staged_finrank_eq_two P hk0) G hsq hex i

/-- **`h⁰ < h¹` along `U` for the genuine moving character** (`hh` of
`exists_staged_st0_of_pinned`, the tree's `StageH0LtH1`; tex 4391–4406, 4519–4575), with the split
hypothesis discharged from the genuine data. Kind: PROVED from the prints,
`StagedKummerResidualCount P`, `sqrtD = s` and `GenuineDiscExcluded s G`. -/
theorem staged_hh_genuine (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 (quadField s)))} (hpin : StagedSupportPinned P S₁)
    (hK : StagedKummerResidualCount P) (hsq : ∀ i, (G.I i).sqrtD = s)
    (hex : GenuineDiscExcluded s G)
    (Gs : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ n ∈ Gs, 0 < n)
    (hGs : ∀ᶠ n in (U : Filter ℕ), n ∈ Gs) :
    ∀ᶠ n in (U : Filter ℕ),
      resRk (fun n => stagedCx P n ∅) n 0 < resRk (fun n => stagedCx P n ∅) n 1 :=
  staged_hh P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin hK
    (movingPrimesSplit_toFamily G P hk0 hsq hex) Gs U hpos hGs

/-- **Initial states of one shape for `C_∅`, genuine moving character** (tex 4391–4406,
4519–4575): `exists_staged_st0_of_pinned` with `heul` and `hh` discharged, for a staged
presentation over `C = (ℚ(s), S, e)` with `Ψ = G.toFamily`. Kind: PROVED from the prints,
flatness, `StagedKummerResidualCount P`, `sqrtD = s` and `GenuineDiscExcluded s G` (the last two
hold for the curve-specific character, `exists_genuineFamilyMovingCharacter_exactSr_disc`). -/
theorem exists_staged_st0_of_pinned_genuine (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 (quadField s)))} (hpin : StagedSupportPinned P S₁)
    (hK : StagedKummerResidualCount P) (hsq : ∀ i, (G.I i).sqrtD = s)
    (hex : GenuineDiscExcluded s G)
    (Gs : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ n ∈ Gs, 0 < n)
    (hGs : ∀ᶠ n in (U : Filter ℕ), n ∈ Gs)
    (hflat : ∀ n [NeZero n], n ∈ Gs → ∀ m, Module.Flat (StageRing n) ((stagedCx P n ∅).X m))
    (z : ∀ n, (stagedCx P n ∅).X 1) (hz : ∀ n, (stagedCx P n ∅).d 1 2 rfl (z n) = 0)
    (lam : ∀ n, (stagedCx P n ∅).X 2 →ₗ[StageRing n] StageRing n)
    (hlam : ∀ n, lam n ∘ₗ (stagedCx P n ∅).d 1 2 rfl = 0) :
    ∃ m0 m1 m2 : ℕ, ∀ᶠ n in (U : Filter ℕ), n ∈ Gs ∧
      Nonempty (CMState m0 m1 m2 (stagedCx P n ∅) 0) :=
  exists_staged_st0_of_pinned_counts P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin hK
    (movingPrimesSplit_toFamily G P hk0 hsq hex) Gs U hpos hGs hflat z hz lam hlam

end Staged

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape
