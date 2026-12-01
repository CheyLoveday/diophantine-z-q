import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.MattuckStaged
import ZInQKernel.Contrib.OneProof.Ms2Retained.RiEuler
import ZInQKernel.Contrib.CloudB3RC53.Mattuck.Two
import ZInQKernel.Contrib.CloudB3RC53.Mattuck.Odd

/-!
# The local Kummer count from the tree's Mattuck theorem

Manuscript `diophantine_zq.tex`, the local count of Lemma `ex:limits-residual-bound`
(tex 4551–4556): `#E(K_w)/2E(K_w) = 2^{2+d_w}` with `d_w = [K_w : ℚ₂]` for `w ∣ 2` and `d_w = 0`
otherwise, for an elliptic curve with full rational `2`-torsion (Mattuck).

The tree proves this count (`CloudB3RC53.Mattuck.mattuckTwo_proof` at `w ∣ 2`, `mattuckOdd_proof`
at `w ∤ 2`) for an integral Weierstrass model over the completed ring of integers `𝒪_w`, in the
form `dim_{𝔽₂} E(K_w)/2 = 2 + [K_w : ℚ₂]` (resp. `2`). Here:

* `dbl_eq_lsmul_range`, `natCard_quot_dbl_eq_modN`, `natCard_torsTwo_eq`, `natCard_modN_two`
  (PROVED): the card form of `KummerFree.LocalKummerCount` and the dimension form agree;
* **`localKummerCount_of_integralModel`** (PROVED): `LocalKummerCount (C.baseChange K_w) d_w` for an
  integral model `C` over `𝒪_w` whose base change is elliptic with `#E(K_w)[2] = 4`, at every
  finite place `w` of every number field;
* **`localKummerCount_of_integral`** (PROVED): the same for a Weierstrass curve over `K_w` whose
  five coefficients lie in `𝒪_w`;
* **`localKummerCount_cubicTwist`** (PROVED): the local twist by an integer `z ≠ 0` of
  `y² = x(x − ℓ)(x + 3ℓ)` over a number field (the curve `E_ℓ`) satisfies the local count at every
  place, its coefficients being integers in `z` and `ℓ`;
* `localKummerCount_stagedTwist_mattuck`, `stagedLocalKummerCount_mattuck`,
  **`stagedKummerResidualCount_mattuck`** (PROVED): the staged presentation's local count and the
  tree's named input `StagedKummerResidualCount P`, with no count hypothesis;
* **`riLocalKummerCount_mattuck`** (PROVED): the local count for the retained-ideal presentation,
  the statement of the tree's `riLocalKummerCount_of_silverman` without `SilvermanVII_6_3`.

No count row is used: neither `MilneADT_I_3_3_count` nor `SilvermanVII_6_3`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EM

open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.CoefModules (cubicCurve)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.RankCounts (vP primesAbove placeOf_liesOver finrank_qp
  natCast_mem_asIdeal_iff)
open ZInQ.Contrib.CloudB3RC53.Mattuck (two mattuckTwo_proof mattuckOdd_proof)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (twoDeg twoDeg_of_not_mem
  StagedKummerResidualCount)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount
open ZInQ.Contrib.OneProof.Ms2Retained (riW riH riW_eq_cubic riH_ne_zero)

/-! ### The card form and the dimension form -/

section Forms

variable (G : Type) [AddCommGroup G]

/-- The doubles are the image of multiplication by `2` as a `ℤ`-linear map. Kind: PROVED. -/
theorem dbl_eq_lsmul_range :
    KummerFree.dbl G = ((LinearMap.lsmul ℤ G) ((2 : ℕ) : ℤ)).range.toAddSubgroup := by
  ext y
  simp [KummerFree.dbl, AddMonoidHom.mem_range, LinearMap.mem_range, two_nsmul, two_zsmul]

/-- `#G/2G = #(G ⧸ 2G)` in the `ModN` spelling. Kind: PROVED. -/
theorem natCard_quot_dbl_eq_modN : Nat.card (G ⧸ KummerFree.dbl G) = Nat.card (ModN G 2) :=
  Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq (dbl_eq_lsmul_range G)).toEquiv

/-- `#G[2]` in the two spellings. Kind: PROVED. -/
theorem natCard_torsTwo_eq : Nat.card (torsTwo G) = Nat.card (Submodule.torsionBy ℤ G 2) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun y => by
    simp [torsTwo, Submodule.mem_torsionBy_iff, two_nsmul, two_zsmul])

/-- An `𝔽₂`-space `G/2G` of positive dimension `d` has `2^d` elements. Kind: PROVED. -/
theorem natCard_modN_two {d : ℕ} (h : Module.finrank (ZMod 2) (ModN G 2) = d) (hd : 0 < d) :
    Nat.card (ModN G 2) = 2 ^ d := by
  have : Module.Finite (ZMod 2) (ModN G 2) := Module.finite_of_finrank_pos (h ▸ hd)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), h, Nat.card_zmod]

end Forms

/-! ### The local count -/

open scoped Classical in
/-- **The local Kummer count for an integral model** (tex 4551–4556): at every finite place `w`
of a number field `K`, for a Weierstrass curve `C` over `𝒪_w` whose base change to `K_w` is
elliptic with `#E(K_w)[2] = 4`, `#E(K_w)/2E(K_w) = 2^{2+d_w}`. From the tree's
`mattuckTwo_proof` (`w ∣ 2`) and `mattuckOdd_proof` (`w ∤ 2`). Kind: PROVED. -/
theorem localKummerCount_of_integralModel {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (C : WeierstrassCurve (v.adicCompletionIntegers K))
    [(C.baseChange (v.adicCompletion K)).IsElliptic]
    (h4 : Nat.card (torsTwo (C.baseChange (v.adicCompletion K)).toAffine.Point) = 4) :
    KummerFree.LocalKummerCount (C.baseChange (v.adicCompletion K)) (twoDeg v) := by
  have h4' := (natCard_torsTwo_eq _).symm.trans h4
  unfold KummerFree.LocalKummerCount
  rw [natCard_quot_dbl_eq_modN]
  by_cases h2 : (2 : 𝓞 K) ∈ v.asIdeal
  · have hP : v.asIdeal ∈ primesAbove K 2 :=
      (natCast_mem_asIdeal_iff K Nat.prime_two v).1 (by exact_mod_cast h2)
    have : v.asIdeal.LiesOver (vP two).asIdeal := placeOf_liesOver K two v.asIdeal hP
    have hfr := (mattuckTwo_proof K v C h4').2
    have htd : twoDeg v = v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
      unfold twoDeg
      exact ite_eq_left_of_eq_true _ _ (eq_true h2)
    rw [htd]
    exact natCard_modN_two _ (hfr.trans (congrArg (2 + ·) (finrank_qp K two v))) (by omega)
  · rw [twoDeg_of_not_mem h2]
    exact natCard_modN_two _ (mattuckOdd_proof (𝓞 K) K v C h2 h4').2 (by norm_num)

open scoped Classical in
/-- **The local Kummer count for a curve with integral coefficients** (tex 4551–4556): at every
finite place `w` of a number field `K`, for an elliptic curve `B` over `K_w` with coefficients in
`𝒪_w` and `#B(K_w)[2] = 4`, `#B(K_w)/2B(K_w) = 2^{2+d_w}`. Kind: PROVED. -/
theorem localKummerCount_of_integral {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (B : WeierstrassCurve (v.adicCompletion K)) [B.IsElliptic]
    (h₁ : B.a₁ ∈ v.adicCompletionIntegers K) (h₂ : B.a₂ ∈ v.adicCompletionIntegers K)
    (h₃ : B.a₃ ∈ v.adicCompletionIntegers K) (h₄ : B.a₄ ∈ v.adicCompletionIntegers K)
    (h₆ : B.a₆ ∈ v.adicCompletionIntegers K) (h4 : Nat.card (torsTwo B.toAffine.Point) = 4) :
    KummerFree.LocalKummerCount B (twoDeg v) := by
  let C : WeierstrassCurve (v.adicCompletionIntegers K) :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have e : C.baseChange (v.adicCompletion K) = B := by
    ext <;> rfl
  rw [← e] at h4 ⊢
  have : (C.baseChange (v.adicCompletion K)).IsElliptic := by
    rw [e]
    infer_instance
  exact localKummerCount_of_integralModel v C h4

open scoped Classical in
/-- **The local count for an integer twist of `E_ℓ`** (tex 4551–4556): over a number field `K`,
for `W = y² = x(x − ℓ)(x + 3ℓ)` and an integer `z ≠ 0`, the local twist of `W` by `z` at any place
`w` has `#E^{(z)}(K_w)/2 = 2^{2+d_w}`: its coefficients are integers in `z` and `ℓ` and its
`2`-torsion is rational. Kind: PROVED. -/
theorem localKummerCount_cubicTwist {K : Type} [Field K] [NumberField K] {ℓ : ℕ}
    (hl : (ℓ : K) ≠ 0) (W : WeierstrassCurve K) (hW : W = cubicCurve 0 (ℓ : K) (-3 * (ℓ : K)))
    (z : ℤ) (hz : (z : K) ≠ 0) (w : HeightOneSpectrum (𝓞 K)) :
    KummerFree.LocalKummerCount (localTwist W (z : K) w) (twoDeg w) := by
  set h : K := (z : K) with hhdef
  let ι := algebraMap K (w.adicCompletion K)
  have hι : Function.Injective ι := ι.injective
  have hd : DistinctRoots (ι (h * 0)) (ι (h * (ℓ : K))) (ι (h * (-3 * (ℓ : K)))) := by
    refine ⟨hι.ne ?_, hι.ne ?_, hι.ne ?_⟩
    · rw [mul_zero]
      exact (mul_ne_zero hz hl).symm
    · rw [mul_zero]
      exact (mul_ne_zero hz (mul_ne_zero (by norm_num) hl)).symm
    · intro he
      have : (4 : K) * (h * ℓ) = 0 := by linear_combination he
      exact mul_ne_zero (by norm_num) (mul_ne_zero hz hl) this
  have e1 : (localTwist W h w).a₁ = 0 := by
    simp only [localTwist, twistK]
  have e3 : (localTwist W h w).a₃ = 0 := by
    simp only [localTwist, twistK]
  have e2 : (localTwist W h w).a₂ =
      -(ι (h * 0) + ι (h * (ℓ : K)) + ι (h * (-3 * (ℓ : K)))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₂,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have e4 : (localTwist W h w).a₄ =
      ι (h * 0) * ι (h * (ℓ : K)) + ι (h * 0) * ι (h * (-3 * (ℓ : K))) +
        ι (h * (ℓ : K)) * ι (h * (-3 * (ℓ : K))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₄,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have e6 : (localTwist W h w).a₆ =
      -(ι (h * 0) * ι (h * (ℓ : K)) * ι (h * (-3 * (ℓ : K)))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₆,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have := isElliptic_of_roots _ e1 e3 e2 e4 e6 hd
  have hhO : ι h ∈ w.adicCompletionIntegers K := by
    simp only [ι, hhdef, map_intCast]
    exact intCast_mem _ _
  have hc : ∀ c : ℤ, ι (h * (c : K)) ∈ w.adicCompletionIntegers K := fun c => by
    rw [map_mul]
    exact mul_mem hhO (by rw [map_intCast]; exact intCast_mem _ c)
  have hc0 : ι (h * 0) ∈ w.adicCompletionIntegers K := by
    simp
  have hcl : ι (h * (ℓ : K)) ∈ w.adicCompletionIntegers K := by
    simpa using hc ℓ
  have hc3 : ι (h * (-3 * (ℓ : K))) ∈ w.adicCompletionIntegers K := by
    simpa using hc (-3 * ℓ)
  refine localKummerCount_of_integral w _ ?_ ?_ ?_ ?_ ?_
    (card_torsTwo_eq_four _ e1 e3 e2 e4 e6 hd)
  · rw [e1]
    exact zero_mem _
  · rw [e2]
    exact neg_mem (add_mem (add_mem hc0 hcl) hc3)
  · rw [e3]
    exact zero_mem _
  · rw [e4]
    exact add_mem (add_mem (mul_mem hc0 hcl) (mul_mem hc0 hc3)) (mul_mem hcl hc3)
  · rw [e6]
    exact neg_mem (mul_mem (mul_mem hc0 hcl) hc3)

/-! ### The staged presentation and the retained-ideal presentation -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

section Staged

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family} {x : Addr Fam.b}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- **The local count at every place for the staged twist** (tex 4551–4556), with no count
hypothesis. Kind: PROVED. -/
theorem localKummerCount_stagedTwist_mattuck (P : StagedPresentation C D Fam x Ψ)
    (w : HeightOneSpectrum (𝓞 C.K)) :
    KummerFree.LocalKummerCount (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := Fam) (x := x) (C := C)) w) (twoDeg w) :=
  localKummerCount_cubicTwist (Nat.cast_ne_zero.2 ell_ne_zero) _ stW_eq_cubic (Fam.h x)
    (stH_ne_zero P) w

/-- **`StagedLocalKummerCount P`** (tex 4551–4556), with no count hypothesis. Kind: PROVED. -/
theorem stagedLocalKummerCount_mattuck (P : StagedPresentation C D Fam x Ψ) :
    KummerFree.StagedLocalKummerCount P :=
  fun w _ => localKummerCount_stagedTwist_mattuck P w

/-- **The residual Kummer count of the staged presentation**: the tree's named input
`StagedKummerResidualCount P`, with no count hypothesis. Kind: PROVED. -/
theorem stagedKummerResidualCount_mattuck (P : StagedPresentation C D Fam x Ψ) :
    StagedKummerResidualCount P :=
  KummerFree.stagedKummerResidualCount_of_localCount P (stagedLocalKummerCount_mattuck P)

end Staged

/-- **The local count for the retained-ideal presentation** (tex 4551–4556): the statement of the
tree's `riLocalKummerCount_of_silverman` without `SilvermanVII_6_3`. Kind: PROVED. -/
theorem riLocalKummerCount_mattuck {h k : ℤ} (P : ZInQ.Manuscript.MsEq35.RIPresentation ℓ h k)
    (w : HeightOneSpectrum (𝓞 P.K)) :
    KummerFree.LocalKummerCount (localTwist (riW P) (riH P) w) (twoDeg w) :=
  localKummerCount_cubicTwist (Nat.cast_ne_zero.2 ell_ne_zero) _ (riW_eq_cubic P) h
    (riH_ne_zero P) w

end ZInQ.Contrib.OneProof.Ms7Mx.EM
