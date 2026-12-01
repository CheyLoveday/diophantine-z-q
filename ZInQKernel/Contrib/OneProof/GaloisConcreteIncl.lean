import ZInQKernel.Contrib.OneProof.GaloisConcreteGS
import ZInQKernel.Contrib.OneProof.GaloisTorsionH1

/-! # Inclusion data for the concrete tower `n ↦ E[2ⁿ](K_S)`

Let `E/ℚ` be an elliptic curve, `S` a finite set of primes and `A n = E[2ⁿ](K_S)` the tower over
`G_S = Gal(K_S/ℚ)` with transitions `u n : A (n+1) → A n`, `P ↦ 2P` (`gsTowerS`). With the
inclusions `i n : E[2ⁿ] ⊆ E[2ⁿ⁺¹]` (`towerI`) we verify the conditions of `GSTower.TowerIncl`:

* the composite of the transitions `π n k : A (k+n) → A k` is `P ↦ 2ⁿP` (`gsTowerS_pr_eq_uIter`,
  `coe_gsTowerS_down_apply`), and the composite of the inclusions `A n → A m` is the inclusion
  `E[2ⁿ] ⊆ E[2ᵐ]` (`gsTowerS_upOf_towerI`);
* `i (n+1) ≫ u (n+1) = u n ≫ i n`: the inclusions commute with multiplication by `2`
  (`towerU_towerI_comm`);
* `u n` followed by `i n` is `P ↦ 2P` on `A (n+1)` (`towerU_comp_towerI`);
* `0 → E[2ⁿ] → E[2ᵏ⁺ⁿ] →(2ⁿ) E[2ᵏ] → 0` is short exact: the inclusion is injective, the kernel of
  multiplication by `2ⁿ` on `E[2ᵏ⁺ⁿ]` is `E[2ⁿ]` (`ker_uIter`), and, under the hypotheses of
  Milne's Proposition 8.1 (all `2`-power torsion of `E(ℚ̄)` is defined over `K_S`),
  multiplication by `2ⁿ` maps `E[2ᵏ⁺ⁿ](K_S)` onto `E[2ᵏ](K_S)` (`uIter_surjective`).

Short exactness in `DiscMod G_S` is checked on the underlying abelian groups, since the forgetful
functor to abelian groups is faithful and preserves homology (`discMod_mono_of_injective`,
`discMod_epi_of_surjective`, `discMod_exact_of_apply`). The result is `towerIncl_S`.
-/

open CategoryTheory Limits WeierstrassCurve ZInQ.Manuscript.RC.Even ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent Abelian

noncomputable section

namespace ZInQ.Contrib.GaloisPT

variable (S : Finset ℕ)

section Incl

attribute [local instance] ksDecEq

variable (E : WeierstrassCurve ℚ)

/-- **`u n` followed by `i n` is multiplication by `2`** on `A (n+1) = E[2ⁿ⁺¹](K_S)`: a point
`P` goes to `2P ∈ E[2ⁿ]` and then, unchanged, back into `E[2ⁿ⁺¹]`. -/
theorem towerU_comp_towerI (n : ℕ) :
    towerU S E n ≫ towerI S E n = (2 : ℕ) • 𝟙 (towerA S E (n + 1)) := by
  rw [two_nsmul]
  apply tower_hom_ext S E
  intro P
  change (2 : ℤ) • (P : ellPoints E (KS S)) = (P : ellPoints E (KS S)) + (P : ellPoints E (KS S))
  exact two_zsmul _

variable [E.IsElliptic]
  (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-- **The composite transition `π n k : A (k+n) → A k` of `gsTowerS` is `uIter n k`**, i.e.
multiplication by `2ⁿ` (`coe_uIter_apply`). By induction on `n`, from `down_succ`. -/
theorem gsTowerS_pr_eq_uIter (n k : ℕ) :
    (gsTowerS S E invv invR).pr n k = uIter S E n k := by
  induction n with
  | zero => exact (gsTowerS S E invv invR).down_self k _
  | succ n ih =>
    change (gsTowerS S E invv invR).down k (Nat.le_add_right k (n + 1)) =
      towerU S E (k + n) ≫ uIter S E n k
    rw [(gsTowerS S E invv invR).down_succ (Nat.le_add_right k n) _, ← ih]
    rfl

/-- **The composite transition `A m → A n` of `gsTowerS` (for `n ≤ m`) is multiplication by
`2^(m-n)`** on underlying points. -/
theorem coe_gsTowerS_down_apply (n m : ℕ) (h : n ≤ m) (P : ellTorsion E (KS S) m) :
    (towerMap S E ((gsTowerS S E invv invR).down n h) P : ellPoints E (KS S)) =
      ((2 ^ (m - n) : ℕ) : ℤ) • (P : ellPoints E (KS S)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (gsTowerS S E invv invR).down n h = uIter S E d n :=
    gsTowerS_pr_eq_uIter S E invv invR d n
  rw [e, coe_uIter_apply, Nat.add_sub_cancel_left]

/-- **The composite of the inclusions `towerI`, `A n → A m` (for `n ≤ m`), is the inclusion
`E[2ⁿ] ⊆ E[2ᵐ]`** (`towerInclLe`). By induction on `m`, from `upOf_succ`; both sides are the
identity on underlying points. -/
theorem gsTowerS_upOf_towerI (n : ℕ) : ∀ (m : ℕ) (h : n ≤ m),
    (gsTowerS S E invv invR).upOf (towerI S E) n h = towerInclLe S E h := by
  intro m h
  induction m, h using Nat.le_induction with
  | base =>
    exact ((gsTowerS S E invv invR).upOf_self (towerI S E) n _).trans
      (tower_hom_ext S E fun _ => rfl)
  | succ m hm ih =>
    refine ((gsTowerS S E invv invR).upOf_succ (towerI S E) hm _).trans ?_
    refine (congrArg (fun f : towerA S E n ⟶ towerA S E m => f ≫ towerI S E m) ih).trans ?_
    exact tower_hom_ext S E fun _ => rfl

/-- The composite `A n → A (k+n) → A k` (inclusion, then multiplication by `2ⁿ`) vanishes:
`E[2ⁿ]` is killed by `2ⁿ`. -/
theorem gsTowerS_upOf_pr_eq_zero (n k : ℕ) :
    (gsTowerS S E invv invR).upOf (towerI S E) n (Nat.le_add_left n k) ≫
      (gsTowerS S E invv invR).pr n k = 0 := by
  rw [gsTowerS_upOf_towerI, gsTowerS_pr_eq_uIter]
  have hker : ∀ P : ellTorsion E (KS S) n,
      towerMap S E (uIter S E n k) (towerMap S E (towerInclLe S E (Nat.le_add_left n k)) P) = 0 :=
    fun P => by
      have hP : towerMap S E (towerInclLe S E (Nat.le_add_left n k)) P ∈
          (towerMap S E (towerInclLe S E (Nat.le_add_left n k))).range := ⟨P, rfl⟩
      rw [← ker_uIter] at hP
      exact hP
  ext P
  exact hker P

section Hyp

variable (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)

/-- **Inclusion data for the tower `n ↦ E[2ⁿ](K_S)`** (under the hypotheses of Milne's
Proposition 8.1): the inclusions `i n = towerI n : E[2ⁿ] ⊆ E[2ⁿ⁺¹]` commute with multiplication
by `2`, `u n ≫ i n = 2 • 𝟙`, and `0 → E[2ⁿ] → E[2ᵏ⁺ⁿ] →(2ⁿ) E[2ᵏ] → 0` is short exact for all
`n, k` (injectivity of the inclusion, `ker_uIter`, `uIter_surjective`). -/
def towerIncl_S : (gsTowerS S E invv invR).TowerIncl where
  i := towerI S E
  comm n := (towerU_towerI_comm S E n).symm
  mul_two n := towerU_comp_towerI S E n
  zero n k := gsTowerS_upOf_pr_eq_zero S E invv invR n k
  shortExact n k :=
    { exact := discMod_exact_of_apply fun x hx => by
        have e := gsTowerS_pr_eq_uIter S E invv invR n k
        have hx0 : towerMap S E (uIter S E n k) x = 0 := by
          rw [← e]
          exact hx
        have hx' : x ∈ (towerMap S E (uIter S E n k)).ker := hx0
        rw [ker_uIter] at hx'
        obtain ⟨y, hy⟩ := hx'
        refine ⟨y, ?_⟩
        change towerMap S E ((gsTowerS S E invv invR).upOf (towerI S E) n
          (Nat.le_add_left n k)) y = x
        rw [gsTowerS_upOf_towerI]
        exact hy
      mono_f := discMod_mono_of_injective _ (by
        change Function.Injective (towerMap S E ((gsTowerS S E invv invR).upOf (towerI S E) n
          (Nat.le_add_left n k)))
        rw [gsTowerS_upOf_towerI]
        exact towerInclLe_injective S E _)
      epi_g := discMod_epi_of_surjective _ (by
        change Function.Surjective (towerMap S E ((gsTowerS S E invv invR).pr n k))
        rw [gsTowerS_pr_eq_uIter]
        exact uIter_surjective S E hM W hW h2 hgood n k) }

/-- The inclusions of `towerIncl_S` are the maps `towerI`. -/
theorem towerIncl_S_i :
    (towerIncl_S S E invv invR hM W hW h2 hgood).i = towerI S E := rfl

end Hyp

end Incl

end ZInQ.Contrib.GaloisPT
