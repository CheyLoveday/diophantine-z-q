import ZInQKernel.Contrib.OneProof.GaloisSelmerLevels
import ZInQKernel.Contrib.OneProof.CyclicTwoCoh

/-! # Finiteness of the limits of the local systems

* `finite_sysHv_two`: `lim_n ∏_v H²(G_v, A_n)` is finite, given local duality in degree two at
  every finite place and a uniform bound on `#Hom_{G_v}(A_n, μ)` (in the application,
  `#E(ℚ_v)[2^∞]` through the Weil pairing);
* `finite_sysHR_succ`: `lim_n H^{q+1}(G_ℝ, A_n)` is finite for `G_ℝ` of order two and a uniform
  bound on the `2`-torsion of `A_n` (`#E[2] = 4`), from `#H^{q+1}(G_ℝ, A) ≤ #A[2]`.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

namespace GSTower

variable {D : GSData} (T : GSTower D)

/-- Local equivariant maps `A_n → μ` are killed by `2^k`. -/
lemma homLoc_kill (v : D.ι) (n : ℕ)
    (φ : (pullbackDisc (D.φv v)).obj (T.A n) ⟶ (pullbackDisc (D.φv v)).obj D.μ) :
    (2 ^ T.k n : ℕ) • φ = 0 := by
  have h : (2 ^ T.k n : ℕ) • φ =
      (∑ _i ∈ Finset.range (2 ^ T.k n), 𝟙 ((pullbackDisc (D.φv v)).obj (T.A n))) ≫ φ := by
    rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_const, Finset.card_range]
  rw [h, sum_id_eq_zero (A := (pullbackDisc (D.φv v)).obj (T.A n)) _ (T.hk n), zero_comp]

lemma homLoc_finite (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0})
    (v : D.ι) (n : ℕ) :
    Finite ((pullbackDisc (D.φv v)).obj (T.A n) ⟶ (pullbackDisc (D.φv v)).obj D.μ) := by
  have := (T.hA n).1
  have := μfin (T.k n)
  refine Finite.of_injective
    (fun φ : (pullbackDisc (D.φv v)).obj (T.A n) ⟶ (pullbackDisc (D.φv v)).obj D.μ =>
      fun a : (T.A n).obj.V =>
      (⟨φ.hom.hom.hom a,
          ((map_nsmul φ.hom.hom.hom (2 ^ T.k n) a).symm.trans
            (congrArg φ.hom.hom.hom (T.hk n a))).trans (map_zero _)⟩ :
        {x : D.μ.obj.V // (2 ^ T.k n : ℕ) • x = 0})) ?_
  intro φ ψ h
  apply DiscMod.hom_ext
  intro a
  exact congrArg Subtype.val (congrFun h a)

/-- **The limit of the finite local `H²` is finite.** -/
theorem finite_sysHv_two (h2 : D.FiniteCohLocal)
    (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0}) (hLD : ∀ v, D.LocalDualityH2 v)
    (hB : ∀ v, ∃ B : ℕ, ∀ n,
      Nat.card ((pullbackDisc (D.φv v)).obj (T.A n) ⟶ (pullbackDisc (D.φv v)).obj D.μ) ≤ B) :
    Finite (T.sysHv 2 h2).L := by
  choose B hBv using hB
  have hcard : ∀ n, Nat.card ((T.sysHv 2 h2).X n) ≤ ∏ v, B v := fun n => by
    change Nat.card (∀ v, D.Hv v 2 (T.A n)) ≤ _
    rw [Nat.card_pi]
    refine Finset.prod_le_prod (fun v _ => ?_)
    have e := Equiv.ofBijective _ (hLD v (T.A n) (T.hA n))
    rw [Nat.card_congr e]
    have := T.homLoc_finite μfin v n
    rw [natCard_dual_of_two_pow_nsmul_eq_zero (T.k n) (T.homLoc_kill v n)]
    exact hBv v n
  exact (invLim_finite_of_card_le (T.sysHv 2 h2).fin hcard).1


/-- **The limit of the real `H^{q+1}` is finite.** -/
theorem finite_sysHR_succ [DiscreteTopology D.GR] (h3 : D.FiniteCohReal)
    (hR : Nat.card D.GR = 2) (hB : ∃ B : ℕ, ∀ n, Nat.card {a : (T.A n).obj.V // 2 • a = 0} ≤ B)
    (q : ℕ) : Finite (T.sysHR (q + 1) h3).L := by
  obtain ⟨B, hBn⟩ := hB
  have hcard : ∀ n, Nat.card ((T.sysHR (q + 1) h3).X n) ≤ B := fun n =>
    (ext_succ_card_le_two_torsion hR q ((pullbackDisc D.φR).obj (T.A n)) (T.hA n).1).trans
      (hBn n)
  exact (invLim_finite_of_card_le (T.sysHR (q + 1) h3).fin hcard).1

end GSTower


namespace FinSys

attribute [local instance] FinSys.md

/-- **A limit along "multiplication by `2`" is torsion free.** If there are injective maps
`ι n : X n → X (n+1)` with `ι n (t n y) = 2 • y`, then the limit has no `ℤ₂`-torsion. -/
theorem torsion_eq_bot_of_two (S : FinSys) (ι : ∀ n, S.X n →+ S.X (n + 1))
    (hι : ∀ n, Function.Injective (ι n)) (h : ∀ n (y : S.X (n + 1)), ι n (S.t n y) = 2 • y) :
    Submodule.torsion ℤ_[2] S.L = ⊥ := by
  have two : ∀ x : S.L, (2 : ℕ) • x = 0 → x = 0 := fun x hx => by
    apply Subtype.ext
    funext n
    apply hι n
    change ι n ((x : ∀ n, S.X n) n) = ι n 0
    rw [map_zero, ← invLim_compat x n, h]
    have := congrArg (fun z : S.L => (z : ∀ n, S.X n) (n + 1)) hx
    exact this
  have pow : ∀ m (x : S.L), (2 ^ m : ℕ) • x = 0 → x = 0 := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      apply ih
      apply two
      rw [← mul_nsmul', ← pow_succ']
      exact hx
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := (Submodule.mem_torsion_iff x).mp hx
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  rw [Submonoid.smul_def] at hcx
  obtain ⟨u, hspec⟩ : ∃ u : ℤ_[2]ˣ, c = (u : ℤ_[2]) * (2 : ℤ_[2]) ^ c.valuation :=
    ⟨_, PadicInt.unitCoeff_spec hc0⟩
  have h2 : ((2 ^ c.valuation : ℕ) : ℤ_[2]) • x = 0 := by
    have e : ((2 ^ c.valuation : ℕ) : ℤ_[2]) = ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * c := by
      have hv : (2 : ℤ_[2]) ^ c.valuation = ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * c := by
        calc (2 : ℤ_[2]) ^ c.valuation
            = ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * ((u : ℤ_[2]) * (2 : ℤ_[2]) ^ c.valuation) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * c := by rw [← hspec]
      rw [← hv]
      push_cast
      rfl
    rw [e, mul_smul, hcx, smul_zero]
  rw [Nat.cast_smul_eq_nsmul] at h2
  rw [Submodule.mem_bot]
  exact pow _ x h2

end FinSys

end ZInQ.Contrib.GaloisPT
