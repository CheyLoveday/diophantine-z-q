import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3Anchor
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwistPointCount
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPointCountBounds

/-!
# App E, lane (d): the `L`-function identity as one named input, with its Euler factor `P > 0`

`k3Value_eq_of_kato_anchor` takes `hLfun : L_S(f, χ_h, 1) = L(E^h, 1) · P` with `P ∈ ℚ`. This file
fixes `P` explicitly as the product of the local factors at the primes of `S`:
`P = eulerAtS W_h S = ∏_{p ∈ S} N_p(W_h) / p`, where `N_p(W_h)` (`ellReductionCount`) counts the points of
the reduction of an integral model `W_h` of `E^h` modulo `p` (point at infinity included; for a model
minimal at `p` this is `#Ẽ^h_ns(𝔽_p)`, so `N_p / p = L_p(E^h, 1)^{-1}` at good, multiplicative and
additive primes alike). It proves `P > 0` (`eulerAtS_pos`, from the point at infinity), and packages
`hLfun` as the single named input `KatoLFunIdentity`.

Classification of `KatoLFunIdentity` (OPEN, one named input): it combines
* the modularity identity `L(E, s) = L(f, s)` (Breuil–Conrad–Diamond–Taylor; lane (a)'s quotation),
  applied to `E` and `E^h`;
* the twist relation of the Frobenius traces `a_p(E^h) = χ_h(p) a_p(E)` at good primes, which is native
  (`natCard_point_ecurveTwist`);
* the Euler factors at `S = prime(2Nd)` (finite bookkeeping), the model `W_h` being minimal at the
  primes of `S`;
* the identity theorem for the analytic continuation at `s = 1`, which is the only unformalized
  ingredient.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular TensorProduct

/-- **The Euler factors at `S`**: `∏_{p ∈ S} N_p(W) / p`. -/
def eulerAtS (W : WeierstrassCurve ℤ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, ((ellReductionCount W p : ℚ) / p)

/-- **The Euler factors at a set of primes are positive** (PROVED: every count includes the point
at infinity). -/
theorem eulerAtS_pos (W : WeierstrassCurve ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < eulerAtS W S := by
  unfold eulerAtS
  apply Finset.prod_pos
  intro p hp
  have _inst : Fact p.Prime := ⟨hS p hp⟩
  have hN : 0 < ellReductionCount W p := natCard_point_pos W
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (hS p hp).pos
  exact div_pos (by exact_mod_cast hN) hp0

/-- `v₂ p ≤ 1` for a prime `p`. -/
theorem padicValNat_two_prime_le_one (p : ℕ) (hp : p.Prime) : padicValNat 2 p ≤ 1 := by
  have _inst : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2; simp
  · rw [padicValNat_primes (p := 2) (q := p) (fun h => hp2 h.symm)]
    exact zero_le_one

/-- **The `2`-adic valuation of the Euler factors at `S` is bounded uniformly in `h`** (PROVED). For
the twist model `W_h = ⟨0, 2ℓh, 0, −3ℓ²h², 0⟩` and a set of primes `S` each of which lies in a fixed
finite set `S_fix` or divides `h`, `|v₂ (eulerAtS W_h S)| ≤ Σ_{p ∈ S_fix} (log₂(p² + 1) + 1)`. At
`p ∣ h` the local factor is `p/p = 1` (`natCard_point_ecurveTwist_of_dvd`); at the remaining primes
`0 ≤ v₂ N_p ≤ log₂(p² + 1)` (`padicValNat_two_card_le`) and `v₂ p ≤ 1`. -/
theorem abs_padicValRat_eulerAtS_le (ℓ : ℕ) (h : ℤ) (S Sfix : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hcover : ∀ p ∈ S, p ∈ Sfix ∨ (p : ℤ) ∣ h) :
    |padicValRat 2 (eulerAtS (⟨0, 2 * ℓ * h, 0, -3 * ℓ ^ 2 * h ^ 2, 0⟩ : WeierstrassCurve ℤ) S)| ≤
      ∑ p ∈ Sfix, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) := by
  set Wh : WeierstrassCurve ℤ := ⟨0, 2 * ℓ * h, 0, -3 * ℓ ^ 2 * h ^ 2, 0⟩ with hWh
  -- each local factor is nonzero
  have hne : ∀ p ∈ S, (((ellReductionCount Wh p : ℚ) / p : ℚ) : ℚ_[2]) ≠ 0 := by
    intro p hp
    have _inst : Fact p.Prime := ⟨hS p hp⟩
    have hN : 0 < ellReductionCount Wh p := natCard_point_pos Wh
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (hS p hp).pos
    exact_mod_cast (div_pos (by exact_mod_cast hN) hp0).ne'
  -- the valuation of the product is the sum of the valuations
  have hsum : padicValRat 2 (eulerAtS Wh S) =
      ∑ p ∈ S, ((padicValNat 2 (ellReductionCount Wh p) : ℤ) - padicValNat 2 p) := by
    rw [← Padic.valuation_ratCast, eulerAtS, Rat.cast_prod, valuation_prod S _ hne]
    refine Finset.sum_congr rfl fun p hp => ?_
    have _inst : Fact p.Prime := ⟨hS p hp⟩
    have hN : 0 < ellReductionCount Wh p := natCard_point_pos Wh
    rw [Padic.valuation_ratCast, padicValRat.div (by exact_mod_cast hN.ne')
      (by exact_mod_cast (hS p hp).ne_zero), padicValRat.of_nat, padicValRat.of_nat]
  rw [hsum]
  -- the terms at primes dividing `h` vanish; the others are bounded
  have hterm : ∀ p ∈ S, |((padicValNat 2 (ellReductionCount Wh p) : ℤ) - padicValNat 2 p)| ≤
      if p ∈ Sfix then ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) else 0 := by
    intro p hp
    have _inst : Fact p.Prime := ⟨hS p hp⟩
    have h1 : padicValNat 2 (ellReductionCount Wh p) ≤ Nat.log 2 (p ^ 2 + 1) :=
      padicValNat_two_card_le Wh p
    have h2 : padicValNat 2 p ≤ 1 := padicValNat_two_prime_le_one p (hS p hp)
    by_cases hdiv : (p : ℤ) ∣ h
    · have hcount : ellReductionCount Wh p = p := natCard_point_ecurveTwist_of_dvd ℓ h p hdiv
      rw [hcount, sub_self, abs_zero]
      split_ifs <;> omega
    · have hfix : p ∈ Sfix := (hcover p hp).resolve_right hdiv
      rw [show (if p ∈ Sfix then ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) else 0) =
          (Nat.log 2 (p ^ 2 + 1) : ℤ) + 1 from by simp [hfix], abs_le]
      constructor <;> omega
  calc |∑ p ∈ S, ((padicValNat 2 (ellReductionCount Wh p) : ℤ) - padicValNat 2 p)|
      ≤ ∑ p ∈ S, |((padicValNat 2 (ellReductionCount Wh p) : ℤ) - padicValNat 2 p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (if p ∈ Sfix then ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ p ∈ S ∩ Sfix, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) := by
        rw [Finset.sum_ite_mem]
    _ ≤ ∑ p ∈ Sfix, ((Nat.log 2 (p ^ 2 + 1) : ℤ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ => by positivity)

section System

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The `L`-function identity** (OPEN, one named input; see the module docstring): Kato's
`S`-truncated twisted value is `L(E^h, 1)` times the Euler factors at `S`,
`L_S(f, χ_h, 1) = L(E^h, 1) · ∏_{p ∈ S} N_p(W_h)/p`. -/
def KatoLFunIdentity (Z : KatoZetaSystem W M) (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D)
    (F1 : ℂ) (Wh : WeierstrassCurve ℤ) : Prop :=
  Z.LS S D χ = F1 * ((eulerAtS Wh S : ℚ) : ℂ)

/-- **The value identity behind (K3)**, with `hLval` reduced to the anchor, `KatoPeriodCompat`-type
period comparison and the named `L`-function identity, and with the Euler factor `P = eulerAtS W_h S`
positive (PROVED). -/
theorem k3Value_eq_of_kato_lfun (Z : KatoZetaSystem W M) (h97 : KatoThm9_7 Z) (h66 : KatoThm6_6 Z)
    (D : ℕ) [NeZero D] (c d : ℤ) (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χℚ : (ZMod D)ˣ → ℚ) (hχ : ∀ b : (ZMod D)ˣ, χ b = (χℚ b : ℂ))
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (h : ℤ) (hh : h ≠ 0) (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (hs2 : s ^ 2 = (h : CyclotomicField D ℚ))
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (χ (-1)) (Z.perf Z.f₀) = Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] Z.δ ξ) = (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (hΩ : Z.Ωper σ ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst : ℚ) (F1 : ℂ) (ΩL : ℝ) (hΩL : ΩL ≠ 0) (Wh : WeierstrassCurve ℤ) (r : ℚ) (hr : r ≠ 0)
    (hanchor : ((Lst : ℚ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F1 / (ΩL : ℂ))
    (hLfun : KatoLFunIdentity Z S D χ F1 Wh)
    (hperL : Z.Ωper σ = (r : ℂ) * (ΩL : ℂ) * (if 0 < h then 1 else Complex.I))
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (κ : ℚ_[2])
    (hcor : κ • ((1 : ℚ_[2]) ⊗ₜ[ℚ] (Z.f₀ ⊗ₜ[ℚ] s)) =
      ∑ b : (ZMod D)ˣ, χℚ b • (LinearMap.lTensor ℚ_[2]
        (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap)) (Z.expStarF D (Z.zloc D c d ξ S)))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    0 < eulerAtS Wh S ∧ ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      x = k3Value cE FE0 unused N sF bε (eulerAtS Wh S / (r * ε)) Lst h :=
  ⟨eulerAtS_pos Wh S hS.2.1,
    k3Value_eq_of_kato_anchor Z h97 h66 D c d ξ S hS h2S hcdS hcd6 hdN hcN hdN' χ χℚ hχ ι hι h hh s hs
      hs2 σ bε hper hδ heB hΩ sF hsF Lst F1 ΩL hΩL (eulerAtS Wh S) r hr hanchor hLfun hperL x cE FE0
      unused N κ hcor hE1⟩

end System

end ZInQ.Manuscript.RC.Even.ExpStar
