import ZInQKernel.Contrib.PAdicHodge.FilZeroHT
import ZInQKernel.Contrib.PAdicHodge.PeriodT
import ZInQKernel.Contrib.PAdicHodge.EmbKSwapC

/-!
# Discharging the period-ring hypotheses

The de Rham functor package and the Kato's-formula packages state their results with two explicit hypotheses
about the period ring: the cyclotomic law `TGalois p` (`σ(t) = χ(σ) t` in `B_dR`) and `BdRInvK p K`
(`B_dR^{G_K} = K` through the Hensel embedding `embK`). Both are theorems on the clean base:

* `tGalois_all : ∀ p, TGalois p` (PROVED, from `tB_galois`);
* `bdRInvK_all : ∀ p K, BdRInvK p K` (PROVED, from `bdRInvK_clean`);
* `finrank_Fil0_of_HT_clean`, `finrank_Fil0_of_HT_two_clean`: `finrank_Fil0_of_HT` and `finrank_Fil0_of_HT_two`
  with both hypotheses discharged (PROVED).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

/-- **The cyclotomic law for `t`**, for every prime (PROVED). -/
theorem tGalois_all : ∀ (p : ℕ) [Fact p.Prime], TGalois p := fun p _ => tB_galois p

/-- **`B_dR^{G_K} = K`**, for every prime and every finite `K/ℚ_p` (PROVED). -/
theorem bdRInvK_all : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K], BdRInvK p K := fun p _ K _ => bdRInvK_clean p K

section Fil0

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {V : TopRep.{u} ℚ_[p] (GK p K)}

/-- `finrank_Fil0_of_HT` with `BdRInvK` and `TGalois` discharged (PROVED). -/
theorem finrank_Fil0_of_HT_clean [FiniteDimensional ℚ_[p] K]
    [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V)
    (deg : Fin (Module.finrank ℚ_[p] V) → ℤ) (φ : Fin (Module.finrank ℚ_[p] V) → V →ₗ[ℚ_[p]] ℂ_[p])
    (hφ : ∀ k, φ k ∈ homHT V (deg k))
    (hd : ∀ (s : Finset (Fin (Module.finrank ℚ_[p] V))) (c : Fin (Module.finrank ℚ_[p] V) → K),
      (∀ j ∈ s, ∀ j' ∈ s, deg j = deg j') →
        ∑ j ∈ s, ((c j : PadicAlgCl p) : ℂ_[p]) • φ j = 0 → ∀ j ∈ s, c j = 0)
    (hdeg : ∀ k, deg k = 0 ∨ deg k = 1) :
    Fil V 1 = ⊥ ∧ Module.finrank ℚ_[p] (Fil V 0) =
      Module.finrank ℚ_[p] K * Fintype.card {k // deg k = 0} :=
  finrank_Fil0_of_HT (bdRInvK_clean p K) (tGalois_all p) hV deg φ hφ hd hdeg

/-- `finrank_Fil0_of_HT_two` with `BdRInvK` and `TGalois` discharged (PROVED): for a two-dimensional de Rham
representation with nonzero Hodge–Tate homomorphisms of degrees `0` and `1`, `Fil¹ = 0` and
`dim Fil⁰ D_dR(V) = [K : ℚ_p]`. -/
theorem finrank_Fil0_of_HT_two_clean [FiniteDimensional ℚ_[p] K]
    [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V) (hdim : Module.finrank ℚ_[p] V = 2)
    {φ₀ φ₁ : V →ₗ[ℚ_[p]] ℂ_[p]} (h₀ : φ₀ ∈ homHT V 0) (h₁ : φ₁ ∈ homHT V 1) (hφ₀ : φ₀ ≠ 0)
    (hφ₁ : φ₁ ≠ 0) :
    Fil V 1 = ⊥ ∧ Module.finrank ℚ_[p] (Fil V 0) = Module.finrank ℚ_[p] K :=
  finrank_Fil0_of_HT_two (bdRInvK_clean p K) (tGalois_all p) hV hdim h₀ h₁ hφ₀ hφ₁

end Fil0

end ZInQ.Contrib.PAdicHodge
