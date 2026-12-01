import ZInQKernel.Contrib.OneProof.Ms3AppE.SelConeHead

/-!
# `H¹(ℚ_S, T)` has rank one at corank zero: Tate's global Euler characteristic

Manuscript App. E, tex 7740–7745 and 7777 (with 7575–7576): the positive-cone computation uses
that, at corank zero, global `H¹` has `ℤ₂`-rank one (`H¹_glob/tors ≅ ℤ₂`), so that `H¹(C_h⁺)`,
an extension of a finite-index subgroup of `H¹_glob` by `T⁺ ≅ ℤ₂`, has rank two. The rank comes
from Tate's global Euler characteristic formula together with the finiteness of `H²_glob`
(tex 7713).

## The printed leaf

* `MilneADT_I_5_1_rat` — PRINT: Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I,
  Thm. 5.1 (Tate's global Euler–Poincaré characteristic), for `K = ℚ`. UNREAD.

## The isolated gap

* `EulerCharLimitRank E fam hN x` — the passage from the Euler characteristic of the finite
  modules `M_i = T/2^i` to the `ℤ₂`-ranks of `H¹_glob = lim_i H¹(G_S, M_i)` and
  `H²_glob = lim_i H²(G_S, M_i)`: if the Euler characteristic formula holds at every precision,
  then `H^q_glob/tors ≅ ℤ₂^{r_q}` for `q = 1, 2` with `r₁ = r₂ + 1`. See its docstring.

## PROVED

* `eulerIdentity_of_print` — the formula at every precision `i`, from the print;
* `hGlob_one_rankOne` — `H¹_glob/tors ≃+ ℤ₂` from the print, the gap and the finiteness of
  `H²_glob`;
* `hGlob_one_rankOne_of_head` — the same with the finiteness of `H²_glob` supplied by the Selmer
  half of the cone sequence at corank zero (`finite_HGlob_two_of_head`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.AppEK1

/-! ### The printed leaf -/

/-- **PRINT — Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Ch. I, Theorem 5.1 (Tate's
global Euler–Poincaré characteristic), for `K = ℚ`.** UNREAD (no lawful copy was consulted; the
statement below is the theorem as it is usually quoted).

Milne: let `S` be a finite set of primes of the number field `K` containing the archimedean
primes, and `M` a finite `G_S`-module whose order is a unit in `R_{K,S}`. Then
`χ(G_S, M) = [H⁰(G_S,M)][H²(G_S,M)]/[H¹(G_S,M)] = ∏_{v archimedean} [H⁰(G_v, M)] / |[M]|_v`.

Specialization: `K = ℚ`, with exactly one archimedean place, which is real, so
`|[M]|_∞ = [M]` and the right side is `[H⁰(G_ℝ, M)]/[M]`; the formula is stated with the
denominators cleared. `G_S = GKS ℚ S` (the archimedean place is always allowed to ramify in the
tree's `G_{ℚ,S}`), `G_ℝ` acts through `realLocMap S` and `H⁰(G_ℝ, M)` is the degree-zero
cohomology of the real cochains `KR S M`; `H^r` is the tree's continuous cochain cohomology.
"The order of `M` is a unit in `R_{K,S}`" is read as in `MilneADTI415All`: every prime dividing
`[M]` lies below a place of `S`. -/
def MilneADT_I_5_1_rat : Prop :=
  ∀ (S : Set (HeightOneSpectrum (𝓞 ℚ))), S.Finite →
    ∀ (M : Type) [AddCommGroup M] [DistribMulAction (GKS ℚ S) M] [TopologicalSpace M]
      [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (GKS ℚ S) M], Finite M →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card M → ∃ v ∈ S, (p : 𝓞 ℚ) ∈ v.asIdeal) →
        Nat.card (contCohomology ℤ (GKS ℚ S) M 0) * Nat.card (contCohomology ℤ (GKS ℚ S) M 2) *
            Nat.card M =
          Nat.card (contCohomology ℤ (GKS ℚ S) M 1) * Nat.card ((KR S M).homology 0)

/-! ### The Euler characteristic at every precision -/

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **Tate's formula for `M_i = T/2^i`** (the central module at precision `2^i`):
`[H⁰(G_S,M_i)][H²(G_S,M_i)][M_i] = [H¹(G_S,M_i)][H⁰(G_ℝ,M_i)]`. -/
def EulerIdentityAt (i : ℕ) : Prop :=
  Nat.card ((primTower E fam hN x).H 0 0 i) * Nat.card ((primTower E fam hN x).H 2 0 i) *
      Nat.card ((primTower E fam hN x).M 0 i) =
    Nat.card ((primTower E fam hN x).H 1 0 i) *
      Nat.card ((KR (familyPlaces fam) ((primTower E fam hN x).M 0 i)).homology 0)

/-- **The formula holds at every precision**, from the printed leaf: `M_i` is finite, and its
order is a power of two while `S` contains the place above two. PROVED. -/
theorem eulerIdentity_of_print [E.IsElliptic] (hP : MilneADT_I_5_1_rat) (i : ℕ) :
    EulerIdentityAt E fam hN x i :=
  hP (familyPlaces fam) (finite_familyPlaces fam) (posCM E fam hN x i) (finite_CM E fam hN x i)
    (fun p hp hd => by
      rw [prime_dvd_card_CM E fam hN x i p hp hd]
      exact two_mem_familyPlaces_pos fam hN)

/-- **Isolated gap — from Tate's formula at finite level to the ranks of the limits**
(tex 7713, 7740–7745, 7777): if the Euler characteristic formula holds for every `M_i = T/2^i`,
then `H¹_glob/tors ≅ ℤ₂^{r₁}` and `H²_glob/tors ≅ ℤ₂^{r₂}` additively, with `r₁ = r₂ + 1`.

This is the standard limit argument; none of its steps is in the tree:
1. finite generation of `H^q_glob = lim_i H^q(G_S, M_i)` over `ℤ₂` and finiteness of
   `(H^q_glob)_tors` (from Tate's finiteness, Milne ADT Cor. I.4.15, at every level, and the
   limit);
2. the exact sequences `0 → H^q_glob/2^i → H^q(G_S, M_i) → H^{q+1}_glob[2^i] → 0` (from
   `0 → M_j → M_{i+j} → M_i → 0` at finite level and Mittag-Leffler for finite groups), which
   give `[H^q(G_S, M_i)] = 2^{i·r_q}·[(H^q_glob)_tors/2^i]·[H^{q+1}_glob[2^i]]`, so that
   `[H^q(G_S, M_i)]` is `2^{i·r_q}` up to a factor bounded independently of `i`;
3. `H⁰_glob = 0` (`hGlob_zero_eq_zero` proves this in the tree under finiteness of `H⁰(ℚ₂,D)`)
   and `[M_i] = 4^i`, `[H⁰(G_ℝ, M_i)] = 2^i·O(1)` (complex conjugation acts on `T` with
   eigenvalues `+1, −1`), so that comparing the growth in `i` of the two sides of the formula
   gives `r₁ − r₂ = 2 − 1 = 1`. -/
def EulerCharLimitRank : Prop :=
  (∀ i : ℕ, EulerIdentityAt E fam hN x i) →
    ∃ r₁ r₂ : ℕ,
      Nonempty ((HGlob E fam hN x 1 ⧸ Submodule.torsion ℤ (HGlob E fam hN x 1)) ≃+
        (Fin r₁ → ℤ_[2])) ∧
      Nonempty ((HGlob E fam hN x 2 ⧸ Submodule.torsion ℤ (HGlob E fam hN x 2)) ≃+
        (Fin r₂ → ℤ_[2])) ∧
      r₁ = r₂ + 1

/-- Every element of a finite abelian group is `ℤ`-torsion. PROVED. -/
theorem mem_torsion_of_finite {G : Type*} [AddCommGroup G] [Finite G] (g : G) :
    g ∈ Submodule.torsion ℤ G := by
  refine (Submodule.mem_torsion_iff g).2
    ⟨⟨(Nat.card G : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Nat.card_pos.ne')⟩, ?_⟩
  change ((Nat.card G : ℕ) : ℤ) • g = 0
  rw [natCast_zsmul]
  exact card_nsmul_eq_zero'

/-- **`H¹_glob/tors ≃+ ℤ₂`** from Tate's formula (print), the limit step (gap) and the finiteness
of `H²_glob`: `H²_glob` finite forces `r₂ = 0`, so `r₁ = 1`. PROVED. -/
theorem hGlob_one_rankOne [E.IsElliptic] (hP : MilneADT_I_5_1_rat)
    (hG : EulerCharLimitRank E fam hN x) (h2 : Finite (HGlob E fam hN x 2)) :
    Nonempty ((HGlob E fam hN x 1 ⧸ Submodule.torsion ℤ (HGlob E fam hN x 1)) ≃+ ℤ_[2]) := by
  obtain ⟨r₁, r₂, ⟨e₁⟩, ⟨e₂⟩, hr⟩ := hG (eulerIdentity_of_print E fam hN x hP)
  have hr₂ : r₂ = 0 := by
    by_contra hne
    have hpos : 0 < r₂ := Nat.pos_of_ne_zero hne
    let v : Fin r₂ → ℤ_[2] := Pi.single ⟨0, hpos⟩ 1
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hpos⟩
      simp [v] at this
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e₂.symm v)
    have h0 : e₂.symm v = 0 := by
      rw [← hy, Submodule.Quotient.mk_eq_zero]
      exact mem_torsion_of_finite y
    exact hv ((e₂.apply_symm_apply v).symm.trans ((congrArg e₂ h0).trans e₂.map_zero))
  subst hr₂
  simp only [zero_add] at hr
  subst hr
  exact ⟨e₁.trans (LinearEquiv.funUnique (Fin 1) ℤ_[2] ℤ_[2]).toAddEquiv⟩

end Central

/-- **`H¹_glob/tors ≃+ ℤ₂` at corank zero from the Selmer half of the cone sequence**, Tate's
formula (print), the limit step (gap), local duality and finite local torsion at the places of
`S_f`, and full rational two-torsion. PROVED. -/
theorem hGlob_one_rankOne_of_head {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    {fam : BinaryFamily N} {hN : N ≠ 0} {x : Fin fam.b → ZMod 2} {τ : LocType2}
    {ι : CentralComparison E fam hN x τ} {Sf : Finset (HeightOneSpectrum (𝓞 ℚ))}
    [HasFullTwoTorsion ℚ (familyPlaces fam) E] (D : SelConeHead ι Sf)
    (hcz : CorankZero E (fam.h x)) (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) (hP : MilneADT_I_5_1_rat)
    (hG : EulerCharLimitRank E fam hN x) :
    Nonempty ((HGlob E fam hN x 1 ⧸ Submodule.torsion ℤ (HGlob E fam hN x 1)) ≃+ ℤ_[2]) :=
  hGlob_one_rankOne E fam hN x hP hG (finite_HGlob_two_of_head D hcz hLD hfin)

end ZInQ.Contrib.OneProof.Ms3AppE
