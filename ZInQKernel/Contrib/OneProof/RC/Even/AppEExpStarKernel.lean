import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarE2

/-!
# App E, lane (d): `ker exp* = H¹_f` from printed leaves (Berger; Bloch–Kato Example 3.11)

The integral statements consumed by expStar (tex 7752) and by the zero-iff of Appendix E are
`DexpKillsKummer dexp K₂` (`K₂ ≤ ker dexp`) and `DexpKerLeKummer dexp K₂` (`ker dexp ≤ K₂`), where `K₂` is
the Kummer image in `H¹(ℚ₂, T)`. This file derives both from three printed statements about the rational
cohomology `H¹(K, V)`, `V = T ⊗ ℚ₂`, recorded as `Prop`s on Bloch–Kato's local data
(`BlochKatoLocalData`), together with the native fact that `H¹(K, T) ⧸ K₂` is torsion-free
(`L₂_isTorsionFree` for the six-term objects).

* `BergerKernelRemark D`: `ker exp* = H¹_g(K, V)`. DERIVED (`EllLocalTwoBK.hB`, `bergerKernelRemark_of_BK`)
  from Bloch–Kato Prop. 3.8 (p. 354), Def. 3.10 (p. 359) and Berger p. 101; the remark of L. Berger quoted
  next is kept as a cross-check only. L. Berger, "Bloch and Kato's exponential map: three
  explicit formulas", Documenta Math. Extra Volume Kato (2003) 99–129, §II.3, p. 116, verbatim: "Kato's
  formula [Ka93, §II.1], which we recall below (it is valid for any field K): PROPOSITION II.5. If V is a de
  Rham representation, then the map from D_dR(V) to H¹(K, B_dR ⊗_{ℚ_p} V) defined by x ↦ [g ↦ log(χ(ḡ))x]
  is an isomorphism, and the dual exponential map exp*_{V*(1)} : H¹(K, V) → D_dR(V) is equal to the
  composition of the map H¹(K, V) → H¹(K, B_dR ⊗_{ℚ_p} V) with the inverse of this isomorphism. Let us
  point out that the image of exp*_{V*(1)} is included in Fil⁰ D_dR(V) and that its kernel is H¹_g(K, V),
  the subgroup of H¹(K, V) corresponding to classes of de Rham extensions of ℚ_p by V."
  Setting, p. 99: "Let p be a prime number, and let V be a p-adic representation of G_K = Gal(K̄/K) where K
  is a finite extension of ℚ_p." Caveats (recorded): the kernel sentence is a remark printed without proof,
  not a numbered statement; the chapter's standing hypothesis (p. 111) is "V will be assumed to be a
  crystalline representation of G_F", while Prop. II.5 itself is stated for de Rham `V` and "valid for any
  field K"; reading the remark in Prop. II.5's de Rham scope is ours (TRANSCRIPTION). `V₂(E^h)` is de Rham,
  not crystalline at `2`. Prop. II.5 also identifies Bloch–Kato's dual exponential with Kato's formula, which
  is the definition of exp* in Kato, Astérisque 295, §9.3, p. 187.
* `BlochKatoEx3112 D`: `H¹_e = H¹_f = H¹_g`. Bloch–Kato, "L-functions and Tamagawa numbers of motives",
  Grothendieck Festschrift I (1990), Example 3.11, p. 361: "Let A be an abelian variety over K. …
  Moreover, (3.11.2) H¹_e(K, T) = H¹_f(K, T) = H¹_g(K, T). … For (3.11.2), it suffices by duality to show
  one of the equalities, e.g. H¹_g = H¹_f, and we may replace T by V." (Read from a third-party scan of the
  published chapter.) We use the `V`-form.
* `BlochKatoEx3111 D K`: the Kummer image spans `H¹_e`. Same Example, (3.11.1): "tan(A) —exp→ A(K) ⊗ ℚ,
  ≀‖ ≀‖ ∂, DR(V_p)/DR(V_p)⁰ —exp→ H¹_e(K, V_p) commutes, with … ∂ from the Kummer sequence", i.e. `∂ ⊗ ℚ`
  identifies `A(K) ⊗ ℚ` with `H¹_e(K, V_p)`. TRANSCRIPTION (ours): `K` is the image of the `2`-adic Kummer
  map in `H¹(K, T)`, so its `ℚ₂`-span in `H¹(K, V)` is `∂(A(K) ⊗ ℚ)`.

PROVED here: `dexpKillsKummer_of_printed`, `dexpKerLeKummer_of_printed`, and the family versions.
-/

universe u v

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Submodule

/-- **Bloch–Kato's local data** for `V = T ⊗ ℚ₂` at a finite place, attached to the integral cohomology
`HT = H¹(K, T)`: the rational cohomology `HV = H¹(K, V)` with the map `rat : H¹(K, T) → H¹(K, V)` (kernel
torsion, image spanning after inverting `2`), the dual exponential `expStarV` in a fixed basis of the
one-dimensional `D⁰_dR(V)`, and the subspaces `H¹_e, H¹_f, H¹_g`. -/
structure BlochKatoLocalData (HT : Type u) [AddCommGroup HT] [Module ℤ_[2] HT] where
  HV : Type v
  [acg : AddCommGroup HV]
  [modQ : Module ℚ_[2] HV]
  rat : HT →+ HV
  rat_smul : ∀ (c : ℤ_[2]) (x : HT), rat (c • x) = (c : ℚ_[2]) • rat x
  rat_ker : ∀ x, rat x = 0 → x ∈ torsion ℤ_[2] HT
  expStarV : HV →ₗ[ℚ_[2]] ℚ_[2]
  He : Submodule ℚ_[2] HV
  Hf : Submodule ℚ_[2] HV
  Hg : Submodule ℚ_[2] HV

attribute [instance] BlochKatoLocalData.acg BlochKatoLocalData.modQ

namespace BlochKatoLocalData

variable {HT : Type u} [AddCommGroup HT] [Module ℤ_[2] HT] (D : BlochKatoLocalData.{u, v} HT)

/-- **The kernel of the dual exponential on `H¹(K, V)` is `H¹_g(K, V)`** (DERIVED: `EllLocalTwoBK.hB`, via
`bergerKernelRemark_of_BK`, from Bloch–Kato Prop. 3.8 (p. 354), Def. 3.10 (p. 359) and Berger p. 101 (exp*
defined by duality), with the duality bookkeeping PROVED there; Berger's p. 116 remark, quoted in the module
docstring, is a cross-check only). -/
def BergerKernelRemark : Prop := LinearMap.ker D.expStarV = D.Hg

/-- **Bloch–Kato, Example 3.11 (3.11.2), p. 361** (printed, `V`-form): `H¹_e = H¹_f = H¹_g`. -/
def BlochKatoEx3112 : Prop := D.He = D.Hf ∧ D.Hf = D.Hg

/-- **Bloch–Kato, Example 3.11 (3.11.1), p. 361** (printed; the identification of `K` with the image of
the `2`-adic Kummer map is our transcription): the Kummer image spans `H¹_e(K, V)`. -/
def BlochKatoEx3111 (K : Submodule ℤ_[2] HT) : Prop := span ℚ_[2] (D.rat '' K) = D.He

/-- Every element of the `ℚ₂`-span of the image of a `ℤ₂`-submodule is `2^{-n}` times the image of an
element of the submodule (PROVED). -/
theorem exists_two_pow_smul_mem (K : Submodule ℤ_[2] HT) {y : D.HV}
    (hy : y ∈ span ℚ_[2] (D.rat '' K)) :
    ∃ (n : ℕ) (k : HT), k ∈ K ∧ ((2 : ℚ_[2]) ^ n) • y = D.rat k := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨0, k, hk, by rw [pow_zero, one_smul]⟩
  | zero => exact ⟨0, 0, K.zero_mem, by rw [smul_zero, map_zero]⟩
  | add y y' _ _ ihy ihy' =>
    obtain ⟨n, k, hk, hy⟩ := ihy
    obtain ⟨n', k', hk', hy'⟩ := ihy'
    refine ⟨n + n', ((2 : ℤ_[2]) ^ n') • k + ((2 : ℤ_[2]) ^ n) • k',
      K.add_mem (K.smul_mem _ hk) (K.smul_mem _ hk'), ?_⟩
    have e1 : (((2 : ℤ_[2]) ^ n' : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ n' := by
      have h := map_pow PadicInt.Coe.ringHom (2 : ℤ_[2]) n'
      rw [map_ofNat] at h
      exact h
    have e2 : (((2 : ℤ_[2]) ^ n : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ n := by
      have h := map_pow PadicInt.Coe.ringHom (2 : ℤ_[2]) n
      rw [map_ofNat] at h
      exact h
    rw [map_add, D.rat_smul, D.rat_smul, e1, e2, ← hy, ← hy', smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm n' n]
  | smul c y _ ihy =>
    obtain ⟨n, k, hk, hy⟩ := ihy
    -- choose `a` with `2^a • c ∈ ℤ₂`
    by_cases hc : c = 0
    · exact ⟨0, 0, K.zero_mem, by rw [hc, zero_smul, smul_zero, map_zero]⟩
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, ‖(2 : ℚ_[2]) ^ a * c‖ ≤ 1 := by
        refine ⟨(-c.valuation).toNat, ?_⟩
        rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (pow_ne_zero _ two_ne_zero) hc,
          Padic.valuation_pow]
        have h2v : (2 : ℚ_[2]).valuation = 1 := by
          have := Padic.valuation_p (p := 2)
          rwa [Nat.cast_ofNat] at this
        rw [h2v, mul_one]
        omega
      obtain ⟨c', hc'⟩ : ∃ c' : ℤ_[2], (c' : ℚ_[2]) = (2 : ℚ_[2]) ^ a * c := ⟨⟨_, ha⟩, rfl⟩
      refine ⟨n + a, c' • k, K.smul_mem _ hk, ?_⟩
      rw [D.rat_smul, hc', ← hy, smul_smul, smul_smul, pow_add]
      congr 1
      ring

/-- **`exp*` kills the Kummer image** (PROVED from the printed leaves): `K ≤ ker dexp` when
`dexp = expStarV ∘ rat`. -/
theorem dexpKillsKummer_of_printed (K : Submodule ℤ_[2] HT) (dexp : HT →ₗ[ℤ_[2]] ℚ_[2])
    (hdexp : ∀ x, dexp x = D.expStarV (D.rat x)) (hB : D.BergerKernelRemark)
    (hBK2 : D.BlochKatoEx3112) (hBK1 : D.BlochKatoEx3111 K) : DexpKillsKummer dexp K := by
  intro k hk
  rw [LinearMap.mem_ker, hdexp]
  have h1 : D.rat k ∈ D.Hg := by
    rw [← hBK2.2, ← hBK2.1, ← hBK1]
    exact subset_span ⟨k, hk, rfl⟩
  rw [← hB] at h1
  exact h1

/-- **`exp*` is injective on `H¹(K, T) ⧸ K`** (PROVED from the printed leaves and the torsion-freeness of
`H¹(K, T) ⧸ K`): `ker dexp ≤ K` when `dexp = expStarV ∘ rat`. -/
theorem dexpKerLeKummer_of_printed (K : Submodule ℤ_[2] HT) [Module.IsTorsionFree ℤ_[2] (HT ⧸ K)]
    (dexp : HT →ₗ[ℤ_[2]] ℚ_[2]) (hdexp : ∀ x, dexp x = D.expStarV (D.rat x))
    (hB : D.BergerKernelRemark) (hBK2 : D.BlochKatoEx3112) (hBK1 : D.BlochKatoEx3111 K) :
    DexpKerLeKummer dexp K := by
  intro x hx
  rw [LinearMap.mem_ker, hdexp] at hx
  have h1 : D.rat x ∈ span ℚ_[2] (D.rat '' K) := by
    rw [hBK1, hBK2.1, hBK2.2, ← hB]
    exact hx
  obtain ⟨n, k, hk, hnk⟩ := D.exists_two_pow_smul_mem K h1
  -- `2^n • x - k` is torsion
  have e2 : (((2 : ℤ_[2]) ^ n : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ n := by
    have h := map_pow PadicInt.Coe.ringHom (2 : ℤ_[2]) n
    rw [map_ofNat] at h
    exact h
  have ht : ((2 : ℤ_[2]) ^ n) • x - k ∈ torsion ℤ_[2] HT := by
    apply D.rat_ker
    rw [map_sub, D.rat_smul, e2, hnk, sub_self]
  -- pass to `HT ⧸ K`
  obtain ⟨⟨a, ha⟩, hax⟩ := (mem_torsion_iff _).mp ht
  have hax' : a • (((2 : ℤ_[2]) ^ n) • x - k) = 0 := hax
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hk0 : K.mkQ k = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hk
  have h2 : a • (((2 : ℤ_[2]) ^ n) • K.mkQ x) = 0 := by
    have := congrArg K.mkQ hax'
    rw [map_smul, map_sub, map_smul, hk0, sub_zero, map_zero] at this
    exact this
  have h3 : ((2 : ℤ_[2]) ^ n) • K.mkQ x = 0 := (smul_eq_zero.mp h2).resolve_left ha0
  have h4 : K.mkQ x = 0 := (smul_eq_zero.mp h3).resolve_left (pow_ne_zero _ two_ne_zero)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h4
  exact h4

end BlochKatoLocalData

/-! ## The family version -/

/-- **A local family with Bloch–Kato data**: for every twist `h`, the local data of `LocalExpStarFamily`
together with Bloch–Kato's local data on `H h = H¹(ℚ₂, T₂(E^h))`, and `dexp h = expStarV ∘ rat`. -/
structure LocalExpStarBKFamily extends LocalExpStarFamily.{u} where
  bk : ∀ h, BlochKatoLocalData.{u, v} (H h)
  dexp_eq : ∀ h x, dexp h x = (bk h).expStarV ((bk h).rat x)

namespace LocalExpStarBKFamily

variable (F : LocalExpStarBKFamily.{u, v})

/-- The printed leaves for every twist: Berger p. 116 (remark), Bloch–Kato (3.11.2) and (3.11.1). -/
def PrintedKernelLeaves : Prop :=
  ∀ h, (F.bk h).BergerKernelRemark ∧ (F.bk h).BlochKatoEx3112 ∧ (F.bk h).BlochKatoEx3111 (F.K h)

/-- `KillsKummer` for the family (PROVED from the printed leaves). -/
theorem killsKummer_of_printed (hP : F.PrintedKernelLeaves) : F.KillsKummer := fun h =>
  (F.bk h).dexpKillsKummer_of_printed (F.K h) (F.dexp h) (F.dexp_eq h) (hP h).1 (hP h).2.1 (hP h).2.2

/-- `DexpKerLeKummer` for every twist with torsion-free `H h ⧸ K h` (PROVED from the printed leaves). -/
theorem kerLeKummer_of_printed (hP : F.PrintedKernelLeaves) (h : ℤ)
    [Module.IsTorsionFree ℤ_[2] (F.H h ⧸ F.K h)] : DexpKerLeKummer (F.dexp h) (F.K h) :=
  (F.bk h).dexpKerLeKummer_of_printed (F.K h) (F.dexp h) (F.dexp_eq h) (hP h).1 (hP h).2.1 (hP h).2.2

/-- **`e₂Bd` from the printed kernel leaves and the square-class naturality** (PROVED). -/
theorem e2Fam_bounded_of_printed (hP : F.PrintedKernelLeaves)
    (hN : F.toLocalExpStarFamily.SquareClassNatural) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ h : ℤ, Odd h → |F.e2Fam h| ≤ C :=
  F.toLocalExpStarFamily.e2Fam_bounded (F.killsKummer_of_printed hP) hN

end LocalExpStarBKFamily

end ZInQ.Manuscript.RC.Even.ExpStar
