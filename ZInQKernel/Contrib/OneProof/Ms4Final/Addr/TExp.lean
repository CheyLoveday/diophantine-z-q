import ZInQKernel.Contrib.OneProof.GenuineSelmer.Package

/-!
# The `t`-expansion of an element of `Frac Λ`

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892) and Lemma
`ex:arith-common-coordinate` (tex 4142–4156): `u_{prim,x}` and `ũ_x` are the `t`-expansions of the
primitive coordinate and of the corrected coordinate, at every character where the coordinate is
regular at `t = 0` (tex 4153–4155).

* **`isTExpansion_unique_right`** (PROVED): an element of `Frac Λ` has at most one `t`-expansion;
* `tExpOr u U₀` (definition): the `t`-expansion of `u` when it exists, and `U₀` otherwise (the
  second branch is never used by the pins below: they assume that the expansion exists);
* **`isTExpansion_tExpOr`**, **`tExpOr_eq`** (PROVED): when `u` has a `t`-expansion, `tExpOr u U₀`
  is one, and it is the only one.

So `tExpOr` involves no free choice where an expansion exists. Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open PowerSeries
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)

/-- `lamIncl` is injective (coefficientwise). PROVED. -/
theorem lamIncl_injective : Function.Injective lamIncl := by
  intro f g hfg
  ext n
  have h := congrArg (coeff n) hfg
  have hlam : ∀ (f : PowerSeries ℤ_[2]) (j : ℕ),
      coeff j (lamIncl f) = ((coeff j f : ℤ_[2]) : ℚ_[2]) := fun f j => by
    simp [lamIncl]
  rw [hlam, hlam] at h
  exact h

/-- **An element of `Frac Λ` has at most one `t`-expansion.** PROVED. -/
theorem isTExpansion_unique_right {u : FractionRing Lambda} {U U' : PowerSeries ℚ_[2]}
    (h : IsTExpansion u U) (h' : IsTExpansion u U') : U = U' := by
  obtain ⟨a, b, hb, hu, hU⟩ := h
  obtain ⟨a', b', hb', hu', hU'⟩ := h'
  have hinj := IsFractionRing.injective Lambda (FractionRing Lambda)
  have hab : a * b' = a' * b := by
    apply hinj
    rw [map_mul, map_mul, ← hu, ← hu']
    ring
  have hb0 : lamIncl b ≠ 0 := fun h0 => hb (lamIncl_injective (h0.trans (map_zero _).symm))
  have hb0' : lamIncl b' ≠ 0 := fun h0 => hb' (lamIncl_injective (h0.trans (map_zero _).symm))
  have key : U * (lamIncl b * lamIncl b') = U' * (lamIncl b * lamIncl b') := by
    calc U * (lamIncl b * lamIncl b') = (U * lamIncl b) * lamIncl b' := by ring
      _ = lamIncl (a * b') := by rw [hU, map_mul]
      _ = lamIncl (a' * b) := by rw [hab]
      _ = (U' * lamIncl b') * lamIncl b := by rw [hU', map_mul]
      _ = U' * (lamIncl b * lamIncl b') := by ring
  exact mul_right_cancel₀ (mul_ne_zero hb0 hb0') key

open scoped Classical in
/-- **The `t`-expansion of `u`**, when it exists; `U₀` otherwise. Definition. -/
def tExpOr (u : FractionRing Lambda) (U₀ : PowerSeries ℚ_[2]) : PowerSeries ℚ_[2] :=
  if h : ∃ U, IsTExpansion u U then h.choose else U₀

/-- When `u` has a `t`-expansion, `tExpOr u U₀` is one. PROVED. -/
theorem isTExpansion_tExpOr {u : FractionRing Lambda} (U₀ : PowerSeries ℚ_[2])
    (h : ∃ U, IsTExpansion u U) : IsTExpansion u (tExpOr u U₀) := by
  unfold tExpOr
  split
  · rename_i h'
    exact h'.choose_spec
  · exact absurd h ‹_›

/-- When `U` is a `t`-expansion of `u`, `tExpOr u U₀ = U`. PROVED. -/
theorem tExpOr_eq {u : FractionRing Lambda} {U : PowerSeries ℚ_[2]} (U₀ : PowerSeries ℚ_[2])
    (h : IsTExpansion u U) : tExpOr u U₀ = U :=
  isTExpansion_unique_right (isTExpansion_tExpOr U₀ ⟨U, h⟩) h

end ZInQ.Contrib.OneProof.Ms4Final
