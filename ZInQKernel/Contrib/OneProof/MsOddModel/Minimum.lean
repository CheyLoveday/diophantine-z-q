import ZInQKernel.Contrib.OneProof.OddDensity.Actual

/-!
# The odd minimum `δ_o` is attained after the App F lower bound

Tex 10151–10200 (Proposition `ex:app-odd-minimum`), tex 2590–2593, 10508–10552. The set of
integers `r` for which a bounded-weight sequence of visible indices has
`v₂ a_M(D_M) - ω(D_M) = r` on a set of the ultrafilter (the `DepthSet`) is bounded below by the
lower bound (F.5) (`v₂ a_M(D) ≥ min(M, ω(D) - C)`) and is nonempty by the fixed witness. Its
attained minimum is `δ_o`.

* `depthSet_lower` (PROVED): (F.5) bounds the depth set below by `-C`.
* `exists_isLeast_depthSet` (PROVED): (F.5) and nonemptiness give an attained minimum.
* `isLeast_depthSet_iff` (PROVED): the attained minimum is unique, so the field `hmin` of the
  odd inputs at the data `W` holds exactly when `W.δo` is that minimum.
* `depthSet_withTheta` (PROVED, `rfl`): the depth set of the bound data does not involve `δo`.

Finding: in the repository's data, `δo` is a field of `W`, carried
unchanged to the bound data `boundData s N = withTheta W …` whose `a_θ` is set after staging.
The manuscript chooses `δ_o` as the minimum of the depths of the actual `a_M` (tex 10188–10193).
`hmin` at the bound data is therefore the equation `W.δo = δ_min(boundData s N)` and is not a
consequence of the stage data for an arbitrary `W`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsOddModel

open ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53.AppGEndpoints Filter

/-- **(F.5) bounds the depth set below** (PROVED). -/
theorem depthSet_lower (U : Ultrafilter ℕ) (M : ℕ → ℕ) (v : ℕ → ℤ → WithTop ℤ)
    (adm : ℕ → ℤ → Prop) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), adm j n → QLe (min (M j : ℚ) ((ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n : ℚ) - C)) (v j n)) :
    ∀ r ∈ DepthSet U M v adm, -C ≤ (r : ℚ) := by
  rintro r ⟨Wb, Ds, h⟩
  obtain ⟨θ, h1, _, h3, h4⟩ := h.exists
  have hq := hF5 θ (Ds θ) h1 _ h4
  rw [h4] at h3
  have h3' : (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega (Ds θ) : ℤ) + r < (M θ : ℤ) := by exact_mod_cast h3
  have h3q : ((ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega (Ds θ) : ℤ) + r : ℚ) < (M θ : ℚ) := by exact_mod_cast h3'
  push_cast at hq h3q
  rcases min_choice (M θ : ℚ) ((ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega (Ds θ) : ℚ) - C) with hmin | hmin
  · rw [hmin] at hq
    linarith
  · rw [hmin] at hq
    linarith

/-- **The odd minimum is attained** (PROVED), from (F.5) and a witness in the depth set. -/
theorem exists_isLeast_depthSet (U : Ultrafilter ℕ) (M : ℕ → ℕ) (v : ℕ → ℤ → WithTop ℤ)
    (adm : ℕ → ℤ → Prop) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), adm j n → QLe (min (M j : ℚ) ((ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n : ℚ) - C)) (v j n))
    (hne : (DepthSet U M v adm).Nonempty) :
    ∃ δ : ℤ, IsLeast (DepthSet U M v adm) δ := by
  classical
  obtain ⟨lb, h1, h2⟩ := Int.exists_least_of_bdd (P := fun r => r ∈ DepthSet U M v adm)
    ⟨⌈-C⌉, fun z hz => Int.ceil_le.mpr (depthSet_lower U M v adm C hF5 z hz)⟩ hne
  exact ⟨lb, h1, fun z hz => h2 z hz⟩

/-- The attained minimum is unique (PROVED). -/
theorem isLeast_depthSet_iff {S : Set ℤ} {δ : ℤ} (h : IsLeast S δ) (a : ℤ) :
    IsLeast S a ↔ a = δ :=
  ⟨fun ha => ha.unique h, fun e => e ▸ h⟩

/-- The depth set of a data with `a_θ` replaced does not involve `δo` (PROVED, `rfl`). -/
theorem depthSet_withTheta {ℓ : ℕ} (W : Wiring.WData ℓ) (a : ℕ → ℤ → ℤ)
    (adm : ℕ → ℤ → Prop) :
    DepthSet (ThetaBound.withTheta W a).stages (ThetaBound.withTheta W a).Mθ
        (fun j n => vZ ((ThetaBound.withTheta W a).aθ j n)) adm =
      DepthSet W.stages W.Mθ (fun j n => vZ (a j n)) adm :=
  rfl

/-- The `δo` of the bound data is the `δo` of the input data (PROVED, `rfl`). -/
theorem withTheta_δo {ℓ : ℕ} (W : Wiring.WData ℓ) (a : ℕ → ℤ → ℤ) :
    (ThetaBound.withTheta W a).δo = W.δo :=
  rfl

/-- **The field `hmin` of the odd inputs at a bound data, isolated** (PROVED): given (F.5) and
a witness, `hmin` holds exactly when the input `δo` equals the attained minimum of the depths of
the bound coefficients. -/
theorem hmin_withTheta_iff {ℓ : ℕ} (W : Wiring.WData ℓ) (a : ℕ → ℤ → ℤ)
    (adm : ℕ → ℤ → Prop) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), adm j n →
      QLe (min (W.Mθ j : ℚ) ((ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n : ℚ) - C)) (vZ (a j n)))
    (hne : (DepthSet W.stages W.Mθ (fun j n => vZ (a j n)) adm).Nonempty) :
    ∃ δ : ℤ, IsLeast (DepthSet W.stages W.Mθ (fun j n => vZ (a j n)) adm) δ ∧
      (IsLeast (DepthSet (ThetaBound.withTheta W a).stages (ThetaBound.withTheta W a).Mθ
        (fun j n => vZ ((ThetaBound.withTheta W a).aθ j n)) adm)
          (ThetaBound.withTheta W a).δo ↔ W.δo = δ) := by
  obtain ⟨δ, hδ⟩ := exists_isLeast_depthSet W.stages W.Mθ (fun j n => vZ (a j n)) adm C hF5 hne
  exact ⟨δ, hδ, isLeast_depthSet_iff hδ W.δo⟩

end ZInQ.Manuscript.RC.MsOddModel
