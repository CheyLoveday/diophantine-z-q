import ZInQKernel.Contrib.OneProof.AppEK1.LambdaIwasawa

/-!
# `Λ[G]` is the inverse limit of `(ℤ/2^j)[Γ_j][G]` along the diagonal

Appendix E, Proposition `ex:app-even-scalar` (tex 7367–7426) states the perfection of `C⁺` over
`Λ[G]` (and `𝒪[G]`), while its models are built at the finite quotients
`(ℤ/2^i)[Γ_n × G]`. To assemble the compatible finite models into one complex over `Λ[G]`
("the bounded finite free limit model", tex 7422), we need that `Λ[G]` is the inverse limit of
the finite group rings along a cofinal sequence. The tree proves `Λ ≅ ℤ₂[[Γ]]`
(`lamCGR_bijective`) for families indexed by all levels and precisions; this file gives the
version along the diagonal `j ↦ (j, j)` (shifted to `j ≥ 1`, where the rings are local), and its
extension to the group ring of a finite group `G`:

* `lamDiag_exists` / `lamDiag_eq_zero` — a diagonal-compatible family in `GRing (j+1) (j+1)` comes
  from a unique `f ∈ Λ` (the argument of `lamCGR_surjective` / `lamCGR_injective`, run on the
  diagonal only);
* `lamGRed j : Λ[G] → GRing (j+1) (j+1) [G]` and `lamG_exists`, `lamG_eq_zero` — the same for
  `Λ[G] = MonoidAlgebra Λ G`, `G` finite.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open PowerSeries ZInQ.Manuscript.AppEK1
open ZInQ.Manuscript.RC.Uniform (Lambda)

/-- The diagonal reduction `GRing (j+2) (j+2) → GRing (j+1) (j+1)`. -/
def diagRed (j : ℕ) : GRing (j + 2) (j + 2) →+* GRing (j + 1) (j + 1) :=
  (precRed (j + 1) (j + 1)).comp (levRed (j + 1) (j + 2))

theorem diagRed_lamLevel (j : ℕ) (f : Lambda) :
    diagRed j (lamLevel (j + 2) (j + 2) f) = lamLevel (j + 1) (j + 1) f :=
  lamLevel_diag (j + 1) f

/-- Extend a family on the shifted diagonal to the whole diagonal. -/
def diagExtend (x : ∀ j, GRing (j + 1) (j + 1)) : ∀ j, GRing j j
  | 0 => precRed 0 0 (levRed 0 1 (x 0))
  | j + 1 => x j

theorem diagExtend_compat (x : ∀ j, GRing (j + 1) (j + 1)) (hx : ∀ j, diagRed j (x (j + 1)) = x j)
    (j : ℕ) : precRed j j (levRed j (j + 1) (diagExtend x (j + 1))) = diagExtend x j := by
  cases j with
  | zero => rfl
  | succ j => exact hx j

/-- **Diagonal surjectivity**: a family on the diagonal, compatible under `precRed ∘ levRed`,
comes from one power series (the argument of `lamCGR_surjective`). -/
theorem lamDiag_exists_full (y : ∀ j, GRing j j)
    (hy : ∀ j, precRed j j (levRed j (j + 1) (y (j + 1))) = y j) :
    ∃ f : Lambda, ∀ j, lamLevel j j f = y j := by
  choose g hg using fun j => lamLevel_surjective j j (y j)
  have hstep : ∀ t j, lamLevel j j (g (j + t)) = y j := by
    intro t
    induction t with
    | zero => exact hg
    | succ t ih =>
      intro j
      rw [← lamLevel_diag, show j + (t + 1) = j + 1 + t by omega, ih (j + 1), hy]
  have hdiff : ∀ j, IwSmall j (g (j + 1) - g j) := fun j =>
    iwSmall_of_lamLevel (by rw [map_sub, hstep 1 j, hg, sub_self])
  have hcauchy : ∀ d m t, (2 : ℤ_[2]) ^ m ∣ coeff d (g (m + t + d)) - coeff d (g (m + d)) := by
    intro d m t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hdiff (m + t + d) d
      rw [map_sub] at h1
      have h2 : (2 : ℤ_[2]) ^ m ∣ (2 : ℤ_[2]) ^ (m + t + d - d) := pow_dvd_pow 2 (by omega)
      have h3 := dvd_add ih (dvd_trans h2 h1)
      rw [show m + (t + 1) + d = m + t + d + 1 by omega]
      convert h3 using 1
      ring
  choose L hL using fun d => iw_padic_limit (fun n => coeff d (g (n + d))) fun m n hmn => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hcauchy d m t
  refine ⟨PowerSeries.mk L, fun j => ?_⟩
  have hJ : lamLevel j j (PowerSeries.mk L) = lamLevel j j (g (j + 2 ^ (j + 1) * j)) := by
    rw [← sub_eq_zero, ← map_sub, lamLevel, nilEval_eq _ _ _ (genU_pow_eq_zero j j),
      PowerSeries.eval₂_trunc_eq_sum_range]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_range] at hd
    have h0 : PadicInt.toZModPow j (coeff d (PowerSeries.mk L - g (j + 2 ^ (j + 1) * j))) = 0 := by
      apply iw_toZModPow_eq_zero
      have h := hL d (j + 2 ^ (j + 1) * j - d)
      rw [show j + 2 ^ (j + 1) * j - d + d = j + 2 ^ (j + 1) * j by omega] at h
      rw [map_sub, coeff_mk, ← dvd_neg, neg_sub]
      exact dvd_trans (pow_dvd_pow 2 (by omega)) h
    rw [coefLevel, RingHom.comp_apply, h0, map_zero, zero_mul]
  rw [hJ, hstep]

/-- **Diagonal surjectivity on the shifted diagonal** `j ↦ (j+1, j+1)`. -/
theorem lamDiag_exists (x : ∀ j, GRing (j + 1) (j + 1)) (hx : ∀ j, diagRed j (x (j + 1)) = x j) :
    ∃ f : Lambda, ∀ j, lamLevel (j + 1) (j + 1) f = x j := by
  obtain ⟨f, hf⟩ := lamDiag_exists_full (diagExtend x) (diagExtend_compat x hx)
  exact ⟨f, fun j => hf (j + 1)⟩

/-- **Diagonal injectivity** (the argument of `lamCGR_injective`). -/
theorem lamDiag_eq_zero (f : Lambda) (hf : ∀ j, lamLevel (j + 1) (j + 1) f = 0) : f = 0 := by
  have hf' : ∀ j, lamLevel j j f = 0 := by
    intro j
    cases j with
    | zero =>
      have : Subsingleton (GRing 0 0) := by
        change Subsingleton (MonoidAlgebra (ZMod (2 ^ 0)) (GammaLevel (0 + 2)))
        rw [pow_zero]
        infer_instance
      exact Subsingleton.elim _ _
    | succ j => exact hf j
  have hs : ∀ j, IwSmall j f := fun j => iwSmall_of_lamLevel (hf' j)
  refine PowerSeries.ext fun d => ?_
  rw [map_zero]
  refine iw_padic_eq_zero fun n => ?_
  have := hs (n + d) d
  rwa [Nat.add_sub_cancel] at this

/-! ### The group ring of a finite group -/

section GroupRing

variable (G : Type) [Monoid G] [Finite G]

/-- The reduction `Λ[G] → (ℤ/2^{j+1})[Γ_{j+3}][G]`. -/
def lamGRed (j : ℕ) : MonoidAlgebra Lambda G →+* MonoidAlgebra (GRing (j + 1) (j + 1)) G :=
  MonoidAlgebra.mapRingHom G (lamLevel (j + 1) (j + 1))

/-- The diagonal reduction of the finite group rings. -/
def diagRedG (j : ℕ) :
    MonoidAlgebra (GRing (j + 2) (j + 2)) G →+* MonoidAlgebra (GRing (j + 1) (j + 1)) G :=
  MonoidAlgebra.mapRingHom G (diagRed j)

variable {G}

omit [Finite G] in
theorem diagRedG_lamGRed (j : ℕ) (x : MonoidAlgebra Lambda G) :
    diagRedG G j (lamGRed G (j + 1) x) = lamGRed G j x := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [diagRedG, lamGRed, lamGRed, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom,
    MonoidAlgebra.coeff_mapRingHom, diagRed_lamLevel]

/-- **`Λ[G]` maps onto the diagonal inverse limit.** -/
theorem lamG_exists (y : ∀ j, MonoidAlgebra (GRing (j + 1) (j + 1)) G)
    (hy : ∀ j, diagRedG G j (y (j + 1)) = y j) : ∃ x, ∀ j, lamGRed G j x = y j := by
  have h : ∀ g : G, ∃ f : Lambda, ∀ j, lamLevel (j + 1) (j + 1) f = (y j).coeff g := fun g =>
    lamDiag_exists (fun j => (y j).coeff g) (fun j => by
      rw [← hy j, diagRedG, MonoidAlgebra.coeff_mapRingHom])
  choose f hf using h
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f), fun j => ?_⟩
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [lamGRed, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.equivFunOnFinite_symm_apply_apply, hf]

omit [Finite G] in
/-- **`Λ[G]` injects into the diagonal inverse limit.** -/
theorem lamG_eq_zero (x : MonoidAlgebra Lambda G) (hx : ∀ j, lamGRed G j x = 0) : x = 0 := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  refine lamDiag_eq_zero (x.coeff g) fun j => ?_
  have := congrArg (fun z => z.coeff g) (hx j)
  simp only [lamGRed, MonoidAlgebra.coeff_mapRingHom] at this
  rw [this]
  rfl

end GroupRing

end ZInQ.Contrib.MsAppEPerfect
