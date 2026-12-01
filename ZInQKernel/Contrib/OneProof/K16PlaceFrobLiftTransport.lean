import ZInQKernel.Contrib.OneProof.K16PlaceFrobLiftBase
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCohTransport

/-!
# Transport of continuous `H¹` along an isomorphism of topological groups

For `e : G ≃ₜ* H` and an abelian group `M` acted on by `G` and `H` compatibly
(`e g • m = g • m`), pulling cocycles back along `e` gives an additive isomorphism
`contH1PullEquiv e : contH1 H M ≃+ contH1 G M`. It is compatible with the evaluation
isomorphisms `h1TrivEquiv` for `HasTwoAdicFrobenius N F` on `G` and its transport
`HasTwoAdicFrobenius (N.map e) (e F)` on `H` (`hasTwoAdicFrobenius_map_equiv`):
`h1TrivEquiv_contH1PullEquiv`. It also intertwines the Frobenius cocycle maps `frobCocycle` for
endomorphisms `ψ_G`, `ψ_H` with `e ∘ ψ_G = ψ_H ∘ e` (`contH1PullEquiv_frobCocycle`).
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology

section Transport

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Type v} [Group H] [TopologicalSpace H]
  (e : G ≃ₜ* H) {M : Type w} [AddCommGroup M] [DistribMulAction G M] [DistribMulAction H M]

/-- Pull-back of continuous `1`-cocycles along `e : G ≃ₜ* H`. -/
def contCocycles1Pull (he : ∀ (g : G) (m : M), e g • m = g • m) :
    contCocycles1 H M →+ contCocycles1 G M where
  toFun f := ⟨fun g => (f : H → M) (e g), f.2.1.comp_continuous e.continuous, fun g h => by
    change (f : H → M) (e (g * h)) = (f : H → M) (e g) + g • (f : H → M) (e h)
    rw [map_mul, f.2.2, he]⟩
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

theorem contCocycles1Pull_apply (he : ∀ (g : G) (m : M), e g • m = g • m)
    (f : contCocycles1 H M) (g : G) :
    (contCocycles1Pull e he f : G → M) g = (f : H → M) (e g) := rfl

theorem contCocycles1Pull_mem_coboundaries (he : ∀ (g : G) (m : M), e g • m = g • m)
    {f : contCocycles1 H M} (hf : f ∈ contCoboundaries1 H M) :
    contCocycles1Pull e he f ∈ contCoboundaries1 G M := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, fun g => ?_⟩
  rw [contCocycles1Pull_apply, hm, he]

/-- Pull-back of continuous `H¹` along `e : G ≃ₜ* H`. -/
def contH1Pull (he : ∀ (g : G) (m : M), e g • m = g • m) : contH1 H M →+ contH1 G M :=
  QuotientAddGroup.map _ _ (contCocycles1Pull e he)
    (fun _ hf => contCocycles1Pull_mem_coboundaries e he hf)

theorem contH1Pull_mk (he : ∀ (g : G) (m : M), e g • m = g • m) (f : contCocycles1 H M) :
    contH1Pull e he (QuotientAddGroup.mk f) = QuotientAddGroup.mk (contCocycles1Pull e he f) :=
  rfl

theorem symm_smul_of_compat (he : ∀ (g : G) (m : M), e g • m = g • m) (h : H) (m : M) :
    e.symm h • m = h • m := by
  rw [← he, ContinuousMulEquiv.apply_symm_apply]

/-- **Transport of continuous `H¹`** along `e : G ≃ₜ* H`, for compatible actions. -/
def contH1PullEquiv (he : ∀ (g : G) (m : M), e g • m = g • m) : contH1 H M ≃+ contH1 G M where
  toFun := contH1Pull e he
  invFun := contH1Pull e.symm (symm_smul_of_compat e he)
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H f =>
      rw [contH1Pull_mk, contH1Pull_mk]
      congr 1
      exact Subtype.ext (funext fun h => congrArg (f : H → M) (e.apply_symm_apply h))
  right_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H f =>
      rw [contH1Pull_mk, contH1Pull_mk]
      congr 1
      exact Subtype.ext (funext fun g => congrArg (f : G → M) (e.symm_apply_apply g))
  map_add' := map_add (contH1Pull e he)

theorem contH1PullEquiv_mk (he : ∀ (g : G) (m : M), e g • m = g • m) (f : contCocycles1 H M) :
    contH1PullEquiv e he (QuotientAddGroup.mk f) =
      QuotientAddGroup.mk (contCocycles1Pull e he f) := rfl

/-- `h1TrivEquiv` commutes with the transport: evaluation at `e F` on `H` is evaluation at `F`
after pulling back along `e`. -/
theorem h1TrivEquiv_contH1PullEquiv [IsTopologicalGroup G] [IsTopologicalGroup H]
    (he : ∀ (g : G) (m : M), e g • m = g • m) {N : Subgroup G} {F : G}
    (hq : HasTwoAdicFrobenius N F) (htrivG : ∀ (g : G) (m : M), g • m = m)
    (htrivH : ∀ (h : H) (m : M), h • m = m) (hM : IsTwoPrimary M) (x : contH1 H M) :
    h1TrivEquiv (hasTwoAdicFrobenius_map_equiv hq e) htrivH hM x =
      h1TrivEquiv hq htrivG hM (contH1PullEquiv e he x) := by
  induction x using QuotientAddGroup.induction_on with
  | H f => rfl

/-- The transport intertwines the Frobenius cocycle maps for `ψ_H ∘ e = e ∘ ψ_G`. -/
theorem contCocycles1Pull_frobCocycle (he : ∀ (g : G) (m : M), e g • m = g • m)
    (htrivG : ∀ (g : G) (m : M), g • m = m) (htrivH : ∀ (h : H) (m : M), h • m = m)
    (ψG : G →* G) (hψG : Continuous ψG) (ψH : H →* H) (hψH : Continuous ψH)
    (hψ : ∀ g : G, ψH (e g) = e (ψG g)) (FrM : M →+ M) (f : contCocycles1 H M) :
    contCocycles1Pull e he (frobCocycle htrivH ψH hψH FrM f) =
      frobCocycle htrivG ψG hψG FrM (contCocycles1Pull e he f) :=
  Subtype.ext (funext fun g => congrArg (fun h => FrM ((f : H → M) h)) (hψ g))

theorem contH1PullEquiv_frobCocycle (he : ∀ (g : G) (m : M), e g • m = g • m)
    (htrivG : ∀ (g : G) (m : M), g • m = m) (htrivH : ∀ (h : H) (m : M), h • m = m)
    (ψG : G →* G) (hψG : Continuous ψG) (ψH : H →* H) (hψH : Continuous ψH)
    (hψ : ∀ g : G, ψH (e g) = e (ψG g)) (FrM : M →+ M) (f : contCocycles1 H M) :
    contH1PullEquiv e he (QuotientAddGroup.mk (frobCocycle htrivH ψH hψH FrM f)) =
      QuotientAddGroup.mk (frobCocycle htrivG ψG hψG FrM (contCocycles1Pull e he f)) := by
  rw [contH1PullEquiv_mk, contCocycles1Pull_frobCocycle e he htrivG htrivH ψG hψG ψH hψH hψ]

end Transport

end ZInQ.Contrib.K16LocalCone
