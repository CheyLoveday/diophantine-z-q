import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllModel

/-!
# Appendix E: kernels of the matrix of a tower model are limits of kernels at the levels

For a tower model `Mo` (`TowerModel D`), `Mo.kerLimEquiv` (PROVED) identifies the kernel of
`DA : Λ[G]^{n₁} → Λ[G]^{n₂}` with the families `(v_k)` of kernel vectors of `D_k = DA ⊗ R_k`
compatible under the transitions `R_{k+1} → R_k`, by `a ↦ (π_k ∘ a)_k`. This is left exactness of
kernels for `Λ[G] = lim_k R_k` (`towLamLimEquiv`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

variable {S : Finset ℕ} {nb : ℕ} {D : PosTowerData S nb}

/-- The compatible families of kernel vectors of the level matrices. -/
def TowerModel.kerFamilies (Mo : TowerModel D) : AddSubgroup (∀ k, Fin Mo.n₁ → towR nb k) where
  carrier := {v | (∀ k, (Mo.Dk k).mulVec (v k) = 0) ∧ ∀ k i, towRho nb k (v (k + 1) i) = v k i}
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨fun k => ?_, fun k i => ?_⟩
    · change (Mo.Dk k).mulVec (v k + w k) = 0
      rw [Matrix.mulVec_add, hv k, hw k, add_zero]
    · change towRho nb k (v (k + 1) i + w (k + 1) i) = v k i + w k i
      rw [map_add, hv' k i, hw' k i]
  zero_mem' := ⟨fun k => Matrix.mulVec_zero _, fun k i => map_zero _⟩
  neg_mem' := by
    rintro v ⟨hv, hv'⟩
    refine ⟨fun k => ?_, fun k i => ?_⟩
    · change (Mo.Dk k).mulVec (-v k) = 0
      rw [Matrix.mulVec_neg, hv k, neg_zero]
    · change towRho nb k (-v (k + 1) i) = -v k i
      rw [map_neg, hv' k i]

theorem TowerModel.level_mulVec (Mo : TowerModel D) (a : Fin Mo.n₁ → Outer.LamGroupRing nb)
    (k : ℕ) :
    (Mo.Dk k).mulVec (fun i => towLam nb k (a i)) = fun j => towLam nb k (Mo.DA.mulVec a j) := by
  rw [← Mo.map k]
  funext j
  exact (RingHom.map_mulVec (towLam nb k) Mo.DA a j).symm

/-- The lift of a compatible family of ring elements. -/
def towLift (x : ∀ k, towR nb k) (hx : ∀ k, towRho nb k (x (k + 1)) = x k) :
    Outer.LamGroupRing nb :=
  (towLamLimEquiv nb).symm ⟨x, hx⟩

theorem towLam_towLift (x : ∀ k, towR nb k) (hx : ∀ k, towRho nb k (x (k + 1)) = x k) (k : ℕ) :
    towLam nb k (towLift x hx) = x k := by
  rw [← towLamLimEquiv_apply, towLift, RingEquiv.apply_symm_apply]

theorem towLam_eq_zero (a : Outer.LamGroupRing nb) (h : ∀ k, towLam nb k a = 0) : a = 0 := by
  apply (towLamLimEquiv nb).injective
  rw [map_zero]
  apply Subtype.ext
  funext k
  rw [towLamLimEquiv_apply]
  exact h k

/-- **Kernels of `DA` are the compatible families of level kernels** (PROVED). -/
def TowerModel.kerLimEquiv (Mo : TowerModel D) :
    LinearMap.ker Mo.DA.mulVecLin ≃+ Mo.kerFamilies where
  toFun a := ⟨fun k i => towLam nb k ((a : Fin Mo.n₁ → Outer.LamGroupRing nb) i),
    fun k => by
      rw [Mo.level_mulVec]
      have ha : Mo.DA.mulVec (a : Fin Mo.n₁ → Outer.LamGroupRing nb) = 0 := a.2
      funext j
      rw [ha]
      exact map_zero _,
    fun k i => towRho_towLam nb k _⟩
  invFun v := ⟨fun i => towLift (fun k => (v : ∀ k, Fin Mo.n₁ → towR nb k) k i)
      (fun k => v.2.2 k i), by
    change Mo.DA.mulVec _ = 0
    funext j
    apply towLam_eq_zero
    intro k
    have h := congrFun (Mo.level_mulVec (fun i => towLift (fun k => (v : ∀ k, Fin Mo.n₁ → towR nb k) k i)
      (fun k => v.2.2 k i)) k) j
    rw [← h]
    have hv : (fun i => towLam nb k (towLift (fun k => (v : ∀ k, Fin Mo.n₁ → towR nb k) k i)
        (fun k => v.2.2 k i))) = (v : ∀ k, Fin Mo.n₁ → towR nb k) k := by
      funext i
      exact towLam_towLift _ _ k
    rw [hv, v.2.1 k]
    rfl⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    apply (towLamLimEquiv nb).injective
    apply Subtype.ext
    funext k
    change towLam nb k (towLift _ _) = towLam nb k _
    rw [towLam_towLift]
  right_inv v := by
    apply Subtype.ext
    funext k i
    exact towLam_towLift _ _ k
  map_add' a b := by
    apply Subtype.ext
    funext k i
    change towLam nb k ((a + b : Fin Mo.n₁ → Outer.LamGroupRing nb) i) =
      towLam nb k ((a : Fin Mo.n₁ → Outer.LamGroupRing nb) i) +
        towLam nb k ((b : Fin Mo.n₁ → Outer.LamGroupRing nb) i)
    rw [Pi.add_apply, map_add]

theorem TowerModel.kerLimEquiv_apply (Mo : TowerModel D) (a : LinearMap.ker Mo.DA.mulVecLin)
    (k : ℕ) (i : Fin Mo.n₁) :
    ((Mo.kerLimEquiv a : Mo.kerFamilies) : ∀ k, Fin Mo.n₁ → towR nb k) k i =
      towLam nb k ((a : Fin Mo.n₁ → Outer.LamGroupRing nb) i) := rfl

end ZInQ.Manuscript.RC.Even.AppE

end
