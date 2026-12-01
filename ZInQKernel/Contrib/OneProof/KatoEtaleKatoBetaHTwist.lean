import ZInQKernel.Contrib.OneProof.KatoEtaleKatoBetaH
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarTwistRoot

/-! # Naturality of the local comparison along the twist isomorphisms `Ψ_c`

For the quadratic twists `E^h = ellE ℓ h` and `c ∈ ℤ₂ˣ` with `c² = h'/h`, the scaling `Ψ_c` by `c` acts on the
`2ⁿ`-torsion over `ℚ̄₂` (`ScaleData.torsMap`, inducing `twistLimEquiv` on the local limits) and on the Tate
modules over `ℚ̄` (`T2Psi`). The two agree under the reductions `πₙ` (`katoBHπ_twist`), so `katoBetaH_natural`
gives **`katoBetaHFam_nat`**: the family `h ↦ katoBetaH (ellE ℓ h)` carries `twistLimEquiv` to `H1Z.map (T2Psi …)`,
in the form of the binder `hβnat` of `hresNative`. The module topology of `T₂(E^h)` is supplied by
`isModuleTopology_T2E`, used locally. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4 TauCeti.ContCohomology

attribute [local instance] hasExt_gp2 decEqQ2bar FinSys.md

section Twist

variable {ℓ : ℕ} {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
  (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2]))

/-- The scaling by `c` over `ℚ̄` and over `ℚ̄₂` agree on base change of points. -/
theorem katoBH_ptHom_bc (P : ellPoints (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2))) :
    ptBaseChange (ellE ℓ h') (katoBHj) ((twistScaleQ hh hh' c hc).ptHom P) =
      (twistScale hh hh' c hc).ptHom (ptBaseChange (ellE ℓ h) (katoBHj) P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · show WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    have hu : (katoBHj).toRatAlgHom (twistQ c hc) = twistU c := rfl
    constructor
    · change (katoBHj).toRatAlgHom (twistQ c hc ^ 2 * x) = twistU c ^ 2 * (katoBHj).toRatAlgHom x
      rw [map_mul, map_pow, hu]
    · change (katoBHj).toRatAlgHom (twistQ c hc ^ 3 * y) = twistU c ^ 3 * (katoBHj).toRatAlgHom y
      rw [map_mul, map_pow, hu]

/-- **`πₙ' ∘ T₂(Ψ_c) = Ψ_c ∘ πₙ`.** -/
theorem katoBHπ_twist (n : ℕ) (t : T2Carrier (ellE ℓ h)) :
    katoBHπ (ellE ℓ h') n (T2Psi hh hh' c hc t) =
      DiscMod.tauMap ((twistScale hh hh' c hc).torsMap (twistU_fix c) (MonoidHom.id (Gp 2)) isOpenStab2 n)
        (katoBHπ (ellE ℓ h) n t) := by
  apply Subtype.ext
  change ptBaseChange (ellE ℓ h') (katoBHj)
      (ellTateProj (ellE ℓ h') (algebraicClosure ℚ (PadicAlgCl 2)) n (T2Psi hh hh' c hc t) : ellPoints _ _) =
    (twistScale hh hh' c hc).ptHom
      (ptBaseChange (ellE ℓ h) (katoBHj) (ellTateProj (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2)) n t :
        ellPoints _ _))
  rw [coe_ellTateProj, coe_ellTateProj, T2Psi_apply, TauCeti.TateModule.proj_map]
  exact katoBH_ptHom_bc hh hh' c hc _

end Twist

section Layer

open ZInQ.Contrib.Tate22

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] [IsModuleTopology ℤ_[2] (T2Carrier E)]
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

attribute [local instance] katoBHAction katoBH_continuousSMul katoBH_free katoBH_finite

/-- **`β` levelwise**: the reduction `πₙ` of `β y` (in the explicit `H¹(G₂, E[2ⁿ](ℚ̄₂))`) is the comparison
`Ext¹ ≃ H¹` applied to the `n`-th layer of `y`. -/
theorem katoBetaH_layer (y : (sysΩ2 E hfin).L) (n : ℕ) :
    explicitCoeff1 (Gp 2) (T2Carrier E) (katoBHπ E n) (tate22_continuous_of_free (katoBHπ_ker E) n)
        ((katoBHTransport E).symm (katoBetaH E hfin y)) =
      ext1Equiv (Gp 2) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) (y.1 n) :=
  katoBHred_beta E hfin y n

end Layer

section Family

variable {ℓ : ℕ} (hE : ∀ h : ℤ, Odd h → (ellE ℓ h).IsElliptic)
  (hfin : ∀ (h : ℤ) (_ : Odd h) (n : ℕ), Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

/-- **The family `h ↦ β_h = katoBetaH (ellE ℓ h)`.** -/
def katoBetaHFam (h : ℤ) (hh : Odd h) :
    (sysΩ2 (ellE ℓ h) (hfin h hh)).L ≃ₗ[ℤ_[2]] ZInQ.Contrib.PAdicHodge.H1Z (T2E (ellE ℓ h)) :=
  @katoBetaH (ellE ℓ h) (hE h hh) (@isModuleTopology_T2E (ellE ℓ h) (hE h hh)) (hfin h hh)

/-- **`hβnat` for the family `katoBetaHFam`.** -/
theorem katoBetaHFam_nat : ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
    (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
    katoBetaHFam hE hfin h' hh' (twistLimEquiv hh hh' c hc (hfin h hh) (hfin h' hh') y) =
      ZInQ.Contrib.PAdicHodge.H1Z.map (T := T2E (ellE ℓ h)) (T' := T2E (ellE ℓ h')) (T2Psi hh hh' c hc)
        (T2Psi_equivariant hh hh' c hc) (continuous_T2Psi hh hh' c hc) (katoBetaHFam hE hfin h hh y) := by
  intro h h' hh hh' c hc y
  have := hE h hh
  have := hE h' hh'
  have := @isModuleTopology_T2E (ellE ℓ h) (hE h hh)
  have := @isModuleTopology_T2E (ellE ℓ h') (hE h' hh')
  exact katoBetaH_natural (hfin h hh) (hfin h' hh')
    (fun n => (twistScale hh hh' c hc).torsMap (twistU_fix c) (MonoidHom.id (Gp 2)) isOpenStab2 n)
    (T2Psi hh hh' c hc) (T2Psi_equivariant hh hh' c hc) (continuous_T2Psi hh hh' c hc) (katoBHπ_twist hh hh' c hc)
    ((twistScale hh hh' c hc).sysHom (twistU_fix c) (hfin h hh) (hfin h' hh')) (fun _ _ => rfl) y

end Family

end ZInQ.Manuscript.RC.Even.ExpStar
