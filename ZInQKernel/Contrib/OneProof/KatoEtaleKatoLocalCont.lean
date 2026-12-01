import ZInQKernel.Contrib.OneProof.K16KatoLocDescent
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocalCq
import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohDelta

/-! # Kato's local cohomology at `2` as continuous-cochain cohomology

Notation: `Ω₂ = katoLCOmega2`, `G₂ = Gal(Ω₂/ℚ₂)` with its Krull topology, `E₂ = etaleSheafEquiv ℚ₂ Ω₂`,
`H^q(Spec ℚ₂, N~) = katoKLHq q N` (derived global sections of `E₂⁻¹ N`), and `H^q_cts(G₂, N)` Mathlib's
`continuousCohomology q` of `N` with the discrete topology (`discModToTopRep`).

* `katoKLHqExtEquiv q N : H^q(Spec ℚ₂, N~) ≃+ Ext^q_{G₂}(ℤ, N)`: derived sections are `Sheaf.H`
  (`etaleHqEquivSheafH`), which is `Ext` of the stalk (`etaleCohomologyEquiv`), followed by the counit
  `E₂ E₂⁻¹ N ≅ N`; natural in `N` (`katoKLHqExtEquiv_natural`).
* `katoKLHqContEquiv q N : H^q(Spec ℚ₂, N~) ≃+ H^q_cts(G₂, N)`: followed by the natural
  `Ext^q(ℤ, N) ≃+ H^q_cts(G, N)` of `AppEContCohDelta` (`extContCohEquiv`, `G` compact); natural in `N`
  (`katoKLHqContEquiv_natural`).
* For a tower `A_m` of discrete `Gal(ℚ̄/ℚ)`-modules with `A_m` killed by `2^m`, the layers of
  `katoLocLim q A t hA = lim_m H^q(Spec ℚ₂, (Res_ι A_m)~)` in continuous-cochain form:
  `katoLocLayerContEquiv` (levelwise), `katoLocLayerContEquiv_trans` (compatible with the transitions),
  `katoLocLimCont q A t` (compatible families of `H^q_cts(G₂, Res_ι A_m)`), and
  **`katoLocLimContEquiv : katoLocLim q A t hA ≃+ katoLocLimCont q A t`**, with
  `katoLocLimContEquiv_smul`: `a ∈ ℤ₂` acts on the `m`-th layer of both sides by `a mod 2^m`.

The passage from compatible families of `H^q_cts(G₂, T/2^m T)` to `H^q_cts(G₂, T)` (Tate 1976, (2.2)) is
not part of this file. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Abelian

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois ZInQ.Manuscript.RC.Even.AppE

section Level

variable (q : ℕ)

/-- `H^q(Spec ℚ₂, N~)` is `Sheaf.H` of `E₂⁻¹ N`. -/
def katoKLHqSheafHEquiv (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (katoKLHq q).obj N ≃+ Sheaf.H ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) q :=
  etaleHqEquivSheafH (Spec (CommRingCat.of ℚ_[2])) q _

/-- `Sheaf.H` of `E₂⁻¹ N` is `Ext^q_{G₂}(ℤ, N)` (the stalk, then the counit `E₂ E₂⁻¹ N ≅ N`). -/
def katoKLSheafHExtEquiv (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    Sheaf.H ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) q ≃+
      Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) N q :=
  (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).trans
    (etaleGaloisExtIsoRight ((etaleSheafEquiv ℚ_[2] katoLCOmega2).counitIso.app N) q)

/-- **`H^q(Spec ℚ₂, N~) ≃ Ext^q_{G₂}(ℤ, N)`.** -/
def katoKLHqExtEquiv (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (katoKLHq q).obj N ≃+ Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) N q :=
  (katoKLHqSheafHEquiv q N).trans (katoKLSheafHExtEquiv q N)

theorem katoKLHqExtEquiv_apply (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (x : (katoKLHq q).obj N) :
    katoKLHqExtEquiv q N x =
      (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q (katoKLHqSheafHEquiv q N x)).comp
        (Ext.mk₀ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).counitIso.hom.app N)) (add_zero q) :=
  rfl

/-- The sheaf comparison is natural. -/
theorem katoKLHqSheafHEquiv_natural {N N' : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (a : N ⟶ N') (x : (katoKLHq q).obj N) :
    katoKLHqSheafHEquiv q N' (((katoKLHq q).map a).hom x) =
      Sheaf.H.map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map a) q (katoKLHqSheafHEquiv q N x) :=
  etaleHqEquivSheafH_natural (Spec (CommRingCat.of ℚ_[2])) q
    ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map a) x

/-- **Naturality of `katoKLHqExtEquiv`** in the coefficient module. -/
theorem katoKLHqExtEquiv_natural {N N' : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (a : N ⟶ N') (x : (katoKLHq q).obj N) :
    katoKLHqExtEquiv q N' (((katoKLHq q).map a).hom x) =
      (katoKLHqExtEquiv q N x).comp (Ext.mk₀ a) (add_zero q) := by
  rw [katoKLHqExtEquiv_apply, katoKLHqExtEquiv_apply, katoKLHqSheafHEquiv_natural,
    etaleCohomologyEquiv_ratTwo_natural, Ext.comp_assoc _ _ _ (add_zero q) (add_zero 0) (by omega),
    Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (add_zero q) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀]
  exact congrArg (fun f => (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q
    (katoKLHqSheafHEquiv q N x)).comp (Ext.mk₀ f) (add_zero q))
    ((etaleSheafEquiv ℚ_[2] katoLCOmega2).counitIso.hom.naturality a)

/-- `Ext^q_{G₂}(ℤ, N) ≃ H^q_cts(G₂, N)`, the natural identification of `AppEContCohDelta` at `G₂`. -/
def katoKLExtContEquiv (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) N q ≃+
      continuousCohomology q ((discModToTopRep (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)).obj N) :=
  @extContCohEquiv _ _ _ _ _
    (inferInstanceAs (HasExt.{0} (DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)))) N q

/-- Naturality of `katoKLExtContEquiv`. -/
theorem katoKLExtContEquiv_natural {N N' : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (a : N ⟶ N') (ξ : Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) N q) :
    katoKLExtContEquiv q N' (ξ.comp (Ext.mk₀ a) (add_zero q)) =
      ConcreteCategory.hom (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        ((discModToTopRep (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)).map a) q) (katoKLExtContEquiv q N ξ) :=
  @extContCohEquiv_naturality _ _ _ _ _
    (inferInstanceAs (HasExt.{0} (DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)))) N N' a q ξ

/-- **`H^q(Spec ℚ₂, N~) ≃ H^q_cts(G₂, N)`** (continuous cochains, `N` discrete). -/
def katoKLHqContEquiv (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (katoKLHq q).obj N ≃+
      continuousCohomology q ((discModToTopRep (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)).obj N) :=
  (katoKLHqExtEquiv q N).trans (katoKLExtContEquiv q N)

/-- **Naturality of `katoKLHqContEquiv`** in the coefficient module. -/
theorem katoKLHqContEquiv_natural {N N' : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (a : N ⟶ N') (x : (katoKLHq q).obj N) :
    katoKLHqContEquiv q N' (((katoKLHq q).map a).hom x) =
      ConcreteCategory.hom (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        ((discModToTopRep (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)).map a) q) (katoKLHqContEquiv q N x) := by
  change katoKLExtContEquiv q N' (katoKLHqExtEquiv q N' (((katoKLHq q).map a).hom x)) = _
  rw [katoKLHqExtEquiv_natural]
  exact katoKLExtContEquiv_natural q a (katoKLHqExtEquiv q N x)

end Level

section Tower

variable (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
  (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- The `m`-th continuous-cochain layer `H^q_cts(G₂, Res_ι A_m)`. -/
abbrev katoLocLayerCont (m : ℕ) :=
  continuousCohomology q
    ((discModToTopRep (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)).obj (katoLCResDecomp.obj (A m)))

/-- The transition `H^q_cts(G₂, Res_ι A_{m+1}) → H^q_cts(G₂, Res_ι A_m)`. -/
def katoLocLayerContT (m : ℕ) : katoLocLayerCont q A (m + 1) →+ katoLocLayerCont q A m :=
  (ConcreteCategory.hom (ContinuousCohomology.map (ContinuousMonoidHom.id _)
    ((discModToTopRep (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)).map (katoLCResDecomp.map (t m))) q)).toLinearMap.toAddMonoidHom

/-- The levelwise comparison `H^q(Spec ℚ₂, (Res_ι A_m)~) ≃+ H^q_cts(G₂, Res_ι A_m)`. -/
def katoLocLayerContEquiv (m : ℕ) : katoLocLayer q A m ≃+ katoLocLayerCont q A m :=
  katoKLHqContEquiv q (katoLCResDecomp.obj (A m))

/-- **The levelwise comparison is compatible with the transitions.** -/
theorem katoLocLayerContEquiv_trans (m : ℕ) (x : katoLocLayer q A (m + 1)) :
    katoLocLayerContEquiv q A m (katoLocLayerT q A t m x) =
      katoLocLayerContT q A t m (katoLocLayerContEquiv q A (m + 1) x) :=
  katoKLHqContEquiv_natural q (katoLCResDecomp.map (t m)) x

/-- **`lim_m H^q_cts(G₂, Res_ι A_m)`**: the compatible families. -/
def katoLocLimCont : AddSubgroup (∀ m, katoLocLayerCont q A m) where
  carrier := {y | ∀ m, katoLocLayerContT q A t m (y (m + 1)) = y m}
  add_mem' {x y} hx hy m := by
    change katoLocLayerContT q A t m (x (m + 1) + y (m + 1)) = x m + y m
    rw [map_add, hx m, hy m]
  zero_mem' m := map_zero (katoLocLayerContT q A t m)
  neg_mem' {x} hx m := by
    change katoLocLayerContT q A t m (-x (m + 1)) = -x m
    rw [map_neg, hx m]

/-- **`lim_m H^q(Spec ℚ₂, (Res_ι A_m)~) ≃+ lim_m H^q_cts(G₂, Res_ι A_m)`.** -/
def katoLocLimContEquiv : katoLocLim q A t hA ≃+ katoLocLimCont q A t where
  toFun x := ⟨fun m => katoLocLayerContEquiv q A m ((x : katoLocPi q A hA) m), fun m => by
    rw [← katoLocLayerContEquiv_trans]
    exact congrArg (katoLocLayerContEquiv q A m) (x.2 m)⟩
  invFun y := ⟨fun m => (katoLocLayerContEquiv q A m).symm (y.1 m), fun m => by
    apply (katoLocLayerContEquiv q A m).injective
    rw [katoLocLayerContEquiv_trans, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact y.2 m⟩
  left_inv x := Subtype.ext (funext fun m => AddEquiv.symm_apply_apply _ _)
  right_inv y := Subtype.ext (funext fun m => AddEquiv.apply_symm_apply _ _)
  map_add' x y := Subtype.ext (funext fun m => map_add (katoLocLayerContEquiv q A m) _ _)

theorem katoLocLimContEquiv_apply (x : katoLocLim q A t hA) (m : ℕ) :
    (katoLocLimContEquiv q A t hA x : ∀ m, katoLocLayerCont q A m) m =
      katoLocLayerContEquiv q A m ((x : katoLocPi q A hA) m) :=
  rfl

/-- **Compatibility with the `ℤ₂`-action**: `a ∈ ℤ₂` acts on the `m`-th layer by `a mod 2^m` on both
sides. -/
theorem katoLocLimContEquiv_smul (a : ℤ_[2]) (x : katoLocLim q A t hA) (m : ℕ) :
    (katoLocLimContEquiv q A t hA (a • x) : ∀ m, katoLocLayerCont q A m) m =
      katoV m a • (katoLocLimContEquiv q A t hA x : ∀ m, katoLocLayerCont q A m) m :=
  map_nsmul (katoLocLayerContEquiv q A m) (katoV m a) ((x : katoLocPi q A hA) m)

end Tower

end ZInQ.Manuscript.RC.KatoSupport
