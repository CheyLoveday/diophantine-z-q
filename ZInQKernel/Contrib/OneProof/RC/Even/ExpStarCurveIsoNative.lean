import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarLocalTwoV2
import ZInQKernel.Contrib.PAdicHodge.ExpStarNatural

/-! # T17 on the native objects: the twist `Ψ_c` on `T₂`, `V₂`, and `hresNative`

For odd `h, h'` and `c ∈ ℤ₂ˣ` with `c² = h'/h`, the curve isomorphism `Ψ_c : E^h → E^{h'}`, `(x, y) ↦ (c²x, c³y)`,
is defined over `ℚ̄ = algebraicClosure ℚ ℚ̄₂` (`c` is algebraic, `c² ∈ ℚ`) and commutes with `G_{ℚ₂}` (`c ∈ ℚ₂`).
It induces

* `T2Psi : T₂(E^h) → T₂(E^{h'})` (Tau Ceti's `TateModule.mapLinearMap` of the point map), continuous and
  `G_{ℚ₂}`-equivariant (`continuous_T2Psi`, `T2Psi_equivariant`);
* `V2Psi : V₂(E^h) → V₂(E^{h'})` (its base change), continuous and equivariant, with `V2Psi ∘ ι = ι ∘ T2Psi`.

`hresNative` proves `ExpStarCurveIsoNaturalII5` for the family `loc2V2Fam` of `loc2V2` from two inputs: the
naturality of the comparisons `β` along `Ψ_c` (`hβnat`) and the transport of the coordinates
(`hcoordnat`: `coord_{h'} ∘ D_dR(V2Psi) = c^k · coord_h` on `Fil⁰`, `k = ±1`). The rest is PK-A's `rat_natural` and
PK-C's `expStar_natural`. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.G9.PkgI4 (GQp)
open scoped TensorProduct

attribute [local instance] hasExt_gp2 FinSys.md decEqQ2bar v2Top v2_isModuleTopology v2_continuousSMul
  v2_isTopologicalAddGroup

/-! ## The scaling map on `E(ℚ̄)` commutes with `σ` fixing the factor -/

section PointMap

variable {E E' : WeierstrassCurve ℚ} {Qbar : Type} [Field Qbar] [CharZero Qbar] [DecidableEq Qbar] {u : Qbar}
  (hs : ScaleData (WeierstrassCurve.Affine.baseChange E Qbar) (WeierstrassCurve.Affine.baseChange E' Qbar) u)

/-- **The scaling map commutes with the point map of `σ` when `σ u = u`.** -/
theorem ScaleData.ptHom_ellPointMap (σ : Gal(Qbar/ℚ)) (hσ : σ u = u) (P : ellPoints E Qbar) :
    hs.ptHom (ellPointMap E Qbar σ P) = ellPointMap E' Qbar σ (hs.ptHom P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    have hσ' : ∀ z : Qbar, (σ.toAlgHom : Qbar →ₐ[ℚ] Qbar) z = σ z := fun _ => rfl
    simp only [hσ', map_mul, map_pow, hσ, and_self]

end PointMap

/-! ## The factor `c ∈ ℚ̄` and the scaling over `ℚ̄` -/

section Factor

variable {ℓ : ℕ} {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
  (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2]))

include hc in
/-- `c ∈ ℚ₂ ⊆ ℚ̄₂` is algebraic over `ℚ` (`c² = h'/h`). -/
theorem twistQ_mem :
    algebraMap ℚ_[2] (PadicAlgCl 2) ((c : ℤ_[2]) : ℚ_[2]) ∈ algebraicClosure ℚ (PadicAlgCl 2) := by
  rw [mem_algebraicClosure_iff]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ((h' : ℚ) / (h : ℚ)),
    Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
  rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, ← map_pow, hc, map_div₀, map_div₀,
    map_intCast, map_intCast, map_intCast, map_intCast, sub_self]

/-- **The factor `c` as an element of `ℚ̄ = algebraicClosure ℚ ℚ̄₂`.** -/
def twistQ : algebraicClosure ℚ (PadicAlgCl 2) := ⟨_, twistQ_mem c hc⟩

theorem coe_twistQ :
    ((twistQ c hc : algebraicClosure ℚ (PadicAlgCl 2)) : PadicAlgCl 2) =
      algebraMap ℚ_[2] (PadicAlgCl 2) ((c : ℤ_[2]) : ℚ_[2]) := rfl

theorem twistQ_sq :
    twistQ c hc ^ 2 = algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h' : ℚ) /
      algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) (h : ℚ) := by
  have hq : ∀ q : ℚ, ((algebraMap ℚ (algebraicClosure ℚ (PadicAlgCl 2)) q :
      algebraicClosure ℚ (PadicAlgCl 2)) : PadicAlgCl 2) = algebraMap ℚ (PadicAlgCl 2) q :=
    fun q => (algebraicClosure ℚ (PadicAlgCl 2)).val.commutes q
  apply Subtype.ext
  rw [IntermediateField.coe_pow, IntermediateField.coe_div, coe_twistQ, hq, hq, ← map_pow, hc, map_div₀,
    map_intCast, map_intCast, map_intCast, map_intCast]

/-- `σ ∈ G_{ℚ₂}` fixes `c` (restricted to `ℚ̄`). -/
theorem galRestrictQbar_twistQ (σ : GQp 2) :
    galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ (twistQ c hc) = twistQ c hc := by
  apply Subtype.ext
  rw [coe_galRestrictQbar_apply, coe_twistQ]
  exact σ.commutes _

include hh hh' in
/-- **`Ψ_c : E^h → E^{h'}` over `ℚ̄`**, the scaling by `c`. -/
theorem twistScaleQ : ScaleData (WeierstrassCurve.Affine.baseChange (ellE ℓ h) (algebraicClosure ℚ (PadicAlgCl 2)))
    (WeierstrassCurve.Affine.baseChange (ellE ℓ h') (algebraicClosure ℚ (PadicAlgCl 2))) (twistQ c hc) :=
  scaleData_qtwist (Ecurve ℓ) (odd_ne_zero_rat hh) (odd_ne_zero_rat hh') (twistQ_sq c hc)

end Factor

/-! ## `Ψ_c` on `T₂` and `V₂` -/

section TwistMaps

variable {ℓ : ℕ} {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
  (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2]))

/-- **`T₂(Ψ_c) : T₂(E^h) → T₂(E^{h'})`.** -/
def T2Psi : T2Carrier (ellE ℓ h) →ₗ[ℤ_[2]] T2Carrier (ellE ℓ h') :=
  TauCeti.TateModule.mapLinearMap (twistScaleQ hh hh' c hc).ptHom

theorem T2Psi_apply (t : T2Carrier (ellE ℓ h)) :
    T2Psi hh hh' c hc t = TauCeti.TateModule.map (twistScaleQ hh hh' c hc).ptHom t := rfl

theorem continuous_T2Psi : Continuous (T2Psi (ℓ := ℓ) hh hh' c hc) :=
  TauCeti.TateModule.continuous_map _

/-- **`T₂(Ψ_c)` is `G_{ℚ₂}`-equivariant.** -/
theorem T2Psi_equivariant (g : ZInQ.Contrib.PAdicHodge.GK 2 ⊥) (t : T2Carrier (ellE ℓ h)) :
    T2Psi hh hh' c hc (tateRho (ellE ℓ h) g t) = tateRho (ellE ℓ h') g (T2Psi hh hh' c hc t) := by
  rw [tateRho_apply, tateRho_apply, ellTateRepRestrict_apply, ellTateRepRestrict_apply, ellTateRep_apply,
    ellTateRep_apply, T2Psi_apply, T2Psi_apply, TauCeti.TateModule.mapLinearMap_apply,
    TauCeti.TateModule.mapLinearMap_apply, ← AddMonoidHom.comp_apply (TauCeti.TateModule.map _),
    ← AddMonoidHom.comp_apply (TauCeti.TateModule.map _), ← TauCeti.TateModule.map_comp,
    ← TauCeti.TateModule.map_comp]
  congr 2
  refine AddMonoidHom.ext fun P => ?_
  exact (twistScaleQ hh hh' c hc).ptHom_ellPointMap _ (galRestrictQbar_twistQ c hc _) P

/-- **`V₂(Ψ_c) : V₂(E^h) → V₂(E^{h'})`**, the base change of `T₂(Ψ_c)`. -/
def V2Psi : V2Carrier (ellE ℓ h) →ₗ[ℚ_[2]] V2Carrier (ellE ℓ h') :=
  (T2Psi hh hh' c hc).baseChange ℚ_[2]

theorem V2Psi_tmul (a : ℚ_[2]) (t : T2Carrier (ellE ℓ h)) :
    V2Psi hh hh' c hc (a ⊗ₜ t) = a ⊗ₜ T2Psi hh hh' c hc t := rfl

theorem continuous_V2Psi : Continuous (V2Psi (ℓ := ℓ) hh hh' c hc) :=
  IsModuleTopology.continuous_of_linearMap _

/-- `V₂(Ψ_c) ∘ ι = ι ∘ T₂(Ψ_c)`. -/
theorem V2Psi_iotaE (t : T2Carrier (ellE ℓ h)) :
    V2Psi hh hh' c hc (iotaE (ellE ℓ h) t) = iotaE (ellE ℓ h') (T2Psi hh hh' c hc t) := rfl

/-- **`V₂(Ψ_c)` is `G_{ℚ₂}`-equivariant.** -/
theorem V2Psi_equivariant (g : ZInQ.Contrib.PAdicHodge.GK 2 ⊥) (v : V2Carrier (ellE ℓ h)) :
    V2Psi hh hh' c hc (v2Rho (ellE ℓ h) g v) = v2Rho (ellE ℓ h') g (V2Psi hh hh' c hc v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a t =>
    rw [v2Rho_tmul, V2Psi_tmul, V2Psi_tmul, v2Rho_tmul, T2Psi_equivariant]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end TwistMaps

/-! ## `hresNative` -/

section Native

variable {ℓ : ℕ} (hE : ∀ h : ℤ, Odd h → (ellE ℓ h).IsElliptic)
  (hfin : ∀ (h : ℤ) (_ : Odd h) (n : ℕ), Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  (β : ∀ (h : ℤ) (hh : Odd h),
    (sysΩ2 (ellE ℓ h) (hfin h hh)).L ≃ₗ[ℤ_[2]] ZInQ.Contrib.PAdicHodge.H1Z (T2E (ellE ℓ h)))
  {ψ : ZInQ.Contrib.PAdicHodge.GK 2 ⊥ →* Multiplicative ℚ_[2]}
  (hK : ∀ (h : ℤ) (_ : Odd h), ZInQ.Contrib.PAdicHodge.KatoFormulaInput ψ (V2E (ellE ℓ h)))
  (coord : ∀ (h : ℤ) (_ : Odd h), ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ h)) 0 →ₗ[ℚ_[2]] ℚ_[2])
  (hcoord : ∀ (h : ℤ) (hh : Odd h), LinearMap.ker (coord h hh) = ⊥)
  (hP352 : ∀ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
    y ∈ @KΩ2 (ellE ℓ h) (hE h hh) (hfin h hh) ↔
      @ratV2 (ellE ℓ h) (hE h hh) (β h hh y) ∈ ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)))

/-- **The family of native local data** `h ↦ loc2V2` (definitions). -/
def loc2V2Fam (h : ℤ) (hh : Odd h) : EllLocalTwoII5 (ellE ℓ h) (hE h hh) :=
  @loc2V2 (ellE ℓ h) (hfin h hh) (β h hh) ψ (hK h hh) (coord h hh) (hE h hh) (hcoord h hh) (hP352 h hh)

/-- `dexpΩ` of the native family (by definition). -/
theorem loc2V2Fam_dexpΩ (h : ℤ) (hh : Odd h) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L) :
    (loc2V2Fam hE hfin β hK coord hcoord hP352 h hh).dexpΩ y =
      coord h hh (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h)) (hK h hh)
        (@ratV2 (ellE ℓ h) (hE h hh) (β h hh y))) := rfl

/-- **`hresNative`: T17 for the native family** (PROVED from `hβnat` and `hcoordnat`). -/
theorem hresNative
    (hβnat : ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
      (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])) (y : (sysΩ2 (ellE ℓ h) (hfin h hh)).L),
      β h' hh' (twistLimEquiv hh hh' c hc (hfin h hh) (hfin h' hh') y) =
        ZInQ.Contrib.PAdicHodge.H1Z.map (T := T2E (ellE ℓ h)) (T' := T2E (ellE ℓ h')) (T2Psi hh hh' c hc)
          (T2Psi_equivariant hh hh' c hc) (continuous_T2Psi hh hh' c hc) (β h hh y))
    (hcoordnat : ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
      (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])), ∃ k ∈ ({1, -1} : Set ℤ), ∀ x,
        coord h' hh' (ZInQ.Contrib.PAdicHodge.DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h'))
          (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc) x) =
          (((c ^ k : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * coord h hh x) :
    ExpStarCurveIsoNaturalII5 hE (loc2V2Fam hE hfin β hK coord hcoord hP352) := by
  intro h h' hh hh' c hc
  obtain ⟨k, hk, hkx⟩ := hcoordnat h h' hh hh' c hc
  refine ⟨k, hk, fun y => ?_⟩
  have := hE h hh
  have := hE h' hh'
  have hrat : ratV2 (ellE ℓ h') (ZInQ.Contrib.PAdicHodge.H1Z.map (T := T2E (ellE ℓ h)) (T' := T2E (ellE ℓ h'))
      (T2Psi hh hh' c hc) (T2Psi_equivariant hh hh' c hc) (continuous_T2Psi hh hh' c hc) (β h hh y)) =
      ZInQ.Contrib.PAdicHodge.H1.map (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h')) (V2Psi hh hh' c hc)
        (V2Psi_equivariant hh hh' c hc) (continuous_V2Psi hh hh' c hc) (ratV2 (ellE ℓ h) (β h hh y)) :=
    ZInQ.Contrib.PAdicHodge.rat_natural (T := T2E (ellE ℓ h)) (V := V2E (ellE ℓ h)) (T' := T2E (ellE ℓ h'))
      (V' := V2E (ellE ℓ h')) (iotaE (ellE ℓ h)) (iotaE_smul (ellE ℓ h)) (continuous_iotaE (ellE ℓ h))
      (iotaE_equivariant (ellE ℓ h)) (iotaE (ellE ℓ h')) (iotaE_smul (ellE ℓ h')) (continuous_iotaE (ellE ℓ h'))
      (iotaE_equivariant (ellE ℓ h')) (T2Psi hh hh' c hc) (T2Psi_equivariant hh hh' c hc)
      (continuous_T2Psi hh hh' c hc) (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc)
      (continuous_V2Psi hh hh' c hc) (V2Psi_iotaE hh hh' c hc) (β h hh y)
  have hexp : ZInQ.Contrib.PAdicHodge.DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h'))
      (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc)
      (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h)) (hK h hh) (ratV2 (ellE ℓ h) (β h hh y))) =
      ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h')) (hK h' hh')
        (ZInQ.Contrib.PAdicHodge.H1.map (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h')) (V2Psi hh hh' c hc)
          (V2Psi_equivariant hh hh' c hc) (continuous_V2Psi hh hh' c hc) (ratV2 (ellE ℓ h) (β h hh y))) :=
    LinearMap.congr_fun (ZInQ.Contrib.PAdicHodge.expStar_natural (V := V2E (ellE ℓ h))
      (W := V2E (ellE ℓ h')) (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc) (continuous_V2Psi hh hh' c hc)
      (hK h hh) (hK h' hh')) (ratV2 (ellE ℓ h) (β h hh y))
  calc (loc2V2Fam hE hfin β hK coord hcoord hP352 h' hh').dexpΩ
        (twistLimEquiv hh hh' c hc (hfin h hh) (hfin h' hh') y)
      = coord h' hh' (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h')) (hK h' hh')
          (ratV2 (ellE ℓ h') (β h' hh' (twistLimEquiv hh hh' c hc (hfin h hh) (hfin h' hh') y)))) :=
        loc2V2Fam_dexpΩ hE hfin β hK coord hcoord hP352 h' hh' _
    _ = coord h' hh' (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h')) (hK h' hh')
          (ratV2 (ellE ℓ h') (ZInQ.Contrib.PAdicHodge.H1Z.map (T := T2E (ellE ℓ h)) (T' := T2E (ellE ℓ h'))
            (T2Psi hh hh' c hc) (T2Psi_equivariant hh hh' c hc) (continuous_T2Psi hh hh' c hc) (β h hh y)))) :=
        congrArg (fun z => coord h' hh' (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h')) (hK h' hh')
          (ratV2 (ellE ℓ h') z))) (hβnat h h' hh hh' c hc y)
    _ = coord h' hh' (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h')) (hK h' hh')
          (ZInQ.Contrib.PAdicHodge.H1.map (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h')) (V2Psi hh hh' c hc)
            (V2Psi_equivariant hh hh' c hc) (continuous_V2Psi hh hh' c hc) (ratV2 (ellE ℓ h) (β h hh y)))) :=
        congrArg (fun z => coord h' hh' (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h')) (hK h' hh') z)) hrat
    _ = coord h' hh' (ZInQ.Contrib.PAdicHodge.DdR.mapFil0 (V := V2E (ellE ℓ h)) (W := V2E (ellE ℓ h'))
          (V2Psi hh hh' c hc) (V2Psi_equivariant hh hh' c hc)
          (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h)) (hK h hh) (ratV2 (ellE ℓ h) (β h hh y)))) :=
        congrArg (coord h' hh') hexp.symm
    _ = (((c ^ k : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * coord h hh (ZInQ.Contrib.PAdicHodge.expStar (V2E (ellE ℓ h))
          (hK h hh) (ratV2 (ellE ℓ h) (β h hh y))) := hkx _
    _ = ((c ^ k : ℤ_[2]ˣ) : ℤ_[2]) • (loc2V2Fam hE hfin β hK coord hcoord hP352 h hh).dexpΩ y :=
        (congrArg (fun q => ((c ^ k : ℤ_[2]ˣ) : ℤ_[2]) • q)
          (loc2V2Fam_dexpΩ hE hfin β hK coord hcoord hP352 h hh y)).symm

end Native

end ZInQ.Manuscript.RC.Even.ExpStar
