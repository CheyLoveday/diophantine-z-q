import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportTate
import ZInQKernel.Contrib.RC53Assist.CentralKummer.RationalKummer

/-!
# Transport of the local points and of the `2`-adic Kummer conditions

For `σ : K₁ ≃+* K₂`, `τ : K̄₁ ≃+* K̄₂` over `σ`, places `v` of `K₁` and `w = σ(v)` of `K₂`, sets
of places `S₂ = σ(S₁)` and an elliptic curve `W₁` over `K₁`, with `W₂ = σ(W₁)`:
* the points of `W₁` over `K̄₁,v` go to points of `W₂` over `K̄₂,w` along `ρ̄ = trLocCl σ hw`
  (`trLocPt`), compatibly with the Galois actions through `trGloc` and with the base points;
* the torsion comparison: `j_w(s · f(Q)) = ρ̄(j_v(Q))` for points `Q` over `K₁,S₁`, `s` the
  inner defect of the localization maps (`trCompPt`);
* the twisted local coefficient map `f_v = s • f` is compatible with `ρ̄⁻¹ (·) ρ̄` on the nose
  (`trLocCoef_smul`), so it gives a map of local cochain complexes (`trLocCochains`);
* this map sends the Kummer cocycle of a tower to the Kummer cocycle of the transported tower
  (`trLocCochains_kummer`), hence the Kummer condition into the Kummer condition
  (`trCondMap`), with the inclusions commuting on the nose (`trCondMap_ι`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain WeierstrassCurve ZInQ.Contrib.CloudB3RC53.RankCounts
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GHom GCx)

section Local

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  {v : HeightOneSpectrum (𝓞 K₁)} {w : HeightOneSpectrum (𝓞 K₂)} (hw : trPlace σ v = w)
  (W₁ : WeierstrassCurve K₁)

/-- The local curves correspond: `ρ(W₁ ⊗ K₁,v) = σ(W₁) ⊗ K₂,w`. -/
theorem trCurveV :
    (W₁.baseChange (v.adicCompletion K₁)).map (trCompl σ hw : _ →+* w.adicCompletion K₂) =
      (W₁.map (σ : K₁ →+* K₂)).baseChange (w.adicCompletion K₂) := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext fun a => trCompl_algebraMap σ hw a

/-- The curves over the algebraic closures correspond along `ρ̄`. -/
theorem trCurveA :
    ((W₁.baseChange (v.adicCompletion K₁)).baseChange
        (AlgebraicClosure (v.adicCompletion K₁))).map
      (trLocCl σ hw : _ →+* AlgebraicClosure (w.adicCompletion K₂)) =
      ((W₁.map (σ : K₁ →+* K₂)).baseChange (w.adicCompletion K₂)).baseChange
        (AlgebraicClosure (w.adicCompletion K₂)) := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  refine RingHom.ext fun a => ?_
  change trLocCl σ hw (algebraMap _ _ (algebraMap K₁ (v.adicCompletion K₁) a)) =
    algebraMap _ _ (algebraMap K₂ (w.adicCompletion K₂) (σ a))
  rw [trLocCl_algebraMap, trCompl_algebraMap]

open scoped Classical in
/-- **The local points transported**, `E₁(K̄₁,v) → E₂(K̄₂,w)` along `ρ̄`. -/
def trLocPt : PtAlg (v.adicCompletion K₁) (W₁.baseChange (v.adicCompletion K₁)) →+
    PtAlg (w.adicCompletion K₂) ((W₁.map (σ : K₁ →+* K₂)).baseChange (w.adicCompletion K₂)) :=
  (ptEquiv _ _).toAddMonoidHom.comp
    ((trPtAlong (trLocCl σ hw : _ →+* AlgebraicClosure (w.adicCompletion K₂))
      (trCurveA σ hw W₁)).comp (ptEquiv _ _).symm.toAddMonoidHom)

open scoped Classical in
theorem trLocPt_ptEquiv
    (P : ((W₁.baseChange (v.adicCompletion K₁)).baseChange
      (AlgebraicClosure (v.adicCompletion K₁))).toAffine.Point) :
    trLocPt σ hw W₁ (ptEquiv _ _ P) =
      ptEquiv _ _ (trPtAlong (trLocCl σ hw : _ →+* AlgebraicClosure (w.adicCompletion K₂))
        (trCurveA σ hw W₁) P) :=
  rfl

/-- The transported local points are compatible with the Galois actions through `trGloc`. -/
theorem trLocPt_smul (g : Gloc K₁ v)
    (X : PtAlg (v.adicCompletion K₁) (W₁.baseChange (v.adicCompletion K₁))) :
    trLocPt σ hw W₁ (g • X) = trGloc σ hw g • trLocPt σ hw W₁ X := by
  obtain ⟨P, rfl⟩ := (ptEquiv _ _).surjective X
  rw [smul_ptEquiv, trLocPt_ptEquiv, trLocPt_ptEquiv, smul_ptEquiv]
  congr 1
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · rw [Affine.Point.map_some, trPtAlong_some, trPtAlong_some, Affine.Point.map_some]
    refine some_eq_some ?_ ?_ _ _
    · change trLocCl σ hw
          ((@id Gal(AlgebraicClosure (v.adicCompletion K₁)/(v.adicCompletion K₁)) g) x) =
        trLocCl σ hw ((@id Gal(AlgebraicClosure (v.adicCompletion K₁)/(v.adicCompletion K₁)) g)
          ((trLocCl σ hw).symm (trLocCl σ hw x)))
      rw [RingEquiv.symm_apply_apply]
    · change trLocCl σ hw
          ((@id Gal(AlgebraicClosure (v.adicCompletion K₁)/(v.adicCompletion K₁)) g) y) =
        trLocCl σ hw ((@id Gal(AlgebraicClosure (v.adicCompletion K₁)/(v.adicCompletion K₁)) g)
          ((trLocCl σ hw).symm (trLocCl σ hw y)))
      rw [RingEquiv.symm_apply_apply]

variable [DecidableEq (v.adicCompletion K₁)] [DecidableEq (w.adicCompletion K₂)]

/-- The rational local points along `ρ`. -/
def trLocBase : (W₁.baseChange (v.adicCompletion K₁)).toAffine.Point →+
    ((W₁.map (σ : K₁ →+* K₂)).baseChange (w.adicCompletion K₂)).toAffine.Point :=
  trPtAlong (trCompl σ hw : _ →+* w.adicCompletion K₂) (trCurveV σ hw W₁)

/-- The transported local points are compatible with the base points. -/
theorem trLocPt_basePt (P : (W₁.baseChange (v.adicCompletion K₁)).toAffine.Point) :
    trLocPt σ hw W₁ (basePt _ _ P) = basePt _ _ (trLocBase σ hw W₁ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · refine ((congrArg (trLocPt σ hw W₁) (basePt_some h)).trans ?_).trans
      ((congrArg (basePt _ _) (trPtAlong_some _ (trCurveV σ hw W₁) h)).trans
        (basePt_some _)).symm
    exact congrArg (ptEquiv _ _) ((trPtAlong_some _ (trCurveA σ hw W₁) _).trans
      (some_eq_some (trLocCl_algebraMap σ hw x) (trLocCl_algebraMap σ hw y) _ _))

/-- **Transported towers**: the image of a division tower of `P` is a division tower of the
image of `P`. -/
theorem trTower {P : (W₁.baseChange (v.adicCompletion K₁)).toAffine.Point}
    {R : ℕ → PtAlg (v.adicCompletion K₁) (W₁.baseChange (v.adicCompletion K₁))}
    (h : IsDivTower _ _ P R) :
    IsDivTower _ ((W₁.map (σ : K₁ →+* K₂)).baseChange (w.adicCompletion K₂))
      (trLocBase σ hw W₁ P) (fun n => trLocPt σ hw W₁ (R n)) :=
  And.intro (by
      show trLocPt σ hw W₁ (R 0) = _
      rw [h.1, trLocPt_basePt])
    (fun n => by
      show 2 • trLocPt σ hw W₁ (R (n + 1)) = trLocPt σ hw W₁ (R n)
      rw [← map_nsmul, h.2 n])

variable (τ : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂)
  (hτ : ∀ x : K₁, τ (algebraMap K₁ (AlgebraicClosure K₁) x) =
    algebraMap K₂ (AlgebraicClosure K₂) (σ x))
  {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
  (hS : TrPlacesRel σ S₁ S₂)

omit [DecidableEq (v.adicCompletion K₁)] [DecidableEq (w.adicCompletion K₂)] in
/-- `j_w(s · τ(x)) = ρ̄(j_v(x))` on `K₁,S₁`. -/
theorem trEmbS (x : KS K₁ S₁) :
    embS K₂ S₂ w ((galS K₂ S₂ (trLocS σ hw τ hτ S₂)).toAlgHom (trTauS σ τ hτ hS x)) =
      trLocCl σ hw (embS K₁ S₁ v x) := by
  change decompEmb K₂ w ((resAbs K₂ S₂ (trTheta σ hw τ hτ) (trTauS σ τ hτ hS x) :
      unramifiedOutside K₂ S₂) : AlgebraicClosure K₂) =
    trLocCl σ hw (decompEmb K₁ v (x : AlgebraicClosure K₁))
  rw [resAbs_apply_coe, trTauS_apply, trTheta_spec, trEmb'_apply, RingEquiv.symm_apply_apply]

omit [DecidableEq (v.adicCompletion K₁)] [DecidableEq (w.adicCompletion K₂)] in
/-- **The torsion comparison**: `j_w(s · f(Q)) = ρ̄(j_v(Q))` for points `Q` over `K₁,S₁`. -/
theorem trCompPt (Q : Pt K₁ S₁ W₁) :
    compPt (W₁.map (σ : K₁ →+* K₂)) w
        (Affine.Point.map (galS K₂ S₂ (trLocS σ hw τ hτ S₂)).toAlgHom
          (trPtS σ τ hτ hS W₁ Q)) =
      trLocPt σ hw W₁ (compPt W₁ v Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · refine ((congrArg (fun Q => compPt (W₁.map (σ : K₁ →+* K₂)) w
        (Affine.Point.map (galS K₂ S₂ (trLocS σ hw τ hτ S₂)).toAlgHom Q))
        (trPtAlong_some _ (trCurveS σ τ hτ hS W₁) h)).trans ?_).trans
      (congrArg (ptEquiv _ _) (trPtAlong_some _ (trCurveA σ hw W₁) _)).symm
    rw [Affine.Point.map_some, compPt_some]
    exact congrArg (ptEquiv _ _)
      (some_eq_some (trEmbS σ hw τ hτ hS x) (trEmbS σ hw τ hτ hS y) _ _)

variable [W₁.IsElliptic] (hFull₁ : ∀ n, FullTorsion K₁ S₁ W₁ (2 ^ n))
  (hFull₂ : ∀ n, FullTorsion K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) (2 ^ n))

/-- **The Kummer functions correspond**: `s • f(κ_v(g)) = κ_w(ρ̄ g ρ̄⁻¹)` for the transported
tower. -/
theorem trKummerFun {P : (W₁.baseChange (v.adicCompletion K₁)).toAffine.Point}
    {R : ℕ → PtAlg (v.adicCompletion K₁) (W₁.baseChange (v.adicCompletion K₁))}
    (h : IsDivTower _ _ P R) (g : Gloc K₁ v) :
    trLocS σ hw τ hτ S₂ • trTate σ τ hτ hS W₁ (tateKummerFunOf W₁ hFull₁ v h g) =
      tateKummerFunOf (W₁.map (σ : K₁ →+* K₂)) hFull₂ w (trTower σ hw W₁ h)
        (trGloc σ hw g) := by
  refine TateS.ext' fun n => compPt_injective (W₁.map (σ : K₁ →+* K₂)) w ?_
  have e₁ : compPt W₁ v ((tateKummerFunOf W₁ hFull₁ v h g).pt n) =
      (towerKummerOf h n g : PtAlg _ _) :=
    congrArg Subtype.val (compTors_tateKummerFunOf W₁ hFull₁ v h g n)
  have e₂ : compPt (W₁.map (σ : K₁ →+* K₂)) w
      ((tateKummerFunOf (W₁.map (σ : K₁ →+* K₂)) hFull₂ w (trTower σ hw W₁ h)
        (trGloc σ hw g)).pt n) =
      (towerKummerOf (trTower σ hw W₁ h) n (trGloc σ hw g) : PtAlg _ _) :=
    congrArg Subtype.val (compTors_tateKummerFunOf _ hFull₂ w (trTower σ hw W₁ h) _ n)
  rw [e₂, coe_towerKummerOf, TateS.pt_smul, trTate_pt, trCompPt, e₁, coe_towerKummerOf, map_sub,
    trLocPt_smul]

omit [DecidableEq (v.adicCompletion K₁)] [DecidableEq (w.adicCompletion K₂)] [W₁.IsElliptic] in
/-- **The twisted local coefficient map** `f_v = s • f`. -/
def trLocCoef : ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁) →ₗ[ℤ_[2]]
    ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂))) where
  toFun m := (trLocS σ hw τ hτ S₂ • trTate σ τ hτ hS W₁ m : TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))
  map_add' a b := (congrArg (trLocS σ hw τ hτ S₂ • ·) (map_add (trTate σ τ hτ hS W₁) a b)).trans
    (smul_add (trLocS σ hw τ hτ S₂) (trTate σ τ hτ hS W₁ a) (trTate σ τ hτ hS W₁ b))
  map_smul' a m :=
    (congrArg (trLocS σ hw τ hτ S₂ • ·) (map_smul (trTate σ τ hτ hS W₁) a m)).trans
      (smul_comm (trLocS σ hw τ hτ S₂) a (trTate σ τ hτ hS W₁ m))

omit [DecidableEq (v.adicCompletion K₁)] [DecidableEq (w.adicCompletion K₂)] [W₁.IsElliptic] in
theorem trLocCoef_continuous : Continuous (trLocCoef σ hw W₁ τ hτ hS) :=
  (continuous_const_smul (trLocS σ hw τ hτ S₂) :
    Continuous fun x : TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) => trLocS σ hw τ hτ S₂ • x).comp
    (trTate_continuous σ τ hτ hS W₁)

omit [DecidableEq (v.adicCompletion K₁)] [DecidableEq (w.adicCompletion K₂)] [W₁.IsElliptic] in
/-- **`f_v` is compatible with `ρ̄⁻¹ (·) ρ̄` on the nose**: the inner defect `s` of the
localization maps is absorbed by the twist. -/
theorem trLocCoef_smul (y : Gloc K₂ w) (m : ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁)) :
    trLocCoef σ hw W₁ τ hτ hS ((trGloc σ hw).symm y • m) =
      y • trLocCoef σ hw W₁ τ hτ hS m := by
  have key : ∀ m' : TateS K₁ S₁ W₁,
      trLocS σ hw τ hτ S₂ • trTate σ τ hτ hS W₁ (locMap K₁ S₁ v ((trGloc σ hw).symm y) • m') =
        locMap K₂ S₂ w y • (trLocS σ hw τ hτ S₂ • trTate σ τ hτ hS W₁ m') := fun m' => by
    rw [trLocMap σ hw τ hτ hS y, trTate_smul, ContinuousMulEquiv.apply_symm_apply, smul_smul,
      smul_smul]
    congr 1
    group
  exact key m

omit [DecidableEq (v.adicCompletion K₁)] [DecidableEq (w.adicCompletion K₂)] [W₁.IsElliptic] in
/-- **The local cochain map** `φ_{L,v}` of the compatible pair `(ρ̄⁻¹ (·) ρ̄, s • f)`. -/
def trLocCochains :
    contCochains ℤ_[2] (Gloc K₁ v) (ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁)) ⟶
      contCochains ℤ_[2] (Gloc K₂ w)
        (ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))) :=
  contCochainsMap ((trGloc σ hw).symm : Gloc K₂ w →ₜ* Gloc K₁ v) (trLocCoef σ hw W₁ τ hτ hS)
    (trLocCoef_continuous σ hw W₁ τ hτ hS) (trLocCoef_smul σ hw W₁ τ hτ hS)

/-- **The Kummer cocycles correspond**: `φ_{L,v}` sends the Kummer cocycle of a tower to the
Kummer cocycle of the transported tower. -/
theorem trLocCochains_kummer {P : (W₁.baseChange (v.adicCompletion K₁)).toAffine.Point}
    {R : ℕ → PtAlg (v.adicCompletion K₁) (W₁.baseChange (v.adicCompletion K₁))}
    (h : IsDivTower _ _ P R) :
    ((trLocCochains σ hw W₁ τ hτ hS).f 1).hom (tateKummerCocycleOf W₁ hFull₁ v h) =
      tateKummerCocycleOf (W₁.map (σ : K₁ →+* K₂)) hFull₂ w (trTower σ hw W₁ h) := by
  apply Subtype.ext
  funext x
  have e := trKummerFun σ hw W₁ τ hτ hS hFull₁ hFull₂ h ((trGloc σ hw).symm (x 0))
  rw [ContinuousMulEquiv.apply_symm_apply] at e
  exact e

/-- `φ_{L,v}` maps `Z_v ⊔ B¹` into `Z_w ⊔ B¹`. -/
theorem trSup_le :
    tateKummerZ W₁ hFull₁ v ⊔
        contB1 ℤ_[2] (Gloc K₁ v) (ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁)) ≤
      (tateKummerZ (W₁.map (σ : K₁ →+* K₂)) hFull₂ w ⊔
        contB1 ℤ_[2] (Gloc K₂ w)
          (ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂))))).comap
        ((trLocCochains σ hw W₁ τ hτ hS).f 1).hom := by
  refine sup_le ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨P, rfl⟩
    have hm := tateKummerCocycleOf_mem_sup (W₁.map (σ : K₁ →+* K₂)) hFull₂ w
      (trTower σ hw W₁ (isDivTower_divTower _ _ P))
    rw [← trLocCochains_kummer σ hw W₁ τ hτ hS hFull₁ hFull₂ (isDivTower_divTower _ _ P)] at hm
    exact hm
  · intro b hb
    obtain ⟨c, rfl⟩ := (mem_contB1_iff b).1 hb
    refine Submodule.mem_sup_right ((mem_contB1_iff _).2
      ⟨((trLocCochains σ hw W₁ τ hτ hS).f 0).hom c, ?_⟩)
    have hc := congrArg (fun f => ModuleCat.Hom.hom f c)
      ((trLocCochains σ hw W₁ τ hτ hS).comm 0 1)
    simp only [ModuleCat.hom_comp] at hc
    exact hc

/-- `φ_{L,v}` preserves the terms of the Kummer conditions. -/
theorem trCondP_mem : ∀ (n : ℕ)
    (x : contCochain ℤ_[2] (Gloc K₁ v) (ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁)) n),
    x ∈ condP (tateKummerZ W₁ hFull₁ v) n →
      ((trLocCochains σ hw W₁ τ hτ hS).f n).hom x ∈
        condP (tateKummerZ (W₁.map (σ : K₁ →+* K₂)) hFull₂ w) n
  | 0, _, _ => Submodule.mem_top (R := ℤ_[2])
      (M := contCochain ℤ_[2] (Gloc K₂ w)
        (ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))) 0)
  | 1, _, hx => trSup_le σ hw W₁ τ hτ hS hFull₁ hFull₂ hx
  | n + 2, x, hx => by
      have hx0 : x = 0 := (Submodule.mem_bot _).1 hx
      subst hx0
      exact (Submodule.mem_bot ℤ_[2] (M := contCochain ℤ_[2] (Gloc K₂ w)
        (ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))) (n + 2))).2
        (map_zero _)

/-- **The map of Kummer conditions** `φ_{U,v}`. -/
def trCondMap :
    GHom (tateKummerCondition W₁ hFull₁ v)
      (tateKummerCondition (W₁.map (σ : K₁ →+* K₂)) hFull₂ w) :=
  natHom ((condSubCx _ (tateKummerZ_cocycle W₁ hFull₁ v)).map
    (condSubCx _ (tateKummerZ_cocycle (W₁.map (σ : K₁ →+* K₂)) hFull₂ w))
    (trLocCochains σ hw W₁ τ hτ hS) (trCondP_mem σ hw W₁ τ hτ hS hFull₁ hFull₂))

/-- **The inclusions of the Kummer conditions commute with `φ_U` and `φ_L` on the nose.** -/
theorem trCondMap_ι (i : ℤ) (x : (tateKummerCondition W₁ hFull₁ v).X i) :
    (tateKummerConditionι (W₁.map (σ : K₁ →+* K₂)) hFull₂ w).f i i rfl
        ((trCondMap σ hw W₁ τ hτ hS hFull₁ hFull₂).f i i rfl x) =
      (natHom (trLocCochains σ hw W₁ τ hτ hS)).f i i rfl
        ((tateKummerConditionι W₁ hFull₁ v).f i i rfl x) := by
  have h1 := natHom_comp_apply ((condSubCx _ (tateKummerZ_cocycle W₁ hFull₁ v)).map
    (condSubCx _ (tateKummerZ_cocycle (W₁.map (σ : K₁ →+* K₂)) hFull₂ w))
    (trLocCochains σ hw W₁ τ hτ hS) (trCondP_mem σ hw W₁ τ hτ hS hFull₁ hFull₂))
    (condSubCx _ (tateKummerZ_cocycle (W₁.map (σ : K₁ →+* K₂)) hFull₂ w)).ι i x
  have h2 := natHom_comp_apply (condSubCx _ (tateKummerZ_cocycle W₁ hFull₁ v)).ι
    (trLocCochains σ hw W₁ τ hτ hS) i x
  exact h1.symm.trans ((congrArg (fun ψ => (natHom ψ).f i i rfl x)
    (SubCx.map_ι (condSubCx _ (tateKummerZ_cocycle W₁ hFull₁ v))
      (condSubCx _ (tateKummerZ_cocycle (W₁.map (σ : K₁ →+* K₂)) hFull₂ w))
      (trLocCochains σ hw W₁ τ hτ hS) (trCondP_mem σ hw W₁ τ hτ hS hFull₁ hFull₂))).trans h2)

end Local

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
