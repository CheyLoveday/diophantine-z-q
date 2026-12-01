import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportLoc
import ZInQKernel.Contrib.OneProof.RC.LambdaCoef.Tate

/-!
# Transport of the points over `K_S` and of the Tate module

For `σ : K₁ ≃+* K₂`, `τ : K̄₁ ≃+* K̄₂` over `σ`, sets of places `S₂ = σ(S₁)` and a curve `W₁` over
`K₁`, with `W₂ = σ(W₁)` (`W₁.map σ`):
* points along an injective ring map, landing on a curve given up to equality (`trPtAlong`);
* the points of `W₁` over `K₁,S₁` go to points of `W₂` over `K₂,S₂` (`trPtS`), compatibly with
  the Galois actions through `trGKS` (`trPtS_smul`);
* the `2`-adic Tate modules: `trTate : T₂E₁ →ₗ[ℤ₂] T₂E₂`, continuous, bijective, with
  `f(g • m) = γ(g) • f(m)` (`trTate_smul`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain WeierstrassCurve ZInQ.Contrib.CloudB3RC53.RankCounts
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.KummerMaps

/-! ### Points along an injective ring map -/

section Along

variable {F L : Type*} [Field F] [Field L] [DecidableEq F] [DecidableEq L]

/-- The points of two equal curves. -/
def trPtCongr {C C' : WeierstrassCurve L} (h : C = C') :
    C.toAffine.Point ≃+ C'.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

theorem trPtCongr_some {C C' : WeierstrassCurve L} (h : C = C') {x y : L}
    (hxy : C.toAffine.Nonsingular x y) :
    trPtCongr h (.some x y hxy) = .some x y (h ▸ hxy) := by
  subst h
  rfl

omit [DecidableEq F] [DecidableEq L] in
theorem trNonsing (f : F →+* L) {C : WeierstrassCurve F} {C' : WeierstrassCurve L}
    (h : C.map f = C') {x y : F} (hxy : C.toAffine.Nonsingular x y) :
    C'.toAffine.Nonsingular (f x) (f y) := by
  subst h
  exact (C.toAffine.map_nonsingular f.injective x y).2 hxy

/-- **Points along an injective ring map** `f : F →+* L`, landing on a curve `C' = C.map f`. -/
def trPtAlong (f : F →+* L) {C : WeierstrassCurve F} {C' : WeierstrassCurve L}
    (h : C.map f = C') : C.toAffine.Point →+ C'.toAffine.Point :=
  (trPtCongr h).toAddMonoidHom.comp
    { toFun := Affine.Point.mapAlong f f.injective
      map_zero' := Affine.Point.mapAlong_zero f f.injective
      map_add' := Affine.Point.mapAlong_add f f.injective }

theorem trPtAlong_some (f : F →+* L) {C : WeierstrassCurve F} {C' : WeierstrassCurve L}
    (h : C.map f = C') {x y : F} (hxy : C.toAffine.Nonsingular x y) :
    trPtAlong f h (.some x y hxy) = .some (f x) (f y) (trNonsing f h hxy) := by
  change trPtCongr h (Affine.Point.mapAlong f f.injective (.some x y hxy)) = _
  rw [Affine.Point.mapAlong_some, trPtCongr_some]

theorem trPtAlong_injective (f : F →+* L) {C : WeierstrassCurve F} {C' : WeierstrassCurve L}
    (h : C.map f = C') : Function.Injective (trPtAlong f h) :=
  (trPtCongr h).injective.comp (Affine.Point.mapAlong_injective f f.injective)

theorem trPtAlong_surjective (f : F →+* L) (hf : Function.Surjective f) {C : WeierstrassCurve F}
    {C' : WeierstrassCurve L} (h : C.map f = C') : Function.Surjective (trPtAlong f h) := by
  intro Q
  rcases Q with _ | ⟨x, y, hxy⟩
  · exact ⟨0, (map_zero _).trans Affine.Point.zero_def⟩
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    have hab : C.toAffine.Nonsingular a b := by
      subst h
      exact (C.toAffine.map_nonsingular f.injective a b).1 hxy
    exact ⟨.some a b hab, trPtAlong_some f h hab⟩

end Along

/-! ### Points over `K_S` and the Tate module -/

section Global

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  (τ : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂)
  (hτ : ∀ x : K₁, τ (algebraMap K₁ (AlgebraicClosure K₁) x) =
    algebraMap K₂ (AlgebraicClosure K₂) (σ x))
  {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
  (hS : TrPlacesRel σ S₁ S₂) (W₁ : WeierstrassCurve K₁)

/-- The base change of `W₁` to `K₁,S₁`, transported along `τ`, is the base change of `σ(W₁)`. -/
theorem trCurveS :
    (W₁.baseChange (KS K₁ S₁)).map (trTauS σ τ hτ hS : KS K₁ S₁ →+* KS K₂ S₂) =
      (W₁.map (σ : K₁ →+* K₂)).baseChange (KS K₂ S₂) := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map]
  congr 1
  refine RingHom.ext fun a => ?_
  exact trTauS_algebraMap σ τ hτ hS a

/-- **The points of `W₁` over `K₁,S₁` transported to points of `σ(W₁)` over `K₂,S₂`.** -/
def trPtS : Pt K₁ S₁ W₁ →+ Pt K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) :=
  trPtAlong (trTauS σ τ hτ hS : KS K₁ S₁ →+* KS K₂ S₂) (trCurveS σ τ hτ hS W₁)

theorem trPtS_injective : Function.Injective (trPtS σ τ hτ hS W₁) :=
  trPtAlong_injective _ _

theorem trPtS_surjective : Function.Surjective (trPtS σ τ hτ hS W₁) :=
  trPtAlong_surjective _ (trTauS σ τ hτ hS).surjective _

/-- The transported points are compatible with the Galois actions through `trGKS`. -/
theorem trPtS_smul (g : GKS K₁ S₁) (P : Pt K₁ S₁ W₁) :
    trPtS σ τ hτ hS W₁ (Affine.Point.map (galS K₁ S₁ g).toAlgHom P) =
      Affine.Point.map (galS K₂ S₂ (trGKS σ τ hτ hS g)).toAlgHom (trPtS σ τ hτ hS W₁ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero]
  · rw [Affine.Point.map_some, trPtS, trPtAlong_some, trPtAlong_some, Affine.Point.map_some]
    refine some_eq_some ?_ ?_ _ _
    · change trTauS σ τ hτ hS (galS K₁ S₁ g x) =
        trTauS σ τ hτ hS (galS K₁ S₁ g ((trTauS σ τ hτ hS).symm (trTauS σ τ hτ hS x)))
      rw [RingEquiv.symm_apply_apply]
    · change trTauS σ τ hτ hS (galS K₁ S₁ g y) =
        trTauS σ τ hτ hS (galS K₁ S₁ g ((trTauS σ τ hτ hS).symm (trTauS σ τ hτ hS y)))
      rw [RingEquiv.symm_apply_apply]

theorem trPtS_mem_tors {N : ℤ} {P : Pt K₁ S₁ W₁}
    (hP : P ∈ AddSubgroup.torsionBy (Pt K₁ S₁ W₁) N) :
    trPtS σ τ hτ hS W₁ P ∈ AddSubgroup.torsionBy (Pt K₂ S₂ (W₁.map (σ : K₁ →+* K₂))) N := by
  have hP' : N • P = 0 := (Submodule.mem_torsionBy_iff _ _).mp hP
  change _ ∈ Submodule.torsionBy ℤ _ N
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul, hP', map_zero]

/-- The transported points on `2^n`-torsion. -/
def trLev (n : ℕ) : Lev K₁ S₁ W₁ n →+ Lev K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) n where
  toFun P := ⟨trPtS σ τ hτ hS W₁ P, trPtS_mem_tors σ τ hτ hS W₁ P.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem trTate_mem (P : TateS K₁ S₁ W₁) :
    (fun n => trLev σ τ hτ hS W₁ n ((P : ∀ n, Lev K₁ S₁ W₁ n) n)) ∈
      tateSub K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) := by
  intro n
  apply Subtype.ext
  change 2 • trPtS σ τ hτ hS W₁ (P.pt (n + 1)) = trPtS σ τ hτ hS W₁ (P.pt n)
  rw [← map_nsmul, P.two_smul_pt]

/-- **The Tate modules**, `T₂E₁ →ₗ[ℤ₂] T₂E₂`, levelwise transport of points. -/
def trTate : TateS K₁ S₁ W₁ →ₗ[ℤ_[2]] TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) where
  toFun P := ⟨_, trTate_mem σ τ hτ hS W₁ P⟩
  map_add' P Q := TateS.ext' fun n => map_add (trPtS σ τ hτ hS W₁) (P.pt n) (Q.pt n)
  map_smul' a P := TateS.ext' fun n => map_nsmul (trPtS σ τ hτ hS W₁) (resN n a) (P.pt n)

theorem trTate_pt (P : TateS K₁ S₁ W₁) (n : ℕ) :
    (trTate σ τ hτ hS W₁ P).pt n = trPtS σ τ hτ hS W₁ (P.pt n) :=
  rfl

/-- **`f(g • m) = γ(g) • f(m)`** for the Tate modules. -/
theorem trTate_smul (g : GKS K₁ S₁) (P : TateS K₁ S₁ W₁) :
    trTate σ τ hτ hS W₁ (g • P) = trGKS σ τ hτ hS g • trTate σ τ hτ hS W₁ P :=
  TateS.ext' fun n => trPtS_smul σ τ hτ hS W₁ g (P.pt n)

attribute [local instance] levTop

theorem trTate_continuous : Continuous (trTate σ τ hτ hS W₁) :=
  continuous_induced_rng.mpr (continuous_pi fun n =>
    (continuous_of_discreteTopology (f := trLev σ τ hτ hS W₁ n)).comp (continuous_projLev n))

theorem trTate_injective : Function.Injective (trTate σ τ hτ hS W₁) := fun _ _ h =>
  TateS.ext' fun n => trPtS_injective σ τ hτ hS W₁ (congrArg (fun R => TateS.pt R n) h)

theorem trTate_surjective : Function.Surjective (trTate σ τ hτ hS W₁) := by
  intro Q
  let g := Function.surjInv (trPtS_surjective σ τ hτ hS W₁)
  have hg : ∀ x, trPtS σ τ hτ hS W₁ (g x) = x := Function.surjInv_eq _
  have hmem : ∀ n, g (Q.pt n) ∈ AddSubgroup.torsionBy (Pt K₁ S₁ W₁) ((2 ^ n : ℕ) : ℤ) :=
    fun n => by
      rw [mem_lev_iff]
      apply trPtS_injective σ τ hτ hS W₁
      rw [map_nsmul, hg, map_zero]
      exact two_pow_nsmul_lev (Q.1 n)
  refine ⟨⟨fun n => ⟨g (Q.pt n), hmem n⟩, fun n => ?_⟩, TateS.ext' fun n => hg (Q.pt n)⟩
  apply Subtype.ext
  change 2 • g (Q.pt (n + 1)) = g (Q.pt n)
  apply trPtS_injective σ τ hτ hS W₁
  rw [map_nsmul, hg, hg, Q.two_smul_pt]

end Global

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
