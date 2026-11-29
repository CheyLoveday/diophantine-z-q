import Mathlib

/-!
# Inversion of injective holomorphic maps

The complex-analytic step "a bijective holomorphic map of Riemann surfaces is biholomorphic",
proved for open subsets of `ℂ`, for one-dimensional complex normed spaces, and for Mathlib's
complex manifolds modelled on such a space (charts with holomorphic transition maps).

* `nhds_le_map_nhds`, `isOpen_image`: an injective holomorphic map on an open set is open
  (the open mapping theorem; injectivity excludes the locally constant alternative).
* `differentiableAt_invFunOn`: its inverse is holomorphic at every point of the image. Where the
  derivative might vanish, the zeros of the derivative are isolated, so the inverse is
  holomorphic on a punctured neighbourhood and continuous at the point; Riemann's removable
  singularity theorem concludes.
* `deriv_ne_zero`: so the derivative never vanishes (chain rule).
* `biholomorphic_onto_image`, `exists_inverse`: the one-variable statement, on `ℂ` and on a
  one-dimensional complex normed space.
* `range_mem_nhds_and_mdifferentiableAt`, `exists_homeomorph_of_bijective`: on complex
  manifolds of dimension one, a left inverse of an injective holomorphic map is holomorphic on
  the (open) range, and a bijective holomorphic map is a homeomorphism with holomorphic inverse.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology Set Function
open scoped Manifold

namespace DelignePSMilne.HolInversion

/-! ## 1. One complex variable -/

/-- **`ℂ` has no isolated points.** Hypothesis `h`: `w = z` for every `w` near `z`. This is
impossible, since the punctured neighbourhood filter of `z` in `ℂ` is not trivial. -/
theorem false_of_eventually_eq {z : ℂ} (h : ∀ᶠ w in 𝓝 z, w = z) : False := by
  have h2 : ∀ᶠ w in 𝓝[≠] z, False := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with w hw1 hw2
    exact hw2 hw1
  exact h2.exists.elim fun _ h => h

variable {f : ℂ → ℂ} {U : Set ℂ}

/-- **Open mapping for injective holomorphic maps.** Hypotheses: `U` is open (`hU`), `f` is
complex differentiable on `U` (`hf`) and injective on `U` (`hinj`), and `z ∈ U` (`hz`). Then
`f` maps every neighbourhood of `z` onto a neighbourhood of `f z`. -/
theorem nhds_le_map_nhds (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {z : ℂ} (hz : z ∈ U) : 𝓝 (f z) ≤ map f (𝓝 z) := by
  rcases (hf.analyticAt (hU.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exact (false_of_eventually_eq ((h.and (hU.mem_nhds hz)).mono
      fun w hw => hinj hw.2 hz hw.1)).elim
  · exact h

/-- **The image of an open set is open.** Hypotheses: `U` is open (`hU`), `f` is complex
differentiable on `U` (`hf`) and injective on `U` (`hinj`). Then `f '' U` is open. -/
theorem isOpen_image (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  exact nhds_le_map_nhds hU hf hinj hz (image_mem_map (hU.mem_nhds hz))

/-- **The inverse is continuous.** Hypotheses: `U` is open (`hU`), `f` is complex
differentiable on `U` (`hf`) and injective on `U` (`hinj`), and `z ∈ U` (`hz`). Then the
inverse `invFunOn f U` is continuous at `f z`. -/
theorem continuousAt_invFunOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {z : ℂ} (hz : z ∈ U) : ContinuousAt (invFunOn f U) (f z) := by
  rw [ContinuousAt, hinj.leftInvOn_invFunOn hz]
  intro V hV
  have hVU : V ∩ U ∈ 𝓝 z := inter_mem hV (hU.mem_nhds hz)
  refine mem_map.2 (mem_of_superset (nhds_le_map_nhds hU hf hinj hz (image_mem_map hVU)) ?_)
  rintro _ ⟨w, hw, rfl⟩
  show invFunOn f U (f w) ∈ V
  rw [hinj.leftInvOn_invFunOn hw.2]
  exact hw.1

/-- **The derivative of the inverse where `f' ≠ 0`.** Hypotheses: `U` is open (`hU`), `f` is
complex differentiable on `U` (`hf`) and injective on `U` (`hinj`), `z ∈ U` (`hz`), and
`deriv f z ≠ 0` (`hd`). Then `invFunOn f U` has derivative `(deriv f z)⁻¹` at `f z`. -/
theorem hasDerivAt_invFunOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {z : ℂ} (hz : z ∈ U) (hd : deriv f z ≠ 0) :
    HasDerivAt (invFunOn f U) (deriv f z)⁻¹ (f z) := by
  have hfd : HasDerivAt f (deriv f z) (invFunOn f U (f z)) := by
    rw [hinj.leftInvOn_invFunOn hz]
    exact ((hf z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  refine HasDerivAt.of_local_left_inverse (continuousAt_invFunOn hU hf hinj hz) hfd hd ?_
  filter_upwards [(isOpen_image hU hf hinj).mem_nhds (mem_image_of_mem f hz)] with y hy
  exact invFunOn_eq hy

/-- **The inverse is holomorphic.** Hypotheses: `U` is open (`hU`), `f` is complex
differentiable on `U` (`hf`) and injective on `U` (`hinj`), and `z ∈ U` (`hz`). Then
`invFunOn f U` is complex differentiable at `f z`. If `deriv f z ≠ 0` this is
`hasDerivAt_invFunOn`. Otherwise `deriv f`, which is analytic, does not vanish identically near
`z` (else `f` would be constant on a ball, against injectivity), so it vanishes nowhere on a
punctured neighbourhood of `z`; the inverse is then complex differentiable on a punctured
neighbourhood of `f z` and continuous at `f z`, and the removable singularity theorem applies. -/
theorem differentiableAt_invFunOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℂ (invFunOn f U) (f z) := by
  rcases eq_or_ne (deriv f z) 0 with _ | hd
  · have han : AnalyticAt ℂ (deriv f) z := (hf.analyticAt (hU.mem_nhds hz)).deriv
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (hU.mem_nhds hz))
      refine false_of_eventually_eq (z := z) ?_
      filter_upwards [Metric.ball_mem_nhds z hr] with w hw
      have hconst : f w = f z :=
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
          (hf.mono fun v hv => (hball v hv).2) (fun v hv => (hball v hv).1) hw
          (Metric.mem_ball_self hr)
      exact hinj (hball w hw).2 hz hconst
    · obtain ⟨W, hW, hWo, hzW⟩ :=
        eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1 hne).and (hU.mem_nhds hz))
      have hS : f '' W ∈ 𝓝 (f z) :=
        nhds_le_map_nhds hU hf hinj hz (image_mem_map (hWo.mem_nhds hzW))
      have hdiff : DifferentiableOn ℂ (invFunOn f U) (f '' W \ {f z}) := by
        rintro _ ⟨⟨w, hw, rfl⟩, hwz⟩
        have hwz' : w ≠ z := fun h => hwz (congrArg f h)
        exact (hasDerivAt_invFunOn hU hf hinj (hW w hw).2
          ((hW w hw).1 hwz')).differentiableAt.differentiableWithinAt
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hS).1
        ⟨hdiff, continuousAt_invFunOn hU hf hinj hz⟩).differentiableAt hS
  · exact (hasDerivAt_invFunOn hU hf hinj hz hd).differentiableAt

/-- **The derivative of an injective holomorphic map vanishes nowhere.** Hypotheses: `U` is
open (`hU`), `f` is complex differentiable on `U` (`hf`) and injective on `U` (`hinj`), and
`z ∈ U` (`hz`). Then `deriv f z ≠ 0`, by the chain rule for `f ∘ invFunOn f U = id` near
`f z` (`differentiableAt_invFunOn`). -/
theorem deriv_ne_zero (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  intro h0
  have hfd : HasDerivAt f (deriv f z) (invFunOn f U (f z)) := by
    rw [hinj.leftInvOn_invFunOn hz]
    exact ((hf z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hcomp := hfd.comp (f z) (differentiableAt_invFunOn hU hf hinj hz).hasDerivAt
  have hid : HasDerivAt (f ∘ invFunOn f U) 1 (f z) := by
    refine (hasDerivAt_id (f z)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_image hU hf hinj).mem_nhds (mem_image_of_mem f hz)] with y hy
    exact invFunOn_eq hy
  have h1 := hcomp.unique hid
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- **Inversion in one variable.** Hypotheses: `U` is open (`hU`), `f` is complex
differentiable on `U` (`hf`) and injective on `U` (`hinj`). Then `f '' U` is open, `deriv f`
vanishes nowhere on `U`, and `invFunOn f U` maps `f '' U` to `U`, inverts `f` on both sides
and is complex differentiable on `f '' U`: `f` is a biholomorphism of `U` onto `f '' U`. -/
theorem biholomorphic_onto_image (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) :
    IsOpen (f '' U) ∧ (∀ z ∈ U, deriv f z ≠ 0) ∧ MapsTo (invFunOn f U) (f '' U) U ∧
      LeftInvOn (invFunOn f U) f U ∧ RightInvOn (invFunOn f U) f (f '' U) ∧
      DifferentiableOn ℂ (invFunOn f U) (f '' U) := by
  refine ⟨isOpen_image hU hf hinj, fun z hz => deriv_ne_zero hU hf hinj hz,
    fun y hy => invFunOn_mem hy, hinj.leftInvOn_invFunOn, fun y hy => invFunOn_eq hy, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (differentiableAt_invFunOn hU hf hinj hz).differentiableWithinAt

/-! ## 2. A one-dimensional complex normed space -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Inversion on a one-dimensional space.** Hypotheses: `E` has dimension one over `ℂ`
(`hE`); `U ⊆ E` is open (`hU`); `g : E → E` is complex differentiable on `U` (`hg`) and
injective on `U` (`hinj`). Then `g '' U` is open, and some `k` maps `g '' U` to `U`, inverts
`g` on both sides (`k (g z) = z` on `U`, `g (k y) = y` on `g '' U`) and is complex
differentiable on `g '' U`. Transported from `biholomorphic_onto_image` along `E ≃L[ℂ] ℂ`. -/
theorem exists_inverse (hE : Module.finrank ℂ E = 1) {g : E → E} {U : Set E} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hinj : InjOn g U) :
    IsOpen (g '' U) ∧ ∃ k : E → E, MapsTo k (g '' U) U ∧ LeftInvOn k g U ∧
      RightInvOn k g (g '' U) ∧ DifferentiableOn ℂ k (g '' U) := by
  let e : E ≃L[ℂ] ℂ :=
    (LinearEquiv.ofFinrankEq E ℂ (by rw [hE, Module.finrank_self])).toContinuousLinearEquiv
  have hU₁ : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hg₁ : DifferentiableOn ℂ (e ∘ g ∘ e.symm) (e.symm ⁻¹' U) :=
    e.differentiable.comp_differentiableOn (hg.comp e.symm.differentiableOn fun _ hx => hx)
  have hinj₁ : InjOn (e ∘ g ∘ e.symm) (e.symm ⁻¹' U) := by
    intro a ha b hb hab
    exact e.symm.injective (hinj ha hb (e.injective hab))
  obtain ⟨ho, -, hmaps, hleft, hright, hdiff⟩ := biholomorphic_onto_image hU₁ hg₁ hinj₁
  have himg : g '' U = e ⁻¹' ((e ∘ g ∘ e.symm) '' (e.symm ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, by simpa using hz, by simp⟩
    · rintro ⟨w, hw, hwy⟩
      refine ⟨e.symm w, hw, e.injective ?_⟩
      simpa using hwy
  refine ⟨by rw [himg]; exact ho.preimage e.continuous,
    e.symm ∘ invFunOn (e ∘ g ∘ e.symm) (e.symm ⁻¹' U) ∘ e,
    fun y hy => hmaps (by rwa [himg] at hy), fun z hz => ?_, fun y hy => ?_, ?_⟩
  · have h := hleft (show e z ∈ e.symm ⁻¹' U by simpa using hz)
    simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h ⊢
    rw [h, ContinuousLinearEquiv.symm_apply_apply]
  · exact e.injective (hright (by rwa [himg] at hy))
  · rw [himg]
    exact e.symm.differentiable.comp_differentiableOn
      (hdiff.comp e.differentiableOn fun _ hx => hx)

/-! ## 3. Complex manifolds of dimension one -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]

/-- **A left inverse of an injective holomorphic map is holomorphic on the range.**
Hypotheses: `E` has dimension one over `ℂ` (`hE`); `M`, `N` are complex manifolds modelled on
`E` (the instances: charts with holomorphic transition maps); `F : M → N` is holomorphic
(`hF`) and injective (`hinj`); `G` is a left inverse of `F` (`hG`); `x₀ : M`. Then `range F`
is a neighbourhood of `F x₀` and `G` is holomorphic at `F x₀`. In the charts at `x₀` and
`F x₀`, `F` is an injective holomorphic map of an open set of `E` (`exists_inverse`). -/
theorem range_mem_nhds_and_mdifferentiableAt (hE : Module.finrank ℂ E = 1) {F : M → N}
    {G : N → M} (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F) (hinj : Injective F)
    (hG : ∀ x, G (F x) = x) (x₀ : M) :
    range F ∈ 𝓝 (F x₀) ∧ MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) G (F x₀) := by
  have hUo : IsOpen ((chartAt E x₀).target ∩
      (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)) :=
    (chartAt E x₀).continuousOn_symm.isOpen_inter_preimage (chartAt E x₀).open_target
      ((chartAt E (F x₀)).open_source.preimage hF.continuous)
  have hx₀ : chartAt E x₀ x₀ ∈ (chartAt E x₀).target ∩
      (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source) := by
    refine ⟨(chartAt E x₀).map_source (mem_chart_source E x₀), ?_⟩
    show F ((chartAt E x₀).symm (chartAt E x₀ x₀)) ∈ (chartAt E (F x₀)).source
    rw [(chartAt E x₀).left_inv (mem_chart_source E x₀)]
    exact mem_chart_source E (F x₀)
  have hfd : DifferentiableOn ℂ (chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm)
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)) := by
    intro z hz
    have h := ((mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E))
      ((chartAt E x₀).map_target hz.1) hz.2).1 (hF ((chartAt E x₀).symm z))).2
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, id_comp, comp_id,
      differentiableWithinAt_univ] at h
    rw [(chartAt E x₀).right_inv hz.1] at h
    exact h.differentiableWithinAt
  have hinjU : InjOn (chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm)
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)) := by
    intro a ha b hb hab
    exact (chartAt E x₀).symm.injOn ha.1 hb.1
      (hinj ((chartAt E (F x₀)).injOn ha.2 hb.2 hab))
  obtain ⟨himo, k, hmaps, hleft, hright, hkd⟩ := exists_inverse hE hUo hfd hinjU
  -- on `V`, `F` is onto and `G = φ⁻¹ ∘ k ∘ ψ`
  have hVo : IsOpen ((chartAt E (F x₀)).source ∩ (chartAt E (F x₀)) ⁻¹'
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)))) :=
    (chartAt E (F x₀)).continuousOn.isOpen_inter_preimage (chartAt E (F x₀)).open_source himo
  have hψx₀ : chartAt E (F x₀) (F x₀) ∈ (chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) ''
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)) := by
    refine ⟨chartAt E x₀ x₀, hx₀, ?_⟩
    simp only [comp_apply, (chartAt E x₀).left_inv (mem_chart_source E x₀)]
  have hFx₀V : F x₀ ∈ (chartAt E (F x₀)).source ∩ (chartAt E (F x₀)) ⁻¹'
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source))) :=
    ⟨mem_chart_source E (F x₀), hψx₀⟩
  have hkey : ∀ y ∈ (chartAt E (F x₀)).source ∩ (chartAt E (F x₀)) ⁻¹'
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source))),
      F ((chartAt E x₀).symm (k (chartAt E (F x₀) y))) = y ∧
        G y = (chartAt E x₀).symm (k (chartAt E (F x₀) y)) := by
    intro y hy
    have h1 : F ((chartAt E x₀).symm (k (chartAt E (F x₀) y))) = y :=
      (chartAt E (F x₀)).injOn (hmaps hy.2).2 hy.1 (hright hy.2)
    refine ⟨h1, ?_⟩
    conv_lhs => rw [← h1]
    exact hG _
  refine ⟨mem_of_superset (hVo.mem_nhds hFx₀V) fun y hy => ⟨_, (hkey y hy).1⟩, ?_⟩
  -- holomorphy of `G` at `F x₀`, in the charts at `F x₀` and `x₀`
  have hk₀ : DifferentiableAt ℂ k (chartAt E (F x₀) (F x₀)) :=
    hkd.differentiableAt (himo.mem_nhds hψx₀)
  have hcont : ContinuousAt G (F x₀) := by
    have hc1 : ContinuousAt (k ∘ chartAt E (F x₀)) (F x₀) :=
      hk₀.continuousAt.comp ((chartAt E (F x₀)).continuousAt (mem_chart_source E (F x₀)))
    have hc : ContinuousAt ((chartAt E x₀).symm ∘ k ∘ chartAt E (F x₀)) (F x₀) :=
      ContinuousAt.comp (f := k ∘ chartAt E (F x₀))
        ((chartAt E x₀).continuousAt_symm (hmaps hψx₀).1) hc1
    refine hc.congr ?_
    filter_upwards [hVo.mem_nhds hFx₀V] with y hy
    exact ((hkey y hy).2).symm
  have hGx₀ : G (F x₀) ∈ (chartAt E x₀).source := by
    rw [hG]
    exact mem_chart_source E x₀
  refine (mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E))
    (mem_chart_source E (F x₀)) hGx₀).2 ⟨hcont, ?_⟩
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, id_comp, comp_id, differentiableWithinAt_univ]
  refine hk₀.congr_of_eventuallyEq ?_
  have hWo : IsOpen ((chartAt E (F x₀)).target ∩
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)))) :=
    (chartAt E (F x₀)).open_target.inter himo
  filter_upwards [hWo.mem_nhds ⟨(chartAt E (F x₀)).map_source (mem_chart_source E (F x₀)),
    hψx₀⟩] with w hw
  have hwV : (chartAt E (F x₀)).symm w ∈ (chartAt E (F x₀)).source ∩ (chartAt E (F x₀)) ⁻¹'
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source))) := by
    refine ⟨(chartAt E (F x₀)).map_target hw.1, ?_⟩
    rw [mem_preimage, (chartAt E (F x₀)).right_inv hw.1]
    exact hw.2
  simp only [comp_apply]
  rw [(hkey _ hwV).2, (chartAt E (F x₀)).right_inv hw.1,
    (chartAt E x₀).right_inv (hmaps hw.2).1]

/-- **The range of an injective holomorphic map is open.** Hypotheses: `E` has dimension one
over `ℂ` (`hE`); `M`, `N` are complex manifolds modelled on `E`; `F : M → N` is holomorphic
(`hF`) and injective (`hinj`). Then `range F` is open in `N`. -/
theorem isOpen_range (hE : Module.finrank ℂ E = 1) {F : M → N}
    (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F) (hinj : Injective F) : IsOpen (range F) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl⟩
  have : Nonempty M := ⟨x⟩
  exact (range_mem_nhds_and_mdifferentiableAt hE hF hinj (leftInverse_invFun hinj) x).1

/-- **A bijective holomorphic map of complex manifolds of dimension one is biholomorphic.**
Hypotheses: `E` has dimension one over `ℂ` (`hE`); `M`, `N` are complex manifolds modelled on
`E`; `F : M → N` is holomorphic (`hF`) and bijective (`hbij`). Then `F` is a homeomorphism
whose inverse is holomorphic. -/
theorem exists_homeomorph_of_bijective (hE : Module.finrank ℂ E = 1) {F : M → N}
    (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F) (hbij : Bijective F) :
    ∃ e : M ≃ₜ N, ⇑e = F ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm := by
  have hG : ∀ x, surjInv hbij.2 (F x) = x := leftInverse_surjInv hbij
  have hGd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (surjInv hbij.2) := fun y => by
    obtain ⟨x, rfl⟩ := hbij.2 y
    exact (range_mem_nhds_and_mdifferentiableAt hE hF hbij.1 hG x).2
  exact ⟨Homeomorph.mk (Equiv.ofBijective F hbij) hF.continuous hGd.continuous, rfl, hGd⟩

end DelignePSMilne.HolInversion
