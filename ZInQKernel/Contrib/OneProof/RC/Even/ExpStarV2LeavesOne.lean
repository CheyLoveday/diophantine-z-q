import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Leaves
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Witness
import ZInQKernel.Contrib.OneProof.TateTwistInvariants
import ZInQKernel.Contrib.PAdicHodge.BdRQuotTensor
import ZInQKernel.Contrib.PAdicHodge.BdRQuotGraded

/-! # The Hodge–Tate leaf from its weight-one half

`V2HodgeTateLeaf1 E` (Fontaine, Invent. Math. 65 (1982), Thm. 2′, p. 388, at `i = 1`) is the weight-`1` half of
`V2HodgeTateLeaf E`. `v2HodgeTateLeaf_of_one` derives the full leaf from it, from a perfect `G_{ℚ₂}`-equivariant
pairing `V₂(E) × V₂(E) → ℚ₂(1)` (`V2SelfDual E`), and from `TateSenH1`, through the generic
`HTOne.exists_homHT_zero_of_one`. In the coordinates of a basis, the pairing identifies `ℂ_p ⊗ V` with
`Hom(V, ℂ_p)`. The weight-one map gives an invariant vector in the kernel of its `ℂ_p`-linear extension, by
`H⁰(G_K, ℂ_p(1)) = 0` (Tate, `tateTwistInvariants_proof`). The extension class in `H¹(G_K, ℂ_p(-1))`, zero by
`TateSenH1`, then splits off a `χ`-eigenvector, whose image is the weight-`0` map.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.HTOne

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {V : TopRep ℚ_[p] (GK p K)}

/-- `g` acting on `ℂ_p ⊗ V` in the coordinates of a basis `f`: `g (∑ z_k ⊗ f_k) = ∑ g(z_k) ⊗ g f_k`. -/
def act (f : Module.Basis (Fin 2) ℚ_[p] V) (g : GK p K) (z : Fin 2 → ℂ_[p]) : Fin 2 → ℂ_[p] :=
  fun j => ∑ k, algebraMap ℚ_[p] ℂ_[p] (f.repr (V.ρ g (f k)) j) * cpAct p g (z k)

theorem act_add (f : Module.Basis (Fin 2) ℚ_[p] V) (g : GK p K) (z z' : Fin 2 → ℂ_[p]) :
    act f g (z + z') = act f g z + act f g z' := by
  funext j
  simp only [act, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem act_sub (f : Module.Basis (Fin 2) ℚ_[p] V) (g : GK p K) (z z' : Fin 2 → ℂ_[p]) :
    act f g (z - z') = act f g z - act f g z' := by
  funext j
  simp only [act, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem act_smul (f : Module.Basis (Fin 2) ℚ_[p] V) (g : GK p K) (c : ℂ_[p]) (z : Fin 2 → ℂ_[p]) :
    act f g (c • z) = cpAct p g c • act f g z := by
  funext j
  simp only [act, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem repr_rho_mul (f : Module.Basis (Fin 2) ℚ_[p] V) (g h : GK p K) (k j : Fin 2) :
    f.repr (V.ρ (g * h) (f k)) j =
      ∑ l, f.repr (V.ρ h (f k)) l * f.repr (V.ρ g (f l)) j := by
  have e : V.ρ (g * h) (f k) = V.ρ g (V.ρ h (f k)) := by
    rw [map_mul]
    rfl
  rw [e]
  conv_lhs => rw [← f.sum_repr (V.ρ h (f k))]
  rw [map_sum, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem act_mul (f : Module.Basis (Fin 2) ℚ_[p] V) (g h : GK p K) (z : Fin 2 → ℂ_[p]) :
    act f (g * h) z = act f g (act f h z) := by
  funext j
  have hL : act f (g * h) z j = ∑ k, ∑ l, algebraMap ℚ_[p] ℂ_[p] (f.repr (V.ρ h (f k)) l) *
      algebraMap ℚ_[p] ℂ_[p] (f.repr (V.ρ g (f l)) j) * cpAct p g (cpAct p h (z k)) := by
    simp only [act]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [repr_rho_mul, map_sum, Finset.sum_mul, Subgroup.coe_mul, cpAct_mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]
  have hR : act f g (act f h z) j = ∑ l, ∑ k, algebraMap ℚ_[p] ℂ_[p] (f.repr (V.ρ g (f l)) j) *
      (algebraMap ℚ_[p] ℂ_[p] (f.repr (V.ρ h (f k)) l) * cpAct p g (cpAct p h (z k))) := by
    simp only [act]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, cpAct_algebraMap]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `Φ(∑ z_k ⊗ f_k) = ∑ z_k φ(f_k)`, the `ℂ_p`-linear extension of `φ : V → ℂ_p`. -/
def ext (f : Module.Basis (Fin 2) ℚ_[p] V) (φ : V →ₗ[ℚ_[p]] ℂ_[p]) (z : Fin 2 → ℂ_[p]) : ℂ_[p] :=
  ∑ k, z k * φ (f k)

theorem ext_add (f : Module.Basis (Fin 2) ℚ_[p] V) (φ : V →ₗ[ℚ_[p]] ℂ_[p]) (z z' : Fin 2 → ℂ_[p]) :
    ext f φ (z + z') = ext f φ z + ext f φ z' := by
  simp only [ext, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ext_sub (f : Module.Basis (Fin 2) ℚ_[p] V) (φ : V →ₗ[ℚ_[p]] ℂ_[p]) (z z' : Fin 2 → ℂ_[p]) :
    ext f φ (z - z') = ext f φ z - ext f φ z' := by
  simp only [ext, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem ext_smul (f : Module.Basis (Fin 2) ℚ_[p] V) (φ : V →ₗ[ℚ_[p]] ℂ_[p]) (c : ℂ_[p])
    (z : Fin 2 → ℂ_[p]) : ext f φ (c • z) = c * ext f φ z := by
  simp only [ext, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem phi_rho (f : Module.Basis (Fin 2) ℚ_[p] V) (φ : V →ₗ[ℚ_[p]] ℂ_[p]) (g : GK p K) (k : Fin 2) :
    φ (V.ρ g (f k)) = ∑ j, algebraMap ℚ_[p] ℂ_[p] (f.repr (V.ρ g (f k)) j) * φ (f j) := by
  conv_lhs => rw [← f.sum_repr (V.ρ g (f k))]
  rw [map_sum]
  simp only [map_smul, Algebra.smul_def]

theorem ext_act (f : Module.Basis (Fin 2) ℚ_[p] V) {φ : V →ₗ[ℚ_[p]] ℂ_[p]} {i : ℤ}
    (hφ : φ ∈ homHT V i) (g : GK p K) (z : Fin 2 → ℂ_[p]) :
    ext f φ (act f g z) = cycPow p g i • cpAct p g (ext f φ z) := by
  rw [mem_homHT] at hφ
  have h : ∀ k, φ (V.ρ g (f k)) = cycPow p g i • cpAct p g (φ (f k)) := fun k => hφ g (f k)
  simp only [ext, act, Finset.sum_mul, map_sum, map_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_smul_comm, ← h k, phi_rho f φ g k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `κ(z)(w) = ∑ z_k B(f_k, w)`. -/
def kap (f : Module.Basis (Fin 2) ℚ_[p] V) (B : LinearMap.BilinForm ℚ_[p] V) (z : Fin 2 → ℂ_[p]) :
    V →ₗ[ℚ_[p]] ℂ_[p] where
  toFun w := ∑ k, z k * algebraMap ℚ_[p] ℂ_[p] (B (f k) w)
  map_add' w w' := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem kap_apply (f : Module.Basis (Fin 2) ℚ_[p] V) (B : LinearMap.BilinForm ℚ_[p] V)
    (z : Fin 2 → ℂ_[p]) (w : V) :
    kap f B z w = ∑ k, z k * algebraMap ℚ_[p] ℂ_[p] (B (f k) w) := rfl

theorem kap_smul (f : Module.Basis (Fin 2) ℚ_[p] V) (B : LinearMap.BilinForm ℚ_[p] V) (c : ℂ_[p])
    (z : Fin 2 → ℂ_[p]) (w : V) : kap f B (c • z) w = c * kap f B z w := by
  simp only [kap_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem kap_act (f : Module.Basis (Fin 2) ℚ_[p] V) (B : LinearMap.BilinForm ℚ_[p] V)
    (hBeq : ∀ (g : GK p K) (v w : V), B (V.ρ g v) (V.ρ g w) = cycPow p g 1 * B v w)
    (g : GK p K) (z : Fin 2 → ℂ_[p]) (w : V) :
    kap f B (act f g z) (V.ρ g w) = cycPow p g 1 • cpAct p g (kap f B z w) := by
  have hB : ∀ k, B (V.ρ g (f k)) (V.ρ g w) =
      ∑ j, f.repr (V.ρ g (f k)) j * B (f j) (V.ρ g w) := by
    intro k
    conv_lhs => rw [← f.sum_repr (V.ρ g (f k))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [kap_apply, act, Finset.sum_mul, map_sum, map_mul, cpAct_algebraMap, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := congrArg (algebraMap ℚ_[p] ℂ_[p]) (hBeq g (f k) w)
  rw [hB k, map_sum] at h2
  simp only [map_mul] at h2
  rw [Algebra.smul_def]
  calc ∑ j, algebraMap ℚ_[p] ℂ_[p] (f.repr (V.ρ g (f k)) j) * cpAct p g (z k) *
        algebraMap ℚ_[p] ℂ_[p] (B (f j) (V.ρ g w))
      = cpAct p g (z k) * ∑ j, algebraMap ℚ_[p] ℂ_[p] (f.repr (V.ρ g (f k)) j) *
          algebraMap ℚ_[p] ℂ_[p] (B (f j) (V.ρ g w)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = cpAct p g (z k) * (algebraMap ℚ_[p] ℂ_[p] (cycPow p g 1) *
          algebraMap ℚ_[p] ℂ_[p] (B (f k) w)) := by rw [h2]
    _ = algebraMap ℚ_[p] ℂ_[p] (cycPow p g 1) * (cpAct p g (z k) * algebraMap ℚ_[p] ℂ_[p] (B (f k) w)) := by
        ring

theorem kap_basis (f b : Module.Basis (Fin 2) ℚ_[p] V) (B : LinearMap.BilinForm ℚ_[p] V)
    (hfb : ∀ i j, B (f i) (b j) = if j = i then 1 else 0) (z : Fin 2 → ℂ_[p]) (j : Fin 2) :
    kap f B z (b j) = z j := by
  rw [kap_apply, Finset.sum_eq_single j]
  · simp [hfb]
  · intro k _ hk
    simp [hfb, Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem kap_injective (f b : Module.Basis (Fin 2) ℚ_[p] V) (B : LinearMap.BilinForm ℚ_[p] V)
    (hfb : ∀ i j, B (f i) (b j) = if j = i then 1 else 0) {z z' : Fin 2 → ℂ_[p]}
    (h : kap f B z = kap f B z') : z = z' := by
  funext j
  rw [← kap_basis f b B hfb z j, ← kap_basis f b B hfb z' j, h]

theorem kap_eq (f b : Module.Basis (Fin 2) ℚ_[p] V) (B : LinearMap.BilinForm ℚ_[p] V)
    (hfb : ∀ i j, B (f i) (b j) = if j = i then 1 else 0) (φ : V →ₗ[ℚ_[p]] ℂ_[p]) :
    kap f B (fun j => φ (b j)) = φ :=
  b.ext fun j => kap_basis f b B hfb _ j

theorem kap_zero (f : Module.Basis (Fin 2) ℚ_[p] V) (B : LinearMap.BilinForm ℚ_[p] V) :
    kap f B 0 = 0 := by
  ext w
  simp [kap_apply]

/-- In `ℂ_p²`, the kernel of a nonzero linear form `(α, β)` is the line through any of its nonzero
vectors. -/
theorem eq_smul_of_mem_ker {α β : ℂ_[p]} (hαβ : α ≠ 0 ∨ β ≠ 0) {x v : Fin 2 → ℂ_[p]}
    (hx : x 0 * α + x 1 * β = 0) (hv : v 0 * α + v 1 * β = 0) {k₀ : Fin 2} (hk₀ : x k₀ ≠ 0) :
    v = (v k₀ / x k₀) • x := by
  have hD : v 0 * x 1 - v 1 * x 0 = 0 := by
    have h1 : α * (v 0 * x 1 - v 1 * x 0) = 0 := by linear_combination x 1 * hv - v 1 * hx
    have h2 : β * (v 0 * x 1 - v 1 * x 0) = 0 := by linear_combination v 0 * hx - x 0 * hv
    rcases hαβ with hα | hβ
    · exact (mul_eq_zero.mp h1).resolve_left hα
    · exact (mul_eq_zero.mp h2).resolve_left hβ
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hk₀]
  fin_cases k₀ <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one]
    linear_combination -hD
  · simp only [Fin.zero_eta, Fin.mk_one]
    linear_combination hD
  · simp

theorem cycPow_neg_one_mul (σ : GQp p) : cycPow p σ (-1) * cycPow p σ 1 = 1 := by
  rw [← cycPow_add]
  simp [cycPow]

theorem cycPow_zero_eq (σ : GQp p) : cycPow p σ 0 = 1 := by
  simp [cycPow]

/-- `χ(g) ∈ ℂ_p`. -/
def chiC (g : GK p K) : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] (cycPow p g 1)

theorem chiC_ne_zero (g : GK p K) : chiC g ≠ 0 := by
  rw [chiC, ne_eq, map_eq_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective]
  exact cycPow_one_ne_zero p g

theorem chiC_mul (g h : GK p K) : chiC (g * h) = chiC g * chiC h := by
  simp only [chiC, Subgroup.coe_mul, cycPow_mul, map_mul]

theorem cpAct_chiC (g h : GK p K) : cpAct p g (chiC h) = chiC h :=
  cpAct_algebraMap p g _

theorem algebraMap_cycPow_neg_one (g : GK p K) :
    algebraMap ℚ_[p] ℂ_[p] (cycPow p g (-1)) = (chiC g)⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [chiC, ← map_mul, mul_comm, cycPow_neg_one_mul, map_one]

theorem cycPow_one_smul (g : GK p K) (z : ℂ_[p]) : cycPow p g 1 • z = chiC g * z :=
  Algebra.smul_def _ _

theorem continuous_chiC : Continuous (chiC (p := p) (K := K)) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp ((continuous_cycPow_one p).comp continuous_subtype_val)

theorem continuous_cpAct_apply (c : ℂ_[p]) : Continuous fun g : GK p K => cpAct p g c := by
  have h := continuous_cpAct_action_of p (isCycUniformizer_ttPlus_of_tGalois (tGalois_all p))
  have h2 : Continuous fun g : GK p K => ((g : GQp p), c) :=
    continuous_subtype_val.prodMk continuous_const
  have h3 := h.comp h2
  exact h3.congr fun g => rfl

theorem continuous_act_apply [FiniteDimensional ℚ_[p] V] [T2Space V]
    (hcont : Continuous fun x : GK p K × V => V.ρ x.1 x.2) (f : Module.Basis (Fin 2) ℚ_[p] V)
    (y : Fin 2 → ℂ_[p]) (j : Fin 2) : Continuous fun g : GK p K => act f g y j := by
  have hrepr : ∀ k, Continuous fun g : GK p K => f.repr (V.ρ g (f k)) j := by
    intro k
    have hco : Continuous (f.coord j) := LinearMap.continuous_of_finiteDimensional _
    exact hco.comp (hcont.comp (Continuous.prodMk continuous_id continuous_const))
  simp only [act]
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp (hrepr k)).mul (continuous_cpAct_apply (y k))

/-- The cocycle `g ↦ a(g)` with `g y = a(g) x₁ + χ(g) y`. -/
def coc (f : Module.Basis (Fin 2) ℚ_[p] V) (y x₁ : Fin 2 → ℂ_[p]) (k₀ : Fin 2) (g : GK p K) : ℂ_[p] :=
  (act f g y - chiC g • y) k₀ / x₁ k₀

/-- **The splitting step.** If `x₁` is invariant and spans the kernel of the weight-one functional
`Φ₁ = ext f φ₁`, and `Φ₁(y) = 1`, then the class of `g ↦ χ(g)⁻¹ a(g)` in `H¹(G_K, ℂ_p(-1))` vanishes,
which gives a `χ`-eigenvector `x₀` with `Φ₁(x₀) = 1`. -/
theorem exists_eigen_of_split [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] [T2Space V]
    (hcont : Continuous fun x : GK p K × V => V.ρ x.1 x.2) (hTS : TateSenH1)
    (f : Module.Basis (Fin 2) ℚ_[p] V) {φ₁ : V →ₗ[ℚ_[p]] ℂ_[p]} (h₁ : φ₁ ∈ homHT V 1)
    {x₁ y : Fin 2 → ℂ_[p]} (hinv : ∀ g, act f g x₁ = x₁) (hΦx₁ : ext f φ₁ x₁ = 0)
    (hΦy : ext f φ₁ y = 1) {k₀ : Fin 2} (hk₀ : x₁ k₀ ≠ 0)
    (hker : ∀ v, ext f φ₁ v = 0 → v = (v k₀ / x₁ k₀) • x₁) :
    ∃ x₀ : Fin 2 → ℂ_[p], (∀ g, act f g x₀ = chiC g • x₀) ∧ ext f φ₁ x₀ = 1 := by
  have hdec : ∀ g, act f g y = coc f y x₁ k₀ g • x₁ + chiC g • y := by
    intro g
    have h0 : ext f φ₁ (act f g y - chiC g • y) = 0 := by
      rw [ext_sub, ext_smul, ext_act f h₁ g y, hΦy, map_one, cycPow_one_smul]
      ring
    have h1 := hker _ h0
    rw [sub_eq_iff_eq_add] at h1
    exact h1
  have hcoc : ∀ g h, coc f y x₁ k₀ (g * h) =
      cpAct p g (coc f y x₁ k₀ h) + chiC h * coc f y x₁ k₀ g := by
    intro g h
    have e1 := hdec (g * h)
    have e2 : act f (g * h) y = cpAct p g (coc f y x₁ k₀ h) • x₁ +
        chiC h • (coc f y x₁ k₀ g • x₁ + chiC g • y) := by
      rw [act_mul, hdec h, act_add, act_smul, act_smul, hinv, hdec g, cpAct_chiC]
    have e3 := congrFun (e1.symm.trans e2) k₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chiC_mul] at e3
    have h4 : (coc f y x₁ k₀ (g * h) - (cpAct p g (coc f y x₁ k₀ h) + chiC h * coc f y x₁ k₀ g)) *
        x₁ k₀ = 0 := by
      linear_combination e3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hk₀)
  have hcont' : Continuous fun g => (chiC g)⁻¹ * coc f y x₁ k₀ g := by
    refine (continuous_chiC.inv₀ chiC_ne_zero).mul ?_
    show Continuous fun g => (act f g y - chiC g • y) k₀ / x₁ k₀
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact ((continuous_act_apply hcont f y k₀).sub (continuous_chiC.mul continuous_const)).div_const _
  have hcoc' : ∀ g h, (chiC (g * h))⁻¹ * coc f y x₁ k₀ (g * h) =
      (chiC g)⁻¹ * coc f y x₁ k₀ g + cycPow p g (-1) • cpAct p g ((chiC h)⁻¹ * coc f y x₁ k₀ h) := by
    intro g h
    rw [hcoc, chiC_mul, Algebra.smul_def, algebraMap_cycPow_neg_one, map_mul, map_inv₀, cpAct_chiC]
    field_simp [chiC_ne_zero g, chiC_ne_zero h]
    ring
  obtain ⟨x, hx⟩ := (hTS p K).1 (-1) (by norm_num) _ hcont' hcoc'
  have ha : ∀ g, coc f y x₁ k₀ g = cpAct p g x - chiC g * x := by
    intro g
    have h := hx g
    rw [Algebra.smul_def, algebraMap_cycPow_neg_one] at h
    have hg := chiC_ne_zero g
    field_simp at h
    linear_combination h
  refine ⟨y - x • x₁, fun g => ?_, ?_⟩
  · rw [act_sub, act_smul, hinv, hdec g, ha g]
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [ext_sub, ext_smul, hΦy, hΦx₁, mul_zero, sub_zero]

/-- **Hodge–Tate weight `0` from weight `1`** for a `2`-dimensional representation `V` of `G_K`
with a perfect `G_K`-equivariant pairing `B : V × V → ℚ_p(1)`, from the vanishing of
`H⁰(G_K, ℂ_p(1))` (Tate) and of `H¹_cont(G_K, ℂ_p(-1))` (`TateSenH1`). -/
theorem exists_homHT_zero_of_one [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V]
    [T2Space V] (hdim : Module.finrank ℚ_[p] V = 2)
    (hcont : Continuous fun x : GK p K × V => V.ρ x.1 x.2)
    (B : LinearMap.BilinForm ℚ_[p] V) (hB : B.Nondegenerate)
    (hBeq : ∀ (g : GK p K) (v w : V), B (V.ρ g v) (V.ρ g w) = cycPow p g 1 * B v w)
    (hTS : TateSenH1) {φ₁ : V →ₗ[ℚ_[p]] ℂ_[p]} (h₁ : φ₁ ∈ homHT V 1) (hφ₁ : φ₁ ≠ 0) :
    ∃ φ₀ ∈ homHT V 0, φ₀ ≠ 0 := by
  classical
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin 2) ℚ_[p] V) := ⟨Module.finBasisOfFinrankEq ℚ_[p] V hdim⟩
  obtain ⟨f, hfb⟩ : ∃ f : Module.Basis (Fin 2) ℚ_[p] V, ∀ i j, B (f i) (b j) = if j = i then 1 else 0 :=
    ⟨B.dualBasis hB b, LinearMap.BilinForm.apply_dualBasis_left hB b⟩
  -- the invariant vector `x₁ ∈ ℂ_p ⊗ V` with `κ(x₁) = φ₁`
  have hkx₁ : kap f B (fun j => φ₁ (b j)) = φ₁ := kap_eq f b B hfb φ₁
  have hx₁0 : (fun j => φ₁ (b j)) ≠ 0 := by
    intro h
    apply hφ₁
    rw [← hkx₁, h, kap_zero]
  have hinv : ∀ g, act f g (fun j => φ₁ (b j)) = fun j => φ₁ (b j) := by
    intro g
    apply kap_injective f b B hfb
    rw [hkx₁]
    refine LinearMap.ext fun w' => ?_
    have hw : V.ρ g (V.ρ g⁻¹ w') = w' := by
      have e : V.ρ (g * g⁻¹) w' = V.ρ g (V.ρ g⁻¹ w') := by
        rw [map_mul]
        rfl
      rw [← e, mul_inv_cancel, map_one]
      rfl
    rw [← hw, kap_act f B hBeq g _ _, hkx₁]
    exact ((mem_homHT.mp h₁) g _).symm
  -- `Φ₁(x₁) ∈ H⁰(G_K, ℂ_p(1)) = 0`
  have hΦx₁ : ext f φ₁ (fun j => φ₁ (b j)) = 0 := by
    apply ZInQ.Contrib.CloudB3W11.tateTwistInvariants_proof p K 1 one_ne_zero
    intro σ hσ
    have h := ext_act f h₁ ⟨σ, hσ⟩ (fun j => φ₁ (b j))
    rw [hinv] at h
    exact h.symm
  -- a vector `y` with `Φ₁(y) = 1`
  obtain ⟨k₁, hk₁⟩ : ∃ k, φ₁ (f k) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hφ₁ (f.ext fun k => by rw [h k, LinearMap.zero_apply])
  have hΦy : ext f φ₁ ((φ₁ (f k₁))⁻¹ • Pi.single k₁ 1) = 1 := by
    rw [ext_smul]
    simp [ext, Pi.single_apply, inv_mul_cancel₀ hk₁]
  -- the kernel of `Φ₁` is the line through `x₁`
  have hαβ : φ₁ (f 0) ≠ 0 ∨ φ₁ (f 1) ≠ 0 := by
    fin_cases k₁
    · exact Or.inl hk₁
    · exact Or.inr hk₁
  obtain ⟨k₀, hk₀⟩ : ∃ k, φ₁ (b k) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx₁0 (funext h)
  have hker : ∀ v, ext f φ₁ v = 0 → v = (v k₀ / φ₁ (b k₀)) • fun j => φ₁ (b j) := by
    intro v hv
    have hx : φ₁ (b 0) * φ₁ (f 0) + φ₁ (b 1) * φ₁ (f 1) = 0 := by
      simpa only [ext, Fin.sum_univ_two] using hΦx₁
    have hv' : v 0 * φ₁ (f 0) + v 1 * φ₁ (f 1) = 0 := by
      simpa only [ext, Fin.sum_univ_two] using hv
    exact eq_smul_of_mem_ker (x := fun j => φ₁ (b j)) hαβ hx hv' hk₀
  obtain ⟨x₀, hx₀act, hx₀Φ⟩ := exists_eigen_of_split hcont hTS f h₁ hinv hΦx₁ hΦy hk₀ hker
  -- `φ₀ = κ(x₀)` has Hodge–Tate weight `0`
  refine ⟨kap f B x₀, ?_, ?_⟩
  · rw [mem_homHT]
    intro g w
    have h := kap_act f B hBeq g x₀ w
    rw [hx₀act, kap_smul, cycPow_one_smul] at h
    rw [cycPow_zero_eq, one_smul]
    exact mul_left_cancel₀ (chiC_ne_zero g) h
  · intro h0
    have hx₀0 : x₀ = 0 := kap_injective f b B hfb (h0.trans (kap_zero f B).symm)
    rw [hx₀0] at hx₀Φ
    simp [ext] at hx₀Φ

end ZInQ.Manuscript.RC.Even.ExpStar.HTOne

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4

/-- **L-D′: the Hodge–Tate weight `1` occurs** (statement leaf): a nonzero `G_{ℚ₂}`-map
`V₂(E) → ℂ₂(1)`. Fontaine, Invent. Math. 65 (1982), Thm. 2′, p. 388, at `i = 1`: the map
`ρ⁰_X : H⁰(X, Ω_X) → Hom_{ℤ_p[G]}(T_p(X), C(1))` is injective, so this `Hom` space has
dimension `≥ d`; read at `X = E` over `K = ℚ₂` (`d = 1`). -/
def V2HodgeTateLeaf1 (E : WeierstrassCurve ℚ) : Prop :=
  ∃ φ ∈ homHT (V2E E) 1, φ ≠ 0

/-- A perfect `G_{ℚ₂}`-equivariant pairing `V₂(E) × V₂(E) → ℚ₂(1)`. -/
def V2SelfDual (E : WeierstrassCurve ℚ) : Prop :=
  ∃ B : LinearMap.BilinForm ℚ_[2] (V2E E), B.Nondegenerate ∧
    ∀ (g : GK 2 ⊥) (v w : V2E E), B ((V2E E).ρ g v) ((V2E E).ρ g w) = cycPow 2 g 1 * B v w

/-- **The full Hodge–Tate leaf from its weight-`1` half** (PROVED): self-duality and `TateSenH1`
give the weight-`0` map. -/
theorem v2HodgeTateLeaf_of_one (E : WeierstrassCurve ℚ) [E.IsElliptic] (hdual : V2SelfDual E)
    (hTS : TateSenH1) (h1 : V2HodgeTateLeaf1 E) : V2HodgeTateLeaf E := by
  obtain ⟨B, hB, hBeq⟩ := hdual
  obtain ⟨φ₁, h₁, hφ₁⟩ := h1
  have : FiniteDimensional ℚ_[2] (V2E E) := finiteDimensional_V2E E
  have : T2Space (V2E E) := t2Space_V2Carrier E
  exact ⟨HTOne.exists_homHT_zero_of_one (finrank_V2E E) (continuous_v2Rho E) B hB hBeq hTS h₁ hφ₁,
    ⟨φ₁, h₁, hφ₁⟩⟩

end ZInQ.Manuscript.RC.Even.ExpStar
