import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.CondBound

/-!
# Q2′, part 20: cones of condition changes (piece CP4b2)

Lemma 8.8 (M: tex 5315–5353, 3501–3530). The local condition changes in the stage comparison
(the Kummer fibre at the old places above `P`, Kummer to full at the other old places,
unramified to full at the new places) are bounded through the cones of the condition maps
`f : U' → U`: if the cohomology of `Cone(f)` is killed by `μ`, the induced comparison of Selmer
complexes is bounded by `μ` on cohomology. This replaces the long exact sequence of the cone by an
elementwise chase.

* `GHomBound.comp` (PROVED): bounds multiply under composition.
* `ConeBound` (definition): the cohomology of `Cone(f)` is killed by `μ`, elementwise.
* `condMap` (definition), **`condMap_bound`** (PROVED): the comparison
  `(a, u', x) ↦ (a, f u', x)` of the Selmer complexes with conditions `ι' : U' → L` and
  `ι : U → L`, `ι ∘ f = ι'`, is bounded by `μ` when `Cone(f)` is.
* `coneBound_of_bound` (PROVED): a map bounded by `μ` on cohomology has cone bounded by `μ²`.
* `coneBound_of_condQuot` (PROVED): for injective `f`, `CondQuotBound f μ` gives `ConeBound f μ`.
* `ConeBound.mul_left`, `coneBound_piMap` (PROVED): scaling, and products of condition maps.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom SelData selCx)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp ghom_reindex)
open ZInQ.Manuscript.RC.SelmerComplex (piCx piMap)

variable {R : Type} [CommRing R]

/-- **Bounds multiply under composition.** PROVED. -/
theorem GHomBound.comp {A B C : GCx R} {f : GHom A B} {g : GHom B C} {μ ν : R}
    (hf : GHomBound f μ) (hg : GHomBound g ν) : GHomBound (ghomComp f g) (μ * ν) := by
  refine ⟨fun i j h x hx hz => ?_, fun i j h z hz => ?_⟩
  · obtain ⟨z, hz⟩ := hz
    have hfx : B.d j (j + 1) rfl (f.f j j rfl x) = 0 := by
      rw [← ghom_comm f j (j + 1) rfl x, hx, map_zero]
    obtain ⟨y, hy⟩ := hg.1 i j h (f.f j j rfl x) hfx ⟨z, hz⟩
    have hνx : A.d j (j + 1) rfl (ν • x) = 0 := by rw [map_smul, hx, smul_zero]
    obtain ⟨x', hx'⟩ := hf.1 i j h (ν • x) hνx ⟨y, by rw [map_smul, hy]⟩
    exact ⟨x', by rw [hx', smul_smul, mul_comm]⟩
  · obtain ⟨y, w, hy, hyw⟩ := hg.2 i j h z hz
    obtain ⟨x, y'', hx, hxy⟩ := hf.2 i j h y hy
    refine ⟨x, g.f i i rfl y'' + μ • w, hx, ?_⟩
    have e := congrArg (g.f j j rfl) hxy
    rw [map_add, map_smul] at e
    rw [ghomComp_apply', map_add, map_smul, ← ghom_comm g i j h y'', mul_smul, ← hyw,
      smul_add, ← e]
    abel

/-- **The cohomology of `Cone(f)` is killed by `μ`**, elementwise: a cone cycle `(u', v)`
(`d u' = 0`, `f u' = d v`) times `μ` is the cone boundary of some `(w', z)`. Definition. -/
def ConeBound {U' U : GCx R} (f : GHom U' U) (μ : R) : Prop :=
  ∀ (k i j : ℤ) (hki : k + 1 = i) (hij : i + 1 = j) (u' : U'.X j) (v : U.X i),
    U'.d j (j + 1) rfl u' = 0 → f.f j j rfl u' = U.d i j hij v →
      ∃ (w' : U'.X i) (z : U.X k),
        U'.d i j hij w' = μ • u' ∧ f.f i i rfl w' - U.d k i hki z = μ • v

/-- Scaling a cone bound. PROVED. -/
theorem ConeBound.mul_left {U' U : GCx R} {f : GHom U' U} {μ : R} (hf : ConeBound f μ)
    (c : R) : ConeBound f (c * μ) := by
  intro k i j hki hij u' v hu hv
  obtain ⟨w', z, h1, h2⟩ := hf k i j hki hij u' v hu hv
  refine ⟨c • w', c • z, ?_, ?_⟩
  · rw [map_smul, h1, smul_smul]
  · rw [map_smul, map_smul, ← smul_sub, h2, smul_smul]

/-- **A cohomology bound on `f` bounds its cone**, with the square of the bound. PROVED. -/
theorem coneBound_of_bound {U' U : GCx R} {f : GHom U' U} {μ : R} (hf : GHomBound f μ) :
    ConeBound f (μ * μ) := by
  intro k i j hki hij u' v hu hv
  obtain ⟨w₀, hw₀⟩ := hf.1 i j hij u' hu ⟨v, hv⟩
  have hc : U.d i (i + 1) rfl (f.f i i rfl w₀ - μ • v) = 0 := by
    subst hij
    rw [map_sub, map_smul, ← ghom_comm f i (i + 1) rfl w₀, hw₀, map_smul, hv, sub_self]
  obtain ⟨w₁, z, hw₁, hwz⟩ := hf.2 k i hki (f.f i i rfl w₀ - μ • v) hc
  refine ⟨μ • w₀ - w₁, z, ?_, ?_⟩
  · subst hij
    rw [map_sub, map_smul, hw₀, hw₁, sub_zero, smul_smul]
  · have e : f.f i i rfl w₁ = μ • f.f i i rfl w₀ - (μ * μ) • v - U.d k i hki z := by
      rw [eq_sub_of_add_eq hwz, smul_sub, smul_smul]
    rw [map_sub, map_smul, e]
    abel

/-- **For an injective condition map, a bound on the quotient is a bound on the cone.**
PROVED. -/
theorem coneBound_of_condQuot {U' U : GCx R} {f : GHom U' U}
    (hinj : ∀ n, Function.Injective (f.f n n rfl)) {μ : R} (hQ : CondQuotBound f μ) :
    ConeBound f μ := by
  intro k i j hki hij u' v hu hv
  subst hij
  obtain ⟨w, q, hwq⟩ := hQ k i hki v ⟨u', hv.symm⟩
  refine ⟨w, -q, ?_, ?_⟩
  · apply hinj (i + 1)
    rw [map_smul, ghom_comm f i (i + 1) rfl w, hv]
    have e := congrArg (U.d i (i + 1) rfl) hwq
    rw [map_smul, map_add, U.d_d, add_zero] at e
    exact e.symm
  · rw [map_neg, sub_neg_eq_add, hwq]

/-- **Products of condition maps**: componentwise cone bounds with a common scalar bound the
cone of the product. PROVED. -/
theorem coneBound_piMap {ι : Type} {U' U : ι → GCx R} (f : ∀ v, GHom (U' v) (U v)) {μ : R}
    (hf : ∀ v, ConeBound (f v) μ) : ConeBound (piMap f) μ := by
  intro k i j hki hij u' v hu hv
  have hu' : ∀ w, (U' w).d j (j + 1) rfl (u' w) = 0 := fun w => congrFun hu w
  have hv' : ∀ w, (f w).f j j rfl (u' w) = (U w).d i j hij (v w) := fun w => congrFun hv w
  choose w' z h1 h2 using fun w => hf w k i j hki hij (u' w) (v w) (hu' w) (hv' w)
  exact ⟨w', z, funext h1, funext h2⟩

/-- **The comparison of Selmer complexes along a condition map** `f : U' → U` with
`ι ∘ f = ι'`: `(a, u', x) ↦ (a, f u', x)`. Definition. -/
def condMap (D : SelData R) {U' : GCx R} (ι' : GHom U' D.L) (f : GHom U' D.U)
    (hf : ∀ (i j : ℤ) (h : i = j) (u : U'.X i), D.ι.f i j h (f.f i i rfl u) = ι'.f i j h u) :
    GHom (selCx ⟨D.G, U', D.L, D.res, ι'⟩) (selCx D) where
  f i j h := h ▸ (LinearMap.id : D.G.X i →ₗ[R] D.G.X i).prodMap
    ((f.f i i rfl).prodMap (LinearMap.id : D.L.X (i - 1) →ₗ[R] D.L.X (i - 1)))
  comm i i₁ j j₁ hij h₁ h₂ hj c := by
    subst hij hj
    obtain ⟨a, u, x⟩ := c
    change (D.G.d i i₁ h₁ a, f.f i₁ i₁ rfl (U'.d i i₁ h₁ u),
        D.res.f i (i₁ - 1) (by omega) a - ι'.f i (i₁ - 1) (by omega) u -
          D.L.d (i - 1) (i₁ - 1) (by omega) x) =
      (D.G.d i i₁ h₂ a, D.U.d i i₁ h₂ (f.f i i rfl u),
        D.res.f i (i₁ - 1) (by omega) a - D.ι.f i (i₁ - 1) (by omega) (f.f i i rfl u) -
          D.L.d (i - 1) (i₁ - 1) (by omega) x)
    rw [f.comm i i₁ i i₁ rfl h₁ h₂ rfl u, hf i (i₁ - 1) (by omega) u]

/-- **A condition change with bounded cone is bounded on cohomology.** PROVED. -/
theorem condMap_bound (D : SelData R) {U' : GCx R} (ι' : GHom U' D.L) (f : GHom U' D.U)
    (hf : ∀ (i j : ℤ) (h : i = j) (u : U'.X i), D.ι.f i j h (f.f i i rfl u) = ι'.f i j h u)
    {μ : R} (hC : ConeBound f μ) : GHomBound (condMap D ι' f hf) μ := by
  refine ⟨fun i j h c hc hb => ?_, fun i j h c hc => ?_⟩
  · subst h
    change D.G.X (i + 1) × U'.X (i + 1) × D.L.X (i + 1 - 1) at c
    obtain ⟨a, u, x⟩ := c
    obtain ⟨⟨b, u₁, y⟩, hb⟩ := hb
    have hc2 : U'.d (i + 1) (i + 1 + 1) rfl u = 0 := congrArg (fun c => c.2.1) hc
    have hb1 : a = D.G.d i (i + 1) rfl b := congrArg Prod.fst hb
    have hb2 : f.f (i + 1) (i + 1) rfl u = D.U.d i (i + 1) rfl u₁ :=
      congrArg (fun c => c.2.1) hb
    have hb3 : x = D.res.f i (i + 1 - 1) (by omega) b - D.ι.f i (i + 1 - 1) (by omega) u₁ -
        D.L.d (i - 1) (i + 1 - 1) (by omega) y := congrArg (fun c => c.2.2) hb
    obtain ⟨w', z, hw', hwz⟩ := hC (i - 1) i (i + 1) (by omega) rfl u u₁ hc2 hb2
    have hι : ι'.f i (i + 1 - 1) (by omega) w' =
        μ • D.ι.f i (i + 1 - 1) (by omega) u₁ +
          D.L.d (i - 1) (i + 1 - 1) (by omega) (D.ι.f (i - 1) (i - 1) rfl z) := by
      rw [← hf i (i + 1 - 1) (by omega) w', eq_add_of_sub_eq hwz, map_add, map_smul,
        D.ι.comm (i - 1) i (i - 1) (i + 1 - 1) rfl (by omega) (by omega) (by omega) z]
    refine ⟨(μ • b, w', μ • y - D.ι.f (i - 1) (i - 1) rfl z), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change D.G.d i (i + 1) rfl (μ • b) = μ • a
      rw [map_smul, hb1]
    · exact hw'
    · change D.res.f i (i + 1 - 1) (by omega) (μ • b) - ι'.f i (i + 1 - 1) (by omega) w' -
          D.L.d (i - 1) (i + 1 - 1) (by omega) (μ • y - D.ι.f (i - 1) (i - 1) rfl z) = μ • x
      rw [hι, map_sub, map_smul, map_smul, hb3, smul_sub, smul_sub]
      abel
  · subst h
    obtain ⟨a, u, x⟩ := c
    have hc1 : D.G.d (i + 1) (i + 1 + 1) rfl a = 0 := congrArg Prod.fst hc
    have hc2 : D.U.d (i + 1) (i + 1 + 1) rfl u = 0 := congrArg (fun c => c.2.1) hc
    have hc3 : D.res.f (i + 1) (i + 1 + 1 - 1) (by omega) a -
        D.ι.f (i + 1) (i + 1 + 1 - 1) (by omega) u -
        D.L.d (i + 1 - 1) (i + 1 + 1 - 1) (by omega) x = 0 := congrArg (fun c => c.2.2) hc
    obtain ⟨w', z, hw', hwz⟩ := hC i (i + 1) (i + 1 + 1) rfl rfl 0 u (map_zero _)
      (by rw [map_zero, hc2])
    rw [smul_zero] at hw'
    have hι : ι'.f (i + 1) (i + 1 + 1 - 1) (by omega) w' =
        μ • D.ι.f (i + 1) (i + 1 + 1 - 1) (by omega) u +
          D.L.d (i + 1 - 1) (i + 1 + 1 - 1) (by omega) (D.ι.f i (i + 1 - 1) (by omega) z) := by
      rw [← hf (i + 1) (i + 1 + 1 - 1) (by omega) w', eq_add_of_sub_eq hwz, map_add, map_smul,
        D.ι.comm i (i + 1) (i + 1 - 1) (i + 1 + 1 - 1) (by omega) rfl (by omega) (by omega) z]
    have h3 := congrArg (μ • ·) hc3
    simp only [smul_sub, smul_zero] at h3
    refine ⟨(μ • a, w', μ • x - D.ι.f i (i + 1 - 1) (by omega) z), (0, -z, 0),
      Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change D.G.d (i + 1) (i + 1 + 1) rfl (μ • a) = 0
      rw [map_smul, hc1, smul_zero]
    · exact hw'
    · change D.res.f (i + 1) (i + 1 + 1 - 1) (by omega) (μ • a) -
          ι'.f (i + 1) (i + 1 + 1 - 1) (by omega) w' -
          D.L.d (i + 1 - 1) (i + 1 + 1 - 1) (by omega)
            (μ • x - D.ι.f i (i + 1 - 1) (by omega) z) = 0
      rw [hι, map_sub, map_smul, map_smul, ← h3]
      abel
    · change μ • a + D.G.d i (i + 1) rfl 0 = μ • a
      rw [map_zero, add_zero]
    · change f.f (i + 1) (i + 1) rfl w' + D.U.d i (i + 1) rfl (-z) = μ • u
      rw [map_neg, ← sub_eq_add_neg]
      exact hwz
    · change μ • x - D.ι.f i (i + 1 - 1) (by omega) z +
          (D.res.f i (i + 1 - 1) (by omega) 0 - D.ι.f i (i + 1 - 1) (by omega) (-z) -
            D.L.d (i - 1) (i + 1 - 1) (by omega) 0) = μ • x
      rw [map_zero, map_zero, map_neg]
      abel

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
