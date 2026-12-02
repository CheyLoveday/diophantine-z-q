import ZInQKernel.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobal

/-!
# Quasi-isomorphisms of relation-indexed complexes, checked on cocycles

For a morphism `f : A → B` of relation-indexed complexes of modules, the induced map on
cohomology in degree `n` is injective as soon as every cocycle whose image is a coboundary is
itself a coboundary, and surjective as soon as every cocycle of `B` is the image of a cocycle of
`A` up to a coboundary. Together these give `QuasiIsoAt` in degree `n`, and in every degree a
quasi-isomorphism.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.QIBridge

open CategoryTheory HomologicalComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

universe u

variable {R : Type u} [CommRing R] {A B : GCx R} (f : GHom A B)

theorem toCC_d_eq (C : GCx R) (i j : ℤ) (h : i + 1 = j) :
    C.toCC.d i j = ModuleCat.ofHom (C.d i j h) := by
  change (if h' : i + 1 = j then ModuleCat.ofHom (C.d i j h') else 0) = _
  split_ifs
  rfl

/-- Injectivity on cohomology in degree `n`, on cocycles. -/
def CohInj (n : ℤ) : Prop :=
  ∀ a : A.X n, A.d n (n + 1) rfl a = 0 → ∀ b : B.X (n - 1),
    f.f n n rfl a = B.d (n - 1) n (sub_add_cancel n 1) b →
      ∃ w : A.X (n - 1), A.d (n - 1) n (sub_add_cancel n 1) w = a

/-- Surjectivity on cohomology in degree `n`, on cocycles. -/
def CohSurj (n : ℤ) : Prop :=
  ∀ b : B.X n, B.d n (n + 1) rfl b = 0 →
    ∃ a : A.X n, A.d n (n + 1) rfl a = 0 ∧
      ∃ c : B.X (n - 1), b = f.f n n rfl a + B.d (n - 1) n (sub_add_cancel n 1) c

theorem mono_homologyMap_of_cohInj (n : ℤ) (h : CohInj f n) :
    Mono (homologyMap (GHom.toCC f) n) := by
  rw [mono_homologyMap_iff_up_to_refinements _ (n - 1) n (n + 1) (CochainComplex.prev ℤ n)
    (CochainComplex.next ℤ n)]
  intro A₀ x₂ hx₂ y₁ hxy
  rw [toCC_d_eq A n (n + 1) rfl] at hx₂
  rw [toCC_d_eq B (n - 1) n (sub_add_cancel n 1)] at hxy
  let x₂' : A₀ →ₗ[R] A.X n := x₂.hom
  let P : Submodule R (A₀ × A.X (n - 1)) :=
    LinearMap.ker (x₂' ∘ₗ LinearMap.fst R A₀ (A.X (n - 1)) -
      A.d (n - 1) n (sub_add_cancel n 1) ∘ₗ LinearMap.snd R A₀ (A.X (n - 1)))
  refine ⟨ModuleCat.of R P, ModuleCat.ofHom ((LinearMap.fst R A₀ (A.X (n - 1))).comp P.subtype),
    ?_, ModuleCat.ofHom ((LinearMap.snd R A₀ (A.X (n - 1))).comp P.subtype), ?_⟩
  · rw [ModuleCat.epi_iff_surjective]
    intro a
    have ha : A.d n (n + 1) rfl (x₂.hom a) = 0 := by
      have := congrArg (fun g => g.hom a) hx₂
      exact this
    have hb : f.f n n rfl (x₂.hom a) = B.d (n - 1) n (sub_add_cancel n 1) (y₁.hom a) := by
      have := congrArg (fun g => g.hom a) hxy
      exact this
    obtain ⟨w, hw⟩ := h _ ha _ hb
    refine ⟨⟨(a, w), ?_⟩, rfl⟩
    change x₂' a - A.d (n - 1) n (sub_add_cancel n 1) w = 0
    rw [hw]
    exact sub_self (x₂' a)
  · rw [toCC_d_eq A (n - 1) n (sub_add_cancel n 1)]
    ext ⟨⟨a, w⟩, hp⟩
    have hp' : x₂' a - A.d (n - 1) n (sub_add_cancel n 1) w = 0 := hp
    exact sub_eq_zero.mp hp'

theorem epi_homologyMap_of_cohSurj (n : ℤ) (h : CohSurj f n) :
    Epi (homologyMap (GHom.toCC f) n) := by
  rw [epi_homologyMap_iff_up_to_refinements _ (n - 1) n (n + 1) (CochainComplex.prev ℤ n)
    (CochainComplex.next ℤ n)]
  intro A₀ y₂ hy₂
  rw [toCC_d_eq B n (n + 1) rfl] at hy₂
  let y₂' : A₀ →ₗ[R] B.X n := y₂.hom
  let P : Submodule R (A₀ × A.X n × B.X (n - 1)) :=
    LinearMap.ker ((A.d n (n + 1) rfl ∘ₗ LinearMap.fst R (A.X n) (B.X (n - 1)) ∘ₗ
        LinearMap.snd R A₀ (A.X n × B.X (n - 1))).prod
      (y₂' ∘ₗ LinearMap.fst R A₀ (A.X n × B.X (n - 1)) -
        (f.f n n rfl ∘ₗ LinearMap.fst R (A.X n) (B.X (n - 1)) +
          B.d (n - 1) n (sub_add_cancel n 1) ∘ₗ LinearMap.snd R (A.X n) (B.X (n - 1))) ∘ₗ
          LinearMap.snd R A₀ (A.X n × B.X (n - 1))))
  refine ⟨ModuleCat.of R P,
    ModuleCat.ofHom ((LinearMap.fst R A₀ (A.X n × B.X (n - 1))).comp P.subtype), ?_,
    ModuleCat.ofHom ((LinearMap.fst R (A.X n) (B.X (n - 1))).comp
      ((LinearMap.snd R A₀ (A.X n × B.X (n - 1))).comp P.subtype)), ?_,
    ModuleCat.ofHom ((LinearMap.snd R (A.X n) (B.X (n - 1))).comp
      ((LinearMap.snd R A₀ (A.X n × B.X (n - 1))).comp P.subtype)), ?_⟩
  · rw [ModuleCat.epi_iff_surjective]
    intro a
    have ha : B.d n (n + 1) rfl (y₂.hom a) = 0 := by
      have := congrArg (fun g => g.hom a) hy₂
      exact this
    obtain ⟨x, hx, c, hc⟩ := h _ ha
    refine ⟨⟨(a, x, c), ?_⟩, rfl⟩
    change (A.d n (n + 1) rfl x, y₂' a - (f.f n n rfl x + B.d (n - 1) n (sub_add_cancel n 1) c)) = 0
    rw [hx, ← hc]
    exact Prod.ext rfl (sub_self (y₂' a))
  · rw [toCC_d_eq A n (n + 1) rfl]
    ext ⟨⟨a, x, c⟩, hp⟩
    have hp' : (A.d n (n + 1) rfl x,
        y₂' a - (f.f n n rfl x + B.d (n - 1) n (sub_add_cancel n 1) c)) = 0 := hp
    exact congrArg Prod.fst hp'
  · rw [toCC_d_eq B (n - 1) n (sub_add_cancel n 1)]
    ext ⟨⟨a, x, c⟩, hp⟩
    have hp' : (A.d n (n + 1) rfl x,
        y₂' a - (f.f n n rfl x + B.d (n - 1) n (sub_add_cancel n 1) c)) = 0 := hp
    have h2 := congrArg Prod.snd hp'
    exact sub_eq_zero.mp h2

/-- **`QuasiIsoAt` from the two cocycle conditions.** -/
theorem quasiIsoAt_of_coh (n : ℤ) (hi : CohInj f n) (hs : CohSurj f n) :
    QuasiIsoAt (GHom.toCC f) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := mono_homologyMap_of_cohInj f n hi
  have := epi_homologyMap_of_cohSurj f n hs
  exact isIso_of_mono_of_epi _

/-- **A quasi-isomorphism from the two cocycle conditions in every degree.** -/
theorem quasiIso_of_coh (hi : ∀ n, CohInj f n) (hs : ∀ n, CohSurj f n) :
    QuasiIso (GHom.toCC f) := by
  rw [quasiIso_iff]
  exact fun n => quasiIsoAt_of_coh f n (hi n) (hs n)

end ZInQ.Contrib.OneProof.Ms7Mx.R17.QIBridge
