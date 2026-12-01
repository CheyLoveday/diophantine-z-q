import ZInQKernel.Contrib.OneProof.RC.Limits.GradedModel
import ZInQKernel.Contrib.OneProof.RC.Even.FreeModels

/-!
# Elementwise quasi-isomorphisms and the inverse-limit comparison (tex 7396–7426)

The manuscript (`diophantine_zq.tex`), Appendix E, proof of Proposition `ex:app-even-scalar`
(tex 7396–7426): the compatible comparisons from the finite free models to the continuous
cochains are quasi-isomorphisms; "Let K_n be their acyclic comparison cones. Their transition maps
are termwise surjective … 0 → lim K_n → ∏ K_n →(1−s) ∏ K_n → 0 … the long exact cohomology
sequence makes lim K_n acyclic. The inverse-limit comparison is therefore a quasi-isomorphism from
the bounded finite free limit model to the continuous coefficient complex." (tex 7411–7424).

* `IsQIso`: an elementwise quasi-isomorphism of relation-indexed complexes (surjective and
  injective on cohomology, stated on cocycles).
* `isQIso_of_retract`, `isQIso_retract_i`: a chain map homotopic to the inclusion of a graded
  deformation retract is an elementwise quasi-isomorphism.
* `GCx.toInt`, `GHom.toInt`, `IsQIso.toInt`: forgetting scalars to abelian groups. The first two
  are declared in the namespace of `GCx` and `GHom` so that dot notation (`φ.toInt`) applies.
* `cone`, `cone_acyclic`: the comparison cone of an elementwise quasi-isomorphism is acyclic
  (tex 7396–7397, 7411).
* `invlim_isQIso`: the inverse-limit comparison is an elementwise quasi-isomorphism on compatible
  sequences (tex 7411–7424), through the acyclicity of the inverse limit of the cones
  (`ZInQ.Manuscript.RC.Even.invlim_acyclic`).

Everything here is PROVED.
-/

namespace ZInQ.Contrib.MsAppEPerfect

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53.SelmerDuality

section
variable {S : Type} [CommRing S]

/-- An elementwise quasi-isomorphism: surjective and injective on cohomology, stated on
cocycles. -/
structure IsQIso {P X : GCx S} (φ : GHom P X) : Prop where
  surj : ∀ (i : ℤ) (x : X.X i), X.d i (i + 1) rfl x = 0 →
    ∃ v : P.X i, P.d i (i + 1) rfl v = 0 ∧
      ∃ y : X.X (i - 1), x = φ.f i i rfl v + X.d (i - 1) i (by omega) y
  inj : ∀ (i : ℤ) (v : P.X i), P.d i (i + 1) rfl v = 0 → ∀ y : X.X (i - 1),
    φ.f i i rfl v = X.d (i - 1) i (by omega) y → ∃ w : P.X (i - 1), P.d (i - 1) i (by omega) w = v

/-- A chain map homotopic to the inclusion of a graded retract (`φ = i + dK + Kd`) is an
elementwise quasi-isomorphism. -/
theorem isQIso_of_retract {P X : GCx S} (R : GRetract X P) (φ : GHom P X)
    (K : ∀ a b : ℤ, b + 1 = a → P.X a →ₗ[S] X.X b)
    (hφ : ∀ n (v : P.X n), φ.f n n rfl v = R.i.f n n rfl v +
      X.d (n - 1) n (by omega) (K n (n - 1) (by omega) v) + K (n + 1) n rfl (P.d n (n + 1) rfl v)) :
    IsQIso φ := by
  constructor
  · intro i x hx
    -- `x = i(p x) + d(h x)` and `φ(p x) = i(p x) + d(K p x)`
    have hpx : P.d i (i + 1) rfl (R.p.f i i rfl x) = 0 := by
      rw [← R.p.comm i (i + 1) i (i + 1) rfl rfl rfl rfl x, hx, map_zero]
    refine ⟨R.p.f i i rfl x, hpx,
      R.h i (i - 1) (by omega) x - K i (i - 1) (by omega) (R.p.f i i rfl x), ?_⟩
    have h1 := R.homotopy i x
    have h2 := hφ i (R.p.f i i rfl x)
    rw [hx, map_zero, add_zero] at h1
    rw [hpx, map_zero, add_zero] at h2
    rw [map_sub, h2]
    linear_combination (norm := abel) h1
  · intro i v hv y hy
    -- `p φ = 1 + d(pK) + (pK)d`
    refine ⟨R.p.f (i - 1) (i - 1) rfl y - R.p.f (i - 1) (i - 1) rfl (K i (i - 1) (by omega) v), ?_⟩
    have h2 := hφ i v
    rw [hv, map_zero, add_zero] at h2
    have h3 := congrArg (R.p.f i i rfl) h2
    rw [map_add, R.p_i, hy, R.p.comm (i - 1) i (i - 1) i rfl (by omega) (by omega) rfl,
      R.p.comm (i - 1) i (i - 1) i rfl (by omega) (by omega) rfl] at h3
    rw [map_sub, h3]
    abel

theorem isQIso_retract_i {P X : GCx S} (R : GRetract X P) : IsQIso R.i :=
  isQIso_of_retract R R.i (fun _ _ _ => 0) (fun n v => by simp)

/-! ### Relation-indexed forms of `IsQIso` -/

theorem IsQIso.surj' {P X : GCx S} {φ : GHom P X} (h : IsQIso φ) (j i k : ℤ) (hji : j + 1 = i)
    (hik : i + 1 = k) (x : X.X i) (hx : X.d i k hik x = 0) :
    ∃ v : P.X i, P.d i k hik v = 0 ∧ ∃ y : X.X j, x = φ.f i i rfl v + X.d j i hji y := by
  subst hik
  obtain rfl : j = i - 1 := by omega
  exact h.surj i x hx

theorem IsQIso.inj' {P X : GCx S} {φ : GHom P X} (h : IsQIso φ) (j i k : ℤ) (hji : j + 1 = i)
    (hik : i + 1 = k) (v : P.X i) (hv : P.d i k hik v = 0) (y : X.X j)
    (hy : φ.f i i rfl v = X.d j i hji y) : ∃ w : P.X j, P.d j i hji w = v := by
  subst hik
  obtain rfl : j = i - 1 := by omega
  exact h.inj i v hv y hy

/-! ### The comparison cone (tex 7396–7397, 7411) -/

/-- The comparison cone of `φ : P → X`: terms `P^{i+1} × X^i`, `d(v, x) = (−dv, φ v + dx)`. -/
def cone {P X : GCx S} (φ : GHom P X) : GCx S where
  X i := ModuleCat.of S (P.X (i + 1) × X.X i)
  d i j h := LinearMap.prod (-(P.d (i + 1) (j + 1) (by omega)) ∘ₗ LinearMap.fst S _ _)
    (φ.f (i + 1) j h ∘ₗ LinearMap.fst S _ _ + X.d i j h ∘ₗ LinearMap.snd S _ _)
  d_d i j k hij hjk c := by
    obtain ⟨v, x⟩ := c
    have e := φ.comm (i + 1) (j + 1) j k hij (by omega) hjk (by omega) v
    refine Prod.ext ?_ ?_
    · change -(P.d (j + 1) (k + 1) _ (-(P.d (i + 1) (j + 1) _ v))) = 0
      rw [map_neg, P.d_d, neg_zero, neg_zero]
    · change φ.f (j + 1) k _ (-(P.d (i + 1) (j + 1) _ v)) +
        X.d j k hjk (φ.f (i + 1) j hij v + X.d i j hij x) = 0
      rw [map_neg, e, map_add, X.d_d]
      abel

theorem cone_d_apply {P X : GCx S} (φ : GHom P X) (i j : ℤ) (h : i + 1 = j)
    (c : P.X (i + 1) × X.X i) :
    (cone φ).d i j h c =
      (-(P.d (i + 1) (j + 1) (by omega) c.1), φ.f (i + 1) j h c.1 + X.d i j h c.2) :=
  rfl

/-- **The comparison cone of an elementwise quasi-isomorphism is acyclic** (tex 7396–7397):
every cocycle of the cone is a boundary. -/
theorem cone_acyclic {P X : GCx S} {φ : GHom P X} (hq : IsQIso φ) (j i k : ℤ) (hji : j + 1 = i)
    (hik : i + 1 = k) (c : (cone φ).X i) (hc : (cone φ).d i k hik c = 0) :
    ∃ c' : (cone φ).X j, (cone φ).d j i hji c' = c := by
  subst hji hik
  obtain ⟨v, x⟩ := c
  rw [cone_d_apply] at hc
  have h1 : P.d (j + 1 + 1) (j + 1 + 1 + 1) rfl v = 0 := neg_eq_zero.mp (congrArg Prod.fst hc)
  have h2 : φ.f (j + 1 + 1) (j + 1 + 1) rfl v + X.d (j + 1) (j + 1 + 1) rfl x = 0 :=
    congrArg Prod.snd hc
  -- `v` is a cocycle with `φ v = d(−x)`, hence `v = d w`
  obtain ⟨w, hw⟩ := hq.inj' (j + 1) (j + 1 + 1) (j + 1 + 1 + 1) rfl rfl v h1 (-x)
    (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h2)
  -- `x + φ w` is a cocycle, hence `φ v' + d y`
  have h3 : X.d (j + 1) (j + 1 + 1) rfl (x + φ.f (j + 1) (j + 1) rfl w) = 0 := by
    rw [map_add, ← φ.comm (j + 1) (j + 1 + 1) (j + 1) (j + 1 + 1) rfl rfl rfl rfl w, hw,
      add_comm (X.d (j + 1) (j + 1 + 1) rfl x)]
    exact h2
  obtain ⟨v', hv', y, hy⟩ := hq.surj' j (j + 1) (j + 1 + 1) rfl rfl _ h3
  refine ⟨(-w + v', y), ?_⟩
  rw [cone_d_apply]
  refine Prod.ext ?_ ?_
  · change -(P.d (j + 1) (j + 1 + 1) rfl (-w + v')) = v
    rw [map_add, hv', add_zero, map_neg, neg_neg, hw]
  · change φ.f (j + 1) (j + 1) rfl (-w + v') + X.d j (j + 1) rfl y = x
    rw [map_add, map_neg]
    linear_combination (norm := abel) -hy

/-- The map of cones induced by compatible maps `πP`, `πX`. -/
def coneMap {P X P' X' : GCx S} (φ : GHom P X) (φ' : GHom P' X') (πP : GHom P P')
    (πX : GHom X X')
    (hcomm : ∀ i (v : P.X i), πX.f i i rfl (φ.f i i rfl v) = φ'.f i i rfl (πP.f i i rfl v)) :
    GHom (cone φ) (cone φ') where
  f i j h := LinearMap.prodMap (πP.f (i + 1) (j + 1) (by omega)) (πX.f i j h)
  comm i i₁ j j₁ hij h₁ h₂ hj c := by
    subst hij h₁ h₂
    obtain ⟨v, x⟩ := c
    refine Prod.ext ?_ ?_
    · change πP.f (i + 1 + 1) (i + 1 + 1) _ (-(P.d (i + 1) (i + 1 + 1) _ v)) =
        -(P'.d (i + 1) (i + 1 + 1) _ (πP.f (i + 1) (i + 1) _ v))
      rw [map_neg, πP.comm (i + 1) (i + 1 + 1) (i + 1) (i + 1 + 1) rfl rfl rfl rfl v]
    · change πX.f (i + 1) (i + 1) _ (φ.f (i + 1) (i + 1) _ v + X.d i (i + 1) _ x) =
        φ'.f (i + 1) (i + 1) _ (πP.f (i + 1) (i + 1) _ v) +
          X'.d i (i + 1) _ (πX.f i i _ x)
      rw [map_add, πX.comm i (i + 1) i (i + 1) rfl rfl rfl rfl x]
      exact congrArg (· + _) (hcomm (i + 1) v)

theorem coneMap_f_apply {P X P' X' : GCx S} (φ : GHom P X) (φ' : GHom P' X') (πP : GHom P P')
    (πX : GHom X X')
    (hcomm : ∀ i (v : P.X i), πX.f i i rfl (φ.f i i rfl v) = φ'.f i i rfl (πP.f i i rfl v))
    (i : ℤ) (c : P.X (i + 1) × X.X i) :
    (coneMap φ φ' πP πX hcomm).f i i rfl c = (πP.f (i + 1) (i + 1) rfl c.1, πX.f i i rfl c.2) :=
  rfl

end

/-! ### Forgetting scalars -/

/-- Forget a complex of `A`-modules to a complex of abelian groups. -/
def _root_.ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx.toInt {A : Type} [CommRing A] (X : GCx A) : GCx ℤ where
  X n := ModuleCat.of ℤ (X.X n)
  d i j h := (X.d i j h).toAddMonoidHom.toIntLinearMap
  d_d i j k hij hjk x := X.d_d i j k hij hjk x

/-- Forget a chain map. -/
def _root_.ZInQ.Contrib.CloudB3RC53.PairedFunctional.GHom.toInt {A : Type} [CommRing A] {X Y : GCx A} (φ : GHom X Y) :
    GHom X.toInt Y.toInt where
  f i j h := (φ.f i j h).toAddMonoidHom.toIntLinearMap
  comm i i₁ j j₁ hij h₁ h₂ hj x := φ.comm i i₁ j j₁ hij h₁ h₂ hj x

theorem IsQIso.toInt {A : Type} [CommRing A] {X Y : GCx A} {φ : GHom X Y} (h : IsQIso φ) :
    IsQIso φ.toInt :=
  ⟨fun i x hx => h.surj i x hx, fun i v hv y hy => h.inj i v hv y hy⟩

/-! ### The inverse limit (tex 7411–7424) -/

section
variable {S : Type} [CommRing S]

/-- **The inverse limit of acyclic complexes with termwise surjective transitions is acyclic**,
in relation-indexed form (tex 7411–7421): a compatible sequence of cocycles is the boundary of a
compatible sequence. This is `ZInQ.Manuscript.RC.Even.invlim_acyclic` transported along
`GCx.toCC`. -/
theorem gcx_invlim_acyclic (K : ℕ → GCx S) (π : ∀ n, GHom (K (n + 1)) (K n))
    (hsurj : ∀ n i, Function.Surjective ((π n).f i i rfl))
    (hex : ∀ n (j i k : ℤ) (hji : j + 1 = i) (hik : i + 1 = k) (c : (K n).X i),
      (K n).d i k hik c = 0 → ∃ c' : (K n).X j, (K n).d j i hji c' = c)
    (j i k : ℤ) (hji : j + 1 = i) (hik : i + 1 = k) (x : ∀ n, (K n).X i)
    (hx : ∀ n, (π n).f i i rfl (x (n + 1)) = x n) (hcyc : ∀ n, (K n).d i k hik (x n) = 0) :
    ∃ y : ∀ n, (K n).X j, (∀ n, (π n).f j j rfl (y (n + 1)) = y n) ∧
      ∀ n, (K n).d j i hji (y n) = x n := by
  subst hik
  obtain rfl : j = i - 1 := by omega
  have hexCC : ∀ n i, ((K n).toCC).ExactAt i := by
    intro n i
    rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1)
      ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel i 1)) ((ComplexShape.up ℤ).next_eq' rfl),
      ShortComplex.moduleCat_exact_iff]
    intro c hc
    obtain ⟨c', hc'⟩ := hex n (i - 1) i (i + 1) (by omega) rfl c
      ((GCx.toCC_d_hom (K n) i (i + 1) rfl c).symm.trans hc)
    exact ⟨c', by
      change ((K n).toCC.d (i - 1) i).hom c' = c
      rw [GCx.toCC_d_hom _ _ _ (by omega)]; exact hc'⟩
  obtain ⟨y, hy1, hy2⟩ := ZInQ.Manuscript.RC.Even.invlim_acyclic (fun n => (K n).toCC)
    (fun n => GHom.toCC (π n)) (fun n i => hsurj n i) hexCC i x hx
    (fun n => by rw [GCx.toCC_d_hom _ _ _ rfl]; exact hcyc n)
  exact ⟨y, hy1, fun n => (GCx.toCC_d_hom (K n) (i - 1) i hji (y n)).symm.trans (hy2 n)⟩

end

/-- **The inverse-limit comparison is a quasi-isomorphism** (tex 7411–7424). Towers of complexes
of abelian groups `P n`, `X n` with termwise surjective transitions, compatible elementwise
quasi-isomorphisms `φ n`. Then on compatible sequences: every compatible sequence of cocycles of
`X` is, compatibly, `φ` of a compatible sequence of cocycles plus a compatible boundary; and a
compatible sequence of cocycles of `P` whose image is a compatible boundary is a compatible
boundary. -/
theorem invlim_isQIso (P X : ℕ → GCx ℤ) (φ : ∀ n, GHom (P n) (X n))
    (πP : ∀ n, GHom (P (n + 1)) (P n)) (πX : ∀ n, GHom (X (n + 1)) (X n))
    (hπP : ∀ n i, Function.Surjective ((πP n).f i i rfl))
    (hπX : ∀ n i, Function.Surjective ((πX n).f i i rfl))
    (hcomm : ∀ n i (v : (P (n + 1)).X i),
      (πX n).f i i rfl ((φ (n + 1)).f i i rfl v) = (φ n).f i i rfl ((πP n).f i i rfl v))
    (hq : ∀ n, IsQIso (φ n)) :
    (∀ (i : ℤ) (x : ∀ n, (X n).X i), (∀ n, (πX n).f i i rfl (x (n + 1)) = x n) →
      (∀ n, (X n).d i (i + 1) rfl (x n) = 0) →
      ∃ (v : ∀ n, (P n).X i) (y : ∀ n, (X n).X (i - 1)),
        (∀ n, (πP n).f i i rfl (v (n + 1)) = v n) ∧ (∀ n, (P n).d i (i + 1) rfl (v n) = 0) ∧
        (∀ n, (πX n).f (i - 1) (i - 1) rfl (y (n + 1)) = y n) ∧
        ∀ n, x n = (φ n).f i i rfl (v n) + (X n).d (i - 1) i (by omega) (y n)) ∧
    (∀ (i : ℤ) (v : ∀ n, (P n).X i) (y : ∀ n, (X n).X (i - 1)),
      (∀ n, (πP n).f i i rfl (v (n + 1)) = v n) → (∀ n, (P n).d i (i + 1) rfl (v n) = 0) →
      (∀ n, (πX n).f (i - 1) (i - 1) rfl (y (n + 1)) = y n) →
      (∀ n, (φ n).f i i rfl (v n) = (X n).d (i - 1) i (by omega) (y n)) →
      ∃ w : ∀ n, (P n).X (i - 1), (∀ n, (πP n).f (i - 1) (i - 1) rfl (w (n + 1)) = w n) ∧
        ∀ n, (P n).d (i - 1) i (by omega) (w n) = v n) := by
  -- the comparison cones `K n` and their termwise surjective transitions (tex 7411–7413)
  let K : ℕ → GCx ℤ := fun n => cone (φ n)
  let πK : ∀ n, GHom (K (n + 1)) (K n) := fun n =>
    coneMap (φ (n + 1)) (φ n) (πP n) (πX n) (hcomm n)
  have hsurjK : ∀ n i, Function.Surjective ((πK n).f i i rfl) := by
    intro n i c
    obtain ⟨a, ha⟩ := hπP n (i + 1) c.1
    obtain ⟨b, hb⟩ := hπX n i c.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  -- the limit of the cones is acyclic (tex 7414–7421)
  have L := gcx_invlim_acyclic K πK hsurjK (fun n => cone_acyclic (hq n))
  -- surjectivity on cohomology, with independent index variables
  have C1 : ∀ (i j : ℤ) (hji : j + 1 = i) (x : ∀ n, (X n).X i),
      (∀ n, (πX n).f i i rfl (x (n + 1)) = x n) → (∀ n, (X n).d i (i + 1) rfl (x n) = 0) →
      ∃ (v : ∀ n, (P n).X i) (y : ∀ n, (X n).X j),
        (∀ n, (πP n).f i i rfl (v (n + 1)) = v n) ∧ (∀ n, (P n).d i (i + 1) rfl (v n) = 0) ∧
        (∀ n, (πX n).f j j rfl (y (n + 1)) = y n) ∧
        ∀ n, x n = (φ n).f i i rfl (v n) + (X n).d j i hji (y n) := by
    intro i j hji x hx hcyc
    subst hji
    -- the cone cocycle `(0, x)`
    let c : ∀ n, (K n).X (j + 1) := fun n => ((0 : (P n).X (j + 1 + 1)), x n)
    obtain ⟨z, hz1, hz2⟩ := L j (j + 1) (j + 1 + 1) rfl rfl c
      (fun n => Prod.ext (map_zero ((πP n).f (j + 1 + 1) (j + 1 + 1) rfl)) (hx n))
      (fun n => by
        rw [cone_d_apply]
        refine Prod.ext ?_ ?_
        · change -((P n).d (j + 1 + 1) (j + 1 + 1 + 1) _ 0) = 0
          rw [map_zero, neg_zero]
        · change (φ n).f (j + 1 + 1) (j + 1 + 1) _ 0 + (X n).d (j + 1) (j + 1 + 1) _ (x n) = 0
          rw [map_zero, zero_add]
          exact hcyc n)
    refine ⟨fun n => (z n).1, fun n => (z n).2, fun n => congrArg Prod.fst (hz1 n),
      fun n => ?_, fun n => congrArg Prod.snd (hz1 n), fun n => ?_⟩
    · have h := congrArg Prod.fst (hz2 n)
      exact neg_eq_zero.mp h
    · exact (congrArg Prod.snd (hz2 n)).symm
  -- injectivity on cohomology, with independent index variables
  have C2 : ∀ (i j : ℤ) (hji : j + 1 = i) (v : ∀ n, (P n).X i) (y : ∀ n, (X n).X j),
      (∀ n, (πP n).f i i rfl (v (n + 1)) = v n) → (∀ n, (P n).d i (i + 1) rfl (v n) = 0) →
      (∀ n, (πX n).f j j rfl (y (n + 1)) = y n) →
      (∀ n, (φ n).f i i rfl (v n) = (X n).d j i hji (y n)) →
      ∃ w : ∀ n, (P n).X j, (∀ n, (πP n).f j j rfl (w (n + 1)) = w n) ∧
        ∀ n, (P n).d j i hji (w n) = v n := by
    intro i j hji v y hv hcyc hy hφ
    subst hji
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    -- the cone cocycle `(v, −y)`
    let c : ∀ n, (K n).X (j' + 1) := fun n => (v n, -y n)
    obtain ⟨z, hz1, hz2⟩ := L j' (j' + 1) (j' + 1 + 1) rfl rfl c
      (fun n => Prod.ext (hv n) (by
        change (πX n).f (j' + 1) (j' + 1) rfl (-y (n + 1)) = -y n
        rw [map_neg, hy n]))
      (fun n => by
        rw [cone_d_apply]
        refine Prod.ext ?_ ?_
        · change -((P n).d (j' + 1 + 1) (j' + 1 + 1 + 1) _ (v n)) = 0
          rw [hcyc n, neg_zero]
        · change (φ n).f (j' + 1 + 1) (j' + 1 + 1) _ (v n) +
            (X n).d (j' + 1) (j' + 1 + 1) _ (-y n) = 0
          rw [map_neg, hφ n, add_neg_cancel])
    refine ⟨fun n => -(z n).1, fun n => ?_, fun n => ?_⟩
    · rw [map_neg]
      exact congrArg Neg.neg (congrArg Prod.fst (hz1 n))
    · rw [map_neg]
      exact congrArg Prod.fst (hz2 n)
  exact ⟨fun i => C1 i (i - 1) (by omega), fun i => C2 i (i - 1) (by omega)⟩

end ZInQ.Contrib.MsAppEPerfect
