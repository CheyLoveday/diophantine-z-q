import ZInQKernel.Contrib.OneProof.RC.Limits.GradedModel

/-!
# Reduction of a finite free model along a coefficient quotient

Appendix E, proof of Proposition `ex:app-even-scalar` (tex 7392–7402): "At successive finite
coefficient quotients, reduction of a minimal finite free model is a minimal model of the reduced
cochains. Two such models are homotopy equivalent; reducing a homotopy inverse modulo the maximal
ideal shows that the comparison is degreewise invertible. Lift these invertible matrices to the
next quotient and change bases."

This file supplies the algebra of "reduction" and "change of basis" for the tree's graded models
(`GRetract`, `matCx`):

* `SLTrans ρ X Y` — a coefficient-change transition: a degreewise `ρ`-semilinear chain map
  `X → Y` along a ring map `ρ : A → B`, termwise surjective, whose kernel is `(ker ρ) • X`. This is
  the shape of the reduction of continuous cochains along a coefficient quotient
  (`M_{n+1} → M_n` with kernel `(ker ρ) M_{n+1}`).
* `SLTrans.desc` — a `ρ`-semilinear map out of `X` descends uniquely to a `B`-linear map out of `Y`.
* `modelSL` — the reduction `A^r → B^r` of a matrix complex, `D ↦ D.map ρ`, is such a transition.
* `descendRetract` — **reduction of a model is a model**: a graded retract of `X` onto `A^r`
  descends to a graded retract of `Y` onto `B^r` with differential matrices `D.map ρ`.
* `FixedModel X r` — a graded model with prescribed ranks `r` (so that models at different
  levels have literally the same index types), and `FixedModel.ofEquiv` — **change of basis**: a
  graded model transported along degreewise linear isomorphisms of the model terms.
* `exists_lift_linearEquiv` — an isomorphism `B^m' ≃ B^m` lifts to an isomorphism `A^m' ≃ A^m`
  when `A` is local and `ρ` is surjective ("lift these invertible matrices").

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional Matrix

/-! ### Coefficient-change transitions and descent -/

section Trans

variable {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B)

/-- **A coefficient-change transition** `X → Y` along `ρ : A → B`: degreewise `ρ`-semilinear,
commuting with the differentials, termwise surjective, with kernel inside `(ker ρ) • X`. -/
structure SLTrans (X : GCx A) (Y : GCx B) where
  /-- The degreewise maps. -/
  π : ∀ n, X.X n →ₛₗ[ρ] Y.X n
  /-- They commute with the differentials. -/
  comm : ∀ a b (h : a + 1 = b) (x : X.X a), π b (X.d a b h x) = Y.d a b h (π a x)
  /-- They are surjective. -/
  surj : ∀ n, Function.Surjective (π n)
  /-- Their kernels lie in `(ker ρ) • X`. -/
  ker : ∀ n (x : X.X n), π n x = 0 → x ∈ (RingHom.ker ρ) • (⊤ : Submodule A (X.X n))

variable {ρ}

/-- A `ρ`-semilinear map kills `(ker ρ) • M`. -/
theorem semilinear_vanish {M Z : Type*} [AddCommGroup M] [Module A M] [AddCommGroup Z] [Module B Z]
    (f : M →ₛₗ[ρ] Z) {x : M} (hx : x ∈ (RingHom.ker ρ) • (⊤ : Submodule A M)) : f x = 0 := by
  refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smulₛₗ, RingHom.mem_ker.mp hr, zero_smul]
  · rw [map_add, hx, hy, add_zero]

namespace SLTrans

variable {X : GCx A} {Y : GCx B} (T : SLTrans ρ X Y)

theorem desc_wd {Z : Type*} [AddCommGroup Z] [Module B Z] {n : ℤ} (f : X.X n →ₛₗ[ρ] Z)
    {x x' : X.X n} (h : T.π n x = T.π n x') : f x = f x' := by
  have h0 : T.π n (x - x') = 0 := by rw [map_sub, h, sub_self]
  have := semilinear_vanish f (T.ker n _ h0)
  rwa [map_sub, sub_eq_zero] at this

/-- **Descent**: a `ρ`-semilinear map out of `Xⁿ` factors uniquely through `Xⁿ → Yⁿ`, as a
`B`-linear map (for surjective `ρ`). -/
def desc (hρ : Function.Surjective ρ) {Z : Type*} [AddCommGroup Z] [Module B Z] (n : ℤ)
    (f : X.X n →ₛₗ[ρ] Z) : Y.X n →ₗ[B] Z where
  toFun y := f (Function.surjInv (T.surj n) y)
  map_add' y y' := by
    rw [← map_add]
    apply T.desc_wd
    rw [map_add, Function.surjInv_eq (T.surj n), Function.surjInv_eq (T.surj n),
      Function.surjInv_eq (T.surj n)]
  map_smul' b y := by
    obtain ⟨a, rfl⟩ := hρ b
    rw [RingHom.id_apply, ← map_smulₛₗ]
    apply T.desc_wd
    rw [map_smulₛₗ, Function.surjInv_eq (T.surj n), Function.surjInv_eq (T.surj n)]

theorem desc_apply (hρ : Function.Surjective ρ) {Z : Type*} [AddCommGroup Z] [Module B Z]
    (n : ℤ) (f : X.X n →ₛₗ[ρ] Z) (x : X.X n) : T.desc hρ n f (T.π n x) = f x :=
  T.desc_wd f (Function.surjInv_eq (T.surj n) _)

/-- Two linear maps out of `Yⁿ` agreeing after `Xⁿ → Yⁿ` are equal. -/
theorem ext_of_comp {Z : Type*} [AddCommGroup Z] [Module B Z] {n : ℤ} {g g' : Y.X n →ₗ[B] Z}
    (h : ∀ x, g (T.π n x) = g' (T.π n x)) : g = g' := by
  ext y
  obtain ⟨x, rfl⟩ := T.surj n y
  exact h x

end SLTrans

/-! ### The reduction of a matrix complex -/

/-- `d² = 0` survives reduction of the matrices. -/
theorem map_dC_sq (rank : ℤ → ℕ)
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (rank b)) (Fin (rank a)) A)
    (hsq : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D b c hbc * D a b hab = 0) :
    ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c),
      (D b c hbc).map ρ * (D a b hab).map ρ = 0 := by
  intro a b c hab hbc
  rw [← Matrix.map_mul, hsq, Matrix.map_zero _ (map_zero ρ)]

/-- Coordinatewise reduction `A^r → B^r`. -/
def vecRed (m : ℕ) : (Fin m → A) →ₛₗ[ρ] (Fin m → B) where
  toFun v j := ρ (v j)
  map_add' v w := funext fun j => map_add ρ _ _
  map_smul' a v := funext fun j => by simp [smul_eq_mul]

@[simp] theorem vecRed_apply (m : ℕ) (v : Fin m → A) (j : Fin m) : vecRed (ρ := ρ) m v j = ρ (v j) :=
  rfl

theorem vecRed_surjective (hρ : Function.Surjective ρ) (m : ℕ) :
    Function.Surjective (vecRed (ρ := ρ) m) := by
  intro w
  refine ⟨fun j => Function.surjInv hρ (w j), funext fun j => ?_⟩
  exact Function.surjInv_eq hρ _

theorem vecRed_ker (m : ℕ) (v : Fin m → A) (hv : vecRed (ρ := ρ) m v = 0) :
    v ∈ (RingHom.ker ρ) • (⊤ : Submodule A (Fin m → A)) := by
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
  exact RingHom.mem_ker.mpr (congrFun hv j)

theorem vecRed_mulVec {m m' : ℕ} (D : Matrix (Fin m') (Fin m) A) (v : Fin m → A) :
    vecRed (ρ := ρ) m' (D *ᵥ v) = D.map ρ *ᵥ vecRed (ρ := ρ) m v := by
  funext j
  simp only [vecRed_apply]
  exact RingHom.map_mulVec ρ D v j

variable (ρ)

/-- **The reduction of a matrix complex** `(A^r, D) → (B^r, D.map ρ)` is a transition. -/
def modelSL (hρ : Function.Surjective ρ) (rank : ℤ → ℕ)
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (rank b)) (Fin (rank a)) A)
    (hsq : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D b c hbc * D a b hab = 0) :
    SLTrans ρ (matCx rank D hsq) (matCx rank (fun a b h => (D a b h).map ρ) (map_dC_sq rank D hsq))
    where
  π n := vecRed (rank n)
  comm a b h x := vecRed_mulVec (D a b h) x
  surj n := vecRed_surjective hρ (rank n)
  ker n x hx := vecRed_ker (rank n) x hx

end Trans

/-! ### Reduction of a model is a model -/

section Descend

variable {A B : Type} [CommRing A] [CommRing B] {ρ : A →+* B} (hρ : Function.Surjective ρ)
  {X : GCx A} {Y : GCx B} (T : SLTrans ρ X Y) {rank : ℤ → ℕ}
  {D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (rank b)) (Fin (rank a)) A}
  {hsq : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D b c hbc * D a b hab = 0}
  (R : GRetract X (matCx rank D hsq))

/-- The descended inclusion `B^r → Y`, `ρ(v) ↦ π(i v)`. -/
def descI (n : ℤ) : (Fin (rank n) → B) →ₗ[B] Y.X n :=
  (modelSL ρ hρ rank D hsq).desc hρ n ((T.π n).comp (R.i.f n n rfl))

/-- The descended projection `Y → B^r`, `π x ↦ ρ(p x)`. -/
def descP (n : ℤ) : Y.X n →ₗ[B] (Fin (rank n) → B) :=
  T.desc hρ n ((vecRed (ρ := ρ) (rank n)).comp (R.p.f n n rfl))

/-- The descended homotopy `Yᵃ → Yᵇ`, `π x ↦ π(h x)`. -/
def descH (a b : ℤ) (h : b + 1 = a) : Y.X a →ₗ[B] Y.X b :=
  T.desc hρ a ((T.π b).comp (R.h a b h))

theorem descI_apply (n : ℤ) (v : Fin (rank n) → A) :
    descI hρ T R n (vecRed (ρ := ρ) (rank n) v) = T.π n (R.i.f n n rfl v) :=
  (modelSL ρ hρ rank D hsq).desc_apply hρ n ((T.π n).comp (R.i.f n n rfl)) v

theorem descP_apply (n : ℤ) (x : X.X n) :
    descP hρ T R n (T.π n x) = vecRed (ρ := ρ) (rank n) (R.p.f n n rfl x) :=
  T.desc_apply hρ n ((vecRed (ρ := ρ) (rank n)).comp (R.p.f n n rfl)) x

theorem descH_apply (a b : ℤ) (h : b + 1 = a) (x : X.X a) :
    descH hρ T R a b h (T.π a x) = T.π b (R.h a b h x) :=
  T.desc_apply hρ a ((T.π b).comp (R.h a b h)) x

/-- The descended inclusion as a chain map. -/
def descIHom :
    GHom (matCx rank (fun a b h => (D a b h).map ρ) (map_dC_sq rank D hsq)) Y where
  f a b h := by subst h; exact descI hρ T R a
  comm := by
    intro a a₁ b b₁ hab h₁ h₂ hb v
    subst hab hb
    obtain ⟨w, rfl⟩ := vecRed_surjective hρ (rank a) v
    show descI hρ T R a₁ ((matCx rank (fun a b h => (D a b h).map ρ) (map_dC_sq rank D hsq)).d
      a a₁ h₁ (vecRed (rank a) w)) = Y.d a a₁ h₂ (descI hρ T R a (vecRed (rank a) w))
    rw [matCx_d_apply, ← vecRed_mulVec (ρ := ρ) (D a a₁ h₁) w, descI_apply, descI_apply,
      ← T.comm a a₁ h₂]
    congr 1
    exact R.i.comm a a₁ a a₁ rfl h₁ h₂ rfl w

theorem descIHom_apply (n : ℤ) (v : Fin (rank n) → B) :
    (descIHom hρ T R).f n n rfl v = descI hρ T R n v :=
  rfl

/-- The descended projection as a chain map. -/
def descPHom :
    GHom Y (matCx rank (fun a b h => (D a b h).map ρ) (map_dC_sq rank D hsq)) where
  f a b h := by subst h; exact descP hρ T R a
  comm := by
    intro a a₁ b b₁ hab h₁ h₂ hb y
    subst hab hb
    obtain ⟨x, rfl⟩ := T.surj a y
    show descP hρ T R a₁ (Y.d a a₁ h₁ (T.π a x)) =
      (matCx rank (fun a b h => (D a b h).map ρ) (map_dC_sq rank D hsq)).d a a₁ h₂
        (descP hρ T R a (T.π a x))
    rw [matCx_d_apply, ← T.comm a a₁ h₁, descP_apply, descP_apply,
      R.p.comm a a₁ a a₁ rfl h₁ h₂ rfl x]
    exact vecRed_mulVec (ρ := ρ) (D a a₁ h₂) _

theorem descPHom_apply (n : ℤ) (y : Y.X n) :
    (descPHom hρ T R).f n n rfl y = descP hρ T R n y :=
  rfl

/-- **Reduction of a graded retract** (tex 7392–7395): a graded retract of `X` onto `(A^r, D)`
descends along a transition `X → Y` to a graded retract of `Y` onto `(B^r, D.map ρ)`. -/
def descendRetract :
    GRetract Y (matCx rank (fun a b h => (D a b h).map ρ) (map_dC_sq rank D hsq)) where
  i := descIHom hρ T R
  p := descPHom hρ T R
  h := descH hρ T R
  p_i := by
    intro n v
    obtain ⟨w, rfl⟩ := vecRed_surjective hρ (rank n) v
    rw [descIHom_apply, descPHom_apply, descI_apply, descP_apply]
    exact congrArg (vecRed (ρ := ρ) (rank n)) (R.p_i n w)
  homotopy := by
    intro n y
    obtain ⟨x, rfl⟩ := T.surj n y
    rw [descPHom_apply, descIHom_apply, descP_apply]
    erw [descI_apply]
    rw [descH_apply,
      ← T.comm (n - 1) n (by omega), ← T.comm n (n + 1) rfl, descH_apply, ← map_sub, ← map_add]
    exact congrArg (T.π n) (R.homotopy n x)
  h_h := by
    intro a b c hab hbc y
    obtain ⟨x, rfl⟩ := T.surj a y
    rw [descH_apply, descH_apply]
    exact (congrArg (T.π c) (R.h_h a b c hab hbc x)).trans (map_zero _)
  h_i := by
    intro a b hab v
    obtain ⟨w, rfl⟩ := vecRed_surjective hρ (rank a) v
    rw [descIHom_apply, descI_apply, descH_apply]
    exact (congrArg (T.π b) (R.h_i a b hab w)).trans (map_zero _)
  p_h := by
    intro a b hab y
    obtain ⟨x, rfl⟩ := T.surj a y
    rw [descPHom_apply, descH_apply, descP_apply]
    exact (congrArg (vecRed (ρ := ρ) (rank b)) (R.p_h a b hab x)).trans (map_zero _)

theorem descendRetract_i_apply (n : ℤ) (v : Fin (rank n) → A) :
    (descendRetract hρ T R).i.f n n rfl (vecRed (ρ := ρ) (rank n) v) = T.π n (R.i.f n n rfl v) :=
  descI_apply hρ T R n v

theorem descendRetract_p_apply (n : ℤ) (x : X.X n) :
    (descendRetract hρ T R).p.f n n rfl (T.π n x) = vecRed (ρ := ρ) (rank n) (R.p.f n n rfl x) :=
  descP_apply hρ T R n x

theorem descendRetract_h_apply (a b : ℤ) (h : b + 1 = a) (x : X.X a) :
    (descendRetract hρ T R).h a b h (T.π a x) = T.π b (R.h a b h x) :=
  descH_apply hρ T R a b h x

end Descend

/-! ### Models with prescribed ranks, and change of basis -/

section Fixed

variable {A : Type} [CommRing A]

/-- **A graded finite free model with prescribed ranks** `r` (a `GradedModel` whose `rank` field
is the parameter `r`). -/
structure FixedModel (X : GCx A) (r : ℤ → ℕ) where
  /-- The model differential matrices. -/
  dC : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) A
  /-- `d_C² = 0`. -/
  dC_sq : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), dC b c hbc * dC a b hab = 0
  /-- The retract data. -/
  retract : GRetract X (matCx r dC dC_sq)

/-- A graded model is a model with prescribed ranks `R.rank`. -/
def GradedModel.toFixed {X : GCx A} (R : GradedModel X) : FixedModel X R.rank :=
  ⟨R.dC, R.dC_sq, R.retract⟩

/-- A model with prescribed ranks is a graded model. -/
def FixedModel.toGraded {X : GCx A} {r : ℤ → ℕ} (M : FixedModel X r) : GradedModel X :=
  ⟨r, M.dC, M.dC_sq, M.retract⟩

/-- The model complex of a model with prescribed ranks. -/
abbrev FixedModel.modelCx {X : GCx A} {r : ℤ → ℕ} (M : FixedModel X r) : GCx A :=
  matCx r M.dC M.dC_sq

/-- Transport of a model along degreewise isomorphisms `e_n : A^{r'_n} ≃ A^{r_n}`: the model
differential becomes `e ∘ d ∘ e⁻¹`. -/
def conjMat {r' r : ℤ → ℕ} (e : ∀ n, (Fin (r' n) → A) ≃ₗ[A] (Fin (r n) → A))
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r' b)) (Fin (r' a)) A) :
    ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) A :=
  fun a b h => LinearMap.toMatrix' ((e b).toLinearMap ∘ₗ Matrix.toLin' (D a b h) ∘ₗ
    (e a).symm.toLinearMap)

theorem conjMat_mulVec {r' r : ℤ → ℕ} (e : ∀ n, (Fin (r' n) → A) ≃ₗ[A] (Fin (r n) → A))
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r' b)) (Fin (r' a)) A) (a b : ℤ) (h : a + 1 = b)
    (v : Fin (r a) → A) : conjMat e D a b h *ᵥ v = e b (D a b h *ᵥ (e a).symm v) := by
  rw [conjMat, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem conjMat_sq {r' r : ℤ → ℕ} (e : ∀ n, (Fin (r' n) → A) ≃ₗ[A] (Fin (r n) → A))
    (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r' b)) (Fin (r' a)) A)
    (hsq : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), D b c hbc * D a b hab = 0) :
    ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c), conjMat e D b c hbc * conjMat e D a b hab = 0 := by
  intro a b c hab hbc
  ext i j
  have : (conjMat e D b c hbc * conjMat e D a b hab) *ᵥ Pi.single j 1 = 0 := by
    rw [← Matrix.mulVec_mulVec, conjMat_mulVec, conjMat_mulVec, LinearEquiv.symm_apply_apply,
      Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec, map_zero]
  have h2 := congrFun this i
  rwa [Matrix.mulVec_single_one] at h2

/-- **Change of basis of a model** (tex 7395–7403: "Lift these invertible matrices to the next
quotient and change bases"): a graded model with ranks `r'` transported along degreewise
isomorphisms `A^{r'} ≃ A^{r}` is a model with ranks `r`; `i ∘ e⁻¹`, `e ∘ p`, `h` unchanged. -/
def modelConj {X : GCx A} (R : GradedModel X) {r : ℤ → ℕ}
    (e : ∀ n, (Fin (R.rank n) → A) ≃ₗ[A] (Fin (r n) → A)) : FixedModel X r where
  dC := conjMat e R.dC
  dC_sq := conjMat_sq e R.dC R.dC_sq
  retract :=
    { i :=
        { f := fun a b h => by subst h; exact R.retract.i.f a a rfl ∘ₗ (e a).symm.toLinearMap
          comm := by
            intro a a₁ b b₁ hab h₁ h₂ hb v
            subst hab hb
            change R.retract.i.f a₁ a₁ rfl ((e a₁).symm (conjMat e R.dC a a₁ h₁ *ᵥ v)) =
              X.d a a₁ h₂ (R.retract.i.f a a rfl ((e a).symm v))
            erw [conjMat_mulVec, LinearEquiv.symm_apply_apply]
            exact R.retract.i.comm a a₁ a a₁ rfl h₁ h₂ rfl _ }
      p :=
        { f := fun a b h => by subst h; exact (e a).toLinearMap ∘ₗ R.retract.p.f a a rfl
          comm := by
            intro a a₁ b b₁ hab h₁ h₂ hb x
            subst hab hb
            change e a₁ (R.retract.p.f a₁ a₁ rfl (X.d a a₁ h₁ x)) =
              conjMat e R.dC a a₁ h₂ *ᵥ e a (R.retract.p.f a a rfl x)
            erw [conjMat_mulVec, LinearEquiv.symm_apply_apply]
            congr 1
            exact R.retract.p.comm a a₁ a a₁ rfl h₁ h₂ rfl x }
      h := R.retract.h
      p_i := by
        intro n v
        change e n (R.retract.p.f n n rfl (R.retract.i.f n n rfl ((e n).symm v))) = v
        erw [R.retract.p_i, LinearEquiv.apply_symm_apply]
      homotopy := by
        intro n x
        change x - R.retract.i.f n n rfl ((e n).symm (e n (R.retract.p.f n n rfl x))) = _
        erw [LinearEquiv.symm_apply_apply]
        exact R.retract.homotopy n x
      h_h := R.retract.h_h
      h_i := by
        intro a b hab v
        exact R.retract.h_i a b hab _
      p_h := by
        intro a b hab x
        change e b (R.retract.p.f b b rfl (R.retract.h a b hab x)) = 0
        erw [R.retract.p_h, map_zero] }

theorem modelConj_i_apply {X : GCx A} (R : GradedModel X) {r : ℤ → ℕ}
    (e : ∀ n, (Fin (R.rank n) → A) ≃ₗ[A] (Fin (r n) → A)) (n : ℤ) (v : Fin (r n) → A) :
    (modelConj R e).retract.i.f n n rfl v = R.retract.i.f n n rfl ((e n).symm v) :=
  rfl

theorem modelConj_p_apply {X : GCx A} (R : GradedModel X) {r : ℤ → ℕ}
    (e : ∀ n, (Fin (R.rank n) → A) ≃ₗ[A] (Fin (r n) → A)) (n : ℤ) (x : X.X n) :
    (modelConj R e).retract.p.f n n rfl x = e n (R.retract.p.f n n rfl x) :=
  rfl

end Fixed

/-! ### Lifting isomorphisms of free modules along a local surjection -/

section Lift

variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [Nontrivial B]
  {ρ : A →+* B} (hρ : Function.Surjective ρ)

include hρ in
/-- An element whose image under a surjection `A → B` (with `A` local, `B ≠ 0`) is a unit is a
unit. -/
theorem isUnit_of_map_isUnit {a : A} (ha : IsUnit (ρ a)) : IsUnit a := by
  by_contra h
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  obtain ⟨c, rfl⟩ := hρ b
  have hm : a * c ∈ IsLocalRing.maximalIdeal A :=
    Ideal.mul_mem_right c _ ((IsLocalRing.mem_maximalIdeal a).mpr h)
  have h1 : 1 - a * c ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, hb, sub_self]
  have hk : RingHom.ker ρ ≤ IsLocalRing.maximalIdeal A :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ρ)
  have := Ideal.add_mem _ (hk h1) hm
  rw [sub_add_cancel] at this
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr this)

include hρ in
/-- **Lifting an isomorphism of free modules** (tex 7395–7403, "Lift these invertible matrices to
the next quotient"): every `B`-linear isomorphism `B^{m'} ≃ B^m` lifts to an `A`-linear
isomorphism `A^{m'} ≃ A^m` reducing to it. -/
theorem exists_lift_linearEquiv {m' m : ℕ} (g : (Fin m' → B) ≃ₗ[B] (Fin m → B)) :
    ∃ e : (Fin m' → A) ≃ₗ[A] (Fin m → A),
      ∀ v, vecRed (ρ := ρ) m (e v) = g (vecRed (ρ := ρ) m' v) := by
  have hm : m' = m := by
    have := g.finrank_eq
    simpa using this
  subst hm
  let G := LinearMap.toMatrix' g.toLinearMap
  let L : Matrix (Fin m') (Fin m') A := Matrix.of fun i j => Function.surjInv hρ (G i j)
  have hL : L.map ρ = G := by
    ext i j
    exact Function.surjInv_eq hρ _
  have hGdet : IsUnit G.det := by
    have hU : IsUnit (g.toLinearMap : Module.End B (Fin m' → B)) :=
      (Module.End.isUnit_iff _).mpr g.bijective
    have : IsUnit (LinearMap.toMatrixAlgEquiv' (g.toLinearMap : Module.End B (Fin m' → B))) :=
      hU.map _
    exact (Matrix.isUnit_iff_isUnit_det _).mp this
  have hLdet : IsUnit L.det := by
    apply isUnit_of_map_isUnit hρ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hL]
    exact hGdet
  have := L.invertibleOfIsUnitDet hLdet
  refine ⟨Matrix.toLinearEquiv' L inferInstance, fun v => ?_⟩
  change vecRed m' (L *ᵥ v) = g (vecRed m' v)
  rw [vecRed_mulVec, hL]
  change Matrix.toLin' (LinearMap.toMatrix' g.toLinearMap) _ = _
  rw [Matrix.toLin'_toMatrix']
  rfl

end Lift

end ZInQ.Contrib.MsAppEPerfect
