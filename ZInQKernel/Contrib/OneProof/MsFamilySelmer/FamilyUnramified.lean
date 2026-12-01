import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyCochains

/-!
# Specialisation of the unramified local conditions

Manuscript `diophantine_zq.tex`, tex 3470–3498 (the unramified condition `[W --(Φ_w − 1)--> W]` at
the chain places, where the coefficients are unramified) and tex 3430–3440 (specialisation of the
family data along a sign character).

For a semilinear `spec' : W^G → W` (along `φ : B →+* A`) of discrete finite representations of
`Gal(K_w^{ur}/K_w) ≃ ℤ̂` commuting with the action:

* `urCocycle_natural`: `spec' ∘ c_y = c_{spec' y}` for the continuous `1`-cocycles of lane RC's
  unramified inflation (`urCocycle`; both are cocycles with the same value at the Frobenius, and the
  powers of the Frobenius are dense, `eq_of_eq_zpow`);
* `urSHom`: the semilinear chain map `[W^G --(Φ−1)--> W^G] → [W --(Φ−1)--> W]`, `spec'` in degrees
  `0, 1`;
* `urSHom_urToLocal`: it intertwines the inflations `urToLocal` into the continuous local cochains
  with the semilinear cochain map `natSemi spec` of a compatible `spec : M^G → M`
  (`spec ∘ f^G = f ∘ spec'`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsFamilySelmer

open CategoryTheory TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.UnramifiedComplex

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Cocycle

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (e : H ≃ₜ* TauCeti.zHat.{0})

/-- Two maps `H → V` satisfying the cocycle identity `c(ab) = a • c(b) + c(a)` and agreeing at the
Frobenius agree on all its powers. Kind: PROVED. -/
theorem cocycle_eq_zpow {V : Type} [AddCommGroup V] [DistribMulAction H V] (c₁ c₂ : H → V)
    (h₁ : ∀ a b, c₁ (a * b) = a • c₁ b + c₁ a) (h₂ : ∀ a b, c₂ (a * b) = a • c₂ b + c₂ a)
    (hF : c₁ (frobElt e) = c₂ (frobElt e)) (n : ℤ) :
    c₁ (frobElt e ^ n) = c₂ (frobElt e ^ n) := by
  have one : ∀ c : H → V, (∀ a b, c (a * b) = a • c b + c a) → c 1 = 0 := by
    intro c hc
    have := hc 1 1
    rw [mul_one, one_smul] at this
    exact (add_eq_left.mp this.symm)
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, one c₁ h₁, one c₂ h₂]
  | succ n ih =>
    rw [zpow_add_one, h₁, h₂, ih, hF]
  | pred n ih =>
    have e1 := h₁ (frobElt e ^ (-(n : ℤ) - 1)) (frobElt e)
    have e2 := h₂ (frobElt e ^ (-(n : ℤ) - 1)) (frobElt e)
    rw [← zpow_add_one, sub_add_cancel] at e1 e2
    rw [ih, hF] at e1
    rw [e1] at e2
    exact add_left_cancel e2

variable {B A : Type} [CommRing B] [CommRing A] [TopologicalSpace B] [TopologicalSpace A]
  {φ : B →+* A}
  (XG : TopRep.{0} B H) [ContinuousSMul H XG.V] [DiscreteTopology XG.V] [Finite XG.V]
  (X : TopRep.{0} A H) [ContinuousSMul H X.V] [DiscreteTopology X.V] [Finite X.V]
  (spec' : XG.V →ₛₗ[φ] X.V) (hs : ∀ (h : H) (x : XG.V), spec' (h • x) = h • spec' x)

include hs in
/-- **The unramified cocycles are natural** under an equivariant semilinear map: `spec' ∘ c_y =
c_{spec' y}`. Kind: PROVED. -/
theorem urCocycle_natural (y : XG.V) (h : H) :
    spec' (urCocycle e XG y h) = urCocycle e X (spec' y) h := by
  have := eq_of_eq_zpow e (f₁ := fun h => spec' (urCocycle e XG y h))
    (f₂ := urCocycle e X (spec' y))
    ((continuous_of_discreteTopology (f := spec')).comp (urCocycle_continuous e XG y))
    (urCocycle_continuous e X (spec' y))
    (cocycle_eq_zpow e (fun h => spec' (urCocycle e XG y h)) (urCocycle e X (spec' y))
      (fun a b => by
        beta_reduce
        rw [urCocycle_cocycle, map_add, hs])
      (fun a b => urCocycle_cocycle e X (spec' y) a b)
      (by beta_reduce; rw [urCocycle_frob, urCocycle_frob]))
  exact congrFun this h

end Cocycle

section UrMap

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (e : H ≃ₜ* TauCeti.zHat.{0})
  {B A : Type} [CommRing B] [CommRing A] [TopologicalSpace B] [TopologicalSpace A]
  {φ : B →+* A}
  (XG : TopRep.{0} B H) (X : TopRep.{0} A H)
  (spec' : XG.V →ₛₗ[φ] X.V) (hs : ∀ (h : H) (x : XG.V), spec' (h • x) = h • spec' x)

theorem moduleCat_iso_inv_hom {R : Type} [Ring R] {P Q : ModuleCat R} (i : P ≅ Q) (y : Q) :
    i.hom.hom (i.inv.hom y) = y := by
  change (i.inv ≫ i.hom).hom y = y
  rw [Iso.inv_hom_id]
  rfl

/-- The components of the specialisation of the unramified complexes: `spec'` in degrees `0` and
`1` (through the identifications of the terms of `HomologicalComplex.double`), zero elsewhere.
Kind: definition. -/
def urSpecF : ∀ n : ℤ, (frobCx (frob e XG)).X n →ₛₗ[φ] (frobCx (frob e X)).X n
  | Int.ofNat 0 => (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e X - 1)) rel01).inv.hom.comp
      (spec'.comp (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e XG - 1)) rel01).hom.hom)
  | Int.ofNat 1 => (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e X - 1)) rel01
        (by decide)).inv.hom.comp
      (spec'.comp (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e XG - 1)) rel01
        (by decide)).hom.hom)
  | Int.ofNat (_ + 2) => 0
  | Int.negSucc _ => 0

include hs in
theorem spec'_frob (y : XG.V) : spec' ((frob e XG - 1) y) = (frob e X - 1) (spec' y) := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, frob_apply, map_sub, hs]

theorem subsingleton_frobCx_X {k : Type} [Ring k] {W : Type} [AddCommGroup W] [Module k W]
    (Φ : W →ₗ[k] W) (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) : Subsingleton ((frobCx Φ).X n) :=
  ModuleCat.subsingleton_of_isZero (isZero_X Φ n h0 h1)

include hs in
theorem urSpecF_comm : ∀ (i j : ℤ) (h : i + 1 = j) (x : (ofCC (frobCx (frob e XG))).X i),
    urSpecF e XG X spec' j ((ofCC (frobCx (frob e XG))).d i j h x) =
      (ofCC (frobCx (frob e X))).d i j h (urSpecF e XG X spec' i x) := by
  intro i j h x
  by_cases hi0 : i = 0
  · subst hi0
    obtain rfl : j = 1 := by omega
    change urSpecF e XG X spec' 1 (((frobCx (frob e XG)).d 0 1).hom x) =
      ((frobCx (frob e X)).d 0 1).hom (urSpecF e XG X spec' 0 x)
    simp only [frobCx]
    rw [HomologicalComplex.double_d _ _ (by decide), HomologicalComplex.double_d _ _ (by decide)]
    change (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e X - 1)) rel01 _).inv.hom
        (spec' ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e XG - 1)) rel01 _).hom.hom
          ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e XG - 1)) rel01 _).inv.hom
            ((frob e XG - 1) ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e XG - 1))
              rel01).hom.hom x))))) =
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e X - 1)) rel01 _).inv.hom
        ((frob e X - 1) ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e X - 1))
          rel01).hom.hom ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e X - 1))
            rel01).inv.hom (spec' ((HomologicalComplex.doubleXIso₀
              (ModuleCat.ofHom (frob e XG - 1)) rel01).hom.hom x)))))
    rw [moduleCat_iso_inv_hom, moduleCat_iso_inv_hom, spec'_frob e XG X spec' hs]
  · by_cases hj01 : j = 0 ∨ j = 1
    · -- the source is zero: `i = -1` (then `j = 0`) is the only case
      have hi : i ≠ 1 := by omega
      have hsub := subsingleton_frobCx_X (frob e XG) i hi0 hi
      rw [@Subsingleton.elim _ hsub x 0]
      erw [map_zero, map_zero, map_zero, map_zero]
      rfl
    · rw [not_or] at hj01
      exact @Subsingleton.elim _ (subsingleton_frobCx_X (frob e X) j hj01.1 hj01.2) _ _

/-- **The specialisation of the unramified complexes** `[W^G --(Φ−1)--> W^G] → [W --(Φ−1)--> W]`
(tex 3470–3498), semilinear along `φ`. Kind: definition (PROVED a chain map). -/
def urSHom : GSHom φ (ofCC (frobCx (frob e XG))) (ofCC (frobCx (frob e X))) where
  f := urSpecF e XG X spec'
  comm := urSpecF_comm e XG X spec' hs

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →ₜ* H)
  [ContinuousSMul H XG.V] [DiscreteTopology XG.V] [Finite XG.V]
  [ContinuousSMul H X.V] [DiscreteTopology X.V] [Finite X.V]
  {MG : Type} [AddCommGroup MG] [Module B MG] [DistribMulAction G MG] [SMulCommClass G B MG]
  [TopologicalSpace MG] [DiscreteTopology MG] [ContinuousAdd MG] [ContinuousSMul G MG]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M] [SMulCommClass G A M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousConstSMul A M]
  [ContinuousSMul G M]
  (spec : MG →ₛₗ[φ] M)
  (fG : XG.V →ₗ[B] MG) (hfG : ∀ (g : G) (x : XG.V), fG (π g • x) = g • fG x)
  (f : X.V →ₗ[A] M) (hf : ∀ (g : G) (x : X.V), f (π g • x) = g • f x)
  (hsf : ∀ x, spec (fG x) = f (spec' x))

include hs hsf in
/-- **The specialisation intertwines the unramified inflations** `urToLocal` (tex 3470–3498):
`natSemi spec ∘ ι^G = ι ∘ urSHom` in every degree. Kind: PROVED. -/
theorem urSHom_urToLocal (n : ℤ) (x : (ofCC (frobCx (frob e XG))).X n) :
    natSemi φ spec n ((ofCCHom (urToLocal e π XG fG hfG)).f n n rfl x) =
      (ofCCHom (urToLocal e π X f hf)).f n n rfl ((urSHom e XG X spec' hs).f n x) := by
  by_cases h0 : n = 0
  · subst h0
    change natSemi φ spec 0 (((urToLocal e π XG fG hfG).f 0).hom x) =
      ((urToLocal e π X f hf).f 0).hom (urSpecF e XG X spec' 0 x)
    rw [urToLocal_f₀, urToLocal_f₀]
    apply Subtype.ext
    funext g
    change spec (fG ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e XG - 1)) rel01).hom.hom
        x)) = f ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e X - 1)) rel01).hom.hom
          ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e X - 1)) rel01).inv.hom
            (spec' ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e XG - 1)) rel01).hom.hom
              x))))
    rw [moduleCat_iso_inv_hom, hsf]
  by_cases h1 : n = 1
  · subst h1
    change natSemi φ spec 1 (((urToLocal e π XG fG hfG).f 1).hom x) =
      ((urToLocal e π X f hf).f 1).hom (urSpecF e XG X spec' 1 x)
    rw [urToLocal_f₁, urToLocal_f₁]
    apply Subtype.ext
    funext g
    change spec (fG (urCocycle e XG ((HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (frob e XG - 1)) rel01 (by decide)).hom.hom x) (π (g 0)))) =
      f (urCocycle e X ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e X - 1)) rel01
        (by decide)).hom.hom ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e X - 1))
          rel01 (by decide)).inv.hom (spec' ((HomologicalComplex.doubleXIso₁
            (ModuleCat.ofHom (frob e XG - 1)) rel01 (by decide)).hom.hom x)))) (π (g 0)))
    rw [moduleCat_iso_inv_hom, hsf, urCocycle_natural e XG X spec' hs]
  · have hsub := subsingleton_frobCx_X (frob e XG) n h0 h1
    rw [@Subsingleton.elim _ hsub x 0]
    erw [map_zero, map_zero, map_zero, map_zero]
    rfl

end UrMap

end ZInQ.Manuscript.RC.MsFamilySelmer
