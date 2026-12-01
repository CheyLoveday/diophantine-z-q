import ZInQKernel.Contrib.OneProof.Ms7E14.PointClassGroup

/-!
# Weil's base-finie theorem (1929, §20) for elliptic curves, and the affine class group

A. Weil, "L'arithmétique sur les courbes algébriques", *Acta Math.* 52 (1929), 281–315, states
in its final form (§20, pp. 312–314; the final statement is on p. 314): « Les systèmes virtuels
de degré 0, rationnels relativement à `k`, forment un groupe abélien `𝔤` de base finie ». On
p. 313 a virtual system is called *rational* if it is equivalent to `g - g'` with `g, g'` rational
systems, and equivalent systems are not distinguished.

For an elliptic curve `E : W` over a number field `K` this file transcribes `𝔤` as follows:

* `VirtualSystem W`: formal `ℤ`-combinations of points of `E` over `K̄` (the origin `O`
  included);
* `ratDeg0 W`: the virtual systems of degree `0` that are rational relative to `K`
  (`Gal(K̄/K)`-invariant: these are the differences `g - g'` of rational systems);
* equivalence over `K̄`: a virtual system of degree `0` is the divisor of a function on `E_K̄`
  exactly when the fractional ideal `∏ 𝔪_P ^ {n_P}` of its affine part is principal in `K̄(E)`
  (`IsPrincipalBar`), the coefficient at `O` being forced by the degree. The dictionary is proved
  in `Ms7MW.DivisorDictionary` (`isPrincipalBar_iff_eq_divisorOf`);
* `WeilGroup W = ratDeg0 W / (principal ones)`, and **`WeilBaseFinie`**: `WeilGroup W` is
  finitely generated for every elliptic `W` over every number field.

Main result (PROVED): **`weilBaseFinieClassGroup_of_weil`**, i.e.
`WeilBaseFinie → WeilBaseFinieClassGroup`.
The map `P ↦ (P) - (O)` is an injective homomorphism `E(K) → 𝔤` (`pointToWeil_injective`). It is
injective because Mathlib's `Point.toClass` over `K̄` is injective (Abel's theorem in genus one),
so `E(K)` is finitely generated, and `Cl(K[E]) ≅ E(K)` (`pointEquivClassGroup`).

The Hilbert 90 step (a `K`-rational divisor that is principal over `K̄` is principal over `K`) is
not needed for this implication: the comparison runs through the points rather than through
`K`-ideals. It is needed only to identify `𝔤` with classes of `K`-rational divisors modulo
divisors of `K`-functions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7MW

open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors

attribute [local instance] Classical.propDecidable

variable {K : Type} [Field K]

/-- `E` over an algebraic closure `K̄` of `K`. -/
abbrev WBar (W : WeierstrassCurve K) : Affine (AlgebraicClosure K) :=
  W.toAffine.baseChange (AlgebraicClosure K)

/-- **Virtual systems** (« systèmes virtuels »): formal `ℤ`-combinations of points of `E` over
`K̄`, the origin `O` included. -/
abbrev VirtualSystem (W : WeierstrassCurve K) : Type :=
  (WBar W).Point →₀ ℤ

/-- The degree of a virtual system. -/
def degree (W : WeierstrassCurve K) : VirtualSystem W →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

/-- The action of `σ ∈ Gal(K̄/K)` on the points of `E` over `K̄`. -/
def conj (W : WeierstrassCurve K) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (WBar W).Point →+ (WBar W).Point :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

/-- The degree-zero virtual systems that are **rational relative to `K`**: invariant under
`Gal(K̄/K)`. -/
def ratDeg0 (W : WeierstrassCurve K) : AddSubgroup (VirtualSystem W) where
  carrier := {D | degree W D = 0 ∧
    ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (P : (WBar W).Point),
      D (conj W σ P) = D P}
  add_mem' {D D'} hD hD' := ⟨by rw [map_add, hD.1, hD'.1, add_zero], fun σ P => by
    rw [Finsupp.add_apply, Finsupp.add_apply, hD.2 σ P, hD'.2 σ P]⟩
  zero_mem' := ⟨map_zero _, fun _ _ => rfl⟩
  neg_mem' {D} hD := ⟨by rw [map_neg, hD.1, neg_zero], fun σ P => by
    rw [Finsupp.neg_apply, Finsupp.neg_apply, hD.2 σ P]⟩

/-- The fractional ideal `𝔪_P` of an affine point of `E_K̄`, and `1` at the origin. -/
def ptIdeal (W : WeierstrassCurve K) :
    (WBar W).Point → (FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField)ˣ
  | .zero => 1
  | .some _ _ h => CoordinateRing.XYIdeal' h

/-- The fractional ideal `∏ 𝔪_P ^ {n_P}` of the affine part of a virtual system. -/
def sysIdeal (W : WeierstrassCurve K) (D : VirtualSystem W) :
    (FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField)ˣ :=
  D.prod fun P n => ptIdeal W P ^ n

/-- For a virtual system **of degree `0`**: `D` is **the divisor of a function over `K̄`** exactly
when the fractional ideal of its affine part is principal (`isPrincipalBar_iff_eq_divisorOf`).
On systems of nonzero degree the condition only sees the affine part; for instance it holds for
`(O)`. -/
def IsPrincipalBar (W : WeierstrassCurve K) (D : VirtualSystem W) : Prop :=
  ((sysIdeal W D : FractionalIdeal (WBar W).CoordinateRing⁰ (WBar W).FunctionField) :
    Submodule (WBar W).CoordinateRing (WBar W).FunctionField).IsPrincipal

/-- The class in `Cl(K̄[E])` of a virtual system. -/
def sysClass (W : WeierstrassCurve K) :
    VirtualSystem W →+ Additive (ClassGroup (WBar W).CoordinateRing) where
  toFun D := Additive.ofMul (ClassGroup.mk (WBar W).FunctionField (sysIdeal W D))
  map_zero' := by simp [sysIdeal]
  map_add' D D' := by
    rw [sysIdeal, sysIdeal, sysIdeal, Finsupp.prod_add_index' (fun _ => zpow_zero _)
      (fun _ _ _ => zpow_add _ _ _), map_mul, ofMul_mul]

/-- **The principal virtual systems are the kernel of the class map.** -/
theorem isPrincipalBar_iff (W : WeierstrassCurve K) (D : VirtualSystem W) :
    IsPrincipalBar W D ↔ sysClass W D = 0 := by
  rw [IsPrincipalBar, ← ClassGroup.mk_eq_one_iff (K := (WBar W).FunctionField)]
  exact ofMul_eq_zero.symm

/-- **Weil's group `𝔤`** (§20, pp. 312–314): the degree-zero virtual systems rational relative to
`K`, modulo those that are divisors of functions over `K̄`. -/
abbrev WeilGroup (W : WeierstrassCurve K) : Type :=
  ratDeg0 W ⧸ ((sysClass W).comp (ratDeg0 W).subtype).ker

/-- **Weil 1929, final form** (§20, pp. 312–314; on p. 314: « Les systèmes virtuels de degré 0,
rationnels relativement à `k`, forment un groupe abélien `𝔤` de base finie »), for elliptic curves
in Weierstrass form over number fields: `𝔤` is finitely generated. -/
def WeilBaseFinie : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K), W.IsElliptic →
    AddGroup.FG (WeilGroup W)

section Points

variable [DecidableEq K] (W : WeierstrassCurve K)

/-- The inclusion `E(K) → E(K̄)`. -/
def incl : W.toAffine.Point →+ (WBar W).Point :=
  Point.map (W' := W.toAffine) (Algebra.ofId K (AlgebraicClosure K))

/-- `Gal(K̄/K)` fixes the points of `E(K)`. -/
theorem conj_incl (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (P : W.toAffine.Point) :
    conj W σ (incl W P) = incl W P := by
  have hcomp : (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp
      (Algebra.ofId K (AlgebraicClosure K)) = Algebra.ofId K (AlgebraicClosure K) :=
    AlgHom.ext fun x => by simp [Algebra.ofId_apply]
  exact (Point.map_map (W' := W.toAffine) (Algebra.ofId K (AlgebraicClosure K))
    (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) P).trans (by rw [hcomp]; rfl)

omit [DecidableEq K] in
/-- A point fixed by `σ` defines a `σ`-invariant unit mass. -/
theorem single_conj_apply (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    {Q : (WBar W).Point} (hQ : conj W σ Q = Q) (P : (WBar W).Point) :
    (Finsupp.single Q (1 : ℤ)) (conj W σ P) = (Finsupp.single Q (1 : ℤ)) P := by
  have hinj : Function.Injective (conj W σ) := Point.map_injective _
  rw [Finsupp.single_apply, Finsupp.single_apply]
  congr 1
  exact propext ⟨fun h => hinj (hQ.trans h), fun h => by rw [← h, hQ]⟩

/-- The virtual system `(P) - (O)` of a point `P ∈ E(K)`. -/
def ptSys (P : W.toAffine.Point) : VirtualSystem W :=
  Finsupp.single (incl W P) 1 - Finsupp.single 0 1

/-- `(P) - (O)` has degree `0` and is rational relative to `K`. -/
theorem ptSys_mem (P : W.toAffine.Point) : ptSys W P ∈ ratDeg0 W := by
  refine ⟨?_, fun σ Q => ?_⟩
  · simp only [ptSys, map_sub, degree, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply,
      sub_self]
  · rw [ptSys, Finsupp.sub_apply, Finsupp.sub_apply, single_conj_apply W σ (conj_incl W σ P),
      single_conj_apply W σ (map_zero _)]

/-- The class of `(P) - (O)` in `Cl(K̄[E])` is the class of `P`. -/
theorem sysClass_ptSys (P : W.toAffine.Point) :
    sysClass W (ptSys W P) = Point.toClass (incl W P) := by
  have hpt (Q : (WBar W).Point) :
      sysClass W (Finsupp.single Q 1) = Point.toClass Q := by
    change Additive.ofMul (ClassGroup.mk _ (sysIdeal W (Finsupp.single Q 1))) = _
    rw [sysIdeal, Finsupp.prod_single_index (zpow_zero _), zpow_one]
    cases Q with
    | zero => simp [ptIdeal]
    | some x y h => rw [ptIdeal, Point.toClass_some]; rfl
  rw [ptSys, map_sub, hpt, hpt, Point.toClass_zero, sub_zero]

/-- **`P ↦ (P) - (O)` as a homomorphism `E(K) → 𝔤`.** Additivity is Abel's theorem over `K̄`:
the class map `Point.toClass` is additive. -/
def pointToWeil : W.toAffine.Point →+ WeilGroup W :=
  AddMonoidHom.mk' (fun P => QuotientAddGroup.mk ⟨ptSys W P, ptSys_mem W P⟩) fun P Q => by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, map_add,
      map_neg, sysClass_ptSys]
    abel

/-- **`P ↦ (P) - (O)` is injective**: if `(P) - (O)` is the divisor of a function over `K̄`, the
class of `P` in `Cl(K̄[E])` is trivial, so `P = O` (`Point.toClass_injective`). -/
theorem pointToWeil_injective : Function.Injective (pointToWeil W) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hk := (QuotientAddGroup.eq_zero_iff _).mp hP
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
    sysClass_ptSys] at hk
  have h0 : incl W P = 0 :=
    Point.toClass_injective (hk.trans (Point.toClass_zero).symm)
  exact Point.map_injective _ (h0.trans (map_zero (incl W)).symm)

end Points

/-- **Mordell–Weil from Weil's theorem**: `E(K)` injects into the finitely generated group `𝔤`,
so it is finitely generated. PROVED. -/
theorem mordellWeil_of_weil (h : WeilBaseFinie) (K : Type) [Field K] [NumberField K]
    [DecidableEq K] (W : WeierstrassCurve K) (hW : W.IsElliptic) :
    AddGroup.FG W.toAffine.Point := by
  have hfg := h K W hW
  rw [← Module.Finite.iff_addGroup_fg] at hfg ⊢
  exact Module.Finite.of_injective (pointToWeil W).toIntLinearMap (pointToWeil_injective W)

/-- **The adapter: `WeilBaseFinieClassGroup` (E14) from Weil 1929 (§20).** `Cl(K[E]) ≅ E(K)`
(`pointEquivClassGroup`) and `E(K)` is finitely generated by `mordellWeil_of_weil`. PROVED. -/
theorem weilBaseFinieClassGroup_of_weil (h : WeilBaseFinie) :
    ZInQ.Contrib.OneProof.Ms7E14.WeilBaseFinieClassGroup :=
  ZInQ.Contrib.OneProof.Ms7E14.weilBaseFinieClassGroup_of_mordellWeil
    fun K _ _ _ W hW => mordellWeil_of_weil h K W hW

end ZInQ.Contrib.OneProof.Ms7MW
