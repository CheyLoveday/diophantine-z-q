import ZInQKernel.Contrib.OneProof.RC.Even.AppEBaseChangeH1
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModelOfShape

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the common model natively over `Λ[G]`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7371–7397, 7519–7578. This file builds
`EvenCommonModel` (lane (c)'s `AppECommonModel.lean`, unchanged) and its inner conjuncts from native
data over `ΛG = Λ[G]`. The rationalizations `φ x` (outer) and `lat` (inner) are both defined as base
change of the degree-one cohomology to `K = Frac A`, followed by one identification
`ι x : H¹(P ⊗ K) ≃ V x`. Their link is therefore PROVED: the inner and outer real classes are images
of the same `Λ[G]`-classes.

Degree-one cohomology is taken concretely as `ker d̄ ⊆ P¹/B¹` (`twoTermDbar`). The base-change
maps on it and their functoriality are in `AppEBaseChangeH1.lean`.

* `ratHom`, `outerRatH1`, `outerUnitH1`, `ratUnitH1`, `outerRatH1_outerUnitH1` (PROVED): the
  maps `H¹(P) → H¹(P ⊗ 𝒪₀[G]) → H¹(P ⊗ K)` at `x` and their composite.
* `EvenNativeModel M hΛ ΛG toOuter`: the native inputs, conjunct by conjunct:
  * MANUSCRIPT TEXT: `P`, `free`, `fin`, `hbdd`, `hdim`, as in `EvenCommonModel` (tex 7371,
    7388–7397, 7487–7500);
  * MANUSCRIPT TEXT: the `Λ[G]`-classes `aΛ` (the fixed real invariant generator) and `bΛ` (the
    integral positive lift), tex 7519–7521, 7562–7566;
  * MANUSCRIPT TEXT: the original basis `t₀, t₁` of `H¹(P ⊗ 𝒪₀[G])` (tex 7522, 7596–7599);
  * MANUSCRIPT TEXT: `ι x : H¹(P ⊗ K) ≃ V x`, with `ι x (aΛ ⊗ K) = a_x`, `ι x (bΛ ⊗ K) = b_x` and
    `θ_x = ι x (t₀ ⊗ K) ∧ ι x (t₁ ⊗ K)`.
* **`EvenNativeModel.toCommon`** (PROVED): the `EvenCommonModel`. `aB`, `bB` are the images of
  `aΛ`, `bΛ`, and `φ x = ι x ∘ (− ⊗ K)`; `φ_a`, `φ_b`, `φ_t` are PROVED.
* `innerUnitH1`, `innerRatH1`, `innerRatH1_innerUnitH1`, `EvenNativeModel.lat`,
  `EvenNativeModel.lat_innerUnitH1` (PROVED): the inner maps `H¹(P) → H¹(P ⊗ R) → H¹(P ⊗ K) → V x`.
* `EvenNativeModel.InnerData N x R toR Mj y F H2`: the inner inputs. They are those of
  `EvenCommonModel.InnerShapeData`, with `lat` replaced by the native `N.lat` (`ι x ∘ (− ⊗ K)` along
  `R → K`), `a = hbas 0` the image of `aΛ` (MANUSCRIPT TEXT, `ha`) and `bR` the image of `bΛ`.
* **`EvenNativeModel.InnerData.toShape`** (PROVED): the `InnerShapeData`. `hlat_a`, `hlat_b` are
  PROVED from `ι x` by functoriality and `hcompat`. **`EvenNativeModel.InnerData.nonempty_innerAt`**
  (PROVED) gives `N.toCommon.InnerAt x R toR Mj y F H2`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory

section Native

open ZInQ.Manuscript.RC.Even.Outer

attribute [local instance] isLocalRing_lamTwoGroupRing

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ}

/-- The rationalization `ΛG → 𝒪₀[G] → K = Frac A` at `x`. -/
def ratHom (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {ΛG : Type} [CommRing ΛG]
    (toOuter : ΛG →+* LamTwoGroupRing nb) (x : Fin nb → ZMod 2) : ΛG →+* FractionRing A :=
  (baseChangeHom A hΛ x).comp toOuter

theorem baseChangeHom_comp_toOuter (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {ΛG : Type}
    [CommRing ΛG] (toOuter : ΛG →+* LamTwoGroupRing nb) (x : Fin nb → ZMod 2) :
    (baseChangeHom A hΛ x).comp toOuter = ratHom hΛ toOuter x :=
  rfl

/-- `H¹(P ⊗ 𝒪₀[G]) → H¹(P ⊗ K)` along `𝒪₀[G] → K` at `x` (on `ker d̄`). -/
abbrev outerRatH1 (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {ΛG : Type} [CommRing ΛG]
    (toOuter : ΛG →+* LamTwoGroupRing nb) (x : Fin nb → ZMod 2)
    (P : CochainComplex (ModuleCat.{0} ΛG) ℤ) :=
  bcTermH1 (Rb := ΛG) (S := LamTwoGroupRing nb) (S' := FractionRing A) toOuter
    (ratHom hΛ toOuter x) (baseChangeHom A hΛ x) (baseChangeHom_comp_toOuter hΛ toOuter x) P

/-- `H¹(P) → H¹(P ⊗ 𝒪₀[G])` (on `ker d̄`). -/
abbrev outerUnitH1 {ΛG : Type} [CommRing ΛG] (toOuter : ΛG →+* LamTwoGroupRing nb)
    (P : CochainComplex (ModuleCat.{0} ΛG) ℤ) :=
  bcUnitH1 (Rb := ΛG) (S := LamTwoGroupRing nb) toOuter P

/-- `H¹(P) → H¹(P ⊗ K)` along `ΛG → 𝒪₀[G] → K` at `x` (on `ker d̄`). -/
abbrev ratUnitH1 (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {ΛG : Type} [CommRing ΛG]
    (toOuter : ΛG →+* LamTwoGroupRing nb) (x : Fin nb → ZMod 2)
    (P : CochainComplex (ModuleCat.{0} ΛG) ℤ) :=
  bcUnitH1 (Rb := ΛG) (S := FractionRing A) (ratHom hΛ toOuter x) P

/-- **Functoriality** (PROVED): `H¹(P) → H¹(P ⊗ 𝒪₀[G]) → H¹(P ⊗ K)` is `H¹(P) → H¹(P ⊗ K)`. -/
theorem outerRatH1_outerUnitH1 (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {ΛG : Type}
    [CommRing ΛG] (toOuter : ΛG →+* LamTwoGroupRing nb) (x : Fin nb → ZMod 2)
    (P : CochainComplex (ModuleCat.{0} ΛG) ℤ) (c : LinearMap.ker (twoTermDbar P)) :
    outerRatH1 hΛ toOuter x P (outerUnitH1 toOuter P c) = ratUnitH1 hΛ toOuter x P c :=
  bcTermH1_bcUnitH1 _ _ _ _ P c

/-- **The native common model** over `ΛG = Λ[G]` (the inputs of `EvenCommonModel`, with the
rationalizations native). The conjuncts are:
* MANUSCRIPT TEXT: `P`, `free`, `fin`, `hbdd` (the compatible finite free model, tex 7371,
  7388–7397); `hdim` (the residual dimensions over `𝒪₀[G]`, tex 7487–7500);
* MANUSCRIPT TEXT: the classes over `Λ[G]`. `aΛ` is the fixed real invariant generator and `bΛ`
  the integral positive lift (tex 7519–7521, 7562–7566), both in `H¹(P) = ker d̄`;
* MANUSCRIPT TEXT: the original basis `t₀, t₁` of `H¹(P ⊗ 𝒪₀[G])` (tex 7522, 7596–7599), as in
  `EvenCommonModel`;
* MANUSCRIPT TEXT: `ι x : H¹(P ⊗ K) ≃ V x`, the identification of the rational cohomology at `x`
  (`K = Frac A`, reached by `ΛG → 𝒪₀[G] → K`). Under it the images of `aΛ`, `bΛ` are `a_x`, `b_x`
  (`hι_a`, `hι_b`), and the image of `t₀ ∧ t₁` is `θ_x` (`hι_t`). -/
structure EvenNativeModel (M : EvenWedgeModel A nb cE) (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A)
    (ΛG : Type) [CommRing ΛG] (toOuter : ΛG →+* LamTwoGroupRing nb) where
  P : CochainComplex (ModuleCat.{0} ΛG) ℤ
  free : ∀ i, Module.Free ΛG (P.X i)
  fin : ∀ i, Module.Finite ΛG (P.X i)
  hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i)
  hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField (LamTwoGroupRing nb))
    ((residualComplex (IsLocalRing.residue (LamTwoGroupRing nb))
      (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P)).homology i) = if i = 1 then 2 else 0
  aΛ : LinearMap.ker (twoTermDbar P)
  bΛ : LinearMap.ker (twoTermDbar P)
  t₀ : (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1
  t₁ : (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1
  ht : Submodule.span (LamTwoGroupRing nb)
    {exteriorPower.ιMulti (LamTwoGroupRing nb) 2 ![t₀, t₁]} = ⊤
  ι : ∀ x, LinearMap.ker (twoTermDbar (baseChangeComplex (ratHom hΛ toOuter x) P))
    ≃ₗ[FractionRing A] M.V x
  hι_a : ∀ x, ι x (ratUnitH1 hΛ toOuter x P aΛ) = M.a x
  hι_b : ∀ x, ι x (ratUnitH1 hΛ toOuter x P bΛ) = M.b x
  hι_t : ∀ x, M.θ x = exteriorPower.ιMulti (FractionRing A) 2
    ![ι x (outerRatH1 hΛ toOuter x P (twoTermHomologyOneEquiv
        (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P) t₀)),
      ι x (outerRatH1 hΛ toOuter x P (twoTermHomologyOneEquiv
        (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P) t₁))]

variable {M : EvenWedgeModel A nb cE} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A} {ΛG : Type}
  [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- The native rationalization `H¹(P ⊗ 𝒪₀[G]) → V x`: `H¹(P ⊗ 𝒪₀[G]) → H¹(P ⊗ K)`, then `ι x`. -/
def EvenNativeModel.φ (N : EvenNativeModel M hΛ ΛG toOuter) (x : Fin nb → ZMod 2) :
    (baseChangeComplex (S := LamTwoGroupRing nb) toOuter N.P).homology 1 →ₛₗ[baseChangeHom A hΛ x]
      M.V x :=
  ((N.ι x).toLinearMap.comp (outerRatH1 hΛ toOuter x N.P)).comp
    (twoTermHomologyOneEquiv (baseChangeComplex (S := LamTwoGroupRing nb) toOuter N.P)).toLinearMap

/-- The image in `H¹(P ⊗ 𝒪₀[G])` of a class of `H¹(P)`. -/
def EvenNativeModel.toOuterH1 (N : EvenNativeModel M hΛ ΛG toOuter)
    (c : LinearMap.ker (twoTermDbar N.P)) :
    (baseChangeComplex (S := LamTwoGroupRing nb) toOuter N.P).homology 1 :=
  (twoTermHomologyOneEquiv (baseChangeComplex (S := LamTwoGroupRing nb) toOuter N.P)).symm
    (outerUnitH1 toOuter N.P c)

/-- **The rationalization of an image is the image of the rationalization** (PROVED: functoriality
of the base change on `H¹`). -/
theorem EvenNativeModel.φ_toOuterH1 (N : EvenNativeModel M hΛ ΛG toOuter) (x : Fin nb → ZMod 2)
    (c : LinearMap.ker (twoTermDbar N.P)) :
    N.φ x (N.toOuterH1 c) = N.ι x (ratUnitH1 hΛ toOuter x N.P c) := by
  exact congrArg (N.ι x) ((congrArg (outerRatH1 hΛ toOuter x N.P) (LinearEquiv.apply_symm_apply
    (twoTermHomologyOneEquiv (baseChangeComplex (S := LamTwoGroupRing nb) toOuter N.P))
    (outerUnitH1 toOuter N.P c))).trans (outerRatH1_outerUnitH1 hΛ toOuter x N.P c))

/-- **The common model from the native data** (PROVED). `aB`, `bB` are the images of `aΛ`, `bΛ`,
and `φ x` is the native rationalization. -/
def EvenNativeModel.toCommon (N : EvenNativeModel M hΛ ΛG toOuter) :
    EvenCommonModel M hΛ ΛG toOuter where
  P := N.P
  free := N.free
  fin := N.fin
  hbdd := N.hbdd
  hdim := N.hdim
  aB := N.toOuterH1 N.aΛ
  bB := N.toOuterH1 N.bΛ
  t₀ := N.t₀
  t₁ := N.t₁
  ht := N.ht
  φ := N.φ
  φ_a x := (N.φ_toOuterH1 x N.aΛ).trans (N.hι_a x)
  φ_b x := (N.φ_toOuterH1 x N.bΛ).trans (N.hι_b x)
  φ_t x := N.hι_t x

section Inner

variable {R : Type} [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] {toR : ΛG →+* R}
  {Mj : Type} [AddCommGroup Mj] [Module R Mj] {y : Mj} {F : R} {H2 : Type} [AddCommGroup H2]
  [Module R H2]

/-- `H¹(P) → H¹(P ⊗ R)` (on `ker d̄`). -/
abbrev innerUnitH1 (R : Type) [CommRing R] (toR : ΛG →+* R) (P : CochainComplex (ModuleCat.{0} ΛG) ℤ) :=
  bcUnitH1 (Rb := ΛG) (S := R) toR P

/-- `H¹(P ⊗ R) → H¹(P ⊗ K)` along `R → K`, when `ΛG → R → K` is `ΛG → 𝒪₀[G] → K`. -/
abbrev innerRatH1 (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) (toOuter : ΛG →+* LamTwoGroupRing nb)
    (x : Fin nb → ZMod 2) (R : Type) [CommRing R] [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (hc : (algebraMap R (FractionRing A)).comp toR = ratHom hΛ toOuter x)
    (P : CochainComplex (ModuleCat.{0} ΛG) ℤ) :=
  bcTermH1 (Rb := ΛG) (S := R) (S' := FractionRing A) toR (ratHom hΛ toOuter x)
    (algebraMap R (FractionRing A)) hc P

theorem innerRatH1_innerUnitH1 (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A)
    (toOuter : ΛG →+* LamTwoGroupRing nb) (x : Fin nb → ZMod 2) (R : Type) [CommRing R]
    [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (hc : (algebraMap R (FractionRing A)).comp toR = ratHom hΛ toOuter x)
    (P : CochainComplex (ModuleCat.{0} ΛG) ℤ) (c : LinearMap.ker (twoTermDbar P)) :
    innerRatH1 hΛ toOuter x R toR hc P (innerUnitH1 R toR P c) = ratUnitH1 hΛ toOuter x P c :=
  bcTermH1_bcUnitH1 _ _ _ _ P c

/-- The native rationalization `H¹(P ⊗ R) → V x`: `H¹(P ⊗ R) → H¹(P ⊗ K)`, then `ι x`. -/
def EvenNativeModel.lat (N : EvenNativeModel M hΛ ΛG toOuter) (x : Fin nb → ZMod 2) (R : Type)
    [CommRing R] [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter) :
    LinearMap.ker (twoTermDbar (baseChangeComplex toR N.P)) →ₛₗ[algebraMap R (FractionRing A)]
      M.V x :=
  (N.ι x).toLinearMap.comp (innerRatH1 hΛ toOuter x R toR
    (hcompat.trans (baseChangeHom_comp_toOuter hΛ toOuter x)) N.P)

/-- **The native inner rationalization of an image** (PROVED: functoriality, with `hcompat`). -/
theorem EvenNativeModel.lat_innerUnitH1 (N : EvenNativeModel M hΛ ΛG toOuter)
    (x : Fin nb → ZMod 2) (R : Type) [CommRing R] [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter)
    (c : LinearMap.ker (twoTermDbar N.P)) :
    N.lat x R toR hcompat (innerUnitH1 R toR N.P c) = N.ι x (ratUnitH1 hΛ toOuter x N.P c) := by
  exact congrArg (N.ι x) (innerRatH1_innerUnitH1 hΛ toOuter x R toR
    (hcompat.trans (baseChangeHom_comp_toOuter hΛ toOuter x)) N.P c)

/-- **The inner inputs on the native model** (one character `x`, one height-one prime; `R = A_𝔭`).
As `EvenCommonModel.InnerShapeData`, but `lat` is the native rationalization, `a = hbas 0` is the
image of `aΛ` (`ha`, MANUSCRIPT TEXT, tex 7562–7566) and `bR` is the image of `bΛ`. -/
structure EvenNativeModel.InnerData (N : EvenNativeModel M hΛ ΛG toOuter) (x : Fin nb → ZMod 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (Mj : Type) [AddCommGroup Mj] [Module R Mj] (y : Mj) (F : R) (H2 : Type) [AddCommGroup H2]
    [Module R H2] where
  /-- the two rationalizations `ΛG → Frac A` agree -/
  hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter
  /-- no cohomology outside degrees one and two (MANUSCRIPT TEXT, tex 7573–7574) -/
  hex : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → (baseChangeComplex toR N.P).ExactAt i
  /-- free degree-one cohomology (MANUSCRIPT TEXT, tex 7574–7575) -/
  hH1 : TwoTermH1TorsionFree (baseChangeComplex toR N.P)
  /-- torsion degree-two cohomology (MANUSCRIPT TEXT, tex 7575–7576) -/
  hH2 : TwoTermH2Torsion (baseChangeComplex toR N.P)
  /-- the basis `(a, ẽ)` of `H¹(C⁺_x ⊗ R)` (MANUSCRIPT TEXT, tex 7562–7566) -/
  hbas : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar (baseChangeComplex toR N.P)))
  /-- `a` is the image of the fixed real invariant generator (MANUSCRIPT TEXT, tex 7562–7566) -/
  ha : hbas 0 = innerUnitH1 R toR N.P N.aΛ
  /-- the positive-cone map, surjective with kernel `R a` (MANUSCRIPT TEXT, tex 7558–7561) -/
  π : LinearMap.ker (twoTermDbar (baseChangeComplex toR N.P)) →ₗ[R] Mj
  hπ_surj : Function.Surjective π
  hπ_a : π (hbas 0) = 0
  hπ_ker : LinearMap.ker π = Submodule.span R {hbas 0}
  /-- the image of the positive lift (MANUSCRIPT TEXT, tex 7519–7521, 7547–7548) -/
  hπ_b : π (innerUnitH1 R toR N.P N.bΛ) = ((2 : R) ^ (cE + 1) * F) • y
  /-- `H²(C⁺_x ⊗ R) = H²(C_{S,x} ⊗ R)` (MANUSCRIPT TEXT, tex 7561) -/
  eH2 : H2 ≃ₗ[R] (twoTermZ2 (baseChangeComplex toR N.P) ⧸
    LinearMap.range (twoTermDbar (baseChangeComplex toR N.P)))
  /-- the determinant lattice, for every two-term model (MANUSCRIPT TEXT, tex 7576–7578), as in
  `EvenCommonModel.InnerShapeData.hθ`, with the native `lat` -/
  hθ : ∀ (ι₁ ι₂ : Type) [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (D : Matrix ι₂ ι₁ R) (g : twoTermComplex D ⟶ baseChangeComplex toR N.P), QuasiIso g →
    ∀ (a' e' : LinearMap.ker D.mulVecLin),
      twoTermH1Class D g a' = (hbas 0 : (baseChangeComplex toR N.P).X 1 ⧸
        twoTermB1 (baseChangeComplex toR N.P)) →
      twoTermH1Class D g e' = (hbas 1 : (baseChangeComplex toR N.P).X 1 ⧸
        twoTermB1 (baseChangeComplex toR N.P)) →
    ∀ (s : ι₂ → ι₁ → FractionRing A),
      (∀ j, (D.map (algebraMap R (FractionRing A))).mulVec (s j) = Pi.single j 1) →
    ∀ (e : Fin 2 ⊕ ι₂ ≃ ι₁), ∃ w : Rˣ,
      M.θ x = (algebraMap R (FractionRing A) w *
        (colsMatrix e (fun k r => algebraMap R (FractionRing A) ((![a', e'] k : ι₁ → R) r))
          s).det⁻¹) •
      exteriorPower.ιMulti (FractionRing A) 2
        ![N.lat x R toR hcompat (hbas 0), N.lat x R toR hcompat (hbas 1)]

/-- **The inner inputs of the common model from the native data** (PROVED). `lat` is native, and
`hlat_a`, `hlat_b` follow from `ι x`'s `hι_a`, `hι_b` by functoriality and `hcompat`. -/
def EvenNativeModel.InnerData.toShape {N : EvenNativeModel M hΛ ΛG toOuter} {x : Fin nb → ZMod 2}
    (D : N.InnerData x R toR Mj y F H2) : N.toCommon.InnerShapeData x R toR Mj y F H2 where
  hcompat := D.hcompat
  hex := D.hex
  hH1 := D.hH1
  hH2 := D.hH2
  hbas := D.hbas
  lat := N.lat x R toR D.hcompat
  hlat_a := by
    change N.lat x R toR D.hcompat (D.hbas 0) = M.a x
    rw [D.ha, N.lat_innerUnitH1]
    exact N.hι_a x
  π := D.π
  hπ_surj := D.hπ_surj
  hπ_a := D.hπ_a
  hπ_ker := D.hπ_ker
  bR := innerUnitH1 R toR N.P N.bΛ
  hlat_b := by
    change N.lat x R toR D.hcompat (innerUnitH1 R toR N.P N.bΛ) = M.b x
    rw [N.lat_innerUnitH1]
    exact N.hι_b x
  hπ_b := D.hπ_b
  eH2 := D.eH2
  hθ := D.hθ

/-- **The inner conjuncts of the native common model** (PROVED: `InnerAt.nonempty_ofShape`). -/
theorem EvenNativeModel.InnerData.nonempty_innerAt [IsPrincipalIdealRing R]
    [IsFractionRing R (FractionRing A)] {N : EvenNativeModel M hΛ ΛG toOuter}
    {x : Fin nb → ZMod 2} (D : N.InnerData x R toR Mj y F H2) :
    Nonempty (N.toCommon.InnerAt x R toR Mj y F H2) :=
  EvenCommonModel.InnerAt.nonempty_ofShape D.toShape

end Inner

end Native

end ZInQ.Manuscript.RC.Even.AppE
