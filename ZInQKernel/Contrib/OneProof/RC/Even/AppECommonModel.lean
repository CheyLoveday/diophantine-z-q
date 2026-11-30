import ZInQKernel.Contrib.OneProof.RC.Even.AppETwoTermModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterFreeModel

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the common model `EvenCommonModel`

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, Proposition `ex:app-even-scalar` and its
proof. This file states the single cited existential that ties the inner two-term models (lane c)
and the outer model (lane e) to one object, the manuscript's compatible finite free model of `C⁺`.

> "It has a compatible finite free model under the coefficient changes used here. For
> `B = 𝒪[G]`, it satisfies `C⁺ ⊗ B ≃ B²[−1]`." (tex 7371–7373)
>
> "Real `H⁰` is included. Over a finite Artin quotient, continuous cochains are filtered unions of
> finite free function modules, hence flat and therefore free. A residual splitting into finite
> cohomology and disks lifts by the nilpotent perturbation series to a finite free model with actual
> homotopies. Minimal models at successive quotients are related by invertible matrices: a homotopy
> equivalence reduces to an isomorphism of minimal residual complexes, and Nakayama applies. Lifting
> these matrices and comparison homotopies makes the models compatible. Their acyclic, termwise
> surjective comparison cones have acyclic inverse limit." (tex 7388–7397)
>
> "The higher real cohomology vanishes over `R`, since two is invertible. Global degree-zero
> cohomology is zero: an invariant would restrict to an invariant of the open nonabelian subgroup on
> the elliptic representation, on which the scalar coefficient character is trivial. Thus the
> positive-cone exact sequence gives
> `0 → R a → H¹(C⁺_x ⊗ R) → R e → 0`, `H²(C⁺_x ⊗ R) = H²(C_{S,x} ⊗ R)`." (tex 7552–7561)
>
> "Let `d₁, …, d_r` be the nonzero Smith entries of a finite free model of `C⁺_x ⊗ R`. All its
> cohomology outside degrees one and two is zero, its degree-one cohomology is free, and its
> degree-two cohomology is torsion. Its inverse determinant lattice, under the rational
> identification with `⋀²H¹`, is therefore generated, up to an `R`-unit, by `(∏_i d_i) a ∧ ẽ`."
> (tex 7572–7578)

The only ring that maps compatibly to both `𝒪₀[G]` (outer) and `A_𝔭` (inner) is `Λ[G]`, since
`𝒪₀ = Λ_{(2)}` inverts elements of every height-one prime of `A = Λ[1/2]`. Cohomology does not
commute with base change, so the common anchor is the complex itself. The witness is a bounded
complex `P` of finite free `Λ[G]`-modules. The file is generic in the ring `ΛG` and in the ring maps
`toOuter : ΛG → 𝒪₀[G]` and `toR : ΛG → R`.

* `baseChangeComplex f P`: `P ⊗ S` along `f : R → S`, termwise `extendScalars`.
* `twoTermComplex D`: the complex `[R^{ι₁} →D R^{ι₂}]` in degrees one and two.
* `EvenTwoTermModel.PositiveConeSeq`: the positive-cone sequence of tex 7558–7561 for the cone map
  `π` of a two-term model (surjective, with kernel `R a`).
* `EvenCommonModel M hΛ ΛG toOuter`: the witness `P` and the outer data. The conjuncts are:
  * MANUSCRIPT TEXT: `P`, `free`, `fin`, `hbdd` (the compatible finite free model, tex 7371,
    7388–7397); `hdim` (the residual dimensions `0, 2, 0` over `𝒪₀[G]`, tex 7487–7500);
  * the (E.4) classes on the outer side, as in lane (e)'s `EvenOuterModel` (tex 7519–7531,
    7539–7540, 7596–7599): `aB`, `bB`, `t₀`, `t₁`, `ht`, `φ`, `φ_a`, `φ_b`, `φ_t`.
* `EvenCommonModel.outer` (PROVED): lane (e)'s `EvenOuterModel`, built natively from `P ⊗ 𝒪₀[G]`.
  Its module `H¹(P ⊗ 𝒪₀[G])` is free of rank two by `freeModel_homology_two`. The free-model data
  are `freeModelDataOfBaseChange`; `baseChange_free`, `baseChange_finite` and
  `baseChange_subsingleton` carry the hypotheses across the base change.
* `EvenCommonModel.InnerAt E x R toR Mj y F H2`: the conjuncts at one character `x` and one
  height-one prime, with `R = A_𝔭`. They are:
  * `hcompat`: the two rationalizations `ΛG → Frac A` agree (lane (e)'s compatibility lemma);
  * `L`: a two-term model (`EvenTwoTermModel`). Its fields, conjunct by conjunct:
    * `ι₁`, `ι₂`, `D`: the two-term model itself, a choice; it exists given `model`'s shape;
    * `eH2`: MANUSCRIPT TEXT, `H²(C⁺_x ⊗ R) = H²(C_{S,x} ⊗ R)` (tex 7561), through `coker D`;
    * `hbas`, `lat`, `hlat_a`: MANUSCRIPT TEXT, the basis `(a, ẽ)` of `H¹` with `a` the image of
      the fixed real invariant generator, and its rationalization (tex 7562–7566);
    * `π`, `hπ_surj`, `hπ_a`: MANUSCRIPT TEXT, the cone map of the positive-cone sequence
      (tex 7558–7561);
    * `bR`, `hlat_b`, `hπ_b`: MANUSCRIPT TEXT, the integral positive lift `b` of `2^{c_E+1} F_E Z_F`
      (tex 7519–7521: "Since real `H¹` is killed by two, `2^{c_E+1}F_EZ_F` has an integral positive
      lift `b`"), with `z = F_E (Z_F)_x = F y` (tex 7547–7548);
    * `s`, `hs`, `e`: choices, the `K`-sections of `D` and an ordering of the columns; they exist
      given `model`'s shape (degree-two cohomology torsion, so `D ⊗ K` is surjective);
    * `w`, `hθ`: MANUSCRIPT TEXT, the inverse determinant lattice is generated, up to an `R`-unit,
      by `(∏ d_i) a ∧ ẽ` (tex 7576–7578), with `θ_x` the image of the original basis (tex 7522).
  * `hπ_ker`: MANUSCRIPT TEXT, the kernel of the cone map is `R a` (tex 7558–7561). It is used only
    by `positiveConeSeq`; (E.4a) does not need it.
  * `model`: DERIVABLE GIVEN the manuscript's cohomology shape. `P ⊗ R` is quasi-isomorphic to the
    two-term complex of `L`. This follows from the manuscript's statement that the finite free
    model of `C⁺_x ⊗ R` has no cohomology outside degrees one and two, free degree-one cohomology
    and torsion degree-two cohomology (tex 7573–7576), by the reduction of a bounded finite free
    complex over the discrete valuation ring `R`. It is not plain standard algebra without that
    shape.
  The cone map `π` is existential: only its shape is constrained (surjective onto `Mj`, with kernel
  `R a`). It is not pinned to the actual cone map, since the structure has no map `P → C_S`. This is
  sound because the conclusions use only the real data (`M`, `Mj`, `y`, `F`, `H2`) and the
  manuscript asserts that such a `π` exists (tex 7553–7561). The existential is therefore weaker
  than the text.
  The base-change compatibility that links `lat` with `φ x` (both are rationalizations of the
  classes of `P`) is DERIVABLE, NOT YET PROVED. Here it enters only through its consequences on the
  classes `a` and `b`, which both models carry (`L.hlat_a`, `L.hlat_b`, `φ_a`, `φ_b`). It is
  recorded by `InnerAt.lat_a`, `InnerAt.lat_b` (PROVED): `lat a_𝔭 = φ x a_B`, `lat b_𝔭 = φ x b_B`.
* `InnerAt.positiveConeSeq`, `InnerAt.hval` (PROVED): the cone sequence, and (E.4a) in the
  receivers' form. `InnerAt.hval` uses only `L`: (E.4a) follows from a bare `EvenTwoTermModel`,
  without `hcompat`, `hπ_ker` or `model`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even.Outer

attribute [local instance] isLocalRing_lamTwoGroupRing

section BaseChange

/-- `P ⊗ S`: the termwise base change of a cochain complex of modules along `f : R → S`. -/
abbrev baseChangeComplex {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : CochainComplex (ModuleCat.{0} R) ℤ) : CochainComplex (ModuleCat.{0} S) ℤ :=
  ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

/-- Base change preserves freeness (PROVED). -/
theorem baseChange_free (M : ModuleCat.{0} R) [Module.Free R M] :
    Module.Free S ((ModuleCat.extendScalars f).obj M) := by
  let _ : Algebra R S := f.toAlgebra
  change Module.Free S (TensorProduct R S M)
  infer_instance

/-- Base change preserves finiteness (PROVED). -/
theorem baseChange_finite (M : ModuleCat.{0} R) [Module.Finite R M] :
    Module.Finite S ((ModuleCat.extendScalars f).obj M) := by
  let _ : Algebra R S := f.toAlgebra
  change Module.Finite S (TensorProduct R S M)
  infer_instance

/-- Base change preserves the zero module (PROVED). -/
theorem baseChange_subsingleton (M : ModuleCat.{0} R) [Subsingleton M] :
    Subsingleton ((ModuleCat.extendScalars f).obj M) := by
  let _ : Algebra R S := f.toAlgebra
  change Subsingleton (TensorProduct R S M)
  infer_instance

/-- The two-term complex `[R^{ι₁} →D R^{ι₂}]` in degrees one and two. -/
abbrev twoTermComplex {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] (D : Matrix ι₂ ι₁ R) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  HomologicalComplex.double
    (ModuleCat.ofHom D.mulVecLin : ModuleCat.of R (ι₁ → R) ⟶ ModuleCat.of R (ι₂ → R))
    (show (ComplexShape.up ℤ).Rel 1 2 from rfl)

end BaseChange

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ}

attribute [local instance] EvenTwoTermModel.fin₁ EvenTwoTermModel.dec₁ EvenTwoTermModel.fin₂
  EvenTwoTermModel.dec₂

/-- **The positive-cone sequence** `0 → R a → H¹(C⁺_x ⊗ R) → Mj → 0` of a two-term model (tex
7558–7561): the cone map is surjective and its kernel is `R a`. -/
def EvenTwoTermModel.PositiveConeSeq {M : EvenWedgeModel A nb cE} {x : Fin nb → ZMod 2}
    {R : Type} [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] {Mj : Type}
    [AddCommGroup Mj] [Module R Mj] {y : Mj} {F : R} {H2 : Type} [AddCommGroup H2] [Module R H2]
    (L : EvenTwoTermModel M x R Mj y F H2) : Prop :=
  Function.Surjective L.π ∧ LinearMap.ker L.π = Submodule.span R {L.hbas 0}

/-- **The common model** (the cited existential of tex 7371, 7388–7397, with the residual
dimensions of tex 7487–7500 and the outer (E.4) classes of tex 7519–7531, 7539–7540, 7596–7599).
The witness `P` is the compatible bounded finite free model of `C⁺` over `ΛG = Λ[G]`. The outer
data live on `H¹(P ⊗ 𝒪₀[G])`, `𝒪₀[G]` reached by `toOuter`. -/
structure EvenCommonModel (M : EvenWedgeModel A nb cE) (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A)
    (ΛG : Type) [CommRing ΛG] (toOuter : ΛG →+* LamTwoGroupRing nb) where
  /-- the compatible finite free model of `C⁺` (MANUSCRIPT TEXT, tex 7371, 7388–7397) -/
  P : CochainComplex (ModuleCat.{0} ΛG) ℤ
  free : ∀ i, Module.Free ΛG (P.X i)
  fin : ∀ i, Module.Finite ΛG (P.X i)
  hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i)
  /-- the residual dimensions `0, 2, 0` over `𝒪₀[G]` (MANUSCRIPT TEXT, tex 7487–7500) -/
  hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField (LamTwoGroupRing nb))
    ((residualComplex (IsLocalRing.residue (LamTwoGroupRing nb))
      (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P)).homology i) = if i = 1 then 2 else 0
  /-- the outer (E.4) classes and the original determinant basis `θ_B = t₀ ∧ t₁` -/
  aB : (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1
  bB : (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1
  t₀ : (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1
  t₁ : (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1
  ht : Submodule.span (LamTwoGroupRing nb)
    {exteriorPower.ιMulti (LamTwoGroupRing nb) 2 ![t₀, t₁]} = ⊤
  /-- character evaluation at `x`, then `𝒪₀ → Frac A`, on `H¹(P ⊗ 𝒪₀[G])` -/
  φ : ∀ x, (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1 →ₛₗ[baseChangeHom A hΛ x] M.V x
  φ_a : ∀ x, φ x aB = M.a x
  φ_b : ∀ x, φ x bB = M.b x
  φ_t : ∀ x, M.θ x = exteriorPower.ιMulti (FractionRing A) 2 ![φ x t₀, φ x t₁]

variable {M : EvenWedgeModel A nb cE} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A} {ΛG : Type}
  [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- **A base-changed bounded finite free complex as lane (e)'s free-model data** (PROVED; generic
in the local ring `B`). -/
def freeModelDataOfBaseChange {B : Type} [CommRing B] [IsLocalRing B] (f : ΛG →+* B)
    (P : CochainComplex (ModuleCat.{0} ΛG) ℤ) (hfree : ∀ i, Module.Free ΛG (P.X i))
    (hfin : ∀ i, Module.Finite ΛG (P.X i))
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) (baseChangeComplex f P)).homology i) =
        if i = 1 then 2 else 0) :
    FreeModelData B where
  P := baseChangeComplex f P
  free i := by
    have := hfree i
    exact baseChange_free f (P.X i)
  fin i := by
    have := hfin i
    exact baseChange_finite f (P.X i)
  hbdd := by
    obtain ⟨lo, up, h⟩ := hbdd
    refine ⟨lo, up, fun i hi => ?_⟩
    have := h i hi
    exact baseChange_subsingleton f (P.X i)
  hdim := hdim
  C := baseChangeComplex f P
  g := 𝟙 _
  qi := inferInstance

/-- **`P ⊗ 𝒪₀[G]` as lane (e)'s free-model data** (PROVED from the conjuncts of `E`). -/
def EvenCommonModel.freeModelData (E : EvenCommonModel M hΛ ΛG toOuter) :
    FreeModelData (LamTwoGroupRing nb) :=
  freeModelDataOfBaseChange toOuter E.P E.free E.fin E.hbdd E.hdim

/-- **The outer model, natively from `P ⊗ 𝒪₀[G]`** (PROVED: `H¹(P ⊗ 𝒪₀[G])` is free of rank two
by `freeModel_homology_two`; lane (e)'s `EvenOuterModel.ofFreeModel`). -/
def EvenCommonModel.outer (E : EvenCommonModel M hΛ ΛG toOuter) : EvenOuterModel M hΛ :=
  EvenOuterModel.ofFreeModel E.freeModelData E.aB E.bB E.t₀ E.t₁ E.ht E.φ E.φ_a E.φ_b E.φ_t

/-- **The conjuncts of the common model at one character and one height-one prime** (`R = A_𝔭`,
`toR : ΛG → R`, `Mj = H¹(C_{S,x} ⊗ R)`, `y`, `F`, `H2 = H²(C_{S,x} ⊗ R)`). -/
structure EvenCommonModel.InnerAt (E : EvenCommonModel M hΛ ΛG toOuter) (x : Fin nb → ZMod 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (Mj : Type) [AddCommGroup Mj] [Module R Mj] (y : Mj) (F : R) (H2 : Type) [AddCommGroup H2]
    [Module R H2] where
  /-- the two rationalizations `ΛG → Frac A` agree (PROVED by lane (e) for its maps) -/
  hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter
  /-- the two-term model of `C⁺_x ⊗ R` with its lattice, cone map and determinant data -/
  L : EvenTwoTermModel M x R Mj y F H2
  /-- the kernel of the cone map is `R a` (MANUSCRIPT TEXT, tex 7558–7561; used only by
  `positiveConeSeq`) -/
  hπ_ker : LinearMap.ker L.π = Submodule.span R {L.hbas 0}
  /-- `P ⊗ R` is quasi-isomorphic to the two-term complex of `L` (DERIVABLE GIVEN the manuscript's
  cohomology shape, tex 7573–7576: the reduction over the discrete valuation ring `R`) -/
  model : ∃ g : twoTermComplex L.D ⟶ baseChangeComplex toR E.P, QuasiIso g

variable {E : EvenCommonModel M hΛ ΛG toOuter} {x : Fin nb → ZMod 2} {R : Type} [CommRing R]
  [IsDomain R] [Algebra R (FractionRing A)] {toR : ΛG →+* R} {Mj : Type} [AddCommGroup Mj]
  [Module R Mj] {y : Mj} {F : R} {H2 : Type} [AddCommGroup H2] [Module R H2]

/-- **The positive-cone sequence** (PROVED from `L.hπ_surj` and `hπ_ker`). -/
theorem EvenCommonModel.InnerAt.positiveConeSeq (I : E.InnerAt x R toR Mj y F H2) :
    I.L.PositiveConeSeq :=
  ⟨I.L.hπ_surj, I.hπ_ker⟩

/-- **The inner and outer real classes agree in `V x`** (PROVED): `lat a_𝔭 = φ x a_B`. -/
theorem EvenCommonModel.InnerAt.lat_a (I : E.InnerAt x R toR Mj y F H2) :
    I.L.lat (I.L.hbas 0) = E.outer.φ x E.outer.aB :=
  I.L.hlat_a.trans (E.φ_a x).symm

/-- **The inner and outer positive lifts agree in `V x`** (PROVED): `lat b_𝔭 = φ x b_B`. -/
theorem EvenCommonModel.InnerAt.lat_b (I : E.InnerAt x R toR Mj y F H2) :
    I.L.lat I.L.bR = E.outer.φ x E.outer.bB :=
  I.L.hlat_b.trans (E.φ_b x).symm

/-- **(E.4a) in the receivers' form from the common model** (PROVED; tex 7545–7589). It uses only
the two-term model `L`. -/
theorem EvenCommonModel.InnerAt.hval [IsDiscreteValuationRing R]
    [IsFractionRing R (FractionRing A)] [Algebra A R] [IsScalarTower A R (FractionRing A)]
    (I : E.InnerAt x R toR Mj y F H2) {num den : A}
    (hs : M.scalar x * algebraMap A (FractionRing A) den = algebraMap A (FractionRing A) num)
    (e : Mj ≃ₗ[R] R) :
    IsDiscreteValuationRing.addVal R (algebraMap A R num) + Module.length R H2 =
      IsDiscreteValuationRing.addVal R (2 * (F * e y) * algebraMap A R den) :=
  I.L.hval hs e

end ZInQ.Manuscript.RC.Even.AppE
