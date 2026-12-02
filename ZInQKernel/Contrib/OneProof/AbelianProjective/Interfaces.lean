import ZInQKernel.Contrib.OneProof.SmoothNormal.Raynaud

/-!
# Interfaces of the abelian-projectivity program

The level-three moduli statement `Y3RouteA.Y3FullThreeRepZ30` follows from
`y3FullThreeRepZ30_of_printed_xdv15_fsa` once the total space of the universal false elliptic curve
of every proof of `BuzzardThm21Cor23V15'` has finite sets in affine opens. This file states that
property as the output of a chain of interface propositions about the restriction
`B = A ×_X Spec Γ(X, U)` of the universal family to an affine open `U` of the moduli scheme `X`
whose ring of sections is a domain, proves the glue between them, and derives the moduli statement
from seven printed inputs and the interface propositions, without `EGAIV17_5_7` and without
`RaynaudLNM119Normal`.

Chain, for `T = B.F.left` over `Spec R`, `R = Γ(X, U)` a domain:

* `D1Prop`: finitely many nonempty affine opens `W i` of `T` meeting every fibre, and invertible
  sheaves `L i` with sections `s i` whose zero schemes have support `(W i)ᶜ`.
* `D2Prop`: every `L i` has a nonzero section on every fibre (`1 ≤ h0`).
* `D3Prop`: some invertible `L` satisfies `FibreCond` at every prime: on the geometric fibre the
  cube of `L` has a projective presentation, and every presentation of `L^(3(m+1))` is finite.
* `C1Prop`: `FibreCond` at `p` gives a power `L^(3(d+1))` with constant `h0` on a basic open
  around `p`.
* `C2Prop`: then that power has a projective presentation over a basic open around `p`.
* `C3Prop`: then some power of `L` has finitely many sections over a basic open around `p` whose
  frame loci are affine and cover (`LocRelAmple`).
* `GProp`: local data at every prime glue to such sections of a power of `L` over all of `T`
  (`AffineFrameCover`).
* Glue (proved here): `AffineFrameCover` gives a presentation whose map to `PNR R N` is affine,
  hence finite sets in affines for `T`, for `f⁻¹ U`, and, with `ZProp`, for the total space.
* `ZProp`: reduction from all affine opens to those whose ring of sections is a domain.

All sheaf-of-modules notions are those of the `Scheme.Modules` interface used by the
projective-presentation results: `IsInvertible`, `tensorPowFLT`, `zeroSchemeIdeal`, `IsFrameOn`,
`ProjPresentation`; fibres are base changes along `Scheme.TwoAffineOpenCover.specMap`.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open Y3QuotientDescent (FiniteSetsInAffines)

namespace Y3Buzzard.AbProj

/-! ## 1. Fibres, powers and frame loci for a scheme over `Spec R` -/

section General

variable {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))

/-- The base change of `f` along `R → A`. -/
abbrev bc (A : Type) [CommRing A] [Algebra R A] : Scheme.{0} :=
  pullback f (Scheme.TwoAffineOpenCover.specMap R A)

/-- The projection of the base change to `T`. -/
abbrev bcFst (A : Type) [CommRing A] [Algebra R A] : bc f A ⟶ T :=
  pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A)

/-- The structure map of the base change. -/
abbrev bcSnd (A : Type) [CommRing A] [Algebra R A] : bc f A ⟶ Spec (CommRingCat.of A) :=
  pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)

/-- A sheaf of modules on `T`, pulled back to the base change. -/
abbrev bcMod (A : Type) [CommRing A] [Algebra R A] (M : T.Modules) : (bc f A).Modules :=
  (Scheme.Modules.pullback (bcFst f A)).obj M

/-- The dimension of the global sections of `M` on the fibre at `p`, as a vector space over the
residue field through the structure map of the fibre. -/
def h0 (M : T.Modules) (p : PrimeSpectrum R) : ℕ :=
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom (bcSnd f p.asIdeal.ResidueField)
    (bcMod f p.asIdeal.ResidueField M) ⊤
  Module.finrank p.asIdeal.ResidueField
    ((bcMod f p.asIdeal.ResidueField M).presheaf.obj (Opposite.op ⊤))

/-- The field of the geometric point over `p`. -/
abbrev geomField (p : PrimeSpectrum R) : Type :=
  AlgebraicClosure p.asIdeal.ResidueField

/-- Semicontinuity in the form used by `D2`: for `f` proper and flat over a noetherian ring and
`M` invertible, `h0 ≥ n` is a closed condition. (This also checks that `h0` is the dimension used
by the semicontinuity theorem.) -/
theorem isClosed_setOf_le_h0 [IsNoetherianRing R] [IsProper f] [Flat f] (M : T.Modules)
    (hM : M.IsInvertible) (n : ℕ) : IsClosed {p : PrimeSpectrum R | n ≤ h0 f M p} :=
  Scheme.Modules.isClosed_setOf_le_finrank_sections_pullback_residueField f M
    hM.exists_trivialization n

/-- The fibre condition at `p`: on the geometric fibre the cube of `L` has a projective
presentation, and every projective presentation of `L ^ (3 (m + 1))` there is finite. -/
def FibreCond (L : T.Modules) (p : PrimeSpectrum R) : Prop :=
  (∃ N : ℕ, Nonempty (((bcMod f (geomField p) L).tensorPowFLT 3).ProjPresentation
      (bcSnd f (geomField p)) N)) ∧
    ∀ (m N : ℕ) (P : ((bcMod f (geomField p) L).tensorPowFLT (3 * (m + 1))).ProjPresentation
      (bcSnd f (geomField p)) N), IsFinite P.toProj

/-- The open subscheme of `T` over an open `V` of the base. -/
abbrev TV (V : (Spec (CommRingCat.of R)).Opens) : Scheme.{0} := (f ⁻¹ᵁ V).toScheme

/-- Its map to `Spec R`. -/
abbrev fV (V : (Spec (CommRingCat.of R)).Opens) : TV f V ⟶ Spec (CommRingCat.of R) :=
  (f ⁻¹ᵁ V).ι ≫ f

/-- A sheaf of modules on `T`, restricted to the open subscheme over `V`. -/
abbrev resMod (V : (Spec (CommRingCat.of R)).Opens) (M : T.Modules) : (TV f V).Modules :=
  (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj M

/-- Output of `C1`: a power `L ^ (3 (d + 1))` has constant `h0` on the fibres over a basic open
containing `p`. -/
def C1Out (L : T.Modules) (p : PrimeSpectrum R) : Prop :=
  ∃ (d : ℕ) (g : R), g ∉ p.asIdeal ∧ ∃ r : ℕ, ∀ q : PrimeSpectrum R, g ∉ q.asIdeal →
    h0 f (L.tensorPowFLT (3 * (d + 1))) q = r

/-- Output of `C2`: a power `L ^ (3 (d + 1))` has a projective presentation over a basic open
containing `p`. -/
def C2Out (L : T.Modules) (p : PrimeSpectrum R) : Prop :=
  ∃ (d : ℕ) (g : R), g ∉ p.asIdeal ∧ ∃ N : ℕ,
    Nonempty ((resMod f (PrimeSpectrum.basicOpen g) (L.tensorPowFLT (3 * (d + 1)))).ProjPresentation
      (fV f (PrimeSpectrum.basicOpen g)) N)

end General

section Frames

variable {X : Scheme.{0}}

/-- `V` is an affine open, the global section `σ` is a frame on `V`, and `V` is the largest open
on which `σ` is a frame. -/
def IsAffineFrameLocus {M : X.Modules} (σ : M.presheaf.obj (Opposite.op ⊤)) (V : X.Opens) :
    Prop :=
  IsAffineOpen V ∧ Scheme.Modules.IsFrameOn σ V ∧
    ∀ W : X.Opens, Scheme.Modules.IsFrameOn σ W → W ≤ V

/-- Finitely many global sections of `M` whose frame loci are affine and cover `X`. -/
def AffineFrameCover (M : X.Modules) : Prop :=
  ∃ (N : ℕ) (σ : Fin (N + 1) → M.presheaf.obj (Opposite.op ⊤)) (V : Fin (N + 1) → X.Opens),
    iSup V = ⊤ ∧ ∀ i, IsAffineFrameLocus (σ i) (V i)

end Frames

/-- Output of `C3`: some power of `L` has an affine frame cover over a basic open containing
`p`. -/
def LocRelAmple {R : Type} [CommRing R] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of R))
    (L : T.Modules) (p : PrimeSpectrum R) : Prop :=
  ∃ (n : ℕ) (g : R), g ∉ p.asIdeal ∧
    AffineFrameCover (resMod f (PrimeSpectrum.basicOpen g) (L.tensorPowFLT (n + 1)))

/-! ## 2. The situation over an affine open of the moduli scheme -/

/-- The moduli scheme of the leaf `B1′`. -/
abbrev X1 (hB1 : BuzzardThm21Cor23V15') : Scheme.{0} := (leafD hB1).X.left

/-- The universal false elliptic curve restricted to the affine open `U`, over `Spec Γ(X, U)`. -/
abbrev BU (hB1 : BuzzardThm21Cor23V15') {U : (X1 hB1).Opens} (hU : IsAffineOpen U) :
    FEC (Spec (CommRingCat.of Γ(X1 hB1, U))) :=
  (leafD hB1).A.pullback hU.fromSpec

/-- The data produced by `D1`. -/
structure D1Package {R : Type} [CommRing R] (B : FEC (Spec (CommRingCat.of R))) where
  /-- The number of affine opens. -/
  n : ℕ
  /-- The invertible sheaves. -/
  L : Fin n → B.F.left.Modules
  isInvertible : ∀ i, (L i).IsInvertible
  /-- The canonical sections. -/
  s : ∀ i, 𝟙_ B.F.left.Modules ⟶ L i
  /-- The affine opens. -/
  W : Fin n → B.F.left.Opens
  isAffineOpen : ∀ i, IsAffineOpen (W i)
  nonempty : ∀ i, (W i : Set B.F.left).Nonempty
  support_eq : ∀ i,
    ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set B.F.left) = (W i : Set B.F.left)ᶜ
  cover : ∀ y : Spec (CommRingCat.of R), ∃ i, ∃ x ∈ (W i : Set B.F.left), B.F.hom.base x = y

/-- `D1`. -/
def D1Prop : Prop :=
  ∀ (hB1 : BuzzardThm21Cor23V15') (U : (X1 hB1).Opens) (hU : IsAffineOpen U),
    IsDomain Γ(X1 hB1, U) → Nonempty (D1Package (BU hB1 hU))

/-- `D2`. -/
def D2Prop : Prop :=
  ∀ (hB1 : BuzzardThm21Cor23V15') (U : (X1 hB1).Opens) (hU : IsAffineOpen U),
    IsDomain Γ(X1 hB1, U) → ∀ (P : D1Package (BU hB1 hU)) (i : Fin P.n)
      (p : PrimeSpectrum Γ(X1 hB1, U)), 1 ≤ h0 (BU hB1 hU).F.hom (P.L i) p

/-- `D3`. -/
def D3Prop : Prop :=
  ∀ (hB1 : BuzzardThm21Cor23V15') (U : (X1 hB1).Opens) (hU : IsAffineOpen U),
    IsDomain Γ(X1 hB1, U) → ∀ P : D1Package (BU hB1 hU),
      (∀ (i : Fin P.n) (p : PrimeSpectrum Γ(X1 hB1, U)), 1 ≤ h0 (BU hB1 hU).F.hom (P.L i) p) →
        ∃ L : (BU hB1 hU).F.left.Modules, L.IsInvertible ∧
          ∀ p : PrimeSpectrum Γ(X1 hB1, U), FibreCond (BU hB1 hU).F.hom L p

/-- `C1`. -/
def C1Prop : Prop :=
  ∀ (hB1 : BuzzardThm21Cor23V15') (U : (X1 hB1).Opens) (hU : IsAffineOpen U),
    IsDomain Γ(X1 hB1, U) → ∀ L : (BU hB1 hU).F.left.Modules, L.IsInvertible →
      ∀ p : PrimeSpectrum Γ(X1 hB1, U), FibreCond (BU hB1 hU).F.hom L p →
        C1Out (BU hB1 hU).F.hom L p

/-- `C2`. -/
def C2Prop : Prop :=
  ∀ (hB1 : BuzzardThm21Cor23V15') (U : (X1 hB1).Opens) (hU : IsAffineOpen U),
    IsDomain Γ(X1 hB1, U) → ∀ L : (BU hB1 hU).F.left.Modules, L.IsInvertible →
      ∀ p : PrimeSpectrum Γ(X1 hB1, U), FibreCond (BU hB1 hU).F.hom L p →
        C1Out (BU hB1 hU).F.hom L p → C2Out (BU hB1 hU).F.hom L p

/-- `C3`. -/
def C3Prop : Prop :=
  ∀ (hB1 : BuzzardThm21Cor23V15') (U : (X1 hB1).Opens) (hU : IsAffineOpen U),
    IsDomain Γ(X1 hB1, U) → ∀ L : (BU hB1 hU).F.left.Modules, L.IsInvertible →
      ∀ p : PrimeSpectrum Γ(X1 hB1, U), FibreCond (BU hB1 hU).F.hom L p →
        C2Out (BU hB1 hU).F.hom L p → LocRelAmple (BU hB1 hU).F.hom L p

/-- `G`. -/
def GProp : Prop :=
  ∀ (hB1 : BuzzardThm21Cor23V15') (U : (X1 hB1).Opens) (hU : IsAffineOpen U),
    IsDomain Γ(X1 hB1, U) → ∀ L : (BU hB1 hU).F.left.Modules, L.IsInvertible →
      (∀ p : PrimeSpectrum Γ(X1 hB1, U), LocRelAmple (BU hB1 hU).F.hom L p) →
        ∃ n : ℕ, AffineFrameCover (L.tensorPowFLT (n + 1))

/-- `Z`: finite sets in affines for the total space from finite sets in affines over the affine
opens of the moduli scheme whose ring of sections is a domain. -/
def ZProp : Prop :=
  ∀ hB1 : BuzzardThm21Cor23V15',
    (∀ (U : (X1 hB1).Opens), IsAffineOpen U → IsDomain Γ(X1 hB1, U) →
      FiniteSetsInAffines ((leafD hB1).A.F.hom ⁻¹ᵁ U).toScheme) →
    FiniteSetsInAffines (leafD hB1).A.F.left

/-! ## 3. Glue -/

section Glue

/-- The standard affine opens `D₊(X i)` cover projective space. -/
theorem iSup_basicOpen_X_eq_top (R : Type) [CommRing R] (N : ℕ) :
    ⨆ i : Fin (N + 1), Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, (MvPolynomial.mem_homogeneousSubmodule 1 _).2
    (MvPolynomial.isHomogeneous_X R i)⟩) ?_
  refine eq_top_iff.2 fun p _ => ?_
  refine MvPolynomial.induction_on p (fun r => ?_) (fun p q hp hq => add_mem hp hq)
    (fun p i hp => mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩))
  exact Subalgebra.algebraMap_mem _
    (⟨MvPolynomial.C r, (MvPolynomial.mem_homogeneousSubmodule 0 _).2
      (MvPolynomial.isHomogeneous_C _ r)⟩ : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)

/-- The standard affine opens `D₊(X i)` are affine. -/
theorem isAffineOpen_basicOpen_X (R : Type) [CommRing R] (N : ℕ) (i : Fin (N + 1)) :
    IsAffineOpen (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i)) :=
  Proj.isAffineOpen_basicOpen _ _
    ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X R i)) one_pos

/-- A morphism to projective space whose pullbacks of the standard charts are affine is an affine
morphism. -/
theorem isAffineHom_of_isAffineOpen_pullbackChart {R : Type} [CommRing R] {X : Scheme.{0}}
    {N : ℕ} (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (h : ∀ i, IsAffineOpen (ProjSpace.pullbackChart φ i)) : IsAffineHom φ := by
  refine isAffineHom_of_forall_exists_isAffineOpen φ fun x => ?_
  have hx : x ∈ ⨆ i : Fin (N + 1), Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i) := by
    rw [iSup_basicOpen_X_eq_top R N]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨_, hi, isAffineOpen_basicOpen_X R N i, h i⟩

/-- Sections of a sheaf of modules on `T` over `Spec R` whose frame loci are affine and cover `T`
give an affine morphism from `T` to projective space over `R`; hence every finite set of points
of `T` lies in an affine open. -/
theorem finiteSetsInAffines_of_affineFrameCover {R : Type} [CommRing R] {T : Scheme.{0}}
    (f : T ⟶ Spec (CommRingCat.of R)) {M : T.Modules} (hM : AffineFrameCover M) :
    FiniteSetsInAffines T := by
  obtain ⟨N, σ, V, hV, hσ⟩ := hM
  obtain ⟨P, hPσ, hle⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top f M N σ V hV
    (fun i W hW => (hσ i).2.1 le_top hW)
  have hchart : ∀ i, ProjSpace.pullbackChart P.toProj i = V i := fun i =>
    le_antisymm ((hσ i).2.2 _ fun W _ hW => by
      have hfr := P.frame i W hW
      rw [hPσ] at hfr
      exact hfr) (hle i)
  have : IsAffineHom P.toProj :=
    isAffineHom_of_isAffineOpen_pullbackChart P.toProj fun i => (hchart i).symm ▸ (hσ i).1
  exact Y3QuotientDescent.finiteSetsInAffines_of_isAffineHom (S := ProjGlue.PNR R N) P.toProj
    (ProjGlue.finiteSetsInAffines_PNR R N)

/-- Finite sets in affines for the total space of `BU` give the same for the preimage of `U` in
the total space of the universal family. -/
theorem fsa_preimage_of_fsa_BU (hB1 : BuzzardThm21Cor23V15') {U : (X1 hB1).Opens}
    (hU : IsAffineOpen U) (h : FiniteSetsInAffines (BU hB1 hU).F.left) :
    FiniteSetsInAffines ((leafD hB1).A.F.hom ⁻¹ᵁ U).toScheme :=
  Y3QuotientDescent.finiteSetsInAffines_of_isAffineHom
    (SmoothNormal.preimageIsoPullback (leafD hB1).A hU).hom h

/-- The chain `D1`–`G` gives finite sets in affines for the total space of `BU`. -/
theorem fsa_BU_of_interfaces (hD1 : D1Prop) (hD2 : D2Prop) (hD3 : D3Prop) (hC1 : C1Prop)
    (hC2 : C2Prop) (hC3 : C3Prop) (hG : GProp) (hB1 : BuzzardThm21Cor23V15')
    (U : (X1 hB1).Opens) (hU : IsAffineOpen U) (hdom : IsDomain Γ(X1 hB1, U)) :
    FiniteSetsInAffines (BU hB1 hU).F.left := by
  obtain ⟨P⟩ := hD1 hB1 U hU hdom
  obtain ⟨L, hL, hFC⟩ := hD3 hB1 U hU hdom P (hD2 hB1 U hU hdom P)
  obtain ⟨n, hn⟩ := hG hB1 U hU hdom L hL fun p =>
    hC3 hB1 U hU hdom L hL p (hFC p)
      (hC2 hB1 U hU hdom L hL p (hFC p) (hC1 hB1 U hU hdom L hL p (hFC p)))
  exact finiteSetsInAffines_of_affineFrameCover (BU hB1 hU).F.hom hn

/-- The interface propositions give finite sets in affines for the total space of the universal
false elliptic curve. -/
theorem fsa_A1_of_interfaces (hZ : ZProp) (hD1 : D1Prop) (hD2 : D2Prop) (hD3 : D3Prop)
    (hC1 : C1Prop) (hC2 : C2Prop) (hC3 : C3Prop) (hG : GProp) (hB1 : BuzzardThm21Cor23V15') :
    FiniteSetsInAffines (leafD hB1).A.F.left :=
  hZ hB1 fun U hU hdom =>
    fsa_preimage_of_fsa_BU hB1 hU (fsa_BU_of_interfaces hD1 hD2 hD3 hC1 hC2 hC3 hG hB1 U hU hdom)

end Glue

/-! ## 4. The level-three moduli statement -/

/-- `Y3RouteA.Y3FullThreeRepZ30` from seven printed inputs and the interface propositions, without
`EGAIV17_5_7` and without `RaynaudLNM119Normal`. -/
theorem y3FullThreeRepZ30_of_printed_abproj (hL : XDV15.BuzzardXDV15Lit) (hM3 : MilneProp207 3)
    (hR : MilneRem84) (hBz : BuzzardLemma22Full5) (hMl : MilneThm125Pts)
    (hB4 : ZeroPreservingIsHomLN) (hZ : ZProp) (hD1 : D1Prop) (hD2 : D2Prop) (hD3 : D3Prop)
    (hC1 : C1Prop) (hC2 : C2Prop) (hC3 : C3Prop) (hG : GProp) (hM5 : MilneProp207 5) :
    Y3RouteA.Y3FullThreeRepZ30 :=
  y3FullThreeRepZ30_of_printed_xdv15_fsa hL hM3 hR hBz hMl hB4
    (fsa_A1_of_interfaces hZ hD1 hD2 hD3 hC1 hC2 hC3 hG) hM5

end Y3Buzzard.AbProj
