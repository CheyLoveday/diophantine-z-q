import ZInQKernel.HDecomp.Faltings.H5Neron
import ZInQKernel.Contrib.HeightBC.Main
import ZInQKernel.HDecomp.ModCurves.Leaves

/-! # von Känel's Lemma 4.1: heights of the Jacobians of `X₀(N)`, `X₁(N)`, `X(N)`

**Source.** R. von Känel, *The effective Shafarevich conjecture for abelian varieties of
`GL₂`-type*, Forum of Mathematics, Sigma 9 (2021), e39, 29 pp., DOI 10.1017/fms.2021.29
(CC BY 4.0, version of record; PDF SHA-256
`5749ce3a371c571655b44174e2a0d65c2e53dc179f518f0e52d585ff73da46f9`). Lemma 4.1, p. 8; its
proof, p. 9; the stable Faltings height `h_F`, §2.1, p. 5; the curves `X(Γ)` and
`J(Γ) = Pic⁰(X(Γ))`, §4, p. 8.

**Contents.**
* §1: the printed stable height `IsStableFaltingsHeight` (§2.1 of the paper: the height of the
  Néron model over a number field where the abelian variety has semistable reduction, metric
  `(i/2)^g ∫ α ∧ ᾱ`), restated word for word from the tree's published-height predicate of the
  height-split rows, over the kernel's objects. The leaves SS1, SS2 are restated the same way.
* §2: the modular curves. `X₁(N)` is the tree's `LeafModCurves.IsX1Model`; `X₀(N)` and `X(N)` are
  new predicates on the same model (function field over `ℚ(j)` inside `\overline{ℚ(j)}`).
* §3: the row `vonKanelLemma41Print`, all three bounds as printed.
* §4: the consumer interface `JavanpeykarJ1Restated` (the body of the H chain's `JavanpeykarJ1`
  over the same kernel definitions) and the glue `javanpeykarJ1_of_vonKanelLemma41`.

**Normalization.** The paper's `h_F` is Faltings' normalization `‖α‖² = (i/2)^g ∫ α ∧ ᾱ`
(p. 5). The tree's model height `GroupModel.height`, hence `IsStableFaltingsHeight` and the
kernel's `ZInQ.DefFaltings.stableFaltingsHeight`, uses the same `(i/2)^g`. So the shift between
the row's height and the consumer's height is `0`; the only step between them is the
identification of the kernel's infimum with the semistable Néron value (N1, SS1, SS2), proved in
§4. `deligne_shift_absorbed` records that `17·10³ ≤ 13·10⁶` would also absorb Deligne's shift
`(g/2) log π` for `g ≤ N²`.

No placeholder proofs and no new axioms. -/

noncomputable section

namespace VonKanelJ1

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open NumberField ZInQ.DefFaltings ZInQ.H5Neron

/-! ## §1. The printed stable height (restated word for word over the kernel's objects) -/

section Points

variable (k : Type) [Field k]

/-- `Spec R` as a `k`-scheme, for a `k`-algebra `R` (its morphisms to `G` are the `R`-points). -/
def algPt (R : Type) [CommRing R] [Algebra k R] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {k}

/-- `Spec S → Spec R` over `k` for a `k`-algebra map `f : R → S`. -/
def algPtMap {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) : algPt k S ⟶ algPt k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (f : R →+* S))) (by
    simp only [algPt, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

end Points

/-- **Semi-abelian identity component** of a group scheme `G` over a field `k`: an open connected
subgroup scheme `U ⊆ G` and a faithfully flat homomorphism `π : U → B` onto an abelian variety
`B` whose kernel is a split torus `𝔾_m^r`, in the functor of points (SGA 7 IX Déf. 2.2 / 3.1).
Word for word the tree's predicate of the height-split rows. -/
def HasSemiAbelianIdentityComponent {k : Type} [Field k] (G : Over (Spec (CommRingCat.of k)))
    [GrpObj G] : Prop :=
  ∃ (U : Over (Spec (CommRingCat.of k))) (_ : GrpObj U) (inc : U ⟶ G),
    IsOpenImmersion inc.left ∧ IsMonHom inc ∧ ConnectedSpace U.left ∧
    ∃ (B : PkgI3.AbVar k) (π : U ⟶ B.X), IsMonHom π ∧ Flat π.left ∧ Surjective π.left ∧
    ∃ (r : ℕ) (e : ∀ (R : Type) [CommRing R] [Algebra k R], (Fin r → Rˣ) →* (algPt k R ⟶ U)),
      (∀ (R : Type) [CommRing R] [Algebra k R], Function.Injective (e R)) ∧
      (∀ (R : Type) [CommRing R] [Algebra k R] (u : algPt k R ⟶ U),
        u ≫ π = 1 ↔ u ∈ (e R).range) ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
        (t : Fin r → Rˣ), e S (fun i => Units.map (f : R →* S) (t i)) = algPtMap f ≫ e R t)

section Fibres

variable {K : Type} [Field K] {A : PkgI3.AbVar K} {L : Type} [Field L] [NumberField L]
  [Algebra K L]

/-- `κ̄(𝔭)`, an algebraic closure of the residue field of `𝓞_L` at `𝔭`. -/
abbrev ResBar (𝔭 : Ideal (𝓞 L)) [𝔭.IsPrime] : Type := AlgebraicClosure 𝔭.ResidueField

/-- The geometric fibre `𝒢 ×_{𝓞_L} κ̄(𝔭)` of a group model at `𝔭`. -/
def geomFibre (𝒢 : GroupModel A L) (𝔭 : Ideal (𝓞 L)) [𝔭.IsPrime] :
    Over (Spec (CommRingCat.of (ResBar 𝔭))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) (ResBar 𝔭))))).obj 𝒢.G

instance (𝒢 : GroupModel A L) (𝔭 : Ideal (𝓞 L)) [𝔭.IsPrime] : GrpObj (geomFibre 𝒢 𝔭) :=
  Functor.grpObjObj

/-- **Semistable reduction everywhere**: at every maximal ideal `𝔭` of `𝓞_L`, the identity
component of the geometric special fibre is semi-abelian (SGA 7 IX Déf. 3.4). -/
def IsSemistable (𝒢 : GroupModel A L) : Prop :=
  ∀ (𝔭 : Ideal (𝓞 L)) [𝔭.IsMaximal], HasSemiAbelianIdentityComponent (geomFibre 𝒢 𝔭)

end Fibres

/-- **The stable Faltings height `h_F` of §2.1 (p. 5)**: `x` is the height of the Néron model of
`A_L` for some number field `L ⊇ K` over which `A` has semistable reduction everywhere. The
kernel's model height `𝒩.height` is the Arakelov degree of the metrized line `e*Ωᵍ` with
`‖α‖² = (i/2)^g ∫ α ∧ ᾱ`, divided by `[L : ℚ]`, which is the paper's `h(A_{L'})`. Word for word
the tree's published-height predicate of the height-split rows. -/
def IsStableFaltingsHeight {K : Type} [Field K] (A : PkgI3.AbVar K) (x : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (𝒩 : GroupModel A L),
    𝒩.IsNeronModel ∧ IsSemistable 𝒩 ∧ 𝒩.height = (x : EReal)

/-- **Leaf SS1 (restated word for word).** Grothendieck's semistable reduction theorem, global
form (SGA 7 I, Exp. IX, Thm 3.6). -/
def SemistableReductionThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : PkgI3.AbVar K),
    ∃ (L₀ : Type) (_ : Field L₀) (_ : NumberField L₀) (_ : Algebra K L₀),
      ∀ 𝒩 : GroupModel A L₀, 𝒩.IsNeronModel → IsSemistable 𝒩

/-- **Leaf SS2 (restated word for word).** Base change of the identity component of a semistable
Néron model (SGA 7 I, Exp. IX, Cor. 3.3). -/
def SemistableNeronBaseChange : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : PkgI3.AbVar K) (L : Type) [Field L] [NumberField L]
    [Algebra K L] (𝒩 : GroupModel A L), 𝒩.IsNeronModel → IsSemistable 𝒩 →
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K L L']
      (𝒩' : GroupModel A L'), 𝒩'.IsNeronModel →
      ∃ 𝒰 𝒱 : GroupModel A L', IsBaseChangeOf 𝒱 𝒩 ∧ IsOpenSubgroupModel 𝒰 𝒩' ∧
        IsOpenSubgroupModel 𝒰 𝒱

/-! ## §2. The modular curves `X₀(N)`, `X₁(N)`, `X(N)` and their Jacobians -/

open LeafModCurves (Qj Kbar EjBar xCoord fieldX1 IsCurve SpecQ RatPt IsJacobian IsX1Model IsJ1)

open Classical in
/-- The kernel polynomial `∏ (T − x(kP))` over the nonzero multiples `kP`, `0 < k < ord P`, of a
point `P` of `E_j` over `\overline{ℚ(j)}`. -/
def kernelPoly (P : EjBar.toAffine.Point) : Polynomial Kbar :=
  ∏ k ∈ (Finset.range (addOrderOf P)).filter (fun k => k • P ≠ 0),
    (Polynomial.X - Polynomial.C (xCoord (k • P)))

/-- **`ℚ(X₀(N))`**: the field generated over `ℚ(j)` by the coefficients of the kernel polynomial
of the cyclic subgroup `⟨P⟩`, for `P` of exact order `N`. It is the fixed field of the
stabilizer of `⟨P⟩` in `Gal(ℚ(j)(E_j[N])/ℚ(j))`, i.e. the field of the moduli problem
`(E, C)`, `C` cyclic of order `N`, which is the function field of `X₀(N)` over `ℚ`. -/
def fieldX0 (P : EjBar.toAffine.Point) : IntermediateField Qj Kbar :=
  IntermediateField.adjoin Qj (Set.range (kernelPoly P).coeff)

/-- **`X` is a model of `X₀(N)` over `ℚ`**, on the model of `LeafModCurves.IsX1Model`: a smooth
proper geometrically connected integral curve over `ℚ` whose function field is isomorphic to
`fieldX0 P` for a point `P` of exact order `N` of `E_j`. -/
def IsX0Model (N : ℕ) (X : Over SpecQ) : Prop :=
  IsCurve X ∧ ∃ (_ : IsIntegral X.left) (P : EjBar.toAffine.Point), addOrderOf P = N ∧
    Nonempty (X.left.functionField ≃+* fieldX0 P)

/-- **`J` is `J₀(N)`**: the Jacobian of some model of `X₀(N)` over `ℚ` with some rational base
point (on the model of `LeafModCurves.IsJ1`). -/
def IsJ0 (N : ℕ) (J : PkgI3.AbVar ℚ) : Prop :=
  ∃ (X : Over SpecQ) (P₀ : RatPt X) (aj : X ⟶ J.X), IsX0Model N X ∧ IsJacobian X P₀ J aj

/-- **`ℚ(j)(x(E_j[N]))`**: the field generated over `ℚ(j)` by the `x`-coordinates of the
`N`-torsion of `E_j`. Its field of constants is `ℚ(ζ_N)`, and over it this is the function field
of the curve of `Γ(N)`. -/
def fieldX (N : ℕ) : IntermediateField Qj Kbar :=
  IntermediateField.adjoin Qj {y | ∃ Q : EjBar.toAffine.Point, N • Q = 0 ∧ y = xCoord Q}

/-- **`X` is a model of `X(N)` over the number field `K`**: a smooth proper geometrically
connected integral curve over `K` whose function field is isomorphic to `ℚ(j)(x(E_j[N]))`
(then `K` is isomorphic to the field of constants `ℚ(ζ_N)`). -/
def IsXModel (N : ℕ) (K : Type) [Field K] (X : Over (Spec (CommRingCat.of K))) : Prop :=
  IsCurve X ∧ ∃ (_ : IsIntegral X.left), Nonempty (X.left.functionField ≃+* fieldX N)

/-- **`J` is `J(N)`**: the Jacobian of some model of `X(N)` over a number field `K` with some
`K`-rational base point. -/
def IsJ (N : ℕ) (K : Type) [Field K] (J : PkgI3.AbVar K) : Prop :=
  ∃ (X : Over (Spec (CommRingCat.of K))) (P₀ : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ X)
    (aj : X ⟶ J.X), IsXModel N K X ∧ IsJacobian X P₀ J aj

/-! ## §3. The row -/

/-- **von Känel, FMS 9 (2021) e39, Lemma 4.1 (p. 8), as printed.** "Lemma 4.1. If `N ≥ 1` is an
integer, then `h_F(J₀(N)) ≤ 7 · 10⁷ (N log N)⁶`, `h_F(J₁(N)) ≤ 17 · 10³ N¹²`,
`h_F(J(N)) ≤ 17 · 10³ N¹⁸`." Here `J₀(N) = J(Γ₀(N))`, `J₁(N) = J(Γ₁(N))`, `J(N) = J(Γ(N))`,
`J(Γ) = Pic⁰(X(Γ))` for `X(Γ)` the smooth projective connected model over `ℚ̄` of the modular
curve of `Γ` (§4, p. 8), and `h_F` is the stable Faltings height of §2.1 (p. 5), with
`h_F(0) = 0`. Over the tree's objects:
* `J₀(N)`, `J₁(N)`: Jacobians over `ℚ` of models over `ℚ` of `X₀(N)`, `X₁(N)` (`IsJ0`, `IsJ1`);
* `J(N)`: the Jacobian over a number field `K` of a model of `X(N)` over `K` (`IsJ`);
* `h_F`: `IsStableFaltingsHeight` (the paper's definition; a stable height, so the value for a
  model over a number field is the value for its base change to `ℚ̄`);
* `log`: `Real.log`. -/
def vonKanelLemma41Print : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∀ J : PkgI3.AbVar ℚ, IsJ0 N J → ∀ x : ℝ, IsStableFaltingsHeight J x →
      x ≤ 7 * 10 ^ 7 * ((N : ℝ) * Real.log N) ^ 6) ∧
    (∀ J : PkgI3.AbVar ℚ, IsJ1 N J → ∀ x : ℝ, IsStableFaltingsHeight J x →
      x ≤ 17 * 10 ^ 3 * (N : ℝ) ^ 12) ∧
    (∀ (K : Type) [Field K] [NumberField K] (J : PkgI3.AbVar K), IsJ N K J →
      ∀ x : ℝ, IsStableFaltingsHeight J x → x ≤ 17 * 10 ^ 3 * (N : ℝ) ^ 18)

/-! ## §4. The consumer and the glue -/

/-- **The consumer's statement**, the body of the H chain's `G0Split.JavanpeykarJ1` over the same
kernel definitions (there `stableFaltingsHeight` is applied to `(LeafAdopt.abVarEquiv ℚ).symm J`,
which is `J` up to structure eta): for every `N ≥ 1` and every `J₁(N)` over `ℚ` of positive
dimension, `h_F(J₁(N)) ≤ 1.3·10⁷ N¹²`. -/
def JavanpeykarJ1Restated : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ J : PkgI3.AbVar ℚ, IsJ1 N J →
    ∀ g : ℕ, J.dim = (g : WithBot ℕ∞) → 1 ≤ g →
    ∀ x : ℝ, stableFaltingsHeight J = (x : EReal) →
      x ≤ 13000000 * (N : ℝ) ^ 12

section Identification

variable (hN1 : NeronModelExists) (hSS1 : SemistableReductionThm)
  (hSS2 : SemistableNeronBaseChange)

include hN1 hSS2 in
/-- **The kernel's stable height is the height of any semistable Néron model** (N1, SS2 and the
kernel's proved base-change, open-subgroup and minimality glue). -/
theorem stableFaltingsHeight_eq_of_semistable {K : Type} [Field K] [NumberField K]
    (A : PkgI3.AbVar K) {L₀ : Type} [Field L₀] [NumberField L₀] [Algebra K L₀]
    (𝒩₀ : GroupModel A L₀) (h𝒩₀ : 𝒩₀.IsNeronModel) (hss : IsSemistable 𝒩₀) :
    stableFaltingsHeight A = 𝒩₀.height := by
  rw [stableFaltingsHeight_eq_iInf_height]
  refine le_antisymm (iInf_le_of_le (FinExt.mk L₀) (iInf_le_of_le 𝒩₀ le_rfl)) ?_
  refine le_iInf fun E => le_iInf fun 𝒢 => ?_
  obtain ⟨L', j1, j2, j3, j4, j5, t1, t2⟩ := compositum K E.L L₀
  obtain ⟨𝒢', h𝒢'⟩ := groupModelBaseChangeExists K A E.L L' 𝒢
  obtain ⟨𝒩', h𝒩'⟩ := hN1 K A L'
  obtain ⟨𝒰, 𝒱, h𝒱, h𝒰𝒩, h𝒰𝒱⟩ := hSS2 K A L₀ 𝒩₀ h𝒩₀ hss L' 𝒩' h𝒩'
  calc 𝒩₀.height = 𝒱.height :=
        (ZInQ.Contrib.HeightBC.modelHeightBaseChange K A L₀ L' 𝒩₀ 𝒱 h𝒱).symm
    _ = 𝒰.height := (ZInQ.Contrib.HeightBC.openSubgroupHeight K A L' 𝒰 𝒱 h𝒰𝒱).symm
    _ = 𝒩'.height := ZInQ.Contrib.HeightBC.openSubgroupHeight K A L' 𝒰 𝒩' h𝒰𝒩
    _ ≤ 𝒢'.height := ZInQ.Contrib.HeightBC.neronModelMinimal K A L' 𝒩' 𝒢' h𝒩'
    _ = 𝒢.height := ZInQ.Contrib.HeightBC.modelHeightBaseChange K A E.L L' 𝒢 𝒢' h𝒢'

include hN1 hSS1 hSS2 in
/-- **Kernel height ⇒ printed height**: if `stableFaltingsHeight A = x`, then `x` is the
printed stable height of `A` (SS1 gives a field of semistable reduction, N1 a Néron model). -/
theorem isStableFaltingsHeight_of_eq {K : Type} [Field K] [NumberField K] (A : PkgI3.AbVar K)
    (x : ℝ) (hx : stableFaltingsHeight A = (x : EReal)) : IsStableFaltingsHeight A x := by
  obtain ⟨L₀, i1, i2, i3, hL₀⟩ := hSS1 K A
  obtain ⟨𝒩₀, h𝒩₀⟩ := hN1 K A L₀
  exact ⟨L₀, i1, i2, i3, 𝒩₀, h𝒩₀, hL₀ 𝒩₀ h𝒩₀,
    (stableFaltingsHeight_eq_of_semistable hN1 hSS2 A 𝒩₀ h𝒩₀ (hL₀ 𝒩₀ h𝒩₀)).symm.trans hx⟩

include hN1 hSS2 in
/-- **Printed height ⇒ kernel height.** -/
theorem eq_of_isStableFaltingsHeight {K : Type} [Field K] [NumberField K] {A : PkgI3.AbVar K}
    {x : ℝ} (h : IsStableFaltingsHeight A x) : stableFaltingsHeight A = (x : EReal) := by
  obtain ⟨L, i1, i2, i3, 𝒩, h𝒩, hss, hx⟩ := h
  rw [stableFaltingsHeight_eq_of_semistable hN1 hSS2 A 𝒩 h𝒩 hss, hx]

end Identification

/-- `17·10³ N¹² ≤ 13·10⁶ N¹²`. -/
theorem constant_le (N : ℕ) : 17 * 10 ^ 3 * (N : ℝ) ^ 12 ≤ 13000000 * (N : ℝ) ^ 12 := by
  have : (0 : ℝ) ≤ (N : ℝ) ^ 12 := by positivity
  nlinarith

/-- **Deligne's shift is absorbed too.** If a reader takes `h_F` in Deligne's normalization
`(i/2π)^g`, the model heights move by `(g/2) log π`; for `1 ≤ N` and `g ≤ N²`,
`17·10³ N¹² + (g/2) log π ≤ 13·10⁶ N¹²`. -/
theorem deligne_shift_absorbed (N g : ℕ) (hN : 1 ≤ N) (hg : (g : ℝ) ≤ (N : ℝ) ^ 2) :
    17 * 10 ^ 3 * (N : ℝ) ^ 12 + (g : ℝ) / 2 * Real.log Real.pi ≤ 13000000 * (N : ℝ) ^ 12 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log Real.pi ≤ 3 := by
    have := Real.log_le_sub_one_of_pos Real.pi_pos
    linarith [Real.pi_lt_four]
  have hlog0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 12 := pow_le_pow_right₀ hN1 (by norm_num)
  have h12 : (1 : ℝ) ≤ (N : ℝ) ^ 12 := one_le_pow₀ hN1
  have hg0 : (0 : ℝ) ≤ g := by positivity
  have : (g : ℝ) / 2 * Real.log Real.pi ≤ (N : ℝ) ^ 12 / 2 * 3 := by
    apply mul_le_mul _ hlog hlog0 (by positivity)
    linarith
  nlinarith

/-- **Glue: the row gives the consumer's `J₁(N)` bound.** From the second clause of Lemma 4.1,
the identification of the kernel's height with the printed one (N1, SS1, SS2), and
`17·10³ ≤ 13·10⁶`. -/
theorem javanpeykarJ1_of_vonKanelLemma41 (h : vonKanelLemma41Print)
    (hN1 : NeronModelExists) (hSS1 : SemistableReductionThm)
    (hSS2 : SemistableNeronBaseChange) : JavanpeykarJ1Restated := by
  intro N hN J hJ _ _ _ x hx
  have hx' : IsStableFaltingsHeight J x := isStableFaltingsHeight_of_eq hN1 hSS1 hSS2 J x hx
  exact ((h N hN).2.1 J hJ x hx').trans (constant_le N)

end VonKanelJ1

end
