import ZInQKernel.Contrib.OneProof.GaloisConcreteGS
import ZInQKernel.Contrib.OneProof.GaloisSelmerLevels
import ZInQKernel.Contrib.OneProof.CupProductOne

/-! # Kummer local conditions on the tower `E[2ⁿ](K_S)`

Fix a finite set `S` of primes and an elliptic curve `E/ℚ`. For an algebraically closed field `Ω`
of characteristic zero over a field `F`, and a topological group `H` acting on `Ω` through
`ρ : H →* Gal(Ω/F)` with open stabilizers, together with a continuous `φ : H → G_S` compatible
with the local map (`φ h = locMapGen F Ω S (ρ h)`):

* **Local points** (`ptsMod`, `torsMod`): `E(Ω)` and `E[2ⁿ](Ω)` as discrete `H`-modules
  (Galois action on coordinates; stabilizers of points are open since those of coordinates are).
* **Comparison** (`torsCompare`, `towerIso`): the map `φ^* E[2ⁿ](K_S) → E[2ⁿ](Ω)` induced by
  `qbarEmb Ω : ℚ̄ → Ω` is equivariant by `qbarEmb_locMapGen`, injective, and bijective under the
  hypotheses of Milne's Proposition 8.1 (both sides have `4ⁿ` elements).
* **Divisibility** (`exists_add_self_eq`): over an algebraically closed field every point of an
  elliptic curve is `2Q` for some `Q` (proved directly here: the
  `x`-coordinate of `2Q` is `(x⁴ - b₄x² - 2b₆x - b₈)/(4x³ + b₂x² + 2b₄x + b₆)`, a quartic equation
  in `x` has a root, the denominator vanishes only at a singular point).
* **Kummer sequence** (`kummerSC`, `kummerSC_shortExact`):
  `0 → E[2ⁿ](Ω) → E(Ω) →(2ⁿ) E(Ω) → 0`, and the Kummer map
  `δₙ : H⁰(H, E(Ω)) = Hom_H(ℤ, E(Ω)) → H¹(H, E[2ⁿ](Ω))`, `f ↦ f^* (extClass)` (`kummerMap`).
  Compatibilities: `iₓ δₙ(P) = δₙ₊₁(2P)` and `uₓ δₙ₊₁(P) = δₙ(P)`.
* **Kummer images** (`kummerImageGen`, `kummerImage`, `kummerImageR`): the preimage of the
  image of `δₙ` in `H¹(H, φ^* E[2ⁿ](K_S))`; under the Milne hypotheses this is the transport
  along `towerIso` (`kummerImageGen_eq_map`).

Specializations: at a finite place `p ∈ S`, `H = Gal(ℚ̄_p/ℚ_p)`, `ρ = id`, `φ = φvS S v`; at the
real place `H = HrealS S ≅ Gal(ℂ/ℝ)` (when `2 ∈ S`), `Ω = ℂ`, `φ` the inclusion.

Then, for Weil pairings on the tower with the compatibility `uDₙ ∘ wₙ = wₙ₊₁ ∘ towerIₙ`
(`WeilTowerCompat`), `kummerConds` are local conditions `T.LocalConds`, and
`KummerSelfAnnihilating` states the self-annihilation of the Kummer images under the cup
product pairing (a literature statement, not proved here).
-/

open CategoryTheory Limits Abelian WeierstrassCurve ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent
  ZInQ.Contrib.DiscreteTensor

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-! ## Halving points over an algebraically closed field -/

section Halving

open Polynomial

/-- **Every point of an elliptic curve over an algebraically closed field is divisible by `2`.**
For `P = (x₀, y₀)`, a root `x` of the monic quartic
`X⁴ - 4x₀X³ - (b₄ + b₂x₀)X² - (2b₆ + 2b₄x₀)X - (b₈ + b₆x₀)` and a root `y` of
`Y² + (a₁x + a₃)Y - (x³ + a₂x² + a₄x + a₆)` give a point `Q = (x, y)`; its tangent is not
vertical (otherwise both partial derivatives vanish at `Q`), and `x(2Q) = x₀`, so `2Q = ±P`. -/
theorem exists_add_self_eq {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (P : W.Point) : ∃ Q : W.Point, Q + Q = P := by
  rcases P with _ | ⟨x₀, y₀, h₀⟩
  · exact ⟨0, add_zero _⟩
  let p : K[X] := X ^ 4 - C (4 * x₀) * X ^ 3 - C (W.b₄ + W.b₂ * x₀) * X ^ 2 -
    C (2 * W.b₆ + 2 * W.b₄ * x₀) * X - C (W.b₈ + W.b₆ * x₀)
  have hp : p.natDegree = 4 := by
    simp only [p]
    compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (by
    rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at hp; simp at hp), hp]; norm_num)
  simp only [p, IsRoot, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hx
  let q : K[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hq : q.natDegree = 2 := by
    simp only [q]
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q (by
    rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at hq; simp at hq), hq]; norm_num)
  simp only [q, IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy
  have heq : W.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    linear_combination hy
  have hns : W.Nonsingular x y := (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈] at hx
  have hD : y ≠ W.negY x y := by
    intro hyy
    have h2 := ((WeierstrassCurve.Affine.nonsingular_iff x y).mp hns).2
    rw [WeierstrassCurve.Affine.negY] at hyy
    rcases h2 with h2 | h2
    · apply h2
      have hD0 : 2 * y + W.a₁ * x + W.a₃ = 0 := by linear_combination hyy
      have hN : (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 = 0 := by
        linear_combination hx - (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x + 4 * x₀) * hy -
          W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * hD0 +
          (W.a₂ + 2 * x + x₀) * (2 * y + W.a₁ * x + W.a₃) * hD0
      exact sub_eq_zero.mp ((pow_eq_zero_iff (n := 2) (by norm_num)).mp hN)
    · exact h2 hyy
  have hX : W.addX x x (W.slope x x y y) = x₀ := by
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hD]
    have hD' : y - W.negY x y ≠ 0 := sub_ne_zero.mpr hD
    rw [WeierstrassCurve.Affine.negY] at hD' ⊢
    generalize hDD : y - (-y - W.a₁ * x - W.a₃) = D at hD' ⊢
    have key : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
        W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * D -
        (W.a₂ + 2 * x + x₀) * D ^ 2 = 0 := by
      rw [← hDD]
      linear_combination hx - (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x + 4 * x₀) * hy
    field_simp
    linear_combination key
  have hsum := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns) hD
  rcases (WeierstrassCurve.Affine.Point.X_eq_iff
      (h₁ := WeierstrassCurve.Affine.nonsingular_add hns hns fun hxy => hD hxy.right)
      (h₂ := h₀)).mp hX with h | h
  · exact ⟨_, hsum.trans h⟩
  · refine ⟨-(WeierstrassCurve.Affine.Point.some x y hns), ?_⟩
    rw [← neg_add, hsum, h, neg_neg]

/-- **Multiplication by `2ⁿ` is surjective** on the points of an elliptic curve over an
algebraically closed field. -/
theorem exists_two_pow_smul_eq {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (n : ℕ) (P : W.Point) :
    ∃ Q : W.Point, ((2 ^ n : ℕ) : ℤ) • Q = P := by
  induction n generalizing P with
  | zero => exact ⟨P, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih P
    obtain ⟨Q, hQ⟩ := exists_add_self_eq W R
    refine ⟨Q, ?_⟩
    rw [← hR, ← hQ, ← two_zsmul, smul_smul, pow_succ, Nat.cast_mul, Nat.cast_two, mul_comm]

end Halving

/-! ## Local points as discrete modules -/

/-- Decidable equality on a field (classical; used only locally, for the group law of `E(Ω)`). -/
@[instance_reducible]
def omegaDecEq (Ω : Type) : DecidableEq Ω := Classical.decEq _

attribute [local instance] ksDecEq omegaDecEq

section LocalPoints

variable (E : WeierstrassCurve ℚ) {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]

/-- The action of `σ ∈ Gal(Ω/F)` on `E(Ω)`: apply `σ` to both coordinates. -/
def galPt (σ : Ω ≃ₐ[F] Ω) : ellPoints E Ω →+ ellPoints E Ω :=
  WeierstrassCurve.Affine.Point.map (W' := E) σ.toRingEquiv.toRingHom.toRatAlgHom

lemma galPt_zero (σ : Ω ≃ₐ[F] Ω) :
    galPt E σ (WeierstrassCurve.Affine.Point.zero : ellPoints E Ω) =
      WeierstrassCurve.Affine.Point.zero := rfl

lemma galPt_some (σ : Ω ≃ₐ[F] Ω) {x y : Ω}
    (h : (WeierstrassCurve.Affine.baseChange E Ω).Nonsingular x y) :
    ∃ h' : (WeierstrassCurve.Affine.baseChange E Ω).Nonsingular (σ x) (σ y),
      galPt E σ (WeierstrassCurve.Affine.Point.some x y h : ellPoints E Ω) =
        WeierstrassCurve.Affine.Point.some (σ x) (σ y) h' :=
  ⟨_, rfl⟩

lemma galPt_one : galPt E (1 : Ω ≃ₐ[F] Ω) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun P => by cases P <;> rfl

lemma galPt_mul (σ τ : Ω ≃ₐ[F] Ω) : galPt E (σ * τ) = (galPt E σ).comp (galPt E τ) :=
  AddMonoidHom.ext fun P => by cases P <;> rfl

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ρ : H →* (Ω ≃ₐ[F] Ω))

/-- `E(Ω)` as an `H`-module, through `ρ`. -/
def ptsAction : Action AddCommGrpCat.{0} H where
  V := AddCommGrpCat.of (ellPoints E Ω)
  ρ :=
    { toFun := fun h => End.of (AddCommGrpCat.ofHom (galPt E (ρ h)))
      map_one' := by
        rw [map_one, galPt_one]
        rfl
      map_mul' := fun g h => by
        rw [map_mul, galPt_mul]
        rfl }

omit [TopologicalSpace H] [IsTopologicalGroup H] in
lemma ptsAction_ρ_apply (h : H) (P : ellPoints E Ω) :
    ((ptsAction E ρ).ρ h).asHom.hom P = galPt E (ρ h) P := rfl

variable (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z : Set (Ω ≃ₐ[F] Ω))))

omit [IsTopologicalGroup H] in
include hρ in
/-- The stabilizer of a point of `E(Ω)` contains the intersection of the (open) stabilizers of
its coordinates. -/
lemma exists_open_fix_pt (P : ellPoints E Ω) :
    ∃ U : Subgroup H, IsOpen (U : Set H) ∧ ∀ h ∈ U, galPt E (ρ h) P = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
  · refine ⟨(MulAction.stabilizer (Ω ≃ₐ[F] Ω) x).comap ρ ⊓
      (MulAction.stabilizer (Ω ≃ₐ[F] Ω) y).comap ρ, ?_, fun h hh => ?_⟩
    · rw [Subgroup.coe_inf]
      exact (hρ x).inter (hρ y)
    · obtain ⟨hx, hy⟩ := Subgroup.mem_inf.mp hh
      have hx' : ρ h x = x := MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp hx)
      have hy' : ρ h y = y := MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp hy)
      obtain ⟨h', hP⟩ := galPt_some E (ρ h) hxy
      rw [hP, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx', hy'⟩

include hρ in
lemma ptsAction_isDiscrete : IsDiscreteAction H (ptsAction E ρ) := by
  intro (P : ellPoints E Ω)
  exact isOpen_stab_of_exists (M := ptsAction E ρ) P (exists_open_fix_pt E ρ hρ P)

/-- **`E(Ω)` as a discrete `H`-module.** -/
def ptsMod : DiscMod H := DiscMod.mk (ptsAction E ρ) (ptsAction_isDiscrete E ρ hρ)

lemma ptsMod_ρ_apply (h : H) (P : ellPoints E Ω) :
    ((ptsMod E ρ hρ).obj.ρ h).asHom.hom P = galPt E (ρ h) P := rfl

lemma galPt_mem_torsion (n : ℕ) (σ : Ω ≃ₐ[F] Ω) (P : ellTorsion E Ω n) :
    galPt E σ (P : ellPoints E Ω) ∈ ellTorsion E Ω n := by
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2,
    map_zero]

/-- The action of `σ ∈ Gal(Ω/F)` on `E[2ⁿ](Ω)`. -/
def galTors (n : ℕ) (σ : Ω ≃ₐ[F] Ω) : ellTorsion E Ω n →+ ellTorsion E Ω n where
  toFun P := ⟨galPt E σ (P : ellPoints E Ω), galPt_mem_torsion E n σ P⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add (galPt E σ) (P : ellPoints E Ω) Q)

lemma coe_galTors (n : ℕ) (σ : Ω ≃ₐ[F] Ω) (P : ellTorsion E Ω n) :
    (galTors E n σ P : ellPoints E Ω) = galPt E σ P := rfl

/-- `E[2ⁿ](Ω)` as an `H`-module. -/
def torsAction (n : ℕ) : Action AddCommGrpCat.{0} H where
  V := AddCommGrpCat.of (ellTorsion E Ω n)
  ρ :=
    { toFun := fun h => End.of (AddCommGrpCat.ofHom (galTors E n (ρ h)))
      map_one' := by
        have : galTors E n (ρ 1) = AddMonoidHom.id _ := AddMonoidHom.ext fun P =>
          Subtype.ext (by rw [coe_galTors, map_one, galPt_one]; rfl)
        rw [this]
        rfl
      map_mul' := fun g h => by
        have : galTors E n (ρ (g * h)) = (galTors E n (ρ g)).comp (galTors E n (ρ h)) :=
          AddMonoidHom.ext fun P => Subtype.ext (by
            rw [coe_galTors, map_mul, galPt_mul]
            rfl)
        rw [this]
        rfl }

include hρ in
lemma torsAction_isDiscrete (n : ℕ) : IsDiscreteAction H (torsAction E ρ n) := by
  intro (P : ellTorsion E Ω n)
  obtain ⟨U, hU, hfix⟩ := exists_open_fix_pt E ρ hρ (P : ellPoints E Ω)
  exact isOpen_stab_of_exists (M := torsAction E ρ n) P
    ⟨U, hU, fun h hh => Subtype.ext (hfix h hh)⟩

/-- **`E[2ⁿ](Ω)` as a discrete `H`-module.** -/
def torsMod (n : ℕ) : DiscMod H := DiscMod.mk (torsAction E ρ n) (torsAction_isDiscrete E ρ hρ n)

lemma torsMod_ρ_apply (n : ℕ) (h : H) (P : ellTorsion E Ω n) :
    ((torsMod E ρ hρ n).obj.ρ h).asHom.hom P = galTors E n (ρ h) P := rfl

/-- The inclusion `E[2ⁿ](Ω) ⟶ E(Ω)`. -/
def torsIncl (n : ℕ) : torsMod E ρ hρ n ⟶ ptsMod E ρ hρ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (ellTorsion E Ω n).subtype.toAddMonoidHom
      comm := fun _ => rfl }

lemma torsIncl_apply (n : ℕ) (P : ellTorsion E Ω n) :
    (torsIncl E ρ hρ n).hom.hom.hom P = (P : ellPoints E Ω) := rfl

/-- Multiplication by `2ⁿ` on `E(Ω)`. -/
def mulMap (n : ℕ) : ptsMod E ρ hρ ⟶ ptsMod E ρ hρ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun P : ellPoints E Ω => ((2 ^ n : ℕ) : ℤ) • P)
        (fun P Q => smul_add _ P Q))
      comm := fun h => by
        ext (P : ellPoints E Ω)
        exact (map_zsmul (galPt E (ρ h)) _ P).symm }

lemma mulMap_apply (n : ℕ) (P : ellPoints E Ω) :
    (mulMap E ρ hρ n).hom.hom.hom P = ((2 ^ n : ℕ) : ℤ) • P := rfl

/-- **The Kummer sequence** `E[2ⁿ](Ω) → E(Ω) →(2ⁿ) E(Ω)`. -/
def kummerSC (n : ℕ) : ShortComplex (DiscMod H) :=
  ShortComplex.mk (torsIncl E ρ hρ n) (mulMap E ρ hρ n) (by
    ext (P : ellTorsion E Ω n)
    exact (Submodule.mem_torsionBy_iff _ _).mp P.2)

/-- **The Kummer sequence is short exact** (`0 → E[2ⁿ](Ω) → E(Ω) →(2ⁿ) E(Ω) → 0`): the kernel of
multiplication by `2ⁿ` is `E[2ⁿ]` by definition, and multiplication by `2ⁿ` is surjective
since `Ω` is algebraically closed (`exists_two_pow_smul_eq`). -/
lemma kummerSC_shortExact [IsAlgClosed Ω] [E.IsElliptic] (n : ℕ) : (kummerSC E ρ hρ n).ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forgetDisc H), ShortComplex.ab_exact_iff]
    intro P hP
    exact ⟨(⟨P, (Submodule.mem_torsionBy_iff _ _).mpr hP⟩ : ellTorsion E Ω n), rfl⟩
  mono_f := (forgetDisc H).mono_of_mono_map
    ((AddCommGrpCat.mono_iff_injective _).2 (fun a b h => Subtype.ext h))
  epi_g := (forgetDisc H).epi_of_epi_map
    ((AddCommGrpCat.epi_iff_surjective _).2 (fun P =>
      exists_two_pow_smul_eq (WeierstrassCurve.Affine.baseChange E Ω) n P))

end LocalPoints

/-! ## The Kummer map and its compatibilities -/

section Kummer

variable (E : WeierstrassCurve ℚ) {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
  [IsAlgClosed Ω] [E.IsElliptic]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [HasExt.{0} (DiscMod H)]
  (ρ : H →* (Ω ≃ₐ[F] Ω))
  (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z : Set (Ω ≃ₐ[F] Ω))))

/-- The class `e ∈ Ext¹(E(Ω), E[2ⁿ](Ω))` of the Kummer sequence. -/
def kummerClass (n : ℕ) : Ext.{0} (ptsMod E ρ hρ) (torsMod E ρ hρ n) 1 :=
  (kummerSC_shortExact E ρ hρ n).extClass

/-- **The Kummer map** `δₙ : H⁰(H, E(Ω)) → H¹(H, E[2ⁿ](Ω))`. Here `H⁰(H, E(Ω))` is
`Hom_H(ℤ, E(Ω))` (an invariant point `P` is `ofInv P`), and `δₙ f = f^*(e)`, the pullback along
`f` of the class `e ∈ Ext¹(E(Ω), E[2ⁿ](Ω))` of the Kummer sequence: the connecting map of the
long exact sequence of `Ext(ℤ, -)`. -/
def kummerMap (n : ℕ) :
    (trivialZDisc H ⟶ ptsMod E ρ hρ) →+ Ext.{0} (trivialZDisc H) (torsMod E ρ hρ n) 1 where
  toFun f := (Ext.mk₀ f).comp (kummerClass E ρ hρ n) (zero_add 1)
  map_zero' := by rw [Ext.mk₀_zero, Ext.zero_comp]
  map_add' f g := by rw [Ext.mk₀_add, Ext.add_comp]

lemma kummerMap_apply (n : ℕ) (f : trivialZDisc H ⟶ ptsMod E ρ hρ) :
    kummerMap E ρ hρ n f = (Ext.mk₀ f).comp (kummerClass E ρ hρ n) (zero_add 1) :=
  rfl

/-- The image of the Kummer map, `δₙ(E(Ω)^H) ⊆ H¹(H, E[2ⁿ](Ω))`. -/
def kummerRange (n : ℕ) : AddSubgroup (Ext.{0} (trivialZDisc H) (torsMod E ρ hρ n) 1) :=
  (kummerMap E ρ hρ n).range

omit [IsAlgClosed Ω] [E.IsElliptic] [HasExt.{0} (DiscMod H)] in
lemma torsion_le (n : ℕ) : ellTorsion E Ω n ≤ ellTorsion E Ω (n + 1) :=
  Submodule.torsionBy_le_torsionBy_of_dvd _ _ (by exact_mod_cast pow_dvd_pow 2 (Nat.le_succ n))

/-- The inclusion `E[2ⁿ](Ω) ⟶ E[2ⁿ⁺¹](Ω)`. -/
def torsI (n : ℕ) : torsMod E ρ hρ n ⟶ torsMod E ρ hρ (n + 1) :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (Submodule.inclusion (torsion_le E n)).toAddMonoidHom
      comm := fun _ => rfl }

omit [IsAlgClosed Ω] [E.IsElliptic] [HasExt.{0} (DiscMod H)] in
lemma two_smul_mem_torsion (n : ℕ) (P : ellTorsion E Ω (n + 1)) :
    (2 : ℤ) • (P : ellPoints E Ω) ∈ ellTorsion E Ω n := by
  rw [Submodule.mem_torsionBy_iff, smul_smul]
  have h := (Submodule.mem_torsionBy_iff _ _).mp P.2
  rw [← h]
  congr 1

/-- Multiplication by `2`, `E[2ⁿ⁺¹](Ω) → E[2ⁿ](Ω)`, as an additive map. -/
def torsUHom (n : ℕ) : ellTorsion E Ω (n + 1) →+ ellTorsion E Ω n where
  toFun P := ⟨(2 : ℤ) • (P : ellPoints E Ω), two_smul_mem_torsion E n P⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' P Q := Subtype.ext (smul_add _ (P : ellPoints E Ω) Q)

/-- Multiplication by `2`, `E[2ⁿ⁺¹](Ω) ⟶ E[2ⁿ](Ω)`. -/
def torsU (n : ℕ) : torsMod E ρ hρ (n + 1) ⟶ torsMod E ρ hρ n :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (torsUHom E n)
      comm := fun h => by
        ext (P : ellTorsion E Ω (n + 1))
        exact Subtype.ext (map_zsmul (galPt E (ρ h)) 2 (P : ellPoints E Ω)).symm }

/-- The morphism `(i, 1, 2)` from the Kummer sequence at level `n` to level `n+1`. -/
def scMapI (n : ℕ) : kummerSC E ρ hρ n ⟶ kummerSC E ρ hρ (n + 1) where
  τ₁ := torsI E ρ hρ n
  τ₂ := 𝟙 _
  τ₃ := mulMap E ρ hρ 1
  comm₁₂ := by
    ext P
    rfl
  comm₂₃ := by
    ext (P : ellPoints E Ω)
    change ((2 ^ (n + 1) : ℕ) : ℤ) • P = ((2 ^ 1 : ℕ) : ℤ) • (((2 ^ n : ℕ) : ℤ) • P)
    rw [smul_smul]
    congr 1
    push_cast
    ring

/-- The morphism `(2, 2, 1)` from the Kummer sequence at level `n+1` to level `n`. -/
def scMapU (n : ℕ) : kummerSC E ρ hρ (n + 1) ⟶ kummerSC E ρ hρ n where
  τ₁ := torsU E ρ hρ n
  τ₂ := mulMap E ρ hρ 1
  τ₃ := 𝟙 _
  comm₁₂ := by
    ext (P : ellTorsion E Ω (n + 1))
    change (2 : ℤ) • (P : ellPoints E Ω) = ((2 ^ 1 : ℕ) : ℤ) • (P : ellPoints E Ω)
    norm_num
  comm₂₃ := by
    ext (P : ellPoints E Ω)
    change ((2 ^ n : ℕ) : ℤ) • (((2 ^ 1 : ℕ) : ℤ) • P) = ((2 ^ (n + 1) : ℕ) : ℤ) • P
    rw [smul_smul]
    congr 1

/-- Naturality of the Kummer class along `scMapI`: `e_n ∘ i = 2 ∘ e_{n+1}`. -/
lemma kummerClass_torsI (n : ℕ) :
    (kummerClass E ρ hρ n).comp (Ext.mk₀ (torsI E ρ hρ n)) (add_zero 1) =
      (Ext.mk₀ (mulMap E ρ hρ 1)).comp (kummerClass E ρ hρ (n + 1)) (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality (kummerSC_shortExact E ρ hρ n)
    (kummerSC_shortExact E ρ hρ (n + 1)) (scMapI E ρ hρ n)

/-- Naturality of the Kummer class along `scMapU`: `e_{n+1} ∘ 2 = e_n`. -/
lemma kummerClass_torsU (n : ℕ) :
    (kummerClass E ρ hρ (n + 1)).comp (Ext.mk₀ (torsU E ρ hρ n)) (add_zero 1) =
      (Ext.mk₀ (𝟙 (ptsMod E ρ hρ))).comp (kummerClass E ρ hρ n) (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality (kummerSC_shortExact E ρ hρ (n + 1))
    (kummerSC_shortExact E ρ hρ n) (scMapU E ρ hρ n)

/-- **`iₓ δₙ(P) = δₙ₊₁(2P)`** (naturality of the extension class along `scMapI`). -/
theorem kummerMap_torsI (n : ℕ) (f : trivialZDisc H ⟶ ptsMod E ρ hρ) :
    extMap (trivialZDisc H) 1 (torsI E ρ hρ n) (kummerMap E ρ hρ n f) =
      kummerMap E ρ hρ (n + 1) (f ≫ mulMap E ρ hρ 1) := by
  rw [extMap_apply, kummerMap_apply, kummerMap_apply, Ext.comp_assoc_of_third_deg_zero,
    kummerClass_torsI, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- **`uₓ δₙ₊₁(P) = δₙ(P)`** (naturality of the extension class along `scMapU`). -/
theorem kummerMap_torsU (n : ℕ) (f : trivialZDisc H ⟶ ptsMod E ρ hρ) :
    extMap (trivialZDisc H) 1 (torsU E ρ hρ n) (kummerMap E ρ hρ (n + 1) f) =
      kummerMap E ρ hρ n f := by
  rw [extMap_apply, kummerMap_apply, kummerMap_apply, Ext.comp_assoc_of_third_deg_zero,
    kummerClass_torsU, Ext.mk₀_id_comp]

end Kummer

/-! ## Comparison with the global tower and the Kummer images -/

section Compare

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) {F Ω : Type} [Field F] [CharZero F] [Field Ω]
  [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ρ : H →* (Ω ≃ₐ[F] Ω))
  (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z : Set (Ω ≃ₐ[F] Ω))))
  (φ : H →ₜ* GS S) (hφ : ∀ h, φ h = locMapGen F Ω S (ρ h))

/-- The embedding `K_S ⊆ ℚ̄ → Ω` (through `qbarEmb Ω`). -/
def ksToΩ : KS S →ₐ[ℚ] Ω := (qbarEmb Ω).comp (KS S).val

omit [IsTopologicalGroup H] in
include hφ in
lemma ksToΩ_apply_smul (h : H) (z : KS S) : ksToΩ S ((φ h) z) = ρ h (ksToΩ S z) := by
  change qbarEmb Ω (((φ h) z : KS S) : Qbar) = ρ h (qbarEmb Ω (z : Qbar))
  rw [hφ]
  exact qbarEmb_locMapGen F Ω S (ρ h) z

/-- The induced map `E(K_S) → E(Ω)`. -/
def ptCompare : ellPoints E (KS S) →+ ellPoints E Ω :=
  WeierstrassCurve.Affine.Point.map (W' := E) (ksToΩ S)

lemma ptCompare_injective : Function.Injective (ptCompare S E (Ω := Ω)) :=
  WeierstrassCurve.Affine.Point.map_injective _

omit [IsTopologicalGroup H] in
include hφ in
/-- **Equivariance**: `E(K_S) → E(Ω)` intertwines `φ h` and `ρ h`. -/
lemma ptCompare_smul (h : H) (P : ellPoints E (KS S)) :
    ptCompare S E (ellPointMap E (KS S) (φ h) P) = galPt E (ρ h) (ptCompare S E P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨ksToΩ_apply_smul S ρ φ hφ h x, ksToΩ_apply_smul S ρ φ hφ h y⟩

lemma ptCompare_mem_torsion (n : ℕ) (P : ellTorsion E (KS S) n) :
    ptCompare S E (P : ellPoints E (KS S)) ∈ ellTorsion E Ω n := by
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2,
    map_zero]

/-- The map `E[2ⁿ](K_S) → E[2ⁿ](Ω)`. -/
def torsCompareHom (n : ℕ) : ellTorsion E (KS S) n →+ ellTorsion E Ω n where
  toFun P := ⟨ptCompare S E P, ptCompare_mem_torsion S E n P⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma torsCompareHom_injective (n : ℕ) :
    Function.Injective (torsCompareHom S E (Ω := Ω) n) :=
  fun _ _ h => Subtype.ext (ptCompare_injective S E (congrArg Subtype.val h))

/-- **The comparison morphism** `φ^* E[2ⁿ](K_S) ⟶ E[2ⁿ](Ω)` of discrete `H`-modules. -/
def torsCompare (n : ℕ) : (pullbackDisc φ).obj (towerA S E n) ⟶ torsMod E ρ hρ n :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (torsCompareHom S E n)
      comm := fun h => by
        ext (P : ellTorsion E (KS S) n)
        exact Subtype.ext (ptCompare_smul S E ρ φ hφ h P) }

lemma torsCompare_apply (n : ℕ) (P : ellTorsion E (KS S) n) :
    (torsCompare S E ρ hρ φ hφ n).hom.hom.hom P = torsCompareHom S E n P := rfl

/-- The comparison intertwines the inclusions `towerI` and `torsI`. -/
lemma torsCompare_towerI (n : ℕ) :
    (pullbackDisc φ).map (towerI S E n) ≫ torsCompare S E ρ hρ φ hφ (n + 1) =
      torsCompare S E ρ hρ φ hφ n ≫ torsI E ρ hρ n :=
  DiscMod.hom_ext fun _ => rfl

/-- The comparison intertwines multiplication by `2`, `towerU` and `torsU`. -/
lemma torsCompare_towerU (n : ℕ) :
    (pullbackDisc φ).map (towerU S E n) ≫ torsCompare S E ρ hρ φ hφ n =
      torsCompare S E ρ hρ φ hφ (n + 1) ≫ torsU E ρ hρ n :=
  DiscMod.hom_ext fun (P : ellTorsion E (KS S) (n + 1)) =>
    Subtype.ext (map_zsmul (ptCompare S E) 2 (P : ellPoints E (KS S)))

section Iso

variable [E.IsElliptic] (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)

/-- `#E[2ⁿ](Ω) = 4ⁿ` for `Ω` algebraically closed of characteristic `0`. -/
lemma natCard_torsΩ (n : ℕ) : Nat.card (ellTorsion E Ω n) = 4 ^ n := by
  obtain ⟨e⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
    (K := Ω) E (n := 2 ^ n) (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero))
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, ← mul_pow]
  norm_num

include hM hW h2 hgood in
/-- **`E[2ⁿ](K_S) → E[2ⁿ](Ω)` is bijective**: injective, and both sides have `4ⁿ` elements
(the left one by Milne's Proposition 8.1, `natCard_towerA`). -/
lemma torsCompareHom_bijective (n : ℕ) : Function.Bijective (torsCompareHom S E (Ω := Ω) n) := by
  have : Finite (ellTorsion E Ω n) := Nat.finite_of_card_ne_zero (by
    rw [natCard_torsΩ]
    positivity)
  refine (torsCompareHom_injective S E n).bijective_of_nat_card_le ?_
  rw [natCard_torsΩ]
  exact (natCard_towerA S E hM W hW h2 hgood n).ge

/-- **`φ^* E[2ⁿ](K_S) ≅ E[2ⁿ](Ω)`** as discrete `H`-modules (Milne hypotheses). -/
def towerIso (n : ℕ) : (pullbackDisc φ).obj (towerA S E n) ≅ torsMod E ρ hρ n :=
  ObjectProperty.isoMk _ (Action.mkIso (M := ((pullbackDisc φ).obj (towerA S E n)).obj)
    (N := (torsMod E ρ hρ n).obj)
    (AddEquiv.ofBijective (torsCompareHom S E n)
      (torsCompareHom_bijective S E hM W hW h2 hgood n)).toAddCommGrpIso (fun h => by
        ext (P : ellTorsion E (KS S) n)
        exact Subtype.ext (ptCompare_smul S E ρ φ hφ h P)))

lemma towerIso_hom (n : ℕ) :
    (towerIso S E ρ hρ φ hφ hM W hW h2 hgood n).hom = torsCompare S E ρ hρ φ hφ n :=
  DiscMod.hom_ext fun _ => rfl

end Iso

variable [E.IsElliptic] [HasExt.{0} (DiscMod H)]

/-- **The Kummer image** in `H¹(H, φ^* E[2ⁿ](K_S))`: the classes whose image in
`H¹(H, E[2ⁿ](Ω))` lies in `δₙ(E(Ω)^H)`. Under the Milne hypotheses this is the transport of
`δₙ(E(Ω)^H)` along `towerIso` (`kummerImageGen_eq_map`). -/
def kummerImageGen (n : ℕ) :
    AddSubgroup (Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj (towerA S E n)) 1) :=
  (kummerRange E ρ hρ n).comap (extMap (trivialZDisc H) 1 (torsCompare S E ρ hρ φ hφ n))

/-- **The Kummer image is the transport of `δₙ(E(Ω)^H)` along `towerIso`.** -/
theorem kummerImageGen_eq_map (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    kummerImageGen S E ρ hρ φ hφ n = (kummerRange E ρ hρ n).map
      (extMap (trivialZDisc H) 1 (towerIso S E ρ hρ φ hφ hM W hW h2 hgood n).inv) := by
  set e := towerIso S E ρ hρ φ hφ hM W hW h2 hgood n
  have he : e.hom = torsCompare S E ρ hρ φ hφ n := towerIso_hom S E ρ hρ φ hφ hM W hW h2 hgood n
  ext x
  constructor
  · intro hx
    refine ⟨extMap (trivialZDisc H) 1 e.hom x, by rw [he]; exact hx, ?_⟩
    rw [← extMap_comp, e.hom_inv_id, extMap_id]
  · rintro ⟨y, hy, rfl⟩
    change extMap (trivialZDisc H) 1 (torsCompare S E ρ hρ φ hφ n)
      (extMap (trivialZDisc H) 1 e.inv y) ∈ kummerRange E ρ hρ n
    rw [← he, ← extMap_comp, e.inv_hom_id, extMap_id]
    exact hy

/-- **`towerI`ₓ maps the Kummer image at level `n` into the one at level `n+1`**
(from `δₙ₊₁(2P) = iₓ δₙ(P)`). -/
theorem kummerImageGen_towerI (n : ℕ) (x : Ext.{0} (trivialZDisc H)
    ((pullbackDisc φ).obj (towerA S E n)) 1) (hx : x ∈ kummerImageGen S E ρ hρ φ hφ n) :
    extMap (trivialZDisc H) 1 ((pullbackDisc φ).map (towerI S E n)) x ∈
      kummerImageGen S E ρ hρ φ hφ (n + 1) := by
  obtain ⟨f, hf⟩ := hx
  refine ⟨f ≫ mulMap E ρ hρ 1, ?_⟩
  rw [← extMap_comp, torsCompare_towerI, extMap_comp, ← kummerMap_torsI]
  exact congrArg _ hf

/-- **`towerU`ₓ maps the Kummer image at level `n+1` into the one at level `n`**
(from `uₓ δₙ₊₁(P) = δₙ(P)`). -/
theorem kummerImageGen_towerU (n : ℕ) (x : Ext.{0} (trivialZDisc H)
    ((pullbackDisc φ).obj (towerA S E (n + 1))) 1)
    (hx : x ∈ kummerImageGen S E ρ hρ φ hφ (n + 1)) :
    extMap (trivialZDisc H) 1 ((pullbackDisc φ).map (towerU S E n)) x ∈
      kummerImageGen S E ρ hρ φ hφ n := by
  obtain ⟨f, hf⟩ := hx
  refine ⟨f, ?_⟩
  rw [← extMap_comp, torsCompare_towerU, extMap_comp, ← kummerMap_torsU]
  exact congrArg _ hf

end Compare

/-! ## The places of `S` -/

section Places

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- Stabilizers in `G_p = Gal(ℚ̄_p/ℚ_p)` are open (`ℚ̄_p/ℚ_p` is algebraic). -/
lemma isOpen_stab_finite (v : placesS S) (z : Ωp v.1) :
    IsOpen ((MonoidHom.id (GvS S v)) ⁻¹'
      (MulAction.stabilizer (Ωp v.1 ≃ₐ[ℚ_[v.1]] Ωp v.1) z : Set (Ωp v.1 ≃ₐ[ℚ_[v.1]] Ωp v.1))) :=
  (stabilizer_isOpen_of_isIntegral (K := ℚ_[v.1]) z).preimage continuous_id

/-- **The Kummer image at a finite place** `v = p ∈ S`:
`kummerImage S E v n ⊆ H¹(G_p, E[2ⁿ](K_S))`, the classes mapping into `δₙ(E(ℚ̄_p)^{G_p})` in
`H¹(G_p, E[2ⁿ](ℚ̄_p))`. -/
def kummerImage (v : placesS S) (n : ℕ) :
    AddSubgroup (Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1) :=
  kummerImageGen S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v) (fun _ => rfl) n

/-- `Gal(ℂ/ℝ) ≃ HrealS S` when `2 ∈ S`. -/
def hrealEquiv (h2 : 2 ∈ S) : GR ≃* HrealS S := MonoidHom.ofInjective (locMapR_injective S h2)

/-- The action of the real decomposition group on `ℂ`, through `HrealS S ≃ Gal(ℂ/ℝ)`. -/
def ρR (h2 : 2 ∈ S) : HrealS S →* GR := (hrealEquiv S h2).symm.toMonoidHom

lemma isOpen_stab_real (h2 : 2 ∈ S) (z : ℂ) :
    IsOpen ((ρR S h2) ⁻¹' (MulAction.stabilizer GR z : Set GR)) := isOpen_discrete _

lemma subgroupIncl_hrealS (h2 : 2 ∈ S) (h : HrealS S) :
    subgroupIncl (HrealS S) h = locMapGen ℝ ℂ S (ρR S h2 h) := by
  have := MonoidHom.ofInjective_apply (locMapR_injective S h2) (x := (hrealEquiv S h2).symm h)
  change ((hrealEquiv S h2 ((hrealEquiv S h2).symm h) : HrealS S) : GS S) = _ at this
  rw [MulEquiv.apply_symm_apply] at this
  exact this

/-- **The Kummer image at the real place**: `kummerImageR S h2 E n ⊆ H¹(G_ℝ, E[2ⁿ](K_S))`,
`G_ℝ = HrealS S ≅ Gal(ℂ/ℝ)`, the classes mapping into `δₙ(E(ℝ))` in `H¹(G_ℝ, E[2ⁿ](ℂ))`. -/
def kummerImageR (h2 : 2 ∈ S) (n : ℕ) :
    AddSubgroup (Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1) :=
  kummerImageGen S E (ρR S h2) (isOpen_stab_real S h2) (subgroupIncl (HrealS S))
    (subgroupIncl_hrealS S h2) n

/-- `towerI`ₓ preserves the Kummer images at a finite place. -/
theorem kummerImage_towerI (v : placesS S) (n : ℕ) (x) (hx : x ∈ kummerImage S E v n) :
    extMap (trivialZDisc (GvS S v)) 1 ((pullbackDisc (φvS S v)).map (towerI S E n)) x ∈
      kummerImage S E v (n + 1) :=
  kummerImageGen_towerI S E _ _ _ _ n x hx

/-- `towerU`ₓ preserves the Kummer images at a finite place. -/
theorem kummerImage_towerU (v : placesS S) (n : ℕ) (x) (hx : x ∈ kummerImage S E v (n + 1)) :
    extMap (trivialZDisc (GvS S v)) 1 ((pullbackDisc (φvS S v)).map (towerU S E n)) x ∈
      kummerImage S E v n :=
  kummerImageGen_towerU S E _ _ _ _ n x hx

/-- `towerI`ₓ preserves the Kummer images at the real place. -/
theorem kummerImageR_towerI (h2 : 2 ∈ S) (n : ℕ) (x) (hx : x ∈ kummerImageR S E h2 n) :
    extMap (trivialZDisc (HrealS S)) 1
      ((pullbackDisc (subgroupIncl (HrealS S))).map (towerI S E n)) x ∈
      kummerImageR S E h2 (n + 1) :=
  kummerImageGen_towerI S E _ _ _ _ n x hx

/-- `towerU`ₓ preserves the Kummer images at the real place. -/
theorem kummerImageR_towerU (h2 : 2 ∈ S) (n : ℕ) (x) (hx : x ∈ kummerImageR S E h2 (n + 1)) :
    extMap (trivialZDisc (HrealS S)) 1
      ((pullbackDisc (subgroupIncl (HrealS S))).map (towerU S E n)) x ∈
      kummerImageR S E h2 n :=
  kummerImageGen_towerU S E _ _ _ _ n x hx

end Places

/-! ## Weil pairings along the tower and the local conditions -/

section Conds

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- A Weil pairing on `A n = E[2ⁿ](K_S)` given explicitly: a bijective, Galois-equivariant
`A n → Hom(A n, μ)` (the data behind `WeilPairing (towerA S E n) (μS S)`). -/
abbrev WeilPairingData (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) : Type :=
  {e : (towerA S E n).obj.V →+ ((towerA S E n).obj.V →+ (μS S).obj.V) //
    Function.Bijective e ∧ ∀ (g : GS S) (x y : (towerA S E n).obj.V),
      e (((towerA S E n).obj.ρ g).asHom.hom x) (((towerA S E n).obj.ρ g).asHom.hom y) =
        ((μS S).obj.ρ g).asHom.hom (e x y)}

/-- The `WeilPairing` statement of explicit data. -/
theorem WeilPairingData.weilPairing {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic] {n : ℕ}
    (ep : WeilPairingData S E n) : WeilPairing (towerA S E n) (μS S) := ⟨ep.1, ep.2⟩

/-- **The Weil isomorphism** `wₙ : A n ≅ A n ^D = Hom(A n, μ)` of a Weil pairing on
`A n = E[2ⁿ](K_S)` (for an explicit family of Weil pairings `eₙ`; `wₙ P = eₙ(P, ·)`). -/
def weilIsoS (ep : ∀ n, WeilPairingData S E n) (n : ℕ) :
    towerA S E n ≅ dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S) :=
  weilIso (towerA_isFinTwo S E n).1 (ep n).1 (ep n).2.1 (ep n).2.2

variable (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-- **Compatibility of the Weil pairings with the tower** (explicit hypothesis):
`uDₙ ∘ wₙ = wₙ₊₁ ∘ towerIₙ` as maps `A n ⟶ A (n+1) ^D`, where `uDₙ` is precomposition with
`towerUₙ` (multiplication by `2`). Pointwise (`weilTowerCompat_iff`):
`e_{2^{n+1}}(i P, Q) = e_{2ⁿ}(P, 2Q)` for `P ∈ E[2ⁿ]`, `Q ∈ E[2ⁿ⁺¹]`. This is a hypothesis
on the given family of pairings; it is derived (`weilTowerCompat_of_levelCompat`) from the
level compatibility `WeilLevelCompat`, which is Milne, "Abelian Varieties", Lemma 16.1. -/
def WeilTowerCompat (ep : ∀ n, WeilPairingData S E n) : Prop :=
  ∀ n, (weilIsoS S E ep n).hom ≫ (gsTowerS S E invv invR).uD n =
    towerI S E n ≫ (weilIsoS S E ep (n + 1)).hom

/-- The compatibility `WeilTowerCompat` in terms of the pairings:
`e_{n+1}(i P, Q) = e_n(P, 2Q)`. -/
theorem weilTowerCompat_iff (ep : ∀ n, WeilPairingData S E n) :
    WeilTowerCompat S E invv invR ep ↔ ∀ n (P : (towerA S E n).obj.V)
      (Q : (towerA S E (n + 1)).obj.V),
      (ep (n + 1)).1 ((towerI S E n).hom.hom.hom P) Q =
        (ep n).1 P ((towerU S E n).hom.hom.hom Q) := by
  constructor
  · intro h n P Q
    have := congrArg (fun f : towerA S E n ⟶ (gsTowerS S E invv invR).AD (n + 1) =>
      ihomEv (f.hom.hom.hom P) Q) (h n)
    exact this.symm
  · intro h n
    refine DiscMod.hom_ext fun P => ihom_ext fun Q => ?_
    exact (h n P Q).symm

/-- `wₙ` on `H¹` at a finite place: `H¹(G_p, A n) → H¹(G_p, A n ^D)`. -/
def wLoc (ep : ∀ n, WeilPairingData S E n) (v : placesS S) (n : ℕ) :
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1 →+
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj
        (dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S))) 1 :=
  extMap (trivialZDisc (GvS S v)) 1 ((pullbackDisc (φvS S v)).map (weilIsoS S E ep n).hom)

/-- `wₙ` on `H¹` at the real place. -/
def wR (ep : ∀ n, WeilPairingData S E n) (n : ℕ) :
    Ext.{0} (trivialZDisc (HrealS S)) ((pullbackDisc (subgroupIncl (HrealS S))).obj
        (towerA S E n)) 1 →+
      Ext.{0} (trivialZDisc (HrealS S)) ((pullbackDisc (subgroupIncl (HrealS S))).obj
        (dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S))) 1 :=
  extMap (trivialZDisc (HrealS S)) 1
    ((pullbackDisc (subgroupIncl (HrealS S))).map (weilIsoS S E ep n).hom)

/-- A commutative square of morphisms induces a commutative square on `Ext`. -/
lemma extMap_square {C : Type*} [Category C] [Abelian C] [HasExt C] {X A B B' T : C} {n : ℕ}
    (x : Ext X A n) {f : A ⟶ B} {g : B ⟶ T} {f' : A ⟶ B'} {g' : B' ⟶ T} (h : f ≫ g = f' ≫ g') :
    extMap X n g (extMap X n f x) = extMap X n g' (extMap X n f' x) := by
  rw [← extMap_comp, h, extMap_comp]

/-- **The Kummer local conditions** `Lₙ ⊆ P¹(A n ^D)`: at each finite place the image of the
Kummer image under `wₙ`, and at the real place likewise. Compatibility with the transitions
comes from `towerI`ₓ (Kummer images, `kummerImage_towerI`) and `WeilTowerCompat`. -/
def kummerConds (h2 : 2 ∈ S) (ep : ∀ n, WeilPairingData S E n)
    (hWc : WeilTowerCompat S E invv invR ep) : (gsTowerS S E invv invR).LocalConds where
  L n := AddSubgroup.prod
    (AddSubgroup.pi Set.univ fun v => (kummerImage S E v n).map (wLoc S E ep v n))
    ((kummerImageR S E h2 n).map (wR S E ep n))
  compat n y hy := by
    obtain ⟨hy1, hy2⟩ := AddSubgroup.mem_prod.mp hy
    refine AddSubgroup.mem_prod.mpr ⟨fun (v : placesS S) _ => ?_, ?_⟩
    · obtain ⟨x, hx, hxy⟩ := hy1 v (Set.mem_univ v)
      refine ⟨_, kummerImage_towerI S E v n x hx, ?_⟩
      have e3 : (pullbackDisc (φvS S v)).map (towerI S E n) ≫
          (pullbackDisc (φvS S v)).map (weilIsoS S E ep (n + 1)).hom =
          (pullbackDisc (φvS S v)).map (weilIsoS S E ep n).hom ≫
            (pullbackDisc (φvS S v)).map ((gsTowerS S E invv invR).uD n) :=
        ((pullbackDisc (φvS S v)).map_comp _ _).symm.trans
          ((congrArg (pullbackDisc (φvS S v)).map (hWc n).symm).trans
            ((pullbackDisc (φvS S v)).map_comp _ _))
      exact (extMap_square x e3).trans
        (congrArg (extMap (trivialZDisc (GvS S v)) 1
          ((pullbackDisc (φvS S v)).map ((gsTowerS S E invv invR).uD n)) :
            Ext.{0} _ _ 1 → Ext.{0} _ _ 1) hxy)
    · obtain ⟨x, hx, hxy⟩ := hy2
      refine ⟨_, kummerImageR_towerI S E h2 n x hx, ?_⟩
      have e3 : (pullbackDisc (subgroupIncl (HrealS S))).map (towerI S E n) ≫
          (pullbackDisc (subgroupIncl (HrealS S))).map (weilIsoS S E ep (n + 1)).hom =
          (pullbackDisc (subgroupIncl (HrealS S))).map (weilIsoS S E ep n).hom ≫
            (pullbackDisc (subgroupIncl (HrealS S))).map ((gsTowerS S E invv invR).uD n) :=
        ((pullbackDisc (subgroupIncl (HrealS S))).map_comp _ _).symm.trans
          ((congrArg (pullbackDisc (subgroupIncl (HrealS S))).map (hWc n).symm).trans
            ((pullbackDisc (subgroupIncl (HrealS S))).map_comp _ _))
      exact (extMap_square x e3).trans
        (congrArg (extMap (trivialZDisc (HrealS S)) 1
          ((pullbackDisc (subgroupIncl (HrealS S))).map ((gsTowerS S E invv invR).uD n)) :
            Ext.{0} _ _ 1 → Ext.{0} _ _ 1) hxy)

end Conds

/-! ## The Kummer leaf: self-annihilation under the Weil cup product -/

section PullbackIhom

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The pullback of a finitely generated module is finitely generated (same group). -/
instance pullbackDisc_moduleFinite (φ : H →ₜ* G) (X : DiscMod G) [hX : Module.Finite ℤ X.obj.V] :
    Module.Finite ℤ ((pullbackDisc φ).obj X).obj.V := hX

/-- **`φ^* Hom(X, M) ≅ Hom(φ^* X, φ^* M)`**: the identity of `Hom_ℤ(X, M)`, equivariant since
`φ(h⁻¹) = φ(h)⁻¹`. -/
def ihomPullbackIso (φ : H →ₜ* G) (X M : DiscMod G) [Module.Finite ℤ X.obj.V] :
    (pullbackDisc φ).obj (ihomObj X M) ≅ ihomObj ((pullbackDisc φ).obj X) ((pullbackDisc φ).obj M) :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun h => by
    ext (f : X.obj.V →ₗ[ℤ] M.obj.V)
    apply ihom_ext
    intro x
    change (M.obj.ρ (φ h)).asHom.hom (f ((X.obj.ρ ((φ h)⁻¹)).asHom.hom x)) =
      (M.obj.ρ (φ h)).asHom.hom (f ((X.obj.ρ (φ h⁻¹)).asHom.hom x))
    rw [map_inv φ h]))

end PullbackIhom

section Leaf

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- `E[2ⁿ](K_S)` is finitely generated over `ℤ` (it is finite). -/
instance towerA_moduleFinite (n : ℕ) : Module.Finite ℤ (towerA S E n).obj.V :=
  haveI := (towerA_isFinTwo S E n).1
  Module.Finite.of_finite

/-- **The Weil cup product at a finite place**
`H¹(G_p, A n) × H¹(G_p, A n) → H²(G_p, μ)`, `(x, y) ↦ x ∪_{eₙ} y = pair₁₁(x, wₙ y)`
(cup product into `A n ⊗ Hom(A n, μ)` followed by evaluation). -/
def weilCupLoc (ep : ∀ n, WeilPairingData S E n) (v : placesS S) (n : ℕ)
    (x y : Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1) :
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 :=
  pair₁₁ ((pullbackDisc (φvS S v)).obj (μS S)) x
    (extMap (trivialZDisc (GvS S v)) 1 (ihomPullbackIso (φvS S v) (towerA S E n) (μS S)).hom
      (wLoc S E ep v n y))

/-- **The Weil cup product at the real place** `H¹(G_ℝ, A n) × H¹(G_ℝ, A n) → H²(G_ℝ, μ)`. -/
def weilCupR (ep : ∀ n, WeilPairingData S E n) (n : ℕ)
    (x y : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1) :
    Ext.{0} (trivialZDisc (HrealS S)) ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 :=
  pair₁₁ ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) x
    (extMap (trivialZDisc (HrealS S)) 1
      (ihomPullbackIso (subgroupIncl (HrealS S)) (towerA S E n) (μS S)).hom (wR S E ep n y))

/-- **The Kummer leaf (literature statement, consumed as a hypothesis; not proved here).**
For every place `v` of `S` (finite or real) and every `n`, the Kummer image `W = kummerImage n v`
in `H¹(k_v, E[2ⁿ])` equals its own annihilator for the pairing
`(x, y) ↦ inv_v(x ∪_{e_{2ⁿ}} y) = inv_v(pair₁₁(x, wₙ y))` (the Weil-pairing cup product
followed by the local invariant).

Source: B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
J. Amer. Math. Soc. 25 (2012), no. 1, 245–269, Proposition 4.11: "Let k_v be a local field.
In (3) for k_v, the group W ≃ Â(k_v)/λA(k_v) is a compact open maximal isotropic subgroup of
(H¹(k_v, A[λ]), q_v), which is therefore weakly metabolic." Definition (§2.1, p. 5): "Call W a
maximal isotropic subgroup of (V, Q) if W^⊥ = W and Q|_W = 0", where `W^⊥` is taken for the
associated pairing. By Corollary 4.7 (p. 16) the associated pairing is `−x ∪_{e_λ} y`, and by
Remark 4.3 elliptic curves with `λ = n` (here `n = 2ⁿ`, `Â = A = E`, the Kummer sequence of
multiplication by `2ⁿ`, whose image `E(k_v)/2ⁿE(k_v)` is `δₙ(E(k_v))`) are covered.

This leaf records only `W^⊥ = W`; it drops the printed condition `Q|_W = 0`, so it is WEAKER
than the printed statement. The sign step (`W^⊥` is the same for a pairing and for its
negative, so `−x ∪ y` may be replaced by `x ∪ y`) is ours, and trivial. Access caveat: the
statement was read from the authors' final manuscript; the printed JAMS pages were not read,
and the page numbers above are the manuscript's.

At the real place the same form is used, `H¹` being Tate cohomology of `Gal(ℂ/ℝ)` (equal to
ordinary `H¹` in degree `1`); see also Milne, *Arithmetic Duality Theorems*, I Remark 3.7
(p. 46). -/
def KummerSelfAnnihilating (h2 : 2 ∈ S) (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) : Prop :=
  (∀ (v : placesS S) (n : ℕ), (kummerImage S E v n : Set _) =
      {x | ∀ y ∈ kummerImage S E v n, invv v (weilCupLoc S E ep v n x y) = 0}) ∧
    ∀ n : ℕ, (kummerImageR S E h2 n : Set _) =
      {x | ∀ y ∈ kummerImageR S E h2 n, invR (weilCupR S E ep n x y) = 0}

end Leaf

end ZInQ.Contrib.GaloisPT
