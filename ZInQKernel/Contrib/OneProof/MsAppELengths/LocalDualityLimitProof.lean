import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralSequences
import ZInQKernel.Contrib.OneProof.MsAppELengths.LocalDualityLength

/-!
# Local duality at the limit, from finite-level duality and the Weil pairing

Manuscript App. E, (K2) paragraph 8 (tex 7277–7300, 7344–7354) and (E.6) (tex 7634–7636):
`H²(ℚ_v, T) ≅ H⁰(ℚ_v, D)^∨` for `T = T₂(E^h)`, `D = E^h[2^∞]`, obtained from local duality at each
precision `E^h[2^i]`, the Weil pairing `E[2^i] ≅ Hom(E[2^i], μ_{2^i})`, and the limit over `i`.

## Inputs
* `LocalDualityData v` — the printed leaf `MilneADTI23` (Milne, *Arithmetic Duality Theorems*,
  2nd ed. (2006), Ch. I, Cor. 2.3, p. 28, READ), applied to the central modules
  `M_i = M_{2,i}` of the constituent tower with `G_v` acting through `locMap`
  (`CentralLocMod`).
* `WeilColim` — the printed leaf `WeilPairingPrint` (Silverman, *The Arithmetic of Elliptic
  Curves*, 2nd ed., GTM 106 (2009), Ch. III, §8, Prop. 8.1, UNREAD), stated on the genuine
  objects as the smallest statement used: injective maps `w_i : H⁰(G_v, M_i^D) → H⁰(ℚ_v, D)`,
  compatible with the dual precision transitions and jointly exhausting `H⁰(ℚ_v, D)`.

## Proved
* `limDualEquiv` — the abstract limit argument: for finite `A_i` with natural dualities
  `A_i ≃ H_i^∨` and an exhausting increasing family `A_i ↪ Y`, `lim_i H_i ≃ Y^∨`;
* `localDualityLimit_of_weil` — `LocalDualityLimit E fam hN x v` from `LocalDualityData v` and
  `WeilColim E fam hN x v` (with `E[2^∞] ⊆ E(ℚ_S)`, which makes each `M_i` finite);
* `localDualityLimit_of_prints` — the same from the two printed Props;
* `length_HLoc_eq'` — `ℓ H²(ℚ_v, T) = g_v`, given in addition finiteness of `E^h(ℚ_v)[2^∞]`.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even ZInQ.Manuscript.AppEK1

/-! ### The evaluation map of a duality between finite groups -/

section Eval

variable {A' H' : Type} [AddCommGroup A'] [AddCommGroup H']

/-- The evaluation map `H' → A'^∨`, `c ↦ (φ ↦ e(φ)(c))`, of a duality `e : A' ≃ H'^∨`. -/
def ldlEvalDual (e : A' ≃+ CharacterModule H') : H' →+ CharacterModule A' :=
  (CharacterModule.dual e.toAddMonoidHom.toIntLinearMap).toAddMonoidHom.comp evalChar

theorem ldlEvalDual_apply (e : A' ≃+ CharacterModule H') (c : H') (φ : A') :
    ldlEvalDual e c φ = e φ c :=
  rfl

theorem ldlEvalDual_injective (e : A' ≃+ CharacterModule H') : Function.Injective (ldlEvalDual e) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  refine CharacterModule.eq_zero_of_character_apply fun χ => ?_
  obtain ⟨φ, rfl⟩ := e.surjective χ
  have h := congrArg (fun ψ : CharacterModule A' => ψ φ) hc
  exact h

/-- **For finite `A'`, the evaluation map `H' → A'^∨` is bijective.** PROVED. -/
theorem evalDual_bijective [Finite A'] (e : A' ≃+ CharacterModule H') :
    Function.Bijective (ldlEvalDual e) := by
  have : Finite (CharacterModule H') := Finite.of_equiv _ e.toEquiv
  have : Finite H' := finite_of_characterModule
  refine (ldlEvalDual_injective e).bijective_of_nat_card_le (le_of_eq ?_)
  rw [card_characterModule, Nat.card_congr e.toEquiv, card_characterModule]

/-- The evaluation isomorphism `H' ≃ A'^∨` for finite `A'`. -/
def evalEquiv [Finite A'] (e : A' ≃+ CharacterModule H') : H' ≃+ CharacterModule A' :=
  AddEquiv.ofBijective (ldlEvalDual e) (evalDual_bijective e)

theorem evalEquiv_apply [Finite A'] (e : A' ≃+ CharacterModule H') (c : H') (φ : A') :
    evalEquiv e c φ = e φ c :=
  rfl

end Eval

/-! ### The abstract limit argument -/

section Abstract

variable {A H : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (H i)]
  {t : ∀ i, A i →+ A (i + 1)} {Y : Type} [AddCommGroup Y] {w : ∀ i, A i →+ Y}

/-- Pushing an element up the family preserves its image in `Y` and the value of a compatible
family of characters. -/
theorem push_compat (hwt : ∀ i φ, w (i + 1) (t i φ) = w i φ)
    {χ : ∀ i, CharacterModule (A i)} (hχ : ∀ i φ, χ (i + 1) (t i φ) = χ i φ)
    {i j : ℕ} (hij : i ≤ j) (φ : A i) : ∃ ψ : A j, w j ψ = w i φ ∧ χ j ψ = χ i φ := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨φ, rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    exact ⟨t n ψ, by rw [hwt, h1], by rw [hχ, h2]⟩

/-- A compatible family of characters takes the same value on two representatives of one
element of `Y`. -/
theorem agree_compat (hw : ∀ i, Function.Injective (w i))
    (hwt : ∀ i φ, w (i + 1) (t i φ) = w i φ)
    {χ : ∀ i, CharacterModule (A i)} (hχ : ∀ i φ, χ (i + 1) (t i φ) = χ i φ)
    {i j : ℕ} {φ : A i} {ψ : A j} (h : w i φ = w j ψ) : χ i φ = χ j ψ := by
  obtain ⟨a, ha1, ha2⟩ := push_compat hwt hχ (le_max_left i j) φ
  obtain ⟨b, hb1, hb2⟩ := push_compat hwt hχ (le_max_right i j) ψ
  have hab : a = b := hw _ (by rw [ha1, hb1, h])
  rw [← ha2, ← hb2, hab]

/-- The level of a chosen representative. -/
def repIdx (hex : ∀ y : Y, ∃ i, ∃ φ : A i, w i φ = y) (y : Y) : ℕ := Classical.choose (hex y)

/-- A chosen representative. -/
def rep (hex : ∀ y : Y, ∃ i, ∃ φ : A i, w i φ = y) (y : Y) : A (repIdx hex y) :=
  Classical.choose (Classical.choose_spec (hex y))

theorem rep_spec (hex : ∀ y : Y, ∃ i, ∃ φ : A i, w i φ = y) (y : Y) :
    w (repIdx hex y) (rep hex y) = y :=
  Classical.choose_spec (Classical.choose_spec (hex y))

/-- The homomorphism `Y → ℚ/ℤ` defined by a compatible family of characters of the `A_i`. -/
def limCharHom (hex : ∀ y : Y, ∃ i, ∃ φ : A i, w i φ = y) (hw : ∀ i, Function.Injective (w i))
    (hwt : ∀ i φ, w (i + 1) (t i φ) = w i φ)
    (χ : ∀ i, CharacterModule (A i)) (hχ : ∀ i φ, χ (i + 1) (t i φ) = χ i φ) :
    Y →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk' (fun y => χ (repIdx hex y) (rep hex y)) (fun y z => by
    obtain ⟨a, ha1, ha2⟩ :=
      push_compat hwt hχ (le_max_left (repIdx hex y) (repIdx hex z)) (rep hex y)
    obtain ⟨b, hb1, hb2⟩ :=
      push_compat hwt hχ (le_max_right (repIdx hex y) (repIdx hex z)) (rep hex z)
    have h : w (repIdx hex (y + z)) (rep hex (y + z)) =
        w (max (repIdx hex y) (repIdx hex z)) (a + b) := by
      rw [rep_spec, map_add, ha1, hb1, rep_spec, rep_spec]
    rw [agree_compat hw hwt hχ h, map_add, ha2, hb2])

/-- The character of `Y` defined by a compatible family of characters of the `A_i`. -/
def limChar (hex : ∀ y : Y, ∃ i, ∃ φ : A i, w i φ = y) (hw : ∀ i, Function.Injective (w i))
    (hwt : ∀ i φ, w (i + 1) (t i φ) = w i φ)
    (χ : ∀ i, CharacterModule (A i)) (hχ : ∀ i φ, χ (i + 1) (t i φ) = χ i φ) :
    CharacterModule Y :=
  limCharHom hex hw hwt χ hχ

theorem limChar_apply (hex : ∀ y : Y, ∃ i, ∃ φ : A i, w i φ = y)
    (hw : ∀ i, Function.Injective (w i)) (hwt : ∀ i φ, w (i + 1) (t i φ) = w i φ)
    (χ : ∀ i, CharacterModule (A i)) (hχ : ∀ i φ, χ (i + 1) (t i φ) = χ i φ) (y : Y) :
    limChar hex hw hwt χ hχ y = χ (repIdx hex y) (rep hex y) :=
  rfl

theorem limChar_apply_of (hex : ∀ y : Y, ∃ i, ∃ φ : A i, w i φ = y)
    (hw : ∀ i, Function.Injective (w i)) (hwt : ∀ i φ, w (i + 1) (t i φ) = w i φ)
    (χ : ∀ i, CharacterModule (A i)) (hχ : ∀ i φ, χ (i + 1) (t i φ) = χ i φ)
    {i : ℕ} {φ : A i} {y : Y} (h : w i φ = y) : limChar hex hw hwt χ hχ y = χ i φ :=
  agree_compat hw hwt hχ ((rep_spec hex y).trans h.symm)

/-- The characters `χ ∘ w_i` come from a precision-compatible family. -/
theorem inv_compat [∀ i, Finite (A i)] (p : ∀ i, H (i + 1) →+ H i)
    (e : ∀ i, A i ≃+ CharacterModule (H i))
    (he : ∀ i (φ : A i) (c : H (i + 1)), e (i + 1) (t i φ) c = e i φ (p i c))
    (hwt : ∀ i φ, w (i + 1) (t i φ) = w i φ) (χ : CharacterModule Y) (i : ℕ) :
    p i ((evalEquiv (e (i + 1))).symm (CharacterModule.dual (w (i + 1)).toIntLinearMap χ)) =
      (evalEquiv (e i)).symm (CharacterModule.dual (w i).toIntLinearMap χ) := by
  apply (evalEquiv (e i)).injective
  rw [AddEquiv.apply_symm_apply]
  ext φ
  have h1 := congrArg (fun ψ : CharacterModule (A (i + 1)) => ψ (t i φ))
    ((evalEquiv (e (i + 1))).apply_symm_apply (CharacterModule.dual (w (i + 1)).toIntLinearMap χ))
  change e i φ (p i ((evalEquiv (e (i + 1))).symm
    (CharacterModule.dual (w (i + 1)).toIntLinearMap χ))) = χ (w i φ)
  rw [← he, ← hwt i φ]
  exact h1

/-- A precision-compatible family `(c_i)` gives a compatible family of characters
`φ ↦ e_i(φ)(c_i)`. -/
theorem evalDual_compat (p : ∀ i, H (i + 1) →+ H i) (e : ∀ i, A i ≃+ CharacterModule (H i))
    (he : ∀ i (φ : A i) (c : H (i + 1)), e (i + 1) (t i φ) c = e i φ (p i c))
    (L : AddSubgroup (∀ i, H i)) (hL : ∀ c, c ∈ L ↔ ∀ i, p i (c (i + 1)) = c i) (c : L) (i : ℕ)
    (φ : A i) : ldlEvalDual (e (i + 1)) (c.1 (i + 1)) (t i φ) = ldlEvalDual (e i) (c.1 i) φ := by
  rw [ldlEvalDual_apply, ldlEvalDual_apply, he, (hL c.1).mp c.2 i]

/-- **The limit of the duals of an exhausting increasing family is the dual of the union.**
For finite `A_i` with natural dualities `e_i : A_i ≃ H_i^∨`
(`e_{i+1}(t_i φ)(c) = e_i(φ)(p_i c)`) and injective `w_i : A_i → Y` with `w_{i+1} ∘ t_i = w_i`
whose images exhaust `Y`, the group `L` of `p`-compatible families of `(H_i)` is isomorphic to
`Y^∨`. PROVED. -/
def limDualEquiv [∀ i, Finite (A i)] (p : ∀ i, H (i + 1) →+ H i)
    (e : ∀ i, A i ≃+ CharacterModule (H i))
    (he : ∀ i (φ : A i) (c : H (i + 1)), e (i + 1) (t i φ) c = e i φ (p i c))
    (hex : ∀ y : Y, ∃ i, ∃ φ : A i, w i φ = y)
    (hw : ∀ i, Function.Injective (w i)) (hwt : ∀ i φ, w (i + 1) (t i φ) = w i φ)
    (L : AddSubgroup (∀ i, H i)) (hL : ∀ c, c ∈ L ↔ ∀ i, p i (c (i + 1)) = c i) :
    L ≃+ CharacterModule Y where
  toFun c := limChar hex hw hwt (fun i => ldlEvalDual (e i) (c.1 i)) (evalDual_compat p e he L hL c)
  invFun χ := ⟨fun i => (evalEquiv (e i)).symm (CharacterModule.dual (w i).toIntLinearMap χ),
    (hL _).mpr (inv_compat p e he hwt χ)⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    refine ((evalEquiv (e i)).symm_apply_eq).mpr ?_
    ext φ
    exact limChar_apply_of hex hw hwt (fun i => ldlEvalDual (e i) (c.1 i))
      (evalDual_compat p e he L hL c) (rfl : w i φ = w i φ)
  right_inv χ := by
    ext y
    have h1 := congrArg (fun ψ : CharacterModule (A (repIdx hex y)) => ψ (rep hex y))
      ((evalEquiv (e (repIdx hex y))).apply_symm_apply
        (CharacterModule.dual (w (repIdx hex y)).toIntLinearMap χ))
    exact h1.trans (congrArg χ (rep_spec hex y))
  map_add' c d := by
    ext y
    change ldlEvalDual (e (repIdx hex y)) (c.1 (repIdx hex y) + d.1 (repIdx hex y)) (rep hex y) =
      ldlEvalDual (e (repIdx hex y)) (c.1 (repIdx hex y)) (rep hex y) +
        ldlEvalDual (e (repIdx hex y)) (d.1 (repIdx hex y)) (rep hex y)
    rw [map_add]
    rfl

end Abstract

/-! ### The central local modules and the Weil-pairing leaf -/

section Weil

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ))

/-- The constituent tower with `G_v` acting through `locMap`. -/
abbrev centralLocTower : IwTower (Gloc ℚ v) :=
  (primTower E fam hN x).restrict (locMap ℚ (familyPlaces fam) v)

/-- **`M_i = M_{2,i}`** with `G_v` acting through `locMap` (`≅ E[2^i](χ_h)` under
`centralCollapse`). -/
abbrev CentralLocMod (i : ℕ) : Type := (centralLocTower E fam hN x v).M 0 i

/-- The dual transition `H⁰(G_v, M_i^D) → H⁰(G_v, M_{i+1}^D)`: precomposition with the
precision map `M_{i+1} → M_i` (multiplication by two under `centralCollapse`). -/
abbrev weilDualPrec (i : ℕ) :
    H0Dual v (CentralLocMod E fam hN x v i) →+ H0Dual v (CentralLocMod E fam hN x v (i + 1)) :=
  H0Dual.map ((centralLocTower E fam hN x v).prec 0 i).toAddMonoidHom
    ((centralLocTower E fam hN x v).prec_smul 0 i)

/-- **The Weil pairing at the limit, on the genuine objects**: maps
`w_i : H⁰(G_v, M_i^D) → H⁰(ℚ_v, D)` (`φ ↦` the point `P` with `φ = e_{2^i}(P, ·)`), injective,
compatible with the dual precision transitions, and jointly exhausting `H⁰(ℚ_v, D)`. -/
structure WeilColim where
  /-- `w_i`. -/
  w : ∀ i, H0Dual v (CentralLocMod E fam hN x v i) →+ H0Dloc E fam hN x v
  w_injective : ∀ i, Function.Injective (w i)
  w_prec : ∀ i φ, w (i + 1) (weilDualPrec E fam hN x v i φ) = w i φ
  w_exhaust : ∀ y, ∃ i, ∃ φ, w i φ = y

/-- **PRINT — UNREAD. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106 (2009),
Ch. III, §8, Prop. 8.1**: the Weil `e_m`-pairing `E[m] × E[m] → μ_m` is bilinear (a),
alternating (b), non-degenerate (c), Galois invariant (d), and compatible,
`e_{mm'}(S, T) = e_m(m'S, T)` for `S ∈ E[mm']`, `T ∈ E[m]` (e). Stated for `E` elliptic with
`E[2^∞] ⊆ E(ℚ_S)` (`HasFullTwoTorsion`, which makes `M_i ≅ E[2^i]`); with `m = 2^i`, (c) and
(d) identify `G_v`-maps `M_i → K̄_vˣ` with the points of `E[2^i]` fixed by the twisted action
(the twist `χ_h` is `±1`-valued), (b) and (e) give the compatibility with `P ↦ 2P`, and every
point of `D` is killed by some `2^i`. -/
def WeilPairingPrint : Prop :=
  E.IsElliptic → HasFullTwoTorsion ℚ (familyPlaces fam) E → Nonempty (WeilColim E fam hN x v)

/-- `M_i` is finite when `E[2^∞] ⊆ E(ℚ_S)` (`#M_i = 4^i`). PROVED. -/
instance finite_centralLocMod [HasFullTwoTorsion ℚ (familyPlaces fam) E] (i : ℕ) :
    Finite (CentralLocMod E fam hN x v i) := by
  have h : Nat.card (Lev ℚ (familyPlaces fam) E i) = (2 ^ i) ^ 2 :=
    HasFullTwoTorsion.full (K := ℚ) (S := familyPlaces fam) (W := E) i
  have : Finite (Lev ℚ (familyPlaces fam) E i) :=
    Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  exact Finite.of_equiv _ (centralCollapse E fam hN x i).toEquiv.symm

/-- Naturality of local duality along the precision maps. PROVED. -/
theorem e_weilDualPrec (D : LocalDualityData v) [∀ i, Finite (CentralLocMod E fam hN x v i)]
    (i : ℕ) (φ : H0Dual v (CentralLocMod E fam hN x v i))
    (c : H2v v (CentralLocMod E fam hN x v (i + 1))) :
    D.e _ (weilDualPrec E fam hN x v i φ) c =
      D.e _ φ ((centralLocTower E fam hN x v).precH 2 0 i c) := by
  have h := D.natural (CentralLocMod E fam hN x v (i + 1)) (CentralLocMod E fam hN x v i)
    ((centralLocTower E fam hN x v).prec 0 i) ((centralLocTower E fam hN x v).prec_smul 0 i) φ
  exact DFunLike.congr_fun h c

/-- **Local duality at the limit from finite-level duality and the Weil pairing**, for any
finite `M_i`. PROVED. -/
theorem localDualityLimit_of_weil_of_finite [∀ i, Finite (CentralLocMod E fam hN x v i)]
    (D : LocalDualityData v) (W : WeilColim E fam hN x v) : LocalDualityLimit E fam hN x v :=
  ⟨limDualEquiv (A := fun i => H0Dual v (CentralLocMod E fam hN x v i))
    (H := fun i => H2v v (CentralLocMod E fam hN x v i))
    (t := fun i => weilDualPrec E fam hN x v i)
    (fun i => ((centralLocTower E fam hN x v).precH 2 0 i).toAddMonoidHom)
    (fun i => D.e (CentralLocMod E fam hN x v i))
    (e_weilDualPrec E fam hN x v D) W.w_exhaust W.w_injective W.w_prec
    (precLim (centralLocTower E fam hN x v) 2 0) (fun _ => Iff.rfl)⟩

/-- **`LocalDualityLimit E fam hN x v`** from `LocalDualityData v` (Milne ADT I Cor. 2.3) and
`WeilColim E fam hN x v` (Silverman AEC III.8.1), with `E[2^∞] ⊆ E(ℚ_S)`. PROVED. -/
theorem localDualityLimit_of_weil [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    (D : LocalDualityData v) (W : WeilColim E fam hN x v) : LocalDualityLimit E fam hN x v :=
  localDualityLimit_of_weil_of_finite E fam hN x v D W

/-- **`LocalDualityLimit` from the two printed leaves**, for `E` elliptic with
`E[2^∞] ⊆ E(ℚ_S)`. PROVED. -/
theorem localDualityLimit_of_prints [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    (hM : MilneADTI23 v) (hW : WeilPairingPrint E fam hN x v) : LocalDualityLimit E fam hN x v := by
  obtain ⟨D⟩ := hM
  obtain ⟨W⟩ := hW inferInstance inferInstance
  exact localDualityLimit_of_weil E fam hN x v D W

/-- **`ℓ H²(ℚ_v, T) = g_v`** from local duality at finite level, the Weil pairing, and finiteness
of `E^h(ℚ_v)[2^∞]`. PROVED. -/
theorem length_HLoc_eq' [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    (D : LocalDualityData v) (W : WeilColim E fam hN x v) [Finite (H0Dloc E fam hN x v)] :
    length ℤ (HLoc E fam hN x v 2) = gv E fam hN x v :=
  length_HLoc_eq E fam hN x v (localDualityLimit_of_weil E fam hN x v D W)

end Weil

end ZInQ.Manuscript.MsAppELengths
