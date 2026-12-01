import ZInQKernel.Contrib.OneProof.GaloisConcreteGS

/-!
# E7.4: `E[2](K_S) ≅ (ℤ/2)²` with trivial `G_S`-action, for `E : y² = x(x - t)(x + 3t)`

For `E = ⟨0, 2t, 0, -3t², 0⟩` (`y² = x³ + 2t x² - 3t² x = x (x - t)(x + 3t)`) with `t ≠ 0` and any
field `K ⊇ ℚ` of characteristic zero, a point `P` with `P + P = 0` is `O` or `(x, 0)` with
`x ∈ {0, t, -3t}` (`two_torsion_cases`): `P = -P` forces `y = -y`, and `y = 0` leaves the cubic.
So `E[2](K)` has the four elements `O, (0,0), (t,0), (-3t,0)` (`natCard_ellTorsion_one`), is an
`𝔽₂`-vector space of dimension `2`, and is `≅ (ℤ/2)²` (`ellTwoTorsionEquiv`). Their coordinates are
rational, so `G_S` acts trivially (`ksGalTors_eq_self`), and as discrete `G_S`-modules
`towerA S E 1 ≅` the trivial module `(ℤ/2)²` (`towerAOneIso`).

The constituent curves `ellE ℓ h = qtwist (Ecurve ℓ) h` of the project are of this form with
`t = ℓ h`; that identification is an assembly step where their definitions are visible.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open WeierstrassCurve CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.EtaleFieldGalois

section Generic

variable {K : Type*} [Field K] [CharZero K] {E : WeierstrassCurve ℚ} {t : ℚ}

/-- The base change of `E` to `K`, as an affine curve. -/
abbrev WK (E : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K] :
    WeierstrassCurve.Affine K :=
  WeierstrassCurve.Affine.baseChange E K

theorem coeffs_WK (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) :
    (WK E K).a₁ = 0 ∧ (WK E K).a₂ = 2 * algebraMap ℚ K t ∧ (WK E K).a₃ = 0 ∧
      (WK E K).a₄ = -3 * algebraMap ℚ K t ^ 2 ∧ (WK E K).a₆ = 0 := by
  subst hE
  simp [WK, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange]

theorem equation_zero_iff (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (x : K) :
    (WK E K).Equation x 0 ↔ x * (x - algebraMap ℚ K t) * (x + 3 * algebraMap ℚ K t) = 0 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := coeffs_WK (K := K) hE
  rw [WeierstrassCurve.Affine.equation_iff, h1, h2, h3, h4, h6]
  constructor <;> intro h <;> linear_combination -h

theorem algebraMap_t_ne_zero (ht : t ≠ 0) : algebraMap ℚ K t ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap ℚ K).injective).2 ht

theorem nonsingular_root (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (ht : t ≠ 0) {x : K}
    (hx : x = 0 ∨ x = algebraMap ℚ K t ∨ x = -3 * algebraMap ℚ K t) :
    (WK E K).Nonsingular x 0 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := coeffs_WK (K := K) hE
  have htK := algebraMap_t_ne_zero (K := K) ht
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨(equation_zero_iff hE x).2 ?_, Or.inl ?_⟩
  · rcases hx with rfl | rfl | rfl <;> ring
  · rw [h1, h2, h4]
    rcases hx with rfl | rfl | rfl
    · have : (3 : K) * algebraMap ℚ K t ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 htK)
      intro h
      exact this (by linear_combination h)
    · have : (4 : K) * algebraMap ℚ K t ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 htK)
      intro h
      exact this (by linear_combination -h)
    · have : (12 : K) * algebraMap ℚ K t ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 htK)
      intro h
      exact this (by linear_combination -h)

variable [DecidableEq K]

/-- **The `2`-torsion points**: `P + P = 0` forces `P = O` or `P = (x, 0)` with `x ∈ {0, t, -3t}`. -/
theorem two_torsion_cases (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (P : (WK E K).Point)
    (hP : P + P = 0) :
    P = 0 ∨ ∃ x : K, (x = 0 ∨ x = algebraMap ℚ K t ∨ x = -3 * algebraMap ℚ K t) ∧
      ∃ h : (WK E K).Nonsingular x 0, P = .some x 0 h := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := coeffs_WK (K := K) hE
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · right
    by_cases hy : y = (WK E K).negY x y
    · have hy0 : y = 0 := by
        rw [WeierstrassCurve.Affine.negY, h1, h3] at hy
        have h2y : (2 : K) * y = 0 := by linear_combination hy
        exact (mul_eq_zero.1 h2y).resolve_left two_ne_zero
      subst hy0
      have heq := (equation_zero_iff hE x).1 h.1
      refine ⟨x, ?_, h, rfl⟩
      rcases mul_eq_zero.1 heq with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Or.inl (sub_eq_zero.1 h''))
      · exact Or.inr (Or.inr (by linear_combination h'))
    · exfalso
      rw [WeierstrassCurve.Affine.Point.add_some (fun hxy => hy hxy.2)] at hP
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP

/-- `(x, 0)` is `2`-torsion. -/
theorem add_self_some_zero (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) {x : K}
    (h : (WK E K).Nonsingular x 0) :
    (WeierstrassCurve.Affine.Point.some x 0 h : (WK E K).Point) +
      WeierstrassCurve.Affine.Point.some x 0 h = 0 := by
  obtain ⟨h1, -, h3, -, -⟩ := coeffs_WK (K := K) hE
  refine WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_
  rw [WeierstrassCurve.Affine.negY, h1, h3]
  ring

end Generic

section KS

variable (S : Finset ℕ)

attribute [local instance] ksDecEq

variable {E : WeierstrassCurve ℚ} {t : ℚ}

/-- The `x`-coordinate of an affine point (`0` at infinity). -/
def xcoord {K : Type*} [Field K] [CharZero K] : (WK E K).Point → K
  | .zero => 0
  | .some x _ _ => x

theorem mem_ellTorsion_one_iff (P : ellPoints E (KS S)) :
    P ∈ ellTorsion E (KS S) 1 ↔ P + P = 0 := by
  rw [Submodule.mem_torsionBy_iff, pow_one, Nat.cast_ofNat, two_zsmul]

/-- The four `2`-torsion points `O, (0,0), (t,0), (-3t,0)`. -/
def twoTorsPt (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (ht : t ≠ 0) (i : Fin 4) :
    ellTorsion E (KS S) 1 :=
  match i with
  | 0 => 0
  | 1 => ⟨.some (0 : KS S) 0 (nonsingular_root hE ht (Or.inl rfl)),
      (mem_ellTorsion_one_iff S _).2 (add_self_some_zero hE _)⟩
  | 2 => ⟨.some (algebraMap ℚ (KS S) t) 0 (nonsingular_root hE ht (Or.inr (Or.inl rfl))),
      (mem_ellTorsion_one_iff S _).2 (add_self_some_zero hE _)⟩
  | 3 => ⟨.some (-3 * algebraMap ℚ (KS S) t) 0 (nonsingular_root hE ht (Or.inr (Or.inr rfl))),
      (mem_ellTorsion_one_iff S _).2 (add_self_some_zero hE _)⟩

theorem twoTorsPt_bijective (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (ht : t ≠ 0) :
    Function.Bijective (twoTorsPt S hE ht) := by
  classical
  have htK := algebraMap_t_ne_zero (K := KS S) ht
  have h02 : (-3 * algebraMap ℚ (KS S) t) ≠ 0 := by
    intro h
    exact htK (by linear_combination -h / 3)
  have h12 : (-3 * algebraMap ℚ (KS S) t) ≠ algebraMap ℚ (KS S) t := by
    intro h
    exact htK (by linear_combination -h / 4)
  let g : ellTorsion E (KS S) 1 → Fin 4 := fun P =>
    if (P : ellPoints E (KS S)) = 0 then 0 else
      if xcoord (P : ellPoints E (KS S)) = 0 then 1 else
        if xcoord (P : ellPoints E (KS S)) = algebraMap ℚ (KS S) t then 2 else 3
  have hg : Function.LeftInverse g (twoTorsPt S hE ht) := by
    intro i
    fin_cases i
    · exact ite_eq_left rfl
    · change (if (WeierstrassCurve.Affine.Point.some _ _ _ : ellPoints E (KS S)) = 0 then (0 : Fin 4)
        else if (0 : KS S) = 0 then 1 else _) = 1
      rw [ite_eq_right (WeierstrassCurve.Affine.Point.some_ne_zero _), ite_eq_left rfl]
    · change (if (WeierstrassCurve.Affine.Point.some _ _ _ : ellPoints E (KS S)) = 0 then (0 : Fin 4)
        else if algebraMap ℚ (KS S) t = 0 then 1 else
          if algebraMap ℚ (KS S) t = algebraMap ℚ (KS S) t then 2 else 3) = 2
      rw [ite_eq_right (WeierstrassCurve.Affine.Point.some_ne_zero _), ite_eq_right htK,
        ite_eq_left rfl]
    · change (if (WeierstrassCurve.Affine.Point.some _ _ _ : ellPoints E (KS S)) = 0 then (0 : Fin 4)
        else if -3 * algebraMap ℚ (KS S) t = 0 then 1 else
          if -3 * algebraMap ℚ (KS S) t = algebraMap ℚ (KS S) t then 2 else 3) = 3
      rw [ite_eq_right (WeierstrassCurve.Affine.Point.some_ne_zero _), ite_eq_right h02,
        ite_eq_right h12]
  refine ⟨hg.injective, fun P => ?_⟩
  rcases two_torsion_cases hE (P : ellPoints E (KS S)) ((mem_ellTorsion_one_iff S _).1 P.2)
    with h0 | ⟨x, hx, h, hP⟩
  · exact ⟨0, Subtype.ext h0.symm⟩
  · rcases hx with rfl | rfl | rfl
    · exact ⟨1, Subtype.ext hP.symm⟩
    · exact ⟨2, Subtype.ext hP.symm⟩
    · exact ⟨3, Subtype.ext hP.symm⟩

theorem natCard_ellTorsion_one (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (ht : t ≠ 0) :
    Nat.card (ellTorsion E (KS S) 1) = 4 := by
  rw [← Nat.card_eq_of_bijective _ (twoTorsPt_bijective S hE ht), Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem two_nsmul_ellTorsion_one (P : ellTorsion E (KS S) 1) : 2 • P = 0 :=
  Subtype.ext (by
    rw [Submodule.coe_smul_of_tower, two_nsmul]
    exact (mem_ellTorsion_one_iff S _).1 P.2)

/-- **`E[2](K_S) ≅ (ℤ/2)²`.** -/
def ellTwoTorsionEquiv (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (ht : t ≠ 0) :
    ellTorsion E (KS S) 1 ≃+ ZMod 2 × ZMod 2 := by
  let _ : Module (ZMod 2) (ellTorsion E (KS S) 1) :=
    AddCommGroup.zmodModule (two_nsmul_ellTorsion_one S)
  have hfin : Finite (ellTorsion E (KS S) 1) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_ellTorsion_one S hE ht]; norm_num)
  have : Module.Finite (ZMod 2) (ellTorsion E (KS S) 1) := Module.Finite.of_finite
  have hrank : Module.finrank (ZMod 2) (ellTorsion E (KS S) 1) = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ellTorsion E (KS S) 1)
    rw [natCard_ellTorsion_one S hE ht, Nat.card_zmod] at h
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  exact (LinearEquiv.ofFinrankEq (R := ZMod 2) _ (ZMod 2 × ZMod 2)
    (by rw [hrank, Module.finrank_prod, Module.finrank_self])).toAddEquiv

/-- **`G_S` acts trivially on `E[2](K_S)`.** -/
theorem ksGalTors_eq_self (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (σ : GS S)
    (P : ellTorsion E (KS S) 1) :
    ksGalTors S E 1 σ P = P := by
  apply Subtype.ext
  rw [coe_ksGalTors]
  rcases two_torsion_cases hE (P : ellPoints E (KS S)) ((mem_ellTorsion_one_iff S _).1 P.2)
    with h0 | ⟨x, hx, h, hP⟩
  · rw [h0]
    exact ell_smul_zero_point E (KS S) σ
  · rw [hP]
    obtain ⟨h', hσ⟩ := ell_smul_some E (KS S) σ h
    rw [hσ, WeierstrassCurve.Affine.Point.some.injEq, map_zero]
    refine ⟨?_, rfl⟩
    rcases hx with rfl | rfl | rfl
    · exact map_zero σ
    · exact σ.commutes t
    · rw [map_mul, map_neg, map_ofNat, σ.commutes]

/-- **E7.4**: `E[2](K_S) ≅ (ℤ/2)²` and `G_S` acts trivially. -/
theorem E7_4 (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (ht : t ≠ 0) :
    Nonempty (ellTorsion E (KS S) 1 ≃+ ZMod 2 × ZMod 2) ∧
    ∀ (σ : GS S) (P : ellTorsion E (KS S) 1), ksGalTors S E 1 σ P = P :=
  ⟨⟨ellTwoTorsionEquiv S hE ht⟩, ksGalTors_eq_self S hE⟩

/-- The trivial discrete `G_S`-module `(ℤ/2)²`. -/
def trivF2Sq : DiscMod (GS S) :=
  DiscMod.mk (Action.trivial (GS S) (AddCommGrpCat.of (ZMod 2 × ZMod 2))) fun _ => by
    have : {g : GS S | (AddCommGrpCat.Hom.hom
        ((Action.trivial (GS S) (AddCommGrpCat.of (ZMod 2 × ZMod 2))).ρ g).asHom) ‹_› = ‹_›} =
        Set.univ := Set.eq_univ_of_forall fun _ => rfl
    rw [this]
    exact isOpen_univ

/-- **E7.4, as discrete modules**: `towerA S E 1 ≅` the trivial module `(ℤ/2)²`. -/
def towerAOneIso (hE : E = ⟨0, 2 * t, 0, -3 * t ^ 2, 0⟩) (ht : t ≠ 0) :
    towerA S E 1 ≅ trivF2Sq S :=
  (ObjectProperty.fullyFaithfulι (IsDiscreteAction (GS S))).preimageIso
    (Action.mkIso (ellTwoTorsionEquiv S hE ht).toAddCommGrpIso fun σ => by
      ext P
      change ellTwoTorsionEquiv S hE ht (ksGalTors S E 1 σ P) = ellTwoTorsionEquiv S hE ht P
      exact congrArg (ellTwoTorsionEquiv S hE ht) (ksGalTors_eq_self S hE σ P))

end KS

end ZInQ.Manuscript.RC.Even.E7
