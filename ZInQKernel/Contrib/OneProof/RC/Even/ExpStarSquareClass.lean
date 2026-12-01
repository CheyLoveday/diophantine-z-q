import ZInQKernel.Contrib.OneProof.RC.Even.EllLocalTwoBK
import ZInQKernel.Contrib.OneProof.GaloisCentralEll

/-! # Square-class naturality of the local data at `2` for the twists `E_ℓ^{(h)}`

For odd `h, h'` with `h ≡ h' (mod 8)` there is `c ∈ ℤ₂^×` with `c² = h'/h`
(`exists_unit_sq_of_mod8`). The quadratic twists `E^h = ellE ℓ h` (`a₁ = a₃ = 0`,
`a₂ = h b₂/4`, `a₄ = h² b₄/2`, `a₆ = h³ b₆/4`) are related over `ℚ̄₂` by
`φ : (x, y) ↦ (c²x, c³y)`. PROVED here:
* (B) `φ` is an additive map `E^h(ℚ̄₂) → E^{h'}(ℚ̄₂)` (`ScaleData.ptHom`, by the chord–tangent
  formulas: the slope scales by `c`), commuting with `Gal(ℚ̄₂/ℚ₂)` (`c ∈ ℚ₂`), restricting to
  `E[2ⁿ]`, with inverse the scaling by `c⁻¹`;
* (C) the induced `ℤ₂`-linear isomorphism `Ψ_c` of `lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))`
  (`twistLimEquiv`, through the morphism of finite systems `ScaleData.sysHom`);
* (D) `Ψ_c(KΩ2) = KΩ2'` (`twistLimEquiv_map_KΩ2`), by naturality of the Kummer extension class
  along the map of Kummer sequences (`ScaleData.kummerMap_torsMap`).
The remaining input is the residual `ExpStarCurveIsoNatural`: `dexpΩ_{h'} ∘ Ψ_c = c^k • dexpΩ_h`
with `k = ±1`. It is a TRANSCRIPTION: functoriality of `exp*` in `V` under an isomorphism of
representations over the fixed field `ℚ₂`, read from the functorial definitions (Bloch–Kato,
Def. 3.10 with (3.8.4) and (1.17); Berger, p. 101: the dual of `exp` along the cup-product
pairing); it relies on the Bloch–Kato identification reading of the local data and on the
reading that each `dexpΩ_h` uses the model's differential `ω_h = dx/2y`. The factor: Milne
(*Elliptic curves*, 2nd ed., Ch. II, p. 82) prints "X = u²X′ + r, Y = u³Y′ + su²X′ + t …
ω′ = uω"; for `φ` the curve `E^{h'}` carries the new coordinates `x′ = c²x`, so Milne's `u` is
`c⁻¹` and `φ*ω_{h'} = c⁻¹ ω_h` (checked here only as the coordinate identity
`omega_scale_coord`); whether the fixed basis of `Fil⁰ D_dR(V)` is `ω` or its dual (`c` versus
`c⁻¹`) is not printed, so the residual allows `k = ±1`. From it, `SquareClassNatural` in the
form of `EllKatoUniform.hNat` is PROVED (`squareClassNatural_of_curveIso`). The residual pins
`Ψ` and the unit, so it is more specific than the existential of `hNat`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open WeierstrassCurve

section PointScale

variable {K : Type} [Field K] [DecidableEq K] {W W' : WeierstrassCurve.Affine K} {u : K}

/-- The coefficient relations of `W' = (u²x, u³y)-image of W` for curves with `a₁ = a₃ = 0`. -/
structure ScaleData (W W' : WeierstrassCurve.Affine K) (u : K) : Prop where
  hu : u ≠ 0
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  a₁' : W'.a₁ = 0
  a₃' : W'.a₃ = 0
  a₂' : W'.a₂ = u ^ 2 * W.a₂
  a₄' : W'.a₄ = u ^ 4 * W.a₄
  a₆' : W'.a₆ = u ^ 6 * W.a₆

variable (hs : ScaleData W W' u)
include hs

omit [DecidableEq K] in
theorem ScaleData.nonsingular {x y : K} (h : W.Nonsingular x y) :
    W'.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  rw [Affine.nonsingular_iff'] at h ⊢
  obtain ⟨he, hn⟩ := h
  rw [Affine.equation_iff'] at he ⊢
  have hu := hs.hu
  refine ⟨?_, ?_⟩
  · rw [hs.a₁', hs.a₃', hs.a₂', hs.a₄', hs.a₆']
    rw [hs.a₁, hs.a₃] at he
    linear_combination u ^ 6 * he
  · rw [hs.a₁, hs.a₃] at hn
    rw [hs.a₁', hs.a₃', hs.a₂', hs.a₄']
    rcases hn with hn | hn
    · left
      have : (0 : K) * (u ^ 3 * y) - (3 * (u ^ 2 * x) ^ 2 + 2 * (u ^ 2 * W.a₂) * (u ^ 2 * x) +
          u ^ 4 * W.a₄) = u ^ 4 * (0 * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero _ hu) hn
    · right
      have : 2 * (u ^ 3 * y) + 0 * (u ^ 2 * x) + 0 = u ^ 3 * (2 * y + 0 * x + 0) := by ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero _ hu) hn

omit [DecidableEq K] in
theorem ScaleData.negY (x y : K) : W'.negY (u ^ 2 * x) (u ^ 3 * y) = u ^ 3 * W.negY x y := by
  simp only [Affine.negY, hs.a₁, hs.a₃, hs.a₁', hs.a₃']
  ring

theorem ScaleData.slope {x₁ x₂ y₁ y₂ : K} (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    W'.slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) = u * W.slope x₁ x₂ y₁ y₂ := by
  have hu := hs.hu
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy' : u ^ 3 * y₁ ≠ W'.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
      rw [hs.negY]
      exact fun h => hy (mul_left_cancel₀ (pow_ne_zero _ hu) h)
    rw [Affine.slope_of_Y_ne (by rw [hx]) hy', Affine.slope_of_Y_ne hx hy]
    rw [hs.negY, hs.a₁', hs.a₂', hs.a₄', hs.a₁]
    have hn : 3 * (u ^ 2 * x₁) ^ 2 + 2 * (u ^ 2 * W.a₂) * (u ^ 2 * x₁) + u ^ 4 * W.a₄ - 0 * (u ^ 3 * y₁)
        = u ^ 3 * (u * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - 0 * y₁)) := by ring
    have hd' : u ^ 3 * y₁ - u ^ 3 * W.negY x₁ y₁ = u ^ 3 * (y₁ - W.negY x₁ y₁) := by ring
    rw [hn, hd', mul_div_mul_left _ _ (pow_ne_zero 3 hu), mul_div_assoc]
  · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun h => hx (mul_left_cancel₀ (pow_ne_zero _ hu) h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp

/-- **The scaling map on points**, `(x, y) ↦ (u²x, u³y)`. -/
def ScaleData.ptFun : W.Point → W'.Point
  | 0 => 0
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (hs.nonsingular h)

theorem ScaleData.ptFun_add (P Q : W.Point) : hs.ptFun (P + Q) = hs.ptFun P + hs.ptFun Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩ <;> rfl
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  have hu := hs.hu
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · have hxy' : u ^ 2 * x₁ = u ^ 2 * x₂ ∧ u ^ 3 * y₁ = W'.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
      rw [hs.negY, hxy.1, hxy.2]
      exact ⟨rfl, rfl⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    show (0 : W'.Point) = _
    exact (Affine.Point.add_of_Y_eq hxy'.1 hxy'.2).symm
  · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧ u ^ 3 * y₁ = W'.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
      rw [hs.negY]
      rintro ⟨h1, h2⟩
      exact hxy ⟨mul_left_cancel₀ (pow_ne_zero _ hu) h1, mul_left_cancel₀ (pow_ne_zero _ hu) h2⟩
    rw [Affine.Point.add_some hxy]
    show Affine.Point.some _ _ _ = Affine.Point.some (u ^ 2 * x₁) (u ^ 3 * y₁) _ +
      Affine.Point.some (u ^ 2 * x₂) (u ^ 3 * y₂) _
    rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, hs.slope hxy]
    simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hs.a₁, hs.a₃, hs.a₁', hs.a₃',
      hs.a₂']
    constructor <;> ring

/-- **The scaling map as an additive map** `W(K) → W'(K)`. -/
def ScaleData.ptHom : W.Point →+ W'.Point where
  toFun := hs.ptFun
  map_zero' := rfl
  map_add' := hs.ptFun_add

omit [DecidableEq K] in
theorem ScaleData.ptFun_inv (hs' : ScaleData W' W u⁻¹) (P : W.Point) :
    hs'.ptFun (hs.ptFun P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  have hu := hs.hu
  show Affine.Point.some _ _ _ = Affine.Point.some x y h
  rw [Affine.Point.some.injEq]
  constructor <;> field_simp

omit [DecidableEq K] in
theorem ScaleData.ptFun_inv_left (hs' : ScaleData W' W u⁻¹) (P : W'.Point) :
    hs.ptFun (hs'.ptFun P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  have hu := hs.hu
  show Affine.Point.some _ _ _ = Affine.Point.some x y h
  rw [Affine.Point.some.injEq]
  constructor <;> field_simp

end PointScale

/-! ## The twists `E^h` and `E^{h'}` over `Ω` -/

section Twist

open ZInQ.Contrib.CloudB3RC53

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

/-- **The quadratic twists `E^h`, `E^{h'}` are related by `(x, y) ↦ (u²x, u³y)` over `Ω`** when
`u² = h'/h`. -/
theorem scaleData_qtwist (E : WeierstrassCurve ℚ) {h h' : ℚ} (hh : h ≠ 0) (hh₀' : h' ≠ 0) {u : Ω}
    (hu : u ^ 2 = algebraMap ℚ Ω h' / algebraMap ℚ Ω h) :
    ScaleData (Affine.baseChange (qtwist E h) Ω) (Affine.baseChange (qtwist E h') Ω) u := by
  have hh' : algebraMap ℚ Ω h ≠ 0 := (map_ne_zero _).mpr hh
  have hh2 : algebraMap ℚ Ω h' = u ^ 2 * algebraMap ℚ Ω h := by
    rw [hu]; field_simp
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, zero_mul, map_eq_zero] at hh2
    exact hh₀' hh2
  refine ⟨hu0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show algebraMap ℚ Ω 0 = 0; simp
  · show algebraMap ℚ Ω 0 = 0; simp
  · show algebraMap ℚ Ω 0 = 0; simp
  · show algebraMap ℚ Ω 0 = 0; simp
  · show algebraMap ℚ Ω (h' * E.b₂ / 4) = u ^ 2 * algebraMap ℚ Ω (h * E.b₂ / 4)
    simp only [map_div₀, map_mul, map_ofNat, hh2]; ring
  · show algebraMap ℚ Ω (h' ^ 2 * E.b₄ / 2) = u ^ 4 * algebraMap ℚ Ω (h ^ 2 * E.b₄ / 2)
    simp only [map_div₀, map_mul, map_pow, map_ofNat, hh2]; ring
  · show algebraMap ℚ Ω (h' ^ 3 * E.b₆ / 4) = u ^ 6 * algebraMap ℚ Ω (h ^ 3 * E.b₆ / 4)
    simp only [map_div₀, map_mul, map_pow, map_ofNat, hh2]; ring

/-- **The direction check for the differentials** (coordinate identity): with `x′ = u²x`,
`y′ = u³y`, `dx′/(2y′) = u⁻¹ · dx/(2y)`, i.e. Milne's `X = u_M²X′` holds with `u_M = u⁻¹`. -/
theorem omega_scale_coord {K : Type} [Field K] {u : K} (hu : u ≠ 0) (x y : K) (hy : y ≠ 0) :
    u ^ 2 / (2 * (u ^ 3 * y)) = u⁻¹ * (1 / (2 * y)) ∧ x = u⁻¹ ^ 2 * (u ^ 2 * x) := by
  constructor
  · field_simp
  · field_simp

end Twist

/-! ## Galois equivariance and the maps of discrete modules -/

section Galois

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

attribute [local instance] omegaDecEq

variable {E E' : WeierstrassCurve ℚ} {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
  {u : Ω} (hs : ScaleData (Affine.baseChange E Ω) (Affine.baseChange E' Ω) u)
  (hfix : ∀ σ : Ω ≃ₐ[F] Ω, σ u = u)

include hfix in
/-- The scaling map commutes with the Galois action (`u` is fixed). -/
theorem ScaleData.ptHom_galPt (σ : Ω ≃ₐ[F] Ω) (P : ellPoints E Ω) :
    hs.ptHom (galPt E σ P) = galPt E' σ (hs.ptHom P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    have hσ : ∀ z : Ω, (σ.toRingEquiv.toRingHom.toRatAlgHom : Ω →ₐ[ℚ] Ω) z = σ z := fun _ => rfl
    simp only [hσ, map_mul, map_pow, hfix σ, and_self]

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ρ : H →* (Ω ≃ₐ[F] Ω))
  (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z : Set (Ω ≃ₐ[F] Ω))))

/-- The scaling map `E(Ω) ⟶ E'(Ω)` of discrete `H`-modules. -/
def ScaleData.ptsMap : ptsMod E ρ hρ ⟶ ptsMod E' ρ hρ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom hs.ptHom
      comm := fun g => by
        ext (P : ellPoints E Ω)
        exact hs.ptHom_galPt hfix (ρ g) P }

theorem ScaleData.ptsMap_apply (P : ellPoints E Ω) :
    (hs.ptsMap hfix ρ hρ).hom.hom.hom P = hs.ptHom P := rfl

/-- The scaling map on `2ⁿ`-torsion. -/
def ScaleData.torsHom (n : ℕ) : ellTorsion E Ω n →+ ellTorsion E' Ω n where
  toFun P := ⟨hs.ptHom (P : ellPoints E Ω), (Submodule.mem_torsionBy_iff _ _).mpr (by
    rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2, map_zero])⟩
  map_zero' := Subtype.ext (map_zero hs.ptHom)
  map_add' P Q := Subtype.ext (map_add hs.ptHom (P : ellPoints E Ω) (Q : ellPoints E Ω))

/-- The scaling map `E[2ⁿ](Ω) ⟶ E'[2ⁿ](Ω)` of discrete `H`-modules. -/
def ScaleData.torsMap (n : ℕ) : torsMod E ρ hρ n ⟶ torsMod E' ρ hρ n :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (hs.torsHom n)
      comm := fun g => by
        ext (P : ellTorsion E Ω n)
        exact Subtype.ext (hs.ptHom_galPt hfix (ρ g) (P : ellPoints E Ω)) }

/-- **The scaling map of Kummer sequences.** -/
def ScaleData.scMap (n : ℕ) : kummerSC E ρ hρ n ⟶ kummerSC E' ρ hρ n where
  τ₁ := hs.torsMap hfix ρ hρ n
  τ₂ := hs.ptsMap hfix ρ hρ
  τ₃ := hs.ptsMap hfix ρ hρ
  comm₁₂ := by
    ext (P : ellTorsion E Ω n)
    rfl
  comm₂₃ := by
    ext (P : ellPoints E Ω)
    exact (map_zsmul hs.ptHom _ P).symm

/-- The scaling maps commute with multiplication by `2` between levels. -/
theorem ScaleData.torsU_torsMap (n : ℕ) :
    torsU E ρ hρ n ≫ hs.torsMap hfix ρ hρ n = hs.torsMap hfix ρ hρ (n + 1) ≫ torsU E' ρ hρ n := by
  ext (P : ellTorsion E Ω (n + 1))
  exact Subtype.ext (map_zsmul hs.ptHom 2 (P : ellPoints E Ω))

variable [IsAlgClosed Ω] [E.IsElliptic] [E'.IsElliptic] [HasExt.{0} (DiscMod H)]

/-- **Naturality of the Kummer class** along the scaling map. -/
theorem ScaleData.kummerClass_torsMap (n : ℕ) :
    (kummerClass E ρ hρ n).comp (Ext.mk₀ (hs.torsMap hfix ρ hρ n)) (add_zero 1) =
      (Ext.mk₀ (hs.ptsMap hfix ρ hρ)).comp (kummerClass E' ρ hρ n) (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality (kummerSC_shortExact E ρ hρ n)
    (kummerSC_shortExact E' ρ hρ n) (hs.scMap hfix ρ hρ n)

/-- **Naturality of the Kummer map**: `φₓ δₙ(P) = δ'ₙ(φ P)`. -/
theorem ScaleData.kummerMap_torsMap (n : ℕ) (f : trivialZDisc H ⟶ ptsMod E ρ hρ) :
    extMap (trivialZDisc H) 1 (hs.torsMap hfix ρ hρ n) (kummerMap E ρ hρ n f) =
      kummerMap E' ρ hρ n (f ≫ hs.ptsMap hfix ρ hρ) := by
  rw [extMap_apply, kummerMap_apply, kummerMap_apply, Ext.comp_assoc_of_third_deg_zero,
    hs.kummerClass_torsMap hfix ρ hρ n, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- The scaling map carries the Kummer image into the Kummer image. -/
theorem ScaleData.torsMap_mem_kummerRange (n : ℕ) {x : Ext.{0} (trivialZDisc H) (torsMod E ρ hρ n) 1}
    (hx : x ∈ kummerRange E ρ hρ n) :
    extMap (trivialZDisc H) 1 (hs.torsMap hfix ρ hρ n) x ∈ kummerRange E' ρ hρ n := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨f ≫ hs.ptsMap hfix ρ hρ, (hs.kummerMap_torsMap hfix ρ hρ n f).symm⟩

end Galois

/-! ## The induced isomorphism of the local limits at `2` -/

section Limit

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

variable {E E' : WeierstrassCurve ℚ} {u : Ωp 2}
  (hs : ScaleData (Affine.baseChange E (Ωp 2)) (Affine.baseChange E' (Ωp 2)) u)
  (hfix : ∀ σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2, σ u = u)
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  (hfin' : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E' (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

/-- The levelwise maps `H¹(G₂, E[2ⁿ]) → H¹(G₂, E'[2ⁿ])` as a morphism of systems. -/
def ScaleData.sysHom : FinSys.Hom (sysΩ2 E hfin) (sysΩ2 E' hfin') where
  f n := extMap (trivialZDisc (Gp 2)) 1 (hs.torsMap hfix (MonoidHom.id (Gp 2)) isOpenStab2 n)
  comm n x := extMap_square _ 1 _ _ _ _ (hs.torsU_torsMap hfix _ isOpenStab2 n).symm x

theorem ScaleData.sysHom_lim_apply (y : (sysΩ2 E hfin).L) (n : ℕ) :
    (((hs.sysHom hfix hfin hfin').lim y : (sysΩ2 E' hfin').L) : ∀ n, (sysΩ2 E' hfin').X n) n =
      extMap (trivialZDisc (Gp 2)) 1 (hs.torsMap hfix (MonoidHom.id (Gp 2)) isOpenStab2 n)
        ((y : ∀ n, (sysΩ2 E hfin).X n) n) := rfl

variable (hs' : ScaleData (Affine.baseChange E' (Ωp 2)) (Affine.baseChange E (Ωp 2)) u⁻¹)
  (hfix' : ∀ σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2, σ u⁻¹ = u⁻¹)

/-- The scaling maps at `u` and `u⁻¹` as an isomorphism `E[2ⁿ] ≅ E'[2ⁿ]`. -/
def ScaleData.torsIso (n : ℕ) :
    torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n ≅ torsMod E' (MonoidHom.id (Gp 2)) isOpenStab2 n where
  hom := hs.torsMap hfix _ isOpenStab2 n
  inv := hs'.torsMap hfix' _ isOpenStab2 n
  hom_inv_id := by
    ext (P : ellTorsion E (Ωp 2) n)
    exact Subtype.ext (hs.ptFun_inv hs' (P : ellPoints E (Ωp 2)))
  inv_hom_id := by
    ext (P : ellTorsion E' (Ωp 2) n)
    exact Subtype.ext (hs.ptFun_inv_left hs' (P : ellPoints E' (Ωp 2)))

/-- **The induced isomorphism `Ψ : lim H¹(G₂, E[2ⁿ]) ≃ lim H¹(G₂, E'[2ⁿ])`.** -/
def scaleLimEquiv : (sysΩ2 E hfin).L ≃ₗ[ℤ_[2]] (sysΩ2 E' hfin').L where
  toLinearMap := (hs.sysHom hfix hfin hfin').lim
  invFun := (hs'.sysHom hfix' hfin' hfin).lim
  left_inv y := Subtype.ext (funext fun n =>
    extMap_inv_hom_apply _ 1 (ScaleData.torsIso hs hfix hs' hfix' n) ((y : ∀ n, (sysΩ2 E hfin).X n) n))
  right_inv z := Subtype.ext (funext fun n =>
    extMap_hom_inv_apply _ 1 (ScaleData.torsIso hs hfix hs' hfix' n) ((z : ∀ n, (sysΩ2 E' hfin').X n) n))

theorem scaleLimEquiv_apply (y : (sysΩ2 E hfin).L) :
    scaleLimEquiv hs hfix hfin hfin' hs' hfix' y = (hs.sysHom hfix hfin hfin').lim y := rfl

theorem scaleLimEquiv_symm_apply (z : (sysΩ2 E' hfin').L) :
    (scaleLimEquiv hs hfix hfin hfin' hs' hfix').symm z = (hs'.sysHom hfix' hfin' hfin).lim z := rfl

variable [E.IsElliptic] [E'.IsElliptic]

/-- The limit of the scaling maps carries the Kummer submodule into the Kummer submodule. -/
theorem ScaleData.sysHom_lim_mem_KΩ2 (hs : ScaleData (Affine.baseChange E (Ωp 2))
    (Affine.baseChange E' (Ωp 2)) u) (hfix : ∀ σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2, σ u = u)
    {y : (sysΩ2 E hfin).L} (hy : y ∈ KΩ2 E hfin) :
    (hs.sysHom hfix hfin hfin').lim y ∈ KΩ2 E' hfin' := fun n =>
  hs.torsMap_mem_kummerRange hfix _ isOpenStab2 n (hy n)

/-- **`Ψ(K) = K'`** (naturality of the Kummer map, both directions). -/
theorem scaleLimEquiv_map_KΩ2 :
    (KΩ2 E hfin).map (scaleLimEquiv hs hfix hfin hfin' hs' hfix' : (sysΩ2 E hfin).L →ₗ[ℤ_[2]]
      (sysΩ2 E' hfin').L) = KΩ2 E' hfin' := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ScaleData.sysHom_lim_mem_KΩ2 hfin hfin' hs hfix hy
  · intro z hz
    refine ⟨(scaleLimEquiv hs hfix hfin hfin' hs' hfix').symm z, ?_, ?_⟩
    · exact ScaleData.sysHom_lim_mem_KΩ2 hfin' hfin hs' hfix' hz
    · exact (scaleLimEquiv hs hfix hfin hfin' hs' hfix').apply_symm_apply z

end Limit

/-! ## The twists `E_ℓ^{(h)}`, `E_ℓ^{(h')}` for `h ≡ h' (mod 8)` -/

section Ell

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

variable {ℓ : ℕ} {h h' : ℤ} (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
  (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2]))

/-- The scaling factor `u = c ∈ ℚ₂ ⊆ ℚ̄₂`. -/
abbrev twistU : Ωp 2 := algebraMap ℚ_[2] (Ωp 2) ((c : ℤ_[2]) : ℚ_[2])

theorem twistU_fix (σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2) : σ (twistU c) = twistU c := σ.commutes _

theorem twistU_inv_fix (σ : Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2) : σ (twistU c)⁻¹ = (twistU c)⁻¹ := by
  rw [map_inv₀, twistU_fix]

theorem odd_ne_zero_rat {k : ℤ} (hk : Odd k) : (k : ℚ) ≠ 0 := by
  rw [Int.cast_ne_zero]
  rintro rfl
  exact (Int.not_odd_iff_even.mpr (Int.even_iff.mpr rfl)) hk

include hc in
theorem twistU_sq : twistU c ^ 2 = algebraMap ℚ (Ωp 2) (h' : ℚ) / algebraMap ℚ (Ωp 2) (h : ℚ) := by
  rw [twistU, ← map_pow, hc, map_div₀, map_intCast, map_intCast, map_intCast, map_intCast]

include hc in
theorem twistU_inv_sq :
    (twistU c)⁻¹ ^ 2 = algebraMap ℚ (Ωp 2) (h : ℚ) / algebraMap ℚ (Ωp 2) (h' : ℚ) := by
  rw [inv_pow, twistU_sq c hc, inv_div]

include hh hh' hc in
/-- `E^h → E^{h'}`, `(x, y) ↦ (c²x, c³y)` (`h'/h = c²`). -/
theorem twistScale : ScaleData (Affine.baseChange (ellE ℓ h) (Ωp 2))
    (Affine.baseChange (ellE ℓ h') (Ωp 2)) (twistU c) :=
  scaleData_qtwist (Ecurve ℓ) (odd_ne_zero_rat hh) (odd_ne_zero_rat hh') (twistU_sq c hc)

include hh hh' hc in
/-- The inverse scaling `E^{h'} → E^h`. -/
theorem twistScaleInv : ScaleData (Affine.baseChange (ellE ℓ h') (Ωp 2))
    (Affine.baseChange (ellE ℓ h) (Ωp 2)) (twistU c)⁻¹ :=
  scaleData_qtwist (Ecurve ℓ) (odd_ne_zero_rat hh') (odd_ne_zero_rat hh) (twistU_inv_sq c hc)

/-- **`Ψ_c : lim_n H¹(G₂, E^h[2ⁿ]) ≃ lim_n H¹(G₂, E^{h'}[2ⁿ])`**, induced by
`(x, y) ↦ (c²x, c³y)`. -/
def twistLimEquiv
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (hfin' : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h') (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)) :
    (sysΩ2 (ellE ℓ h) hfin).L ≃ₗ[ℤ_[2]] (sysΩ2 (ellE ℓ h') hfin').L :=
  scaleLimEquiv (twistScale hh hh' c hc) (twistU_fix c) hfin hfin' (twistScaleInv hh hh' c hc)
    (twistU_inv_fix c)

theorem twistLimEquiv_map_KΩ2 [(ellE ℓ h).IsElliptic] [(ellE ℓ h').IsElliptic]
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (hfin' : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ h') (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)) :
    (KΩ2 (ellE ℓ h) hfin).map (twistLimEquiv hh hh' c hc hfin hfin' :
      (sysΩ2 (ellE ℓ h) hfin).L →ₗ[ℤ_[2]] (sysΩ2 (ellE ℓ h') hfin').L) = KΩ2 (ellE ℓ h') hfin' :=
  scaleLimEquiv_map_KΩ2 _ _ hfin hfin' _ _

end Ell

/-! ## The residual and `SquareClassNatural` -/

section Natural

open ZInQ.Contrib.GaloisPT

variable {ℓ : ℕ} (hE : ∀ h : ℤ, Odd h → (ellE ℓ h).IsElliptic)
  (loc2 : ∀ (h : ℤ) (hh : Odd h), EllLocalTwoBK (ellE ℓ h) (hE h hh))

/-- **`ExpStarCurveIsoNatural`** (TRANSCRIPTION; see the module docstring): for odd `h, h'` and
`c ∈ ℤ₂^×` with `c² = h'/h`, the dual exponentials of `E^h` and `E^{h'}` correspond under the
isomorphism `Ψ_c` induced by `(x, y) ↦ (c²x, c³y)`, up to the factor `c^k` with `k = ±1`. -/
def ExpStarCurveIsoNatural : Prop :=
  ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
    (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])),
    ∃ k ∈ ({1, -1} : Set ℤ), ∀ y,
      (loc2 h' hh').dexpΩ (twistLimEquiv hh hh' c hc (loc2 h hh).hfin (loc2 h' hh').hfin y) =
        ((c ^ k : ℤ_[2]ˣ) : ℤ_[2]) • (loc2 h hh).dexpΩ y

/-- **`SquareClassNatural`** (the `hNat` form), PROVED from `ExpStarCurveIsoNatural`. -/
theorem squareClassNatural_of_curveIso (hres : ExpStarCurveIsoNatural hE loc2) :
    ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h'), h ≡ h' [ZMOD 8] →
      ∃ (Ψ : (sysΩ2 (ellE ℓ h) (loc2 h hh).hfin).L ≃ₗ[ℤ_[2]]
          (sysΩ2 (ellE ℓ h') (loc2 h' hh').hfin).L) (u : ℤ_[2]ˣ),
        (@KΩ2 (ellE ℓ h) (hE h hh) (loc2 h hh).hfin).map
            (Ψ : (sysΩ2 (ellE ℓ h) (loc2 h hh).hfin).L →ₗ[ℤ_[2]]
              (sysΩ2 (ellE ℓ h') (loc2 h' hh').hfin).L) =
          @KΩ2 (ellE ℓ h') (hE h' hh') (loc2 h' hh').hfin ∧
        ∀ y, (loc2 h' hh').dexpΩ (Ψ y) = (u : ℤ_[2]) • (loc2 h hh).dexpΩ y := by
  intro h h' hh hh' hcong
  obtain ⟨c, hc⟩ := exists_unit_sq_of_mod8 hh hh' hcong
  obtain ⟨k, -, hk⟩ := hres h h' hh hh' c hc
  exact ⟨twistLimEquiv hh hh' c hc _ _, c ^ k,
    @twistLimEquiv_map_KΩ2 ℓ h h' hh hh' c hc (hE h hh) (hE h' hh') _ _, hk⟩

end Natural

end ZInQ.Manuscript.RC.Even.ExpStar
