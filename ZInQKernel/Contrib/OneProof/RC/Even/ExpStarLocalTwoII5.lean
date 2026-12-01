import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarSquareClass

/-! # Local data at `2`, Bloch–Kato p. 352 form, with the kernel of `exp*` from Berger Prop. II.5

Two printed restatements of the local leaves at `2`, combined in one structure `EllLocalTwoII5`.

**(T10) The Kummer image.** Bloch–Kato (*L-functions and Tamagawa numbers of motives*,
Grothendieck Festschrift I, 1990), p. 352: "For the Tate module T of an abelian variety A, these
three subgroups coincide and equal the image of A(K) in H¹(K, T)", with p. 354: "(3.7.3)
H¹_*(K, T) ≝ ι⁻¹(H¹_*(K, T ⊗ ℚ)); ι : H¹(K, T) → H¹(K, T ⊗ ℚ) (* = e, f, g)". As a Prop on the
integral module `HT` with its rational map `rat = ι`: `BlochKatoP352 K : ∀ x, x ∈ K ↔ rat x ∈ H¹_f`,
and, for `* = g`, `BlochKatoP352g K : ∀ x, x ∈ K ↔ rat x ∈ H¹_g`. With `ker exp* = H¹_g` the `g`-form
alone gives both `DexpKillsKummer` and `DexpKerLeKummer` (`dexpKillsKummer_of_P352g`,
`dexpKerLeKummer_of_P352g`), with no torsion-freeness hypothesis; the `f`-form needs `H¹_f = H¹_g` as
well (`dexpKillsKummer_of_P352`, `dexpKerLeKummer_of_P352`). (p. 352 is stated for the total Tate module `T = ∏_ℓ T_ℓ`, with (3.7.4)
`H¹_*(K, T) ≝ ∏ H¹_*(K, T_ℓ)`; the passage to the `2`-part is a printed definition plus the
elementary step that the image of `A(K)` in `∏_ℓ H¹(K, T_ℓ)` projects onto its image in
`H¹(K, T₂)`, not formalized here.) That `K = KΩ2` is the image of `E(ℚ₂)` is PROVED
(`KΩ2_eq_range_points`).

**(T14) The kernel of `exp*`.** Berger (*Bloch and Kato's exponential map: three explicit formulas*,
Doc. Math. Extra Vol. Kato (2003)), p. 116: "PROPOSITION II.5. If V is a de Rham representation,
then the map from D_dR(V) to H¹(K, B_dR ⊗_{ℚ_p} V) defined by x ↦ [g ↦ log(χ(ḡ))x] is an
isomorphism, and the dual exponential map exp*_{V*(1)} : H¹(K, V) → D_dR(V) is equal to the
composition of the map H¹(K, V) → H¹(K, B_dR ⊗_{ℚ_p} V) with the inverse of this isomorphism."
(introduced as "valid for any field K"; it is followed by "Let us now return to a crystalline
representation V of G_F", so it is outside the chapter's crystalline standing hypothesis), together
with p. 101: "… to define Bloch and Kato's dual exponential map exp*_{K,V*(1)} : H¹(K, V) →
Fil⁰ D_dR(V)" (codomain `Fil⁰`), and Bloch–Kato p. 353: "(3.7.2) … H¹_g(K, V) =
Ker(H¹(K, V) → H¹(K, B_DR ⊗ V))". `V = V₂(E)` is de Rham by Bloch–Kato Ex. 3.11, p. 361.
Modelled by `KatoFormulaData` (the map `loc`, the isomorphism `κ`, `Fil⁰`, and the coordinate on
`Fil⁰` in which `expStarV` is read); `bergerKernelRemark_of_II5` PROVES `ker expStarV = H¹_g`.

**The combined structure carries only what is consumed.** `EllLocalTwoII5` holds the kernel remark
`ker exp* = H¹_g` (field `hB`) and the `g`-form of p. 352 (field `hP352`); these are all that
`dexpKillsKummer` and `dexpKerLeKummer` use, and no field constrains `BK.He` or `BK.Hf`. The Prop. II.5
route remains one way to supply `hB`: `EllLocalTwoII5.ofKatoFormula` builds the structure from Kato's
formula data, Prop. II.5, (3.7.2), (3.11.2) and the `f`-form of p. 352, so the structure is a weakening
of that form.

The fields of `BK` are read as Bloch–Kato's objects for `V₂(E)` over `ℚ₂` (the reading of the local
data, TRANSCRIPTION); `expStarV` is the dual exponential in a fixed basis of the one-dimensional
`Fil⁰ D_dR(V)`.
-/

universe u v w₁ w₂

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Submodule

namespace BlochKatoLocalData

variable {HT : Type u} [AddCommGroup HT] [Module ℤ_[2] HT] (D : BlochKatoLocalData.{u, v} HT)

/-- **Bloch–Kato, p. 352, with (3.7.3), p. 354** (PRINTED; module docstring): the integral
subgroup `H¹_f(K, T) = ι⁻¹(H¹_f(K, V))` is the image of `A(K)`, here the submodule `K`. -/
def BlochKatoP352 (K : Submodule ℤ_[2] HT) : Prop := ∀ x : HT, x ∈ K ↔ D.rat x ∈ D.Hf

/-- `exp*` kills the Kummer image, from the p. 352 form (PROVED). -/
theorem dexpKillsKummer_of_P352 (K : Submodule ℤ_[2] HT) (dexp : HT →ₗ[ℤ_[2]] ℚ_[2])
    (hdexp : ∀ x, dexp x = D.expStarV (D.rat x)) (hB : D.BergerKernelRemark)
    (hBK2 : D.BlochKatoEx3112) (hP : D.BlochKatoP352 K) : DexpKillsKummer dexp K := by
  intro x hx
  have h1 : D.rat x ∈ LinearMap.ker D.expStarV := by
    rw [hB, ← hBK2.2]
    exact (hP x).mp hx
  rw [LinearMap.mem_ker, hdexp]
  exact h1

/-- The kernel of `exp*` lies in the Kummer image, from the p. 352 form (PROVED; no
torsion-freeness hypothesis). -/
theorem dexpKerLeKummer_of_P352 (K : Submodule ℤ_[2] HT) (dexp : HT →ₗ[ℤ_[2]] ℚ_[2])
    (hdexp : ∀ x, dexp x = D.expStarV (D.rat x)) (hB : D.BergerKernelRemark)
    (hBK2 : D.BlochKatoEx3112) (hP : D.BlochKatoP352 K) : DexpKerLeKummer dexp K := by
  intro x hx
  rw [LinearMap.mem_ker, hdexp] at hx
  have h1 : D.rat x ∈ D.Hg := by
    rw [← hB]
    exact hx
  rw [← hBK2.2] at h1
  exact (hP x).mpr h1

/-- **Transport of the p. 352 form** along a linear isomorphism carrying `K'` onto `K`: in terms of
`D` and `e` (for the pulled-back data, whose `rat` is `D.rat ∘ e` and whose `H¹_f` is `D`'s). -/
theorem p352_transport {HT' : Type w₁} [AddCommGroup HT'] [Module ℤ_[2] HT']
    (e : HT' ≃ₗ[ℤ_[2]] HT) {K : Submodule ℤ_[2] HT} {K' : Submodule ℤ_[2] HT'}
    (hK : K'.map (e : HT' →ₗ[ℤ_[2]] HT) = K) (hP : D.BlochKatoP352 K) :
    ∀ x : HT', x ∈ K' ↔ D.rat (e x) ∈ D.Hf := by
  intro x
  rw [← hP, ← hK]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', hxx'⟩
    rw [e.injective hxx'] at hx'
    exact hx'

/-- **Bloch–Kato, p. 352, with (3.7.3), p. 354, for `* = g`** (PRINTED; module docstring): the integral
subgroup `H¹_g(K, T) = ι⁻¹(H¹_g(K, V))` is the image of `A(K)`, here the submodule `K` (p. 352: "these
three subgroups coincide and equal the image of A(K)"; proved as (3.11.2), p. 361). -/
def BlochKatoP352g (K : Submodule ℤ_[2] HT) : Prop := ∀ x : HT, x ∈ K ↔ D.rat x ∈ D.Hg

/-- `exp*` kills the Kummer image, from the `g`-form of p. 352 (PROVED). -/
theorem dexpKillsKummer_of_P352g (K : Submodule ℤ_[2] HT) (dexp : HT →ₗ[ℤ_[2]] ℚ_[2])
    (hdexp : ∀ x, dexp x = D.expStarV (D.rat x)) (hB : D.BergerKernelRemark)
    (hP : D.BlochKatoP352g K) : DexpKillsKummer dexp K := by
  intro x hx
  have h1 : D.rat x ∈ LinearMap.ker D.expStarV := by
    rw [hB]
    exact (hP x).mp hx
  rw [LinearMap.mem_ker, hdexp]
  exact h1

/-- The kernel of `exp*` lies in the Kummer image, from the `g`-form of p. 352 (PROVED; no
torsion-freeness hypothesis). -/
theorem dexpKerLeKummer_of_P352g (K : Submodule ℤ_[2] HT) (dexp : HT →ₗ[ℤ_[2]] ℚ_[2])
    (hdexp : ∀ x, dexp x = D.expStarV (D.rat x)) (hB : D.BergerKernelRemark)
    (hP : D.BlochKatoP352g K) : DexpKerLeKummer dexp K := by
  intro x hx
  rw [LinearMap.mem_ker, hdexp] at hx
  have h1 : D.rat x ∈ D.Hg := by
    rw [← hB]
    exact hx
  exact (hP x).mpr h1

/-- **Transport of the `g`-form of p. 352** along a linear isomorphism carrying `K'` onto `K`. -/
theorem p352g_transport {HT' : Type w₁} [AddCommGroup HT'] [Module ℤ_[2] HT']
    (e : HT' ≃ₗ[ℤ_[2]] HT) {K : Submodule ℤ_[2] HT} {K' : Submodule ℤ_[2] HT'}
    (hK : K'.map (e : HT' →ₗ[ℤ_[2]] HT) = K) (hP : D.BlochKatoP352g K) :
    ∀ x : HT', x ∈ K' ↔ D.rat (e x) ∈ D.Hg := by
  intro x
  rw [← hP, ← hK]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', hxx'⟩
    rw [e.injective hxx'] at hx'
    exact hx'

/-- **Kato's formula data** (Berger, Prop. II.5): the map `loc : H¹(K, V) → H¹(K, B_dR ⊗ V)`, the
isomorphism `κ : D_dR(V) ≃ H¹(K, B_dR ⊗ V)` of Prop. II.5, `Fil⁰ D_dR(V)`, and the coordinate on
`Fil⁰` (injective: a fixed basis of the one-dimensional `Fil⁰ D_dR(V)`). -/
structure KatoFormulaData where
  HB : Type w₁
  [acgB : AddCommGroup HB]
  [modB : Module ℚ_[2] HB]
  loc : D.HV →ₗ[ℚ_[2]] HB
  DdR : Type w₂
  [acgD : AddCommGroup DdR]
  [modD : Module ℚ_[2] DdR]
  κ : DdR ≃ₗ[ℚ_[2]] HB
  Fil0 : Submodule ℚ_[2] DdR
  coord : Fil0 →ₗ[ℚ_[2]] ℚ_[2]
  coord_injective : Function.Injective coord

attribute [local instance] KatoFormulaData.acgB KatoFormulaData.modB KatoFormulaData.acgD
  KatoFormulaData.modD

namespace KatoFormulaData

variable {D} (KF : KatoFormulaData.{u, v, w₁, w₂} D)

/-- **Berger, Prop. II.5, p. 116, with the definition p. 101** (PRINTED; module docstring): `exp*`
is `κ⁻¹ ∘ loc`, it lands in `Fil⁰ D_dR(V)`, and `expStarV` is its coordinate. -/
def KatoFormulaII5 : Prop :=
  ∀ y : D.HV, ∃ h : KF.κ.symm (KF.loc y) ∈ KF.Fil0, D.expStarV y = KF.coord ⟨_, h⟩

/-- **Bloch–Kato (3.7.2), p. 353** (PRINTED definition): `H¹_g(K, V) = ker(H¹(K, V) →
H¹(K, B_dR ⊗ V))`. -/
def BlochKato372 : Prop := D.Hg = LinearMap.ker KF.loc

/-- **`ker exp* = H¹_g`** (`BergerKernelRemark`), PROVED from Prop. II.5 and (3.7.2): `κ⁻¹` is an
isomorphism and the coordinate is injective on `Fil⁰`. -/
theorem bergerKernelRemark_of_II5 (hII5 : KF.KatoFormulaII5) (h372 : KF.BlochKato372) :
    D.BergerKernelRemark := by
  show LinearMap.ker D.expStarV = D.Hg
  rw [h372]
  ext y
  obtain ⟨h, hy⟩ := hII5 y
  rw [LinearMap.mem_ker, LinearMap.mem_ker, hy]
  constructor
  · intro h0
    have h1 : (⟨KF.κ.symm (KF.loc y), h⟩ : KF.Fil0) = 0 :=
      KF.coord_injective (h0.trans (map_zero KF.coord).symm)
    have h2 : KF.κ.symm (KF.loc y) = 0 := congrArg Subtype.val h1
    rw [← KF.κ.apply_symm_apply (KF.loc y), h2, map_zero]
  · intro h0
    have h1 : (⟨KF.κ.symm (KF.loc y), h⟩ : KF.Fil0) = 0 := by
      apply Subtype.ext
      show KF.κ.symm (KF.loc y) = 0
      rw [h0, map_zero]
    rw [h1, map_zero]

end KatoFormulaData

end BlochKatoLocalData

/-! ## The combined local data at `2` -/

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

/-- **The local data at `2` of one elliptic curve, in the p. 352 form, with the kernel of `exp*`**
(module docstring). -/
structure EllLocalTwoII5 (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) where
  /-- the levels are finite (cited, as the six-term lane's local finiteness) -/
  hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)
  /-- the dual exponential in a fixed basis of `Fil⁰ D_dR` -/
  dexpΩ : (sysΩ2 E hfin).L →ₗ[ℤ_[2]] ℚ_[2]
  /-- Bloch–Kato's local data -/
  BK : BlochKatoLocalData.{0, 0} (sysΩ2 E hfin).L
  /-- `dexpΩ = expStarV ∘ rat` -/
  hdexp : ∀ y, dexpΩ y = BK.expStarV (BK.rat y)
  /-- the kernel of `exp*` is `H¹_g` (from Berger, Prop. II.5, p. 116 with p. 101, and Bloch–Kato
  (3.7.2), p. 353: `ofKatoFormula`) -/
  hB : BK.BergerKernelRemark
  /-- Bloch–Kato, p. 352, with (3.7.3), p. 354, for `* = g` (PRINTED; proved as (3.11.2), p. 361;
  total Tate module → `2`-part elementary) -/
  hP352 : BK.BlochKatoP352g (KΩ2 E hfin)

namespace EllLocalTwoII5

variable {E : WeierstrassCurve ℚ} {hE : E.IsElliptic} (T : EllLocalTwoII5 E hE)

/-- **The Prop. II.5 form gives the structure** (PROVED): Kato's formula data with Berger's
Prop. II.5 and (3.7.2) give the kernel remark, and (3.11.2) turns the `f`-form of p. 352 into the
`g`-form. -/
def ofKatoFormula (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (dexpΩ : (sysΩ2 E hfin).L →ₗ[ℤ_[2]] ℚ_[2]) (BK : BlochKatoLocalData.{0, 0} (sysΩ2 E hfin).L)
    (hdexp : ∀ y, dexpΩ y = BK.expStarV (BK.rat y)) (KF : BK.KatoFormulaData.{0, 0, 0, 0})
    (hII5 : KF.KatoFormulaII5) (h372 : KF.BlochKato372) (hBK2 : BK.BlochKatoEx3112)
    (hP352 : BK.BlochKatoP352 (KΩ2 E hfin)) : EllLocalTwoII5 E hE :=
  ⟨hfin, dexpΩ, BK, hdexp, KF.bergerKernelRemark_of_II5 hII5 h372,
    fun x => (hP352 x).trans (by rw [hBK2.2])⟩

/-- The local module `H = lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))`. -/
abbrev H : Type := (sysΩ2 E T.hfin).L

/-- Its Kummer submodule `H¹_f(ℚ₂, T)`. -/
abbrev K : Submodule ℤ_[2] T.H := KΩ2 E T.hfin

/-- `exp*` kills the Kummer image (PROVED). -/
theorem dexpKillsKummer : DexpKillsKummer T.dexpΩ (KΩ2 E T.hfin) :=
  T.BK.dexpKillsKummer_of_P352g _ T.dexpΩ T.hdexp T.hB T.hP352

/-- The kernel of `exp*` lies in the Kummer image (PROVED; no torsion-freeness hypothesis). -/
theorem dexpKerLeKummer : DexpKerLeKummer T.dexpΩ (KΩ2 E T.hfin) :=
  T.BK.dexpKerLeKummer_of_P352g _ T.dexpΩ T.hdexp T.hB T.hP352

/-- `exp*` kills the Kummer image, submodule form (PROVED). -/
theorem killsKummer : T.K ≤ LinearMap.ker T.dexpΩ := T.dexpKillsKummer

/-- The local `e₂` of `E`. -/
def e2 : ℤ := e2Of T.K T.dexpΩ

/-- **The six-term transport of the p. 352 form** (replacing the transport of the span form): for
any isomorphism `e : HT' ≃ H` carrying `K'` onto `K`, `x ∈ K' ↔ rat (e x) ∈ H¹_g`. -/
theorem p352_comap {HT' : Type} [AddCommGroup HT'] [Module ℤ_[2] HT'] (e : HT' ≃ₗ[ℤ_[2]] T.H)
    {K' : Submodule ℤ_[2] HT'} (hK : K'.map (e : HT' →ₗ[ℤ_[2]] T.H) = T.K) :
    ∀ x : HT', x ∈ K' ↔ T.BK.rat (e x) ∈ T.BK.Hg :=
  T.BK.p352g_transport e hK T.hP352

/-- The kernel facts on a module carried onto `H` by `e`, with `dexp = dexpΩ ∘ e` (PROVED). -/
theorem dexpKillsKummer_comap {HT' : Type} [AddCommGroup HT'] [Module ℤ_[2] HT']
    (e : HT' ≃ₗ[ℤ_[2]] T.H) {K' : Submodule ℤ_[2] HT'}
    (hK : K'.map (e : HT' →ₗ[ℤ_[2]] T.H) = T.K) :
    DexpKillsKummer (T.dexpΩ ∘ₗ (e : HT' →ₗ[ℤ_[2]] T.H)) K' := by
  intro x hx
  exact T.dexpKillsKummer ((T.hP352 (e x)).mpr ((T.p352_comap e hK x).mp hx))

/-- The kernel of `dexpΩ ∘ e` lies in `K'` (PROVED; no torsion-freeness hypothesis). -/
theorem dexpKerLeKummer_comap {HT' : Type} [AddCommGroup HT'] [Module ℤ_[2] HT']
    (e : HT' ≃ₗ[ℤ_[2]] T.H) {K' : Submodule ℤ_[2] HT'}
    (hK : K'.map (e : HT' →ₗ[ℤ_[2]] T.H) = T.K) :
    DexpKerLeKummer (T.dexpΩ ∘ₗ (e : HT' →ₗ[ℤ_[2]] T.H)) K' := by
  intro x hx
  exact (T.p352_comap e hK x).mpr ((T.hP352 (e x)).mp (T.dexpKerLeKummer hx))

end EllLocalTwoII5

/-! ## Square-class naturality over the combined local data -/

section Natural

variable {ℓ : ℕ} (hE : ∀ h : ℤ, Odd h → (ellE ℓ h).IsElliptic)
  (loc2 : ∀ (h : ℤ) (hh : Odd h), EllLocalTwoII5 (ellE ℓ h) (hE h hh))

/-- `ExpStarCurveIsoNatural` over `EllLocalTwoII5` (the same TRANSCRIPTION as in
`ExpStarSquareClass`). -/
def ExpStarCurveIsoNaturalII5 : Prop :=
  ∀ (h h' : ℤ) (hh : Odd h) (hh' : Odd h') (c : ℤ_[2]ˣ)
    (hc : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 = (h' : ℚ_[2]) / (h : ℚ_[2])),
    ∃ k ∈ ({1, -1} : Set ℤ), ∀ y,
      (loc2 h' hh').dexpΩ (twistLimEquiv hh hh' c hc (loc2 h hh).hfin (loc2 h' hh').hfin y) =
        ((c ^ k : ℤ_[2]ˣ) : ℤ_[2]) • (loc2 h hh).dexpΩ y

/-- **`SquareClassNatural`** (the `hNat` form) over `EllLocalTwoII5`, PROVED from the residual. -/
theorem squareClassNatural_of_curveIsoII5 (hres : ExpStarCurveIsoNaturalII5 hE loc2) :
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
