import ZInQKernel.Contrib.OneProof.AppEK1.PositiveTower
import ZInQKernel.Contrib.OneProof.AppEK1.CentralIdentification

/-!
# The central objects of (E.6)–(E.8) on the genuine modules

Manuscript App. E, proof of Proposition `ex:app-central-calibration` (tex 7614–7779). At the
central level `n = 2` (the `k = 0` part of the constituent tower `primTower`, where
`ℤ[Γ_2](χ_x κ⁻¹) ⊗ E[2^i] ≅ E[2^i](χ_h)` by `centralCollapse`), the compact cohomology of
`T = T₂(E^h)` is the inverse limit over the precision `i`. This file defines, from the existing
genuine objects:

* `precLim T q k` — `lim_i H^q(G, M_{k,i})` at a fixed level `k`, for any coefficient tower,
  and `precLimMap` for a morphism of towers;
* `HGlob q = H^q(G_{ℚ,S}, T)`, `HLoc v q = H^q(ℚ_v, T)` (along `locMap`),
  `HReal q = H^q(ℝ, T)` (along `realLocMap`), the localizations `locH v q`, `realLocH q`;
* `PosH q = lim_i H^q(C⁺_{2,i})`, the central positive complex `C_h⁺` (`posTowerH` at `k = 0`);
* `Pts`, the twisted action `twAct σ P = χ_x(σ⁻¹)·σP` (the action of `centralCollapse_smul`),
  `Dtw = E(ℚ_S)[2^∞]`, `H0D = H⁰(ℚ, D)`, `H0Dloc v = H⁰(ℚ_v, D)` and the restriction
  `resD v : H⁰(ℚ, D) → H⁰(ℚ_v, D)`, PROVED injective;
* for a central identification `ι` at two (`CentralComparison`, e.g. `centralIdent`), the
  localization `kumLoc ι : H¹(ℚ_S, T) → H¹(ℚ₂, T_τ) = LocLim E τ`, the image `J₂ ι` of global
  `H¹` in `L₂ = H¹(ℚ₂, T_τ)/H¹_f = L2 E τ`, and `L₂/J₂`;
* the lengths: `lenH2glob = ℓH²_glob`, `gv v = g_v`, `g`, `r q = ℓH^q(ℝ,T)`,
  `iJ ι = i = ℓ(L₂/J₂)`, `kK = k` (torsion length of `K = ker(H¹_glob → H¹_ℝ)`),
  `mK = m` (free index of `K`), `gTors = ℓ (H¹_glob)_tors`, `p₀ = ℓ P_tors`,
  `lenH2pos = ℓH²(C_h⁺)`, `cokerR = coker(H¹_glob → H¹_ℝ)`.

All lengths are `Module.length ℤ` (`ℕ∞`-valued); for finite `2`-primary groups this is the
`ℤ₂`-length of the manuscript. Kinds: genuine definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1

/-! ### Limits over the precision at a fixed level -/

section PrecLim

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T : IwTower G)

/-- **`lim_i H^q(G, M_{k,i})`** at a fixed level `k`: the precision-compatible families. -/
def precLim (q k : ℕ) : AddSubgroup (∀ i : ℕ, T.H q k i) where
  carrier := {c | ∀ i, T.precH q k i (c (i + 1)) = c i}
  add_mem' {c d} hc hd i := by simp only [Pi.add_apply, map_add, hc i, hd i]
  zero_mem' _ := map_zero _
  neg_mem' {c} hc i := by simp only [Pi.neg_apply, map_neg, hc i]

variable {T} {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {T' : IwTower H}
  {φ : H →ₜ* G}

/-- The map of precision limits induced by a morphism of towers. -/
def precLimMap (F : T.Hom T' φ) (q k : ℕ) : precLim T q k →+ precLim T' q k where
  toFun c := ⟨fun i => F.mapH q k i (c.1 i), fun i => by
    rw [← LinearMap.comp_apply, ← F.mapH_precH, LinearMap.comp_apply, c.2 i]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem precLimMap_val (F : T.Hom T' φ) (q k : ℕ) (c : precLim T q k) (i : ℕ) :
    (precLimMap F q k c).1 i = F.mapH q k i (c.1 i) :=
  rfl

end PrecLim

/-! ### The central global, local and real cohomology of `T = T₂(E^h)` -/

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **`H^q(ℚ_S/ℚ, T)`**, `T = T₂E ⊗ χ_h`: `lim_i H^q(G_{ℚ,S}, ℤ[Γ_2](χ_x κ⁻¹) ⊗ E[2^i])`. -/
abbrev HGlob (q : ℕ) : Type := precLim (primTower E fam hN x) q 0

/-- **`H^q(ℚ_v, T)`**: `lim_i H^q(G_{ℚ_v}, M_{2,i})`, `G_{ℚ_v}` acting through `locMap`. -/
abbrev HLoc (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) : Type :=
  precLim ((primTower E fam hN x).restrict (locMap ℚ (familyPlaces fam) v)) q 0

/-- **`H^q(ℝ, T)`**: `lim_i H^q(G_ℝ, M_{2,i})`, `G_ℝ` acting through `realLocMap`. -/
abbrev HReal (q : ℕ) : Type :=
  precLim ((primTower E fam hN x).restrict (realLocMap (familyPlaces fam))) q 0

/-- **The localization** `H^q(ℚ_S, T) → H^q(ℚ_v, T)`. -/
def locH (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) : HGlob E fam hN x q →+ HLoc E fam hN x v q :=
  precLimMap ((primTower E fam hN x).restrictHom (locMap ℚ (familyPlaces fam) v)) q 0

/-- **The restriction to the real place** `H^q(ℚ_S, T) → H^q(ℝ, T)`. -/
def realLocH (q : ℕ) : HGlob E fam hN x q →+ HReal E fam hN x q :=
  precLimMap ((primTower E fam hN x).restrictHom (realLocMap (familyPlaces fam))) q 0

/-- **`H^q(C_h⁺) = lim_i H^q(C⁺_{2,i})`**, the central positive complex. -/
def posLim (q : ℤ) : AddSubgroup (∀ i : ℕ, posTowerH (primTower E fam hN x) q 0 i) where
  carrier := {c | ∀ i, posPrecH (primTower E fam hN x) q 0 i (c (i + 1)) = c i}
  add_mem' {c d} hc hd i := by simp only [Pi.add_apply, map_add, hc i, hd i]
  zero_mem' _ := map_zero _
  neg_mem' {c} hc i := by simp only [Pi.neg_apply, map_neg, hc i]

/-- `H^q(C_h⁺)` as a type. -/
abbrev PosH (q : ℤ) : Type := posLim E fam hN x q

/-! ### `D = E^h[2^∞]` and its invariants -/

/-- The points `E(ℚ_S)`. -/
abbrev Pts : Type := (E.baseChange (KS ℚ (familyPlaces fam))).toAffine.Point

open scoped Classical in
/-- **The twisted action** `σ ⋆ P = χ_x(σ⁻¹) · σP` on `E(ℚ_S)` (the action of `G_{ℚ,S}` on
`T = T₂E ⊗ χ_h` under `centralCollapse_smul`). -/
def twAct (σ : GKS ℚ (familyPlaces fam)) : Pts E fam →+ Pts E fam :=
  (zsmulAddGroupHom ((famChar fam hN x σ⁻¹ : ℤˣ) : ℤ)).comp
    (Affine.Point.map (W' := E) (galS ℚ (familyPlaces fam) σ).toAlgHom)

/-- **`D = E(ℚ_S)[2^∞]`**, the `2`-primary torsion of `E(ℚ_S)`. -/
abbrev Dtw : AddSubgroup (Pts E fam) := AddCommGroup.primaryComponent (Pts E fam) 2

/-- **`H⁰(ℚ, D)`**: the `2`-primary points fixed by the twisted action (`E^h(ℚ)[2^∞]`). -/
def H0D : AddSubgroup (Pts E fam) :=
  Dtw E fam ⊓ ⨅ σ : GKS ℚ (familyPlaces fam), AddMonoidHom.eqLocus (twAct E fam hN x σ)
    (AddMonoidHom.id _)

/-- **`H⁰(ℚ_v, D)`**: the `2`-primary points fixed by the twisted action of `G_{ℚ_v}`
(through `locMap`), i.e. `E^h(ℚ_v)[2^∞]`. -/
def H0Dloc (v : HeightOneSpectrum (𝓞 ℚ)) : AddSubgroup (Pts E fam) :=
  Dtw E fam ⊓ ⨅ σ : Gloc ℚ v,
    AddMonoidHom.eqLocus (twAct E fam hN x (locMap ℚ (familyPlaces fam) v σ)) (AddMonoidHom.id _)

theorem H0D_le_H0Dloc (v : HeightOneSpectrum (𝓞 ℚ)) : H0D E fam hN x ≤ H0Dloc E fam hN x v :=
  inf_le_inf_left _ (le_iInf fun σ => iInf_le _ (locMap ℚ (familyPlaces fam) v σ))

/-- **The restriction** `H⁰(ℚ, D) → H⁰(ℚ_v, D)`. -/
def resD (v : HeightOneSpectrum (𝓞 ℚ)) : H0D E fam hN x →+ H0Dloc E fam hN x v :=
  AddSubgroup.inclusion (H0D_le_H0Dloc E fam hN x v)

/-- **Restriction `H⁰(ℚ, D) → H⁰(ℚ_v, D)` is injective** (tex 7731–7733, at `v = 2`). PROVED. -/
theorem resD_injective (v : HeightOneSpectrum (𝓞 ℚ)) : Function.Injective (resD E fam hN x v) :=
  AddSubgroup.inclusion_injective _

end Central

section CoefChange

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T : IwTower G)
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  {NN : ℕ → Type} [∀ i, AddCommGroup (NN i)] [∀ i, DistribMulAction H (NN i)]
  [∀ i, TopologicalSpace (NN i)] [∀ i, DiscreteTopology (NN i)] [∀ i, ContinuousAdd (NN i)]
  [∀ i, ContinuousSMul H (NN i)]
  (f : ∀ i, T.M 0 i →ₗ[ℤ] NN i) (hf : ∀ i (h : H) (m : T.M 0 i), f i (φ h • m) = h • f i m)
  (t : ∀ i, NN (i + 1) →ₗ[ℤ] NN i) (ht : ∀ i (h : H) (m : NN (i + 1)), t i (h • m) = h • t i m)

/-- `H^q(G, M_{0,i}) → H^q(H, N_i)` along `φ` and an equivariant coefficient map `f_i`. -/
abbrev coefLocMap (q i : ℕ) : T.H q 0 i →ₗ[ℤ] contCohomology ℤ H (NN i) q :=
  (contCohomologyMap φ (f i) continuous_of_discreteTopology (hf i) q).hom

include ht in
theorem coefLocMap_prec (hc : ∀ i, f i ∘ₗ T.prec 0 i = t i ∘ₗ f (i + 1)) (q i : ℕ)
    (c : T.H q 0 (i + 1)) :
    (contCohomologyMap (ContinuousMonoidHom.id H) (t i) continuous_of_discreteTopology
        (idCompat (ht i)) q).hom (coefLocMap T φ f hf q (i + 1) c) =
      coefLocMap T φ f hf q i (T.precH q 0 i c) := by
  have h := cohMap_square φ _ (T.prec_smul 0 i) _ (ht i) _ (hf (i + 1)) _ (hf i) (hc i) q
  exact (DFunLike.congr_fun h c).symm

end CoefChange

/-! ### The local quotient at two and the image of global `H¹` -/

section Central2

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} {τ : LocType2} (ι : CentralComparison E fam hN x τ)

/-- The coefficient identification `ι_i` as a `ℤ`-linear map. -/
abbrev iotaLin (i : ℕ) :
    (primTower E fam hN x).M 0 i →ₗ[ℤ] TorsAlg QTwo (locCurve E τ) (2 ^ i) :=
  (ι.toEquiv i).toIntLinearEquiv.toLinearMap

/-- **`H¹(G_{ℚ,S}, M_{2,i}) → H¹(G_{ℚ₂}, B_τ[2^i])`**: restriction along `locMap` followed by
`ι`. -/
abbrev kumLocMap (i : ℕ) : (primTower E fam hN x).H 1 0 i →ₗ[ℤ] LocH1 E τ i :=
  coefLocMap (primTower E fam hN x) (locMap ℚ (familyPlaces fam) placeTwo) (iotaLin ι)
    ι.equivariant 1 i

theorem kumLocMap_prec (i : ℕ) (c : (primTower E fam hN x).H 1 0 (i + 1)) :
    (locTrans E τ i).hom (kumLocMap ι (i + 1) c) =
      kumLocMap ι i ((primTower E fam hN x).precH 1 0 i c) :=
  coefLocMap_prec (primTower E fam hN x) (locMap ℚ (familyPlaces fam) placeTwo) (iotaLin ι)
    ι.equivariant (fun i => twoMulTors (locCurve E τ) i) (fun i => twoMulTors_smul _ i)
    (fun i => LinearMap.ext fun m => ι.compat i m) 1 i c

/-- **The localization at two** `H¹(ℚ_S, T) → H¹(ℚ₂, T_τ) = LocLim E τ`. -/
def kumLoc : HGlob E fam hN x 1 →+ LocLim E τ where
  toFun c := ⟨fun i => kumLocMap ι i (c.1 i), fun i => by
    rw [kumLocMap_prec, c.2 i]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

variable [E.IsElliptic]

/-- **`J₂`**: the image of global `H¹` in `L₂ = H¹(ℚ₂, T_τ)/H¹_f`. -/
def J₂ : AddSubgroup (L2 E τ) :=
  ((L2.mk E τ).toAddMonoidHom.comp (kumLoc ι)).range

/-- **`L₂/J₂`.** -/
abbrev L2modJ2 : Type := L2 E τ ⧸ J₂ ι

/-- `i = ℓ(L₂/J₂)`. -/
abbrev iJ : ℕ∞ := length ℤ (L2modJ2 ι)

end Central2

/-! ### The central lengths -/

section Lengths

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- `ℓ H²_glob`. -/
abbrev lenH2glob : ℕ∞ := length ℤ (HGlob E fam hN x 2)

/-- `g_v = ℓ E^h(ℚ_v)[2^∞] = ℓ H⁰(ℚ_v, D)`. -/
abbrev gv (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ∞ := length ℤ (H0Dloc E fam hN x v)

/-- `g = ℓ E^h(ℚ)[2^∞] = ℓ H⁰(ℚ, D)`. -/
abbrev gG : ℕ∞ := length ℤ (H0D E fam hN x)

/-- `r_q = ℓ H^q(ℝ, T)`. -/
abbrev rR (q : ℕ) : ℕ∞ := length ℤ (HReal E fam hN x q)

/-- `H¹_glob → H¹_ℝ`, `ℤ`-linear. -/
abbrev realLin1 : HGlob E fam hN x 1 →ₗ[ℤ] HReal E fam hN x 1 :=
  (realLocH E fam hN x 1).toIntLinearMap

/-- `K = ker(H¹_glob → H¹_ℝ)`. -/
abbrev Kker : Submodule ℤ (HGlob E fam hN x 1) := LinearMap.ker (realLin1 E fam hN x)

/-- `k`, the torsion length of `K`. -/
abbrev kK : ℕ∞ :=
  length ℤ (Kker E fam hN x ⊓ Submodule.torsion ℤ (HGlob E fam hN x 1) :
    Submodule ℤ (HGlob E fam hN x 1))

/-- `m`, the free index of `K` in `H¹_glob`: `ℓ((H¹/H¹_tors)/(image of K))`. -/
abbrev mK : ℕ∞ :=
  length ℤ (HGlob E fam hN x 1 ⧸ (Kker E fam hN x ⊔ Submodule.torsion ℤ (HGlob E fam hN x 1)))

/-- `ℓ (H¹_glob)_tors`. -/
abbrev gTors : ℕ∞ := length ℤ (Submodule.torsion ℤ (HGlob E fam hN x 1))

/-- `coker(H¹_glob → H¹_ℝ)`. -/
abbrev cokerR : Type := HReal E fam hN x 1 ⧸ (realLocH E fam hN x 1).range

/-- `p₀ = ℓ P_tors`, `P = H¹(C_h⁺)`. -/
abbrev p₀ : ℕ∞ := length ℤ (Submodule.torsion ℤ (PosH E fam hN x 1))

/-- `ℓ H²(C_h⁺)`. -/
abbrev lenH2pos : ℕ∞ := length ℤ (PosH E fam hN x 2)

end Lengths

end ZInQ.Manuscript.MsAppELengths
