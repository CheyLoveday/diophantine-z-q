import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralObjects
import ZInQKernel.Contrib.OneProof.MsAppELengths.LengthAlgebra
import ZInQKernel.Contrib.OneProof.MsAppELengths.RealSurjective
import ZInQKernel.Contrib.OneProof.MsAppELengths.CharacterLength

/-!
# The exact sequences of (E.6)–(E.7) on the central objects, and their length identities

Manuscript App. E, proof of Proposition `ex:app-central-calibration` (tex 7680–7745).

## The sequences (data on the genuine objects of `CentralObjects.lean`)

* `SelConeData ι Sf h2` — the cone / Poitou–Tate sequence (tex 7697–7726)
  `0 → L₂/J₂ → H²(C_Sel) → H²_glob → ⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0`,
  with the genuine localization `locAll` in the middle, and the description of the component
  at two of the last map through local duality and restriction (`two`), which is what the
  manuscript uses at tex 7728–7733. `X` is `H²(C_Sel)`: the Selmer cone `C_Sel` and `Ш` are not
  built in the repository, so `X` is part of the data; the manuscript identifies
  `ℓ H²(C_Sel) = s(h)` (tex 7714–7721).
* `PosConeOne`, `PosConeTwo` — the two positive-cone sequences (tex 7728–7741)
  `0 → T⁺ → P → K → 0` (`T⁺ = H⁰(ℝ,T)`, `P = H¹(C_h⁺)`, `K = ker(H¹_glob → H¹_ℝ)`) and
  `0 → coker(H¹_glob → H¹_ℝ) → H²(C_h⁺) → H²_glob → H²_ℝ`, with the genuine `realLocH 2`.
  Surjectivity of `H²_glob → H²_ℝ` is not assumed: it is PROVED from `SelConeData`
  (`realLocH_two_surjective`), as the manuscript argues.
* `LocalDualityLimit v` — `H²(ℚ_v, T) ≃ H⁰(ℚ_v, D)^∨` (local duality at the limit).

The printed sources: Nekovář, *Selmer complexes*, Astérisque 310 (2006), 5.7.1.4–5.7.1.7 and
6.1.3 (UNREAD; cited for the constructions, no Nekovář statement is a leaf here), and Milne, ADT I
Cor. 2.3 (READ; the leaf `MilneADTI23` of `LocalDuality.lean`) with the limit over `2^i`.

## Proved length identities (`Module.length ℤ`, in `ℕ∞`)

* `length_HLoc_eq` — `ℓ H²(ℚ_v,T) = g_v` from `LocalDualityLimit v` and finiteness of
  `E^h(ℚ_v)[2^∞]`;
* `e6_enat` — `i + ℓH²_glob + g = ℓH²(C_Sel) + (Σ_v g_v + r₂)`, i.e. (E.6);
* `realLocH_two_surjective` — `H²_glob → H²_ℝ` is onto;
* `coker_enat` — `ℓ coker + ℓ(H¹_glob)_tors + m = r₁ + k` (no hypotheses);
* `k_eq` — `k = p₀ + a_s`;
* `pos_four` — `ℓ coker + ℓH²_glob = ℓH²(C_h⁺) + r₂`.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-! ### Local duality at the limit -/

/-- **Local duality for `T`** at a finite place: `H²(ℚ_v, T) ≃ H⁰(ℚ_v, D)^∨`
(Milne, ADT I Cor. 2.3 at each level `E[2^i]`, the Weil pairing `E[2^i] ≅ Hom(E[2^i], μ_{2^i})`,
and the limit over `i`; manuscript tex 7277–7300, 7344–7354, 7634–7636). -/
def LocalDualityLimit (v : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  Nonempty (HLoc E fam hN x v 2 ≃+ CharacterModule (H0Dloc E fam hN x v))

/-- **`ℓ H²(ℚ_v, T) = g_v`** from local duality and finiteness of `E^h(ℚ_v)[2^∞]`. PROVED. -/
theorem length_HLoc_eq (v : HeightOneSpectrum (𝓞 ℚ)) (hv : LocalDualityLimit E fam hN x v)
    [Finite (H0Dloc E fam hN x v)] : length ℤ (HLoc E fam hN x v 2) = gv E fam hN x v := by
  obtain ⟨e⟩ := hv
  rw [e.toIntLinearEquiv.length_eq]
  have h := length_characterModule (H0Dloc E fam hN x v)
  convert h using 2

instance finite_H0D [Finite (H0Dloc E fam hN x placeTwo)] : Finite (H0D E fam hN x) :=
  Finite.of_injective _ (resD_injective E fam hN x placeTwo)

/-! ### The cone sequence -/

variable {E fam hN x} [E.IsElliptic] {τ : LocType2} (ι : CentralComparison E fam hN x τ)
  (Sf : Finset (HeightOneSpectrum (𝓞 ℚ))) (h2 : placeTwo ∈ Sf)

variable (E fam hN x) in
/-- `⊕_{v ∈ S_f} H²(ℚ_v, T)`. -/
abbrev LocSum : Type := (v : Sf) → HLoc E fam hN x v.1 2

variable (E fam hN x) in
/-- **The localization** `H²_glob → ⊕_{v ∈ S_f} H²(ℚ_v, T) ⊕ H²(ℝ, T)`. -/
def locAll : HGlob E fam hN x 2 →ₗ[ℤ] LocSum E fam hN x Sf × HReal E fam hN x 2 :=
  LinearMap.prod (LinearMap.pi fun v => (locH E fam hN x v.1 2).toIntLinearMap)
    (realLocH E fam hN x 2).toIntLinearMap

variable (E fam hN x) in
open scoped Classical in
/-- The inclusion of the component at two. -/
abbrev single2 : HLoc E fam hN x placeTwo 2 →ₗ[ℤ] LocSum E fam hN x Sf :=
  LinearMap.single ℤ (fun v : Sf => HLoc E fam hN x v.1 2) ⟨placeTwo, h2⟩

/-- **The cone sequence of (E.6)** (tex 7697–7726):
`0 → L₂/J₂ → H²(C_Sel) → H²_glob → ⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0`,
exact, with the genuine localization in the middle, and with the component at two of the last
map equal to the dual of the restriction `H⁰(ℚ,D) → H⁰(ℚ₂,D)` composed with local duality
`e₂ : H²(ℚ₂,T) ≃ H⁰(ℚ₂,D)^∨`. `X` is `H²(C_Sel)`. -/
structure SelConeData where
  /-- `H²(C_Sel)`. -/
  X : Type
  [acg : AddCommGroup X]
  α : L2modJ2 ι →ₗ[ℤ] X
  β : X →ₗ[ℤ] HGlob E fam hN x 2
  σ : LocSum E fam hN x Sf × HReal E fam hN x 2 →ₗ[ℤ] CharacterModule (H0D E fam hN x)
  e₂ : HLoc E fam hN x placeTwo 2 ≃ₗ[ℤ] CharacterModule (H0Dloc E fam hN x placeTwo)
  α_inj : Function.Injective α
  αβ : Function.Exact α β
  βloc : Function.Exact β (locAll E fam hN x Sf)
  locσ : Function.Exact (locAll E fam hN x Sf) σ
  σ_surj : Function.Surjective σ
  two : ∀ y, σ (single2 E fam hN x Sf h2 y, 0) =
    CharacterModule.dual (resD E fam hN x placeTwo).toIntLinearMap (e₂ y)

attribute [instance] SelConeData.acg

variable {ι Sf h2}

/-- **`H²_glob → H²(ℝ, T)` is onto** (tex 7728–7733): a real component is cancelled by a
component at two, since `H⁰(ℚ,D) → H⁰(ℚ₂,D)` is injective. PROVED. -/
theorem realLocH_two_surjective (D : SelConeData ι Sf h2) :
    Function.Surjective (realLocH E fam hN x 2) := by
  have h := realComponent_surjective (R := ℤ) (locAll E fam hN x Sf).toAddMonoidHom
    D.σ.toAddMonoidHom D.locσ (single2 E fam hN x Sf h2).toAddMonoidHom
    (resD E fam hN x placeTwo).toIntLinearMap (resD_injective E fam hN x placeTwo)
    D.e₂.toEquiv D.two
  intro y
  obtain ⟨w, hw⟩ := h y
  exact ⟨w, hw⟩

/-- **(E.6), additive form** (tex 7722–7726): with local duality and finiteness of local
torsion at every `v ∈ S_f`,
`i + ℓH²_glob + g = ℓH²(C_Sel) + (Σ_{v∈S_f} g_v + r₂)`. PROVED. -/
theorem e6_enat (D : SelConeData ι Sf h2)
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) :
    iJ ι + lenH2glob E fam hN x + gG E fam hN x =
      length ℤ D.X + (∑ v ∈ Sf, gv E fam hN x v + rR E fam hN x 2) := by
  have : Finite (H0Dloc E fam hN x placeTwo) := hfin _ h2
  have h5 := length_five_term D.α D.β (locAll E fam hN x Sf) D.σ D.α_inj D.αβ D.βloc D.locσ
    D.σ_surj
  have hF : length ℤ (CharacterModule (H0D E fam hN x)) = gG E fam hN x := by
    have h := length_characterModule (H0D E fam hN x)
    convert h using 2
  have hS : length ℤ (LocSum E fam hN x Sf × HReal E fam hN x 2) =
      ∑ v ∈ Sf, gv E fam hN x v + rR E fam hN x 2 := by
    rw [length_prod, length_pi_of_fintype]
    congr 1
    rw [← Finset.sum_coe_sort Sf]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : Finite (H0Dloc E fam hN x v.1) := hfin v.1 v.2
    exact length_HLoc_eq E fam hN x v.1 (hLD v.1 v.2)
  rw [hF, hS] at h5
  exact h5

/-! ### The positive cone -/

variable (E fam hN x) in
/-- **The first positive-cone sequence** (tex 7734–7741), from the long exact sequence of the
triangle `C(ℝ,T)[−1] → C_h⁺ → C(ℚ_S,T)` (`posSES`, Nekovář 6.1.3) at the central level:
`0 → T⁺ → P → K → 0` with `T⁺ = H⁰(ℝ,T)`, `P = H¹(C_h⁺)`, `K = ker(H¹_glob → H¹_ℝ)`
(`H⁰(ℚ,T) = 0`), the image of `T⁺` meeting `P_tors` trivially (`T⁺` is torsion free). -/
structure PosConeOne where
  /-- `T⁺ = H⁰(ℝ,T) → P`. -/
  a : HReal E fam hN x 0 →+ PosH E fam hN x 1
  /-- `P → H¹_glob`, with image `K`. -/
  b : PosH E fam hN x 1 →+ HGlob E fam hN x 1
  a_inj : Function.Injective a
  ab : Function.Exact a b
  b_range : LinearMap.range b.toIntLinearMap = Kker E fam hN x
  a_free : LinearMap.range a.toIntLinearMap ⊓ Submodule.torsion ℤ (PosH E fam hN x 1) = ⊥

variable (E fam hN x) in
/-- **The second positive-cone sequence** (tex 7734–7741), from the same long exact sequence:
`0 → coker(H¹_glob → H¹_ℝ) → H²(C_h⁺) → H²_glob → H²_ℝ` exact. (Surjectivity of the last map
is proved, `realLocH_two_surjective`.) -/
structure PosConeTwo where
  /-- `coker(H¹_glob → H¹_ℝ) → H²(C_h⁺)`. -/
  φ : cokerR E fam hN x →+ PosH E fam hN x 2
  /-- `H²(C_h⁺) → H²_glob`. -/
  ψ : PosH E fam hN x 2 →+ HGlob E fam hN x 2
  φ_inj : Function.Injective φ
  φψ : Function.Exact φ ψ
  ψreal : Function.Exact ψ (realLocH E fam hN x 2)

/-- `a_s`, the saturation index of the real line `a(T⁺)` in `P/P_tors`: the length of the
torsion of `P/(a(T⁺) + P_tors)`. -/
abbrev aSat (P : PosConeOne E fam hN x) : ℕ∞ :=
  length ℤ (Submodule.torsion ℤ (PosH E fam hN x 1 ⧸
    (LinearMap.range P.a.toIntLinearMap ⊔ Submodule.torsion ℤ (PosH E fam hN x 1))))

omit [E.IsElliptic] in
variable (E fam hN x) in
/-- **The cokernel formula, additive form** (tex 7648–7651, 7743–7745):
`ℓ coker(H¹_glob → H¹_ℝ) + ℓ(H¹_glob)_tors + m = r₁ + k`. PROVED, no hypotheses. -/
theorem coker_enat :
    length ℤ (cokerR E fam hN x) + gTors E fam hN x + mK E fam hN x =
      rR E fam hN x 1 + kK E fam hN x :=
  length_coker_add' (realLocH E fam hN x 1)

omit [E.IsElliptic] in
/-- **`k = p₀ + a_s`** (tex 7743–7745). PROVED from `0 → T⁺ → P → K → 0`. -/
theorem k_eq (P : PosConeOne E fam hN x) :
    kK E fam hN x = p₀ E fam hN x + aSat P := by
  have hker : LinearMap.ker P.b.toIntLinearMap = LinearMap.range P.a.toIntLinearMap :=
    LinearMap.exact_iff.mp P.ab
  have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((P.b.toIntLinearMap.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ P.b_range))
  rw [kK, ← length_torsion_submodule, ← length_torsion_congr e]
  exact length_torsion_quot (LinearMap.range P.a.toIntLinearMap) P.a_free

/-- **The positive-cone four-term identity**: `ℓ coker + ℓH²_glob = ℓH²(C_h⁺) + r₂`, using the
surjectivity of `H²_glob → H²_ℝ` proved from the cone sequence. PROVED. -/
theorem pos_four (D : SelConeData ι Sf h2) (P : PosConeTwo E fam hN x) :
    length ℤ (cokerR E fam hN x) + lenH2glob E fam hN x =
      lenH2pos E fam hN x + rR E fam hN x 2 :=
  length_four_term P.φ.toIntLinearMap P.ψ.toIntLinearMap (realLocH E fam hN x 2).toIntLinearMap
    P.φ_inj P.φψ P.ψreal
    (realLocH_two_surjective D)

end ZInQ.Manuscript.MsAppELengths
