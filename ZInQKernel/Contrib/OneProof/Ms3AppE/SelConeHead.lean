import ZInQKernel.Contrib.OneProof.Ms2AppE.Assembly32

/-!
# The Selmer cone of App. E: the Selmer half and the `H²` half of the cone sequence

Manuscript App. E, proof of Proposition `ex:app-central-calibration`, tex 7684–7730.

The isolated gap `NekovarPoitouTateSelCone ι Sf h2` asserts the exact cone sequence
`0 → L₂/J₂ → Sel_{2^∞}(E^h/ℚ)^∨ → H²_glob → ⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0`
on the genuine objects (`SelConeDataGenuine`). The two halves of this sequence come from two
different parts of the argument of tex 7695–7726, and they are used differently downstream, so
they are split here into two named statements on the same genuine objects:

* `SelConeHead ι Sf` — the **Selmer half** `0 → L₂/J₂ → Sel^∨ → H²_glob → ⊕ H²(ℚ_v,T) ⊕ H²(ℝ,T)`
  (exact at `L₂/J₂`, at `Sel^∨` and at `H²_glob`). In the manuscript this is the
  orthogonal-Kummer specialization of Poitou–Tate (tex 7695–7712): the compact Kummer images at
  finite `v ≠ 2` and at the real place are the whole local `H¹` (tex 7707–7710), at two the
  quotient is `L₂` (tex 7710), and the discrete orthogonal conditions are the Selmer conditions
  of `Sel_{2^∞}(E^h/ℚ)`, so the dual of `H¹(ℚ_S, D)` modulo the local conditions is
  `Sel_{2^∞}(E^h/ℚ)^∨`.
* `SelConeTail E fam hN x Sf h2` — the **`H²` half**
  `H²_glob → ⊕ H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0` with the stated component at two. In the
  manuscript this is the last three terms of the Poitou–Tate sequence passed to the limit
  ("high-degree localization at the real place terminates the sequence", tex 7711–7712).

`nekovarPoitouTateSelCone_iff` (PROVED): the gap is exactly the conjunction of the two halves.
`finite_HGlob_two_of_head` (PROVED): the Selmer half alone, at corank zero, makes `H²_glob`
finite (tex 7713: "This also makes `H²_glob` finite"), given local duality and finiteness of the
local torsion at the places of `S_f` and full rational two-torsion.

## Why the halves are not derived here from a printed Poitou–Tate leaf

The printed theorem (Milne, *Arithmetic Duality Theorems*, 2nd ed., Thm. I.4.10, the nine-term
sequence, UNREAD) concerns a finite `G_S`-module `M` and its Cartier dual `M^D = Hom(M, μ)`, with
the maps `⊕_v H^i(ℚ_v, M) → H^{2-i}(G_S, M^D)^*` given by local duality and restriction. The
tree has local duality in degree two at finite places (`MilneADTI23`, with `H⁰(G_v, M^D)`), but
no global Cartier dual `M^D` of a `G_{ℚ,S}`-module, no restriction from it to the local duals, no
Tate cohomology `Ĥ⁰(ℝ, M^D)` at the real place, and no `H¹(ℚ_S, D)` for `D = E^h[2^∞]`. Without
these the printed sequence cannot be stated faithfully on the tree's objects, so the two halves
stay isolated; their docstrings list exactly what each needs.

Kinds: two structures (the isolated statements), PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.AppEK1

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} [E.IsElliptic] {τ : LocType2}

section Split

variable (ι : CentralComparison E fam hN x τ) (Sf : Finset (HeightOneSpectrum (𝓞 ℚ)))
  (h2 : placeTwo ∈ Sf)

/-- **The Selmer half of the cone sequence** (tex 7695–7712, isolated):
`0 → L₂/J₂ → Sel_{2^∞}(E^h/ℚ)^∨ → H²_glob → ⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T)` is exact, with the
genuine localization `locAll` as last map.

What a proof needs (none of it is in the tree): the limit over `n` of the Poitou–Tate segment
`H¹(G_S, T/2ⁿ) → ⊕_v H¹(ℚ_v, T/2ⁿ) ⊕ H¹(ℝ, T/2ⁿ) → H¹(G_S, (T/2ⁿ)^D)^* → H²(G_S, T/2ⁿ) → ⊕_v H²`
(Milne, ADT, Thm. I.4.10, UNREAD; the limit is exact by Mittag-Leffler for finite groups); the
Weil pairing `(T/2ⁿ)^D ≅ E^h[2ⁿ]` and `colim_n H¹(G_S, E^h[2ⁿ]) = H¹(ℚ_S, D)`; the exact
annihilation of the compact and discrete Kummer images under local duality (tex 7699–7710,
including the real Kummer line `T⁻/2`, tex 7670–7680); the identification of the classes of
`H¹(ℚ_S, D)` satisfying the discrete Kummer conditions with `selmerTwoPower (qtwist E h)` (a
subgroup of `H¹(G_ℚ, E^h(ℚˢ)[2^∞])`, so also inflation from `G_{ℚ,S}` and the twist
`T₂E ⊗ χ_h = T₂(E^h)`, tex 7665); and, at two, the comparison `ι` between the coefficients of
`HGlob` and `T₂B_τ`, under which the compact Kummer image is `H1f`. -/
structure SelConeHead where
  α : L2modJ2 ι →ₗ[ℤ] H2Sel E fam x
  β : H2Sel E fam x →ₗ[ℤ] HGlob E fam hN x 2
  α_inj : Function.Injective α
  αβ : Function.Exact α β
  βloc : Function.Exact β (locAll E fam hN x Sf)

variable (E fam hN x) in
/-- **The `H²` half of the cone sequence** (tex 7711–7712, 7726, isolated):
`H²_glob → ⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0` is exact, with the genuine
localization `locAll` and with the component at two of the last map the dual of the restriction
`H⁰(ℚ,D) → H⁰(ℚ₂,D)` composed with local duality `e₂ : H²(ℚ₂,T) ≃ H⁰(ℚ₂,D)^∨`.

What a proof needs (none of it is in the tree): the last three terms of the Poitou–Tate sequence
`H²(G_S, M) → ⊕_{v∈S} H²(ℚ_v, M) → H⁰(G_S, M^D)^* → 0` for `M = T/2ⁿ`, with the real place
(Milne, ADT, Thm. I.4.10, UNREAD); the Weil pairing `M^D ≅ E^h[2ⁿ]`, so that
`colim_n H⁰(G_S, M^D) = H⁰(ℚ, D)`; the limit over `n` (exact, the groups being finite); and the
identification of the local terms with `HLoc v 2`, `HReal 2` and of the local duality at two
with `e₂`. -/
structure SelConeTail where
  σ : LocSum E fam hN x Sf × HReal E fam hN x 2 →ₗ[ℤ] CharacterModule (H0D E fam hN x)
  e₂ : HLoc E fam hN x placeTwo 2 ≃ₗ[ℤ] CharacterModule (H0Dloc E fam hN x placeTwo)
  locσ : Function.Exact (locAll E fam hN x Sf) σ
  σ_surj : Function.Surjective σ
  two : ∀ y, σ (single2 E fam hN x Sf h2 y, 0) =
    CharacterModule.dual (resD E fam hN x placeTwo).toIntLinearMap (e₂ y)

/-- The Selmer half as a proposition. -/
def SelConeHeadExact : Prop := Nonempty (SelConeHead ι Sf)

variable (E fam hN x) in
/-- The `H²` half as a proposition. -/
def SelConeTailExact : Prop := Nonempty (SelConeTail E fam hN x Sf h2)

variable {ι Sf h2}

/-- The halves of genuine cone data. -/
def headOf (D : SelConeDataGenuine ι Sf h2) : SelConeHead ι Sf where
  α := D.α
  β := D.β
  α_inj := D.α_inj
  αβ := D.αβ
  βloc := D.βloc

/-- The `H²` half of genuine cone data. -/
def tailOf (D : SelConeDataGenuine ι Sf h2) : SelConeTail E fam hN x Sf h2 where
  σ := D.σ
  e₂ := D.e₂
  locσ := D.locσ
  σ_surj := D.σ_surj
  two := D.two

/-- Genuine cone data from the two halves. -/
def selConeDataGenuine_of_head_tail (H : SelConeHead ι Sf) (T : SelConeTail E fam hN x Sf h2) :
    SelConeDataGenuine ι Sf h2 where
  α := H.α
  β := H.β
  σ := T.σ
  e₂ := T.e₂
  α_inj := H.α_inj
  αβ := H.αβ
  βloc := H.βloc
  locσ := T.locσ
  σ_surj := T.σ_surj
  two := T.two

/-- **The gap `NekovarPoitouTateSelCone` is exactly the conjunction of its two halves.**
PROVED. -/
theorem nekovarPoitouTateSelCone_iff :
    NekovarPoitouTateSelCone ι Sf h2 ↔
      SelConeHeadExact ι Sf ∧ SelConeTailExact E fam hN x Sf h2 :=
  ⟨fun ⟨D⟩ => ⟨⟨headOf D⟩, ⟨tailOf D⟩⟩, fun ⟨⟨H⟩, ⟨T⟩⟩ => ⟨selConeDataGenuine_of_head_tail H T⟩⟩

end Split

/-! ### Finiteness of `H²_glob` from the Selmer half -/

section Finite

variable {ι : CentralComparison E fam hN x τ} {Sf : Finset (HeightOneSpectrum (𝓞 ℚ))}

omit [E.IsElliptic] in
/-- At corank zero `Sel_{2^∞}(E^h/ℚ)^∨` is finite. PROVED. -/
theorem finite_H2Sel (hcz : CorankZero E (fam.h x)) : Finite (H2Sel E fam x) := by
  have := finite_selmerTwoPower_of_corankZero (ZInQ.Contrib.CloudB3RC53.qtwist E (fam.h x)) hcz
  infer_instance

/-- With local duality and finite local torsion at the places of `S_f`, and full rational
two-torsion, the target `⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T)` of `locAll` is finite. PROVED. -/
theorem finite_locTarget [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) :
    Finite (LocSum E fam hN x Sf × HReal E fam hN x 2) := by
  have hloc : ∀ v : Sf, Finite (HLoc E fam hN x v.1 2) := fun v => by
    obtain ⟨e⟩ := hLD v.1 v.2
    have := hfin v.1 v.2
    exact Finite.of_equiv _ e.symm.toEquiv
  have := (hReal_two_finite_card E fam hN x).1
  infer_instance

/-- **A group with a finite subgroup and a homomorphism with that kernel into a finite group is
finite.** PROVED. -/
theorem finite_of_ker_range {G Q : Type*} [AddCommGroup G] [AddCommGroup Q] [Finite Q]
    (f : G →+ Q) (hker : Finite f.ker) : Finite G := by
  have h := AddSubgroup.index_mul_card f.ker
  rw [AddSubgroup.index_ker] at h
  have h1 : Nat.card f.range ≠ 0 := Nat.card_pos.ne'
  have h2 : Nat.card f.ker ≠ 0 := Nat.card_pos.ne'
  exact Nat.finite_of_card_ne_zero (h ▸ mul_ne_zero h1 h2)

/-- **`H²_glob` is finite** at corank zero, from the Selmer half of the cone sequence alone
(tex 7713), local duality and finite local torsion at the places of `S_f`, and full rational
two-torsion (for the finiteness of `H²(ℝ,T)`). PROVED. -/
theorem finite_HGlob_two_of_head [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    (D : SelConeHead ι Sf) (hcz : CorankZero E (fam.h x))
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) : Finite (HGlob E fam hN x 2) := by
  have := finite_H2Sel (E := E) (fam := fam) (x := x) hcz
  have := finite_locTarget (Sf := Sf) (hN := hN) hLD hfin
  refine finite_of_ker_range (locAll E fam hN x Sf).toAddMonoidHom ?_
  refine Finite.of_surjective (fun s : H2Sel E fam x => (⟨D.β s, ?_⟩ : (locAll E fam hN x Sf).toAddMonoidHom.ker)) ?_
  · exact (D.βloc (D.β s)).2 ⟨s, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨s, hs⟩ := (D.βloc y).1 hy
    exact ⟨s, Subtype.ext hs⟩

/-- `H²_glob` is finite at corank zero from the genuine cone data. PROVED. -/
theorem finite_HGlob_two_of_selCone [HasFullTwoTorsion ℚ (familyPlaces fam) E] {h2 : placeTwo ∈ Sf}
    (h : NekovarPoitouTateSelCone ι Sf h2) (hcz : CorankZero E (fam.h x))
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) : Finite (HGlob E fam hN x 2) :=
  let ⟨D⟩ := h
  finite_HGlob_two_of_head (headOf D) hcz hLD hfin

end Finite

end ZInQ.Contrib.OneProof.Ms3AppE
