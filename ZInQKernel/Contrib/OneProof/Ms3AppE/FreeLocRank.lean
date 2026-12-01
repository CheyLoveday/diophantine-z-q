import ZInQKernel.Contrib.OneProof.Ms3AppE.RankTwoEuler

/-!
# `FreeLocInjective` at corank zero

Manuscript App. E, tex 7693–7714 and 7752: a global class whose localization at two lies in
`H¹_f` is torsion. In the manuscript the kernel of `H¹(ℚ_S, T) → L₂` is the compact Selmer group,
which is torsion at corank zero. Here the statement is proved from three facts about the genuine
objects:

1. `L₂ = H¹(ℚ₂, T_τ)/H¹_f` is torsion free (it embeds into `ℚ₂` by the functional `ex_τ` of
   Kato's clause R2, `KatoRecipCentral`) and nonzero (isolated: `L2Nontrivial`, tex 7637–7638:
   "the free rank-one quotient `L₂`");
2. the image `J₂` of global `H¹` in `L₂` has finite index: `L₂/J₂` embeds into the finite group
   `Sel_{2^∞}(E^h/ℚ)^∨` by the Selmer half of the cone sequence (`SelConeHead`, tex 7697–7706), so
   `J₂ ≠ 0`;
3. `H¹_glob/tors ≃ ℤ₂` (`hGlob_one_rankOne_of_head`: Tate's Euler characteristic, the limit step
   `EulerCharLimitRank`, and the finiteness of `H²_glob` from the Selmer half).

Then `H¹_glob → L₂` is a nonzero `ℤ₂`-linear map from a module of rank one modulo torsion into a
torsion-free module, so its kernel is the torsion (`ker_torsion_of_rankOne`).

## The identifications `ι`

`FreeLocInjective ι` is asserted for every `ι : CentralComparison …` (an identification, at every
precision, of the central coefficients with `B_τ[2^i]` over `G_{ℚ₂}`). The proof below uses `ι`
only through `J₂ ι ≠ 0`, which comes from the Selmer half for the same `ι`. `CentralComparison`
carries no free data that could falsify the statement: two identifications differ by a
`G_{ℚ₂}`-automorphism of `T₂B_τ`, and the saturated Kummer image `H1f` is the Bloch–Kato finite
part, which such automorphisms preserve (this is what makes the Selmer half plausible for every
`ι`; it is not used in the proofs here).

## PROVED

* `twoSeparated_padicInt`, `ker_torsion_of_rankOne` — the abstract argument;
* `freeLocInjective_of_rankOne` — `FreeLocInjective ι` from `H¹_glob/tors ≃ ℤ₂`, an injective
  `ex : L₂ → ℚ₂` and one global class with nonzero image in `L₂`;
* `exists_kumLoc_ne_zero_of_head` — such a class exists, from the Selmer half at corank zero and
  `L2Nontrivial`;
* `freeLocInjective_of_head` — **headline**: `FreeLocInjective ι` at corank zero.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.AppEK1

/-! ### The abstract argument -/

/-- `ℤ₂` is `2`-adically separated. PROVED. -/
theorem twoSeparated_padicInt : TwoSeparated ℤ_[2] := by
  intro y hy
  have h := CentralModel.twoSeparated_fun 1 (fun _ => y) (fun k => by
    obtain ⟨y', hy'⟩ := hy k
    exact ⟨fun _ => y', funext fun _ => hy'⟩)
  exact congrFun h 0

/-- **The kernel of a nonzero `ℤ₂`-linear map from a module of rank one modulo torsion into a
module embedded in `ℚ₂` is the torsion.** Let `H/tors ≃ ℤ₂` additively (hence `ℤ₂`-linearly,
`map_smul_of_separated`), `ex : L → ℚ₂` injective `ℤ₂`-linear and `φ : H → L` `ℤ₂`-linear with
`φ z ≠ 0`. If `φ w = 0` and `w` were not torsion, then with `a, b` the images of `w, z` in `ℤ₂`,
`a z − b w` is torsion, so `0 = φ(a z − b w) = a φ z`, contradicting `a ≠ 0`, `φ z ≠ 0`. PROVED. -/
theorem ker_torsion_of_rankOne {H L : Type} [AddCommGroup H] [Module ℤ_[2] H] [AddCommGroup L]
    [Module ℤ_[2] L] {ex : L →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) (φ : H →ₗ[ℤ_[2]] L)
    (e : (H ⧸ Submodule.torsion ℤ H) ≃+ ℤ_[2]) {z : H} (hz : φ z ≠ 0) (w : H) (hw : φ w = 0) :
    w ∈ Submodule.torsion ℤ H := by
  by_contra hwt
  let f : H →+ ℤ_[2] :=
    e.toAddMonoidHom.comp (Submodule.mkQ (Submodule.torsion ℤ H)).toAddMonoidHom
  have hf : ∀ (c : ℤ_[2]) (m : H), f (c • m) = c • f m :=
    map_smul_of_separated twoSeparated_padicInt f
  have hmem : ∀ m : H, f m = 0 → m ∈ Submodule.torsion ℤ H := fun m hm => by
    have h0 : (Submodule.mkQ (Submodule.torsion ℤ H) m) = 0 :=
      e.injective (hm.trans e.map_zero.symm)
    exact (Submodule.Quotient.mk_eq_zero _).1 h0
  have hfw : f w ≠ 0 := fun h => hwt (hmem w h)
  have hker : f (f w • z - f z • w) = 0 := by
    rw [map_sub, hf, hf, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have h0 := map_eq_zero_of_torsion hex φ (hmem _ hker)
  rw [map_sub, map_smul, map_smul, hw, smul_zero, sub_zero] at h0
  have h1 := congrArg ex h0
  rw [map_smul, map_zero, smul_padic_eq] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact hfw (PadicInt.coe_eq_zero.1 h)
  · exact hz (hex (h.trans ex.map_zero.symm))

/-! ### The genuine objects -/

section Central

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} [E.IsElliptic] {τ : LocType2}

variable (E τ) in
/-- **Isolated gap — `L₂ ≠ 0`** (tex 7637–7638: "the free rank-one quotient
`L₂ = H¹(ℚ₂,T_h)/H¹_f(ℚ₂,T_h)`"; also tex 7638–7639, 7710). In the manuscript `L₂` is free of
rank one because `H¹(ℚ₂, T)` has `ℤ₂`-rank `[ℚ₂:ℚ₂]·rank T = 2` by Tate's local Euler
characteristic (Milne, ADT, Thm. I.2.8, in the tree as `MilneADT_I_2_8`, applied at every level
and passed to the limit, with `H⁰(ℚ₂, T) = 0` and `H²(ℚ₂, T)` finite) and `H¹_f` is the
saturated Kummer image of `B_τ(ℚ₂) ⊗ ℤ₂`, of rank one (Mattuck's theorem, Silverman AEC VII.6.3,
UNREAD). Missing in the tree: the limit computation of the rank of `LocLim E τ` and the rank of
`H1f E τ`. Only nontriviality is used here. -/
def L2Nontrivial : Prop := ∃ y : L2 E τ, y ≠ 0

/-- **`FreeLocInjective ι` from rank one of global `H¹`**: if `H¹_glob/tors ≃+ ℤ₂`, `L₂` embeds
into `ℚ₂` by a `ℤ₂`-linear map, and some global class has nonzero image in `L₂`, then every
global class with localization in `H¹_f` is torsion. PROVED. -/
theorem freeLocInjective_of_rankOne (ι : CentralComparison E fam hN x τ)
    {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex)
    (e : (HGlob E fam hN x 1 ⧸ Submodule.torsion ℤ (HGlob E fam hN x 1)) ≃+ ℤ_[2])
    (hJ : ∃ z : HGlob E fam hN x 1, L2.mk E τ (kumLoc ι z) ≠ 0) : FreeLocInjective ι := by
  obtain ⟨z, hz⟩ := hJ
  intro w hw
  exact ker_torsion_of_rankOne hex (L2.mk E τ ∘ₗ kumLocZ2 ι) e (z := z) hz w hw

/-- **Some global class has nonzero image in `L₂`**, at corank zero, from the Selmer half of the
cone sequence (`L₂/J₂ ↪ Sel_{2^∞}(E^h/ℚ)^∨`, finite), an injective `ex : L₂ → ℚ₂` (so `L₂` is
torsion free) and `L₂ ≠ 0`: otherwise `J₂ = 0` and `L₂ = L₂/J₂` would be finite, nonzero and
torsion free. PROVED. -/
theorem exists_kumLoc_ne_zero_of_head {ι : CentralComparison E fam hN x τ}
    {Sf : Finset (HeightOneSpectrum (𝓞 ℚ))} (D : SelConeHead ι Sf) (hcz : CorankZero E (fam.h x))
    {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]} (hex : Function.Injective ex) (hL : L2Nontrivial E τ) :
    ∃ z : HGlob E fam hN x 1, L2.mk E τ (kumLoc ι z) ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have := finite_H2Sel (E := E) (fam := fam) (x := x) hcz
  have hfinQ : Finite (L2modJ2 ι) := Finite.of_injective _ D.α_inj
  have hinj : Function.Injective (QuotientAddGroup.mk (s := J₂ ι) : L2 E τ → L2modJ2 ι) := by
    intro a b hab
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq).1 hab
    have h0 : -a + b = 0 := hz.symm.trans (hall z)
    rw [neg_add_eq_zero] at h0
    exact h0
  have : Finite (L2 E τ) := Finite.of_injective _ hinj
  obtain ⟨y, hy⟩ := hL
  apply hy
  have hn : (Nat.card (L2 E τ)) • y = 0 := card_nsmul_eq_zero'
  have h1 := congrArg ex hn
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h1
  have h2 : ex y = 0 := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast Nat.card_pos.ne')
  exact hex (h2.trans ex.map_zero.symm)

/-- **`FreeLocInjective ι` at corank zero** (tex 7693–7714, 7752), for any identification `ι`,
from: the Selmer half of the cone sequence for `ι` (`SelConeHead`), Tate's global Euler
characteristic (print `MilneADT_I_5_1_rat`) with the limit step (gap `EulerCharLimitRank`), local
duality and finite local torsion at the places of `S_f`, full rational two-torsion, an injective
`ℤ₂`-linear `ex : L₂ → ℚ₂` (Kato's clause R2) and `L₂ ≠ 0` (gap `L2Nontrivial`). PROVED. -/
theorem freeLocInjective_of_head [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    (ι : CentralComparison E fam hN x τ) {Sf : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (D : SelConeHead ι Sf) (hcz : CorankZero E (fam.h x))
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) (hP : MilneADT_I_5_1_rat)
    (hG : EulerCharLimitRank E fam hN x) {ex : L2 E τ →ₗ[ℤ_[2]] ℚ_[2]}
    (hex : Function.Injective ex) (hL : L2Nontrivial E τ) : FreeLocInjective ι :=
  let ⟨e⟩ := hGlob_one_rankOne_of_head D hcz hLD hfin hP hG
  freeLocInjective_of_rankOne ι hex e (exists_kumLoc_ne_zero_of_head D hcz hex hL)

end Central

end ZInQ.Contrib.OneProof.Ms3AppE
