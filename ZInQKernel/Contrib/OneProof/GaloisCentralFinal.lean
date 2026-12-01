import ZInQKernel.Contrib.OneProof.GaloisCentralLengths
import ZInQKernel.Contrib.OneProof.GaloisX1Local

/-! # The held-free central length input with the Kummer local conditions

**Literature hypotheses that depend on the local invariant maps, for one common choice.** The
invariant maps `inv_v`, `inv_ℝ` enter only through local duality, Poitou–Tate and the
Kummer self-annihilation; Poitou–Tate (`Ker γ = Im β`) is a reciprocity statement across all
places, so these must hold for one common choice. The headline takes
`hN : ∃ invv invR, P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆`, one named `Prop` per printed statement, each
quoted verbatim in its own docstring:
1. `LocalDualityH2 v` (every finite place): NSW (7.2.6), p. 380, `i = 0` form for `H²`;
2. `PoitouTate410b`: Milne ADT I Thm 4.10(b), `r = 2`;
3. `LocalDualityH1 v` (every finite place): NSW (7.2.6), p. 380, `i = 1`;
4. `LocalDualityH1R`: NSW (7.2.17), p. 390 (= Milne ADT I Thm 2.13(a), p. 35), `i = 1`;
5. `PoitouTate410b_one`: Milne ADT I Thm 4.10(b), `r = 1`;
6. `KummerSelfAnnihilatingPR`: Poonen–Rains Prop. 4.11, bilinear form with the printed sign
   (weaker than printed: `Q|_W = 0` is dropped); the sign step is native
   (`kummerSelfAnnihilating_of_PR`).
The reciprocity law `Σ_v inv_v = 0` is not a separate hypothesis: it is part of what makes 2 and
5 true for the canonical invariant maps of local class field theory, which are the maps in 1, 3,
4 and 6. The pairing `e_λ` and the `H²(𝔾_m)`-invariants of Poonen–Rains are identified with the
family `ep` and the maps `invv` by using the same `ep` and the same witness in 6.

**Data independent of the invariants.** The finiteness hypotheses are stated for the invariant
maps `0`; the corank-zero hypothesis `fin₂` and the Poitou–Tate isomorphisms `e` (NSW (8.6.7))
with their naturality `he` (open obligation `ShaPairingNatural`) for every choice of invariant
maps (the modules do not depend on them, so each is one statement).

**Milne's Lemma 3.3 and Remark 3.7 in printed form.** `MilneADT_I_3_3_printed` (Lemma 3.3, openness
dropped) gives the consumed odd form natively (`odd_of_printed`, a proof from the independent review
of the previous edition). The real place enters in the consumed form `MilneADT_I_3_7_real`, which
is proved natively (`milneADT_I_3_7_real_proved`, `GaloisRealNormTwo`); `real_of_printed` derives
it from Remark 3.7 in printed form (`MilneRealIdentity`, the identity component is `ℝ/ℤ`, and
`MilneRealIndex`, `2·A(ℝ) ⊆ A(ℝ)°` of finite index).

**Headline** (`centralLength_kummer_exists`): for a witness of `hN` (returned with the
conclusion) there is a `CentralLengthGalois` for `E/ℚ` and `G_{ℚ,S}` whose `s` is the length of
`lim_n Sel_n^∨` for the Kummer local conditions, with `i = ℓ(L₂/J₂)`
(`L₂ = H¹(ℚ₂, T)/H¹_f(ℚ₂, T)`, `J₂` the image of `H¹(G_S, T)`), `G = Σ_{p ∈ S} g_p`,
`g = log₂ #E(ℚ)[2^∞]` and `r₁ ≤ 2`. The single Weil family `ep` supplies the Weil pairings; its
level compatibility is Milne, Abelian Varieties, Lemma 16.1.
-/

universe w

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even WeierstrassCurve

noncomputable section

namespace ZInQ.Contrib.GaloisPT

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The zero invariant maps (a reference choice for stating invariant-free data). -/
def invv₀ : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂ := fun _ => 0

/-- The zero real invariant map. -/
def invR₀ : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂ := 0

section MilnePrinted

open Classical in
/-- **Milne, *Arithmetic Duality Theorems*, 2nd ed., I Lemma 3.3, p. 41**: "In the situation of
the theorem, A(K) contains an open subgroup of finite index isomorphic to R^{dim(A)}; …" For an
elliptic curve `A = W` over `K = ℚ_p`: `dim A = 1`, `R = ℤ_p`. Openness is dropped (no topology on
`W(ℚ_p)` is used); otherwise this is the printed statement. -/
def MilneADT_I_3_3_printed (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ W : WeierstrassCurve ℚ_[p], W.IsElliptic → ∃ U : AddSubgroup W.toAffine.Point,
    U.FiniteIndex ∧ Nonempty (U ≃+ (Fin 1 → ℤ_[p]))

open Classical in
/-- **The printed Lemma 3.3 gives the consumed odd form** (native: `2` is a unit of `ℤ_p` for odd
`p`, `bijective_two_nsmul_of_padicInt`). This proof is the one given in the independent review of
the previous edition. -/
theorem odd_of_printed (p : ℕ) [Fact p.Prime] (hpr : MilneADT_I_3_3_printed p) :
    MilneADT_I_3_3_odd p := by
  intro hp W hW
  obtain ⟨U, hU, ⟨e⟩⟩ := hpr W hW
  exact ⟨U, hU, bijective_two_nsmul_of_padicInt p hp U 1 e⟩

open Classical in
/-- **Milne ADT I Remark 3.7, p. 46, part (a)**: "The group A(ℝ)° is a connected, commutative,
compact real Lie group of dimension dim(A), and therefore it is isomorphic to (ℝ/ℤ)^{dim(A)}."
Algebraic form for an elliptic `W/ℝ` and the subgroup `U = W(ℝ)°`: `U ≃+ ℝ/ℤ`. -/
def MilneRealIdentity (W : WeierstrassCurve ℝ) (U : AddSubgroup W.toAffine.Point) : Prop :=
  Nonempty (U ≃+ AddCircle (1 : ℝ))

open Classical in
/-- **Milne ADT I Remark 3.7, p. 46, part (b)**: "The norm map A(ℂ) → A(ℝ) is continuous and A(ℂ) is
compact and connected, and so its image is a closed connected subgroup of A(ℝ). Since it contains
the subgroup 2A(ℝ) of A(ℝ), which has finite index in A(ℝ), it must also be open, and therefore it
equals A(ℝ)°." Algebraic form for `U = W(ℝ)°`: `2·W(ℝ) ⊆ U`, and `2·W(ℝ)` has finite index. -/
def MilneRealIndex (W : WeierstrassCurve ℝ) (U : AddSubgroup W.toAffine.Point) : Prop :=
  (∀ P : W.toAffine.Point, (2 : ℕ) • P ∈ U) ∧
    (AddMonoidHom.range (nsmulAddMonoidHom (α := W.toAffine.Point) 2)).FiniteIndex

open Classical in
/-- **Remark 3.7 gives the consumed real form** (native): `U ⊇ 2·W(ℝ)` has finite index (the
one-line step), and `ℝ/ℤ` is `2`-divisible. -/
theorem real_of_printed (h : ∀ W : WeierstrassCurve ℝ, W.IsElliptic →
    ∃ U : AddSubgroup W.toAffine.Point, MilneRealIdentity W U ∧ MilneRealIndex W U) :
    MilneADT_I_3_7_real := by
  intro W hW
  obtain ⟨U, ⟨e⟩, hsub, hfin⟩ := h W hW
  have hle : AddMonoidHom.range (nsmulAddMonoidHom (α := W.toAffine.Point) 2) ≤ U := by
    rintro _ ⟨P, rfl⟩
    exact hsub P
  have hU : U.FiniteIndex := AddSubgroup.finiteIndex_of_le hle
  refine ⟨U, hU, fun u hu => ?_⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e ⟨u, hu⟩)
  let w : U := e.symm (((t / 2 : ℝ) : AddCircle (1 : ℝ)))
  refine ⟨(w : W.toAffine.Point), w.2, ?_⟩
  have h2 : (2 : ℕ) • (((t / 2 : ℝ)) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul]
    congr 1
    ring
  have : (2 : ℕ) • w = ⟨u, hu⟩ := by
    apply e.injective
    rw [map_nsmul]
    simp only [w, AddEquiv.apply_symm_apply]
    rw [h2]
    exact ht
  exact congrArg Subtype.val this

end MilnePrinted

/-- **Poonen–Rains, Prop. 4.11, with the printed sign** (bilinear form, `Q|_W = 0` dropped as in
`KummerSelfAnnihilating`, whose docstring has the quotation): by Cor. 4.7 the pairing associated
with the quadratic form is `−x ∪_{e} y`, so `W^⊥ = W` reads, at each place,
`W = {x | ∀ y ∈ W, −inv(x ∪_e y) = 0}`. -/
def KummerSelfAnnihilatingPR (h2 : 2 ∈ S) (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) : Prop :=
  (∀ (v : placesS S) (n : ℕ), (kummerImage S E v n : Set _) =
      {x | ∀ y ∈ kummerImage S E v n, -(invv v (weilCupLoc S E ep v n x y)) = 0}) ∧
    ∀ n : ℕ, (kummerImageR S E h2 n : Set _) =
      {x | ∀ y ∈ kummerImageR S E h2 n, -(invR (weilCupR S E ep n x y)) = 0}

/-- **The sign step** (native): the annihilators for `−B` and `B` agree. -/
theorem kummerSelfAnnihilating_of_PR (h2 : 2 ∈ S) (ep : ∀ n, WeilPairingData S E n)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (h : KummerSelfAnnihilatingPR S E h2 ep invv invR) :
    KummerSelfAnnihilating S E h2 ep invv invR := by
  refine ⟨fun v n => (h.1 v n).trans ?_, fun n => (h.2 n).trans ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, neg_eq_zero]
  · ext x
    simp only [Set.mem_ofPred_eq, neg_eq_zero]

variable (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
  (hM3 : ∀ v : placesS S, MilneADT_I_3_3 v.1)
  (ep : ∀ n, WeilPairingData S E n) (hLvl : WeilLevelCompat S E ep)

/-- The Kummer local conditions for given invariant maps (the compatibility from Lemma 16.1). -/
def kummerCondsL
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) :
    (gsTowerS S E invv invR).LocalConds :=
  kummerConds S E invv invR h2 ep
    (weilTowerCompat_of_levelCompat S E invv invR hM W hW h2 hgood ep hLvl)

variable (h1 : (gsDataS S (invv₀ S) (invR₀ S)).FiniteCohGS)
  (hloc : (gsDataS S (invv₀ S) (invR₀ S)).FiniteCohLocal)
  (e : ∀ (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂) (n : ℕ),
    (gsDataS S invv invR).Sha 2 ((gsTowerS S E invv invR).A n) ≃+
      ((gsDataS S invv invR).Sha 1 (dualTwo ((gsTowerS S E invv invR).A n)
        ((gsTowerS S E invv invR).hA n).1 (gsDataS S invv invR).μ) →+ Λ₂))
  (he : ∀ invv invR, (gsDataS S invv invR).ShaPairingNatural
    (gsTowerS S E invv invR).A (gsTowerS S E invv invR).hA (gsTowerS S E invv invR).u (e invv invR))
  (fin₂ : ∀ (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂),
    Finite ((gsTowerS S E invv invR).sysSd h1 (μS_fin S)
      (kummerCondsL S E hM W hW h2 hgood ep hLvl invv invR)).L)

include hM3 hloc e he fin₂ in
/-- **The held-free central length input with the Kummer local conditions** (module
docstring). -/
theorem centralLength_kummer_exists [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hTop : ∀ v : placesS S, TopDegreeVanishing (GvS S v)) (hS : ∀ p ∈ S, p.Prime)
    (hL3 : ∀ v : placesS S, MilneADT_I_3_3_printed v.1)
    (hLR : MilneADT_I_3_7_real)
    (hN : ∃ invv invR, (∀ v, (gsDataS S invv invR).LocalDualityH2 v) ∧
      (gsDataS S invv invR).PoitouTate410b ∧ (∀ v, (gsDataS S invv invR).LocalDualityH1 v) ∧
      (gsDataS S invv invR).LocalDualityH1R ∧ (gsDataS S invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR S E h2 ep invv invR) :
    ∃ invv invR, ((∀ v, (gsDataS S invv invR).LocalDualityH2 v) ∧
      (gsDataS S invv invR).PoitouTate410b ∧ (∀ v, (gsDataS S invv invR).LocalDualityH1 v) ∧
      (gsDataS S invv invR).LocalDualityH1R ∧ (gsDataS S invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR S E h2 ep invv invR) ∧
      ∃ (h1' : (gsDataS S invv invR).FiniteCohGS) (hloc' : (gsDataS S invv invR).FiniteCohLocal)
        (C : CentralLengthGalois),
      C.s = flen ((gsTowerS S E invv invR).sysSd h1' (μS_fin S)
        (kummerCondsL S E hM W hW h2 hgood ep hLvl invv invR)).L ∧
      C.i = flen (L₂ S E invv invR hloc' h2 ⧸ J₂ S E invv invR hloc' h1' h2) ∧
      (C.G : ℤ) = ∑ p ∈ S, (appEBdLocalTorsLen E p : ℤ) ∧
      C.g = Nat.log 2 (Nat.card (AddCommGroup.primaryComponent E.toAffine.Point 2)) ∧
      C.r₁ ≤ 2 := by
  obtain ⟨invv, invR, hN⟩ := hN
  have hLD2 := hN.1
  have hPT := hN.2.1
  have hLD1 := hN.2.2.1
  have hLDR1 := hN.2.2.2.1
  have hPT1 := hN.2.2.2.2.1
  have hSA := kummerSelfAnnihilating_of_PR S E h2 ep invv invR hN.2.2.2.2.2
  have hWP : ∀ n, WeilPairing (towerA S E n) (μS S) := fun n => (ep n).weilPairing
  have h1' : (gsDataS S invv invR).FiniteCohGS := h1
  have hloc' : (gsDataS S invv invR).FiniteCohLocal := hloc
  have hWc := weilTowerCompat_of_levelCompat S E invv invR hM W hW h2 hgood ep hLvl
  have fin₂' : Finite ((gsTowerS S E invv invR).sysSd h1' (μS_fin S)
      (kummerConds S E invv invR h2 ep hWc)).L := fin₂ invv invR
  refine ⟨invv, invR, hN, h1', hloc', centralLengthE S invv invR E hM W hW h2 hgood hM3 hWP h1'
    hloc' hPT hLD2 (e invv invR) (he invv invR) (kummerConds S E invv invR h2 ep hWc) fin₂',
    rfl, ?_, ?_, ?_, ?_⟩
  · exact centralLengthE_i S E invv invR hloc' h1' h2 hM W hW hgood ep hWc hSA
      (fun v => odd_of_printed v.1 (hL3 v)) (hLR) hPT1 hLD1 hLDR1
      (e invv invR) (he invv invR) hM3 hWP hPT hLD2 fin₂'
  · exact centralLengthE_G_eq_sum_S S invv invR E hM W hW h2 hgood hM3 hWP h1' hloc' hPT hLD2
      (e invv invR) (he invv invR) _ fin₂' hTop hS
  · exact centralLengthE_g_eq S invv invR E hM W hW h2 hgood hM3 hWP h1' hloc' hPT hLD2
      (e invv invR) (he invv invR) _ fin₂'
  · exact centralLengthE_r₁_le S invv invR E hM W hW h2 hgood hM3 hWP h1' hloc' hPT hLD2
      (e invv invR) (he invv invR) _ fin₂'

end ZInQ.Contrib.GaloisPT
