import ZInQKernel.Contrib.OneProof.GaloisKummerQuotients
import ZInQKernel.Contrib.OneProof.ExtOneContH1

/-! # The Selmer groups of the tower `E[2ⁿ](K_S)` in explicit `H¹` form

Let `S` be a finite set of primes with `2 ∈ S`, `E/ℚ` an elliptic curve, `G_S = Gal(K_S/ℚ)` and
`A n = E[2ⁿ](K_S)` (`towerA S E n`). For a place `v` of `S` let `G_v` be the local group
(`G_p = Gal(ℚ̄_p/ℚ_p)` at a prime `p ∈ S`, and the real decomposition group `HrealS S ≅ Gal(ℂ/ℝ)`
at the real place), `Ω_v` the corresponding algebraically closed field (`ℚ̄_p`, resp. `ℂ`).

* **Explicit Selmer group** (`SelH1`). The coefficient map `κ_v : A n → E[2ⁿ](Ω_v) ⊆ E(Ω_v)`
  (`kummerCoeffV`, `kummerCoeffR`: the pullback of `A n` to `G_v`, then `torsCompare`, then the
  inclusion `torsIncl`) gives `selLocV v n = H¹(κ_v) ∘ res_v : H¹(G_S, A n) → H¹(G_v, E(Ω_v))`
  on explicit continuous cohomology (cocycles modulo coboundaries), and
  `SelH1 n = {y | selLocV v n y = 0 for every finite v, and selLocR n y = 0}`.
  By the long exact sequence of the Kummer sequence (`kummerIncl_ker`), the kernel of
  `H¹(G_v, A n) → H¹(G_v, E(Ω_v))` is the Kummer image `δₙ(E(Ω_v)^{G_v})`, so `SelH1 n` is the
  classical `2ⁿ`-Selmer group: the classes whose restrictions lie in the local Kummer images
  (`mem_SelH1_iff`).
* **Comparison with the derived Selmer group** (`selH1Equiv`). For Weil pairings `ep` on the tower
  compatible with the transitions (`hWc : WeilTowerCompat`) and the Kummer local conditions
  `LC = kummerConds`, the Selmer group of the tower `Sel LC n ⊆ Ext¹(ℤ, A n ^D)` is carried
  isomorphically onto `SelH1 n` by `x ↦ ext1Equiv (w_n⁻¹_* x)`: transport along the Weil
  isomorphism `w_n : A n ≅ A n ^D` on `Ext¹`, then the identification
  `Ext¹_{DiscMod G_S}(ℤ, A n) ≅ H¹(G_S, A n)` (`ext1Equiv`; `G_S` is profinite). The local
  conditions match: localization commutes with `w_n⁻¹_*`, the condition `kummerConds` at `v` is
  the image of the Kummer image under the (injective) map induced by `w_n`, and on the explicit
  side the comparison `h1Ext` (inverse of `ext1Equiv`, defined for every topological group) is
  natural in the coefficients and compatible with restriction.
* **Transitions** (`selH1Equiv_selMap`, `H1Map_towerI_mem_SelH1`). Under `selH1Equiv` the
  transition `selMap` (induced by the dual of multiplication by `2`) becomes `H¹(towerI)`
  (induced by the inclusion `E[2ⁿ] ⊆ E[2ⁿ⁺¹]`), by `uDₙ ∘ wₙ = wₙ₊₁ ∘ towerIₙ`; and `H¹(towerI)`
  maps `SelH1 n` into `SelH1 (n + 1)` (from `δₙ₊₁(2P) = iₓ δₙ(P)`).

The Milne hypotheses (Proposition 8.1 of Milne's notes on elliptic curves) are not needed for
these statements: the Kummer images and the conditions `kummerConds` are defined without them.
-/

open CategoryTheory Limits Abelian WeierstrassCurve ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent
  ZInQ.Contrib.DiscreteTensor

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-! ## Transport of `Ext` along an isomorphism -/

section ExtIso

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

/-- An isomorphism `e : A ≅ B` induces `Ext^q(X, A) ≃ Ext^q(X, B)`, `x ↦ e_* x`, with inverse
`(e⁻¹)_*`. -/
def extIsoEquiv (X : C) (q : ℕ) {A B : C} (e : A ≅ B) : Ext X A q ≃+ Ext X B q where
  toFun := extMap X q e.hom
  invFun := extMap X q e.inv
  left_inv x := by
    rw [← extMap_comp, e.hom_inv_id, extMap_id]
  right_inv x := by
    rw [← extMap_comp, e.inv_hom_id, extMap_id]
  map_add' x y := map_add _ x y

lemma extIsoEquiv_apply (X : C) (q : ℕ) {A B : C} (e : A ≅ B) (x : Ext X A q) :
    extIsoEquiv X q e x = extMap X q e.hom x := rfl

/-- The map induced on `Ext` by an isomorphism is injective. -/
lemma extMap_injective_of_iso (X : C) (q : ℕ) {A B : C} (e : A ≅ B) :
    Function.Injective (extMap X q e.hom) :=
  (extIsoEquiv X q e).injective

end ExtIso

/-! ## The explicit Selmer group -/

section SelH1

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The coefficient map at a finite place `v = p`: `A n` pulled back to `G_p`, then
`E[2ⁿ](K_S) → E[2ⁿ](ℚ̄_p)` (`torsCompare`), then the inclusion `E[2ⁿ](ℚ̄_p) ⊆ E(ℚ̄_p)`. It is the
coefficient map of `kummerInclV`. -/
def kummerCoeffV (v : placesS S) (n : ℕ) :
    (pullbackDisc (φvS S v)).obj (towerA S E n) ⟶
      ptsMod E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) :=
  torsCompare S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v) (fun _ => rfl) n ≫
    torsIncl E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) n

omit [E.IsElliptic] in
lemma kummerInclV_apply (v : placesS S) (n : ℕ)
    (x : Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1) :
    kummerInclV S E v n x = extMap (trivialZDisc (GvS S v)) 1 (kummerCoeffV S E v n) x := rfl

/-- The explicit local map at a finite place `v = p`:
`H¹(G_S, A n) → H¹(G_p, A n) → H¹(G_p, E(ℚ̄_p))`, restriction followed by `H¹(kummerCoeffV)`. -/
def selLocV (v : placesS S) (n : ℕ) :
    DiscMod.H1 (towerA S E n) →+
      DiscMod.H1 (ptsMod E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v)) :=
  (DiscMod.H1Map (kummerCoeffV S E v n)).comp (DiscMod.H1Res (φvS S v) (towerA S E n))

variable (h2 : 2 ∈ S)

/-- The coefficient map at the real place: `A n` pulled back to `G_ℝ = HrealS S`, then
`E[2ⁿ](K_S) → E[2ⁿ](ℂ)`, then the inclusion `E[2ⁿ](ℂ) ⊆ E(ℂ)` (the coefficient map of
`kummerInclR`). -/
def kummerCoeffR (n : ℕ) :
    (pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n) ⟶
      ptsMod E (ρR S h2) (isOpen_stab_real S h2) :=
  torsCompare S E (ρR S h2) (isOpen_stab_real S h2) (subgroupIncl (HrealS S))
    (subgroupIncl_hrealS S h2) n ≫ torsIncl E (ρR S h2) (isOpen_stab_real S h2) n

omit [E.IsElliptic] in
lemma kummerInclR_apply (n : ℕ)
    (x : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (towerA S E n)) 1) :
    kummerInclR S E h2 n x = extMap (trivialZDisc (HrealS S)) 1 (kummerCoeffR S E h2 n) x := rfl

/-- The explicit local map at the real place:
`H¹(G_S, A n) → H¹(G_ℝ, A n) → H¹(G_ℝ, E(ℂ))`. -/
def selLocR (n : ℕ) :
    DiscMod.H1 (towerA S E n) →+ DiscMod.H1 (ptsMod E (ρR S h2) (isOpen_stab_real S h2)) :=
  (DiscMod.H1Map (kummerCoeffR S E h2 n)).comp
    (DiscMod.H1Res (subgroupIncl (HrealS S)) (towerA S E n))

/-- **The `2ⁿ`-Selmer group in explicit `H¹` form**: the classes `y ∈ H¹(G_S, E[2ⁿ](K_S))`
(continuous cocycles modulo coboundaries) whose restriction to every local group `G_v` dies in
`H¹(G_v, E(Ω_v))`, i.e. lies in the Kummer image `δₙ(E(Ω_v)^{G_v})` (`mem_SelH1_iff`). -/
def SelH1 (n : ℕ) : AddSubgroup (DiscMod.H1 (towerA S E n)) :=
  (⨅ v : placesS S, (selLocV S E v n).ker) ⊓ (selLocR S E h2 n).ker

omit [E.IsElliptic] in
/-- Membership in `SelH1`, unfolded. -/
theorem mem_SelH1 (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    y ∈ SelH1 S E h2 n ↔
      (∀ v : placesS S, DiscMod.H1Map (kummerCoeffV S E v n)
          (DiscMod.H1Res (φvS S v) (towerA S E n) y) = 0) ∧
        DiscMod.H1Map (kummerCoeffR S E h2 n)
          (DiscMod.H1Res (subgroupIncl (HrealS S)) (towerA S E n) y) = 0 := by
  rw [SelH1, AddSubgroup.mem_inf, AddSubgroup.mem_iInf]
  rfl

/-- `selLocV` vanishes exactly when the restriction to `G_p` lies in the Kummer image: via the
comparison `h1Ext` (injective, natural, compatible with restriction) the explicit local map
becomes `kummerInclV ∘ res_p`, whose kernel is the Kummer image (`kummerIncl_ker`). -/
theorem selLocV_eq_zero_iff (v : placesS S) (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    selLocV S E v n y = 0 ↔
      resExt (φvS S v) (towerA S E n) 1 (h1Ext (towerA S E n) y) ∈ kummerImage S E v n := by
  have hk := SetLike.ext_iff.mp (kummerIncl_ker S E (MonoidHom.id (GvS S v))
    (isOpen_stab_finite S v) (φvS S v) (fun _ => rfl) n)
    (resExt (φvS S v) (towerA S E n) 1 (h1Ext (towerA S E n) y))
  change _ ↔ resExt (φvS S v) (towerA S E n) 1 (h1Ext (towerA S E n) y) ∈
    kummerImageGen S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v)
      (fun _ => rfl) n
  rw [← hk, AddMonoidHom.mem_ker]
  change _ ↔ extMap (trivialZDisc (GvS S v)) 1 (kummerCoeffV S E v n)
    (resExt (φvS S v) (towerA S E n) 1 (h1Ext (towerA S E n) y)) = 0
  rw [← h1Ext_res, ← h1Ext_naturality]
  exact ⟨fun h => (congrArg (h1Ext _) h).trans (map_zero _),
    fun h => h1Ext_injective _ (h.trans (map_zero _).symm)⟩

/-- `selLocR` vanishes exactly when the restriction to `G_ℝ` lies in the Kummer image. -/
theorem selLocR_eq_zero_iff (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    selLocR S E h2 n y = 0 ↔
      resExt (subgroupIncl (HrealS S)) (towerA S E n) 1 (h1Ext (towerA S E n) y) ∈
        kummerImageR S E h2 n := by
  have hk := SetLike.ext_iff.mp (kummerIncl_ker S E (ρR S h2) (isOpen_stab_real S h2)
    (subgroupIncl (HrealS S)) (subgroupIncl_hrealS S h2) n)
    (resExt (subgroupIncl (HrealS S)) (towerA S E n) 1 (h1Ext (towerA S E n) y))
  change _ ↔ resExt (subgroupIncl (HrealS S)) (towerA S E n) 1 (h1Ext (towerA S E n) y) ∈
    kummerImageGen S E (ρR S h2) (isOpen_stab_real S h2) (subgroupIncl (HrealS S))
      (subgroupIncl_hrealS S h2) n
  rw [← hk, AddMonoidHom.mem_ker]
  change _ ↔ extMap (trivialZDisc (HrealS S)) 1 (kummerCoeffR S E h2 n)
    (resExt (subgroupIncl (HrealS S)) (towerA S E n) 1 (h1Ext (towerA S E n) y)) = 0
  rw [← h1Ext_res, ← h1Ext_naturality]
  exact ⟨fun h => (congrArg (h1Ext _) h).trans (map_zero _),
    fun h => h1Ext_injective _ (h.trans (map_zero _).symm)⟩

/-- **`SelH1` is the classical Selmer group**: `y ∈ SelH1 n` iff the restriction of the derived
class `h1Ext y ∈ Ext¹(ℤ, A n)` to every local group lies in the Kummer image. -/
theorem mem_SelH1_iff (n : ℕ) (y : DiscMod.H1 (towerA S E n)) :
    y ∈ SelH1 S E h2 n ↔
      (∀ v : placesS S, resExt (φvS S v) (towerA S E n) 1 (h1Ext (towerA S E n) y) ∈
          kummerImage S E v n) ∧
        resExt (subgroupIncl (HrealS S)) (towerA S E n) 1 (h1Ext (towerA S E n) y) ∈
          kummerImageR S E h2 n := by
  rw [mem_SelH1]
  exact and_congr (forall_congr' fun v => selLocV_eq_zero_iff S E v n y)
    (selLocR_eq_zero_iff S E h2 n y)

/-- **`H¹(towerI)` maps `SelH1 n` into `SelH1 (n + 1)`**: restriction and `h1Ext` commute with
the inclusion `E[2ⁿ] ⊆ E[2ⁿ⁺¹]`, and the inclusion maps Kummer images into Kummer images
(`δₙ₊₁(2P) = iₓ δₙ(P)`). -/
theorem H1Map_towerI_mem_SelH1 (n : ℕ) (y : DiscMod.H1 (towerA S E n))
    (hy : y ∈ SelH1 S E h2 n) : DiscMod.H1Map (towerI S E n) y ∈ SelH1 S E h2 (n + 1) := by
  rw [mem_SelH1_iff] at hy ⊢
  obtain ⟨hv, hR⟩ := hy
  rw [h1Ext_naturality]
  refine ⟨fun v => ?_, ?_⟩
  · exact (congrArg (fun z => z ∈ kummerImage S E v (n + 1))
      (resExt_extMap (φvS S v) (towerI S E n) 1 (h1Ext (towerA S E n) y))).mpr
      (kummerImage_towerI S E v n _ (hv v))
  · exact (congrArg (fun z => z ∈ kummerImageR S E h2 (n + 1))
      (resExt_extMap (subgroupIncl (HrealS S)) (towerI S E n) 1 (h1Ext (towerA S E n) y))).mpr
      (kummerImageR_towerI S E h2 n _ hR)

end SelH1

/-! ## Comparison with the Selmer groups of the tower -/

section Compare

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic] (h2 : 2 ∈ S)
  (ep : ∀ n, WeilPairingData S E n)

/-- **The Weil transport to explicit `H¹`**:
`Ext¹(ℤ, A n ^D) ≃ Ext¹(ℤ, A n) ≃ H¹(G_S, A n)`, `x ↦ ext1Equiv ((w_n⁻¹)_* x)`, where
`w_n : A n ≅ A n ^D` is the Weil isomorphism (`weilIsoS`). -/
def weilH1Equiv (n : ℕ) :
    Ext.{0} (trivialZDisc (GS S)) (dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S)) 1 ≃+
      DiscMod.H1 (towerA S E n) :=
  (extIsoEquiv (trivialZDisc (GS S)) 1 (weilIsoS S E ep n).symm).trans
    (ext1Equiv (GS S) (towerA S E n))

lemma weilH1Equiv_apply (n : ℕ)
    (x : Ext.{0} (trivialZDisc (GS S))
      (dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S)) 1) :
    weilH1Equiv S E ep n x =
      ext1Equiv (GS S) (towerA S E n) (extMap (trivialZDisc (GS S)) 1 (weilIsoS S E ep n).inv x) :=
  rfl

/-- The derived class of `weilH1Equiv x` is `(w_n⁻¹)_* x`. -/
lemma h1Ext_weilH1Equiv (n : ℕ)
    (x : Ext.{0} (trivialZDisc (GS S))
      (dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S)) 1) :
    h1Ext (towerA S E n) (weilH1Equiv S E ep n x) =
      extMap (trivialZDisc (GS S)) 1 (weilIsoS S E ep n).inv x := by
  rw [weilH1Equiv_apply, ← ext1Equiv_symm_apply, AddEquiv.symm_apply_apply]

variable (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hWc : WeilTowerCompat S E invv invR ep)

/-- **The local conditions correspond**: `x ∈ Sel_n = (β¹)⁻¹(kummerConds n)` iff its Weil
transport lies in `SelH1 n`. Writing `x = (w_n)_* x'`, localization commutes with `(w_n)_*`
(`resExt_extMap`); since `(w_n)_*` is injective on local `H¹`, `(w_n)_* (res_v x')` lies in the
image of the Kummer image under `(w_n)_*` iff `res_v x'` lies in the Kummer image; and
`x' = h1Ext (weilH1Equiv x)` (`mem_SelH1_iff`). -/
theorem mem_Sel_iff (n : ℕ)
    (x : Ext.{0} (trivialZDisc (GS S))
      (dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S)) 1) :
    x ∈ GSTower.Sel (kummerConds S E invv invR h2 ep hWc) n ↔
      weilH1Equiv S E ep n x ∈ SelH1 S E h2 n := by
  obtain ⟨x', rfl⟩ : ∃ x', x = extMap (trivialZDisc (GS S)) 1 (weilIsoS S E ep n).hom x' :=
    ⟨extMap (trivialZDisc (GS S)) 1 (weilIsoS S E ep n).inv x, by
      rw [← extMap_comp, Iso.inv_hom_id, extMap_id]⟩
  rw [mem_SelH1_iff, h1Ext_weilH1Equiv, ← extMap_comp, Iso.hom_inv_id, extMap_id]
  have keyV : ∀ v : placesS S,
      resExt (φvS S v) (dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S)) 1
          (extMap (trivialZDisc (GS S)) 1 (weilIsoS S E ep n).hom x') ∈
          (kummerImage S E v n).map (wLoc S E ep v n) ↔
        resExt (φvS S v) (towerA S E n) 1 x' ∈ kummerImage S E v n := fun v =>
    (congrArg (fun z => z ∈ (kummerImage S E v n).map (wLoc S E ep v n))
      (resExt_extMap (φvS S v) (weilIsoS S E ep n).hom 1 x')).to_iff.trans
      (AddSubgroup.mem_map_iff_mem (extMap_injective_of_iso _ 1
        ((pullbackDisc (φvS S v)).mapIso (weilIsoS S E ep n))))
  have keyR : resExt (subgroupIncl (HrealS S))
        (dualTwo (towerA S E n) (towerA_isFinTwo S E n).1 (μS S)) 1
          (extMap (trivialZDisc (GS S)) 1 (weilIsoS S E ep n).hom x') ∈
          (kummerImageR S E h2 n).map (wR S E ep n) ↔
        resExt (subgroupIncl (HrealS S)) (towerA S E n) 1 x' ∈ kummerImageR S E h2 n :=
    (congrArg (fun z => z ∈ (kummerImageR S E h2 n).map (wR S E ep n))
      (resExt_extMap (subgroupIncl (HrealS S)) (weilIsoS S E ep n).hom 1 x')).to_iff.trans
      (AddSubgroup.mem_map_iff_mem (extMap_injective_of_iso _ 1
        ((pullbackDisc (subgroupIncl (HrealS S))).mapIso (weilIsoS S E ep n))))
  refine AddSubgroup.mem_prod.trans (and_congr ⟨fun h v => (keyV v).mp (h v (Set.mem_univ v)),
    fun h v _ => (keyV v).mpr (h v)⟩ keyR)

/-- **The Selmer group of the tower is the explicit Selmer group**:
`Sel_n = (β¹)⁻¹(kummerConds n) ⊆ Ext¹(ℤ, A n ^D)` is isomorphic to `SelH1 n ⊆ H¹(G_S, A n)` by
`x ↦ ext1Equiv ((w_n⁻¹)_* x)` (`weilH1Equiv`), the restriction of an isomorphism under which the
local conditions correspond (`mem_Sel_iff`). -/
def selH1Equiv (n : ℕ) :
    GSTower.Sel (kummerConds S E invv invR h2 ep hWc) n ≃+ SelH1 S E h2 n where
  toFun x := ⟨weilH1Equiv S E ep n x.1, (mem_Sel_iff S E h2 ep invv invR hWc n x.1).mp x.2⟩
  invFun y := ⟨(weilH1Equiv S E ep n).symm y.1, (mem_Sel_iff S E h2 ep invv invR hWc n _).mpr
    (by rw [AddEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((weilH1Equiv S E ep n).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((weilH1Equiv S E ep n).apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add (weilH1Equiv S E ep n) x.1 y.1)

lemma coe_selH1Equiv (n : ℕ) (x : GSTower.Sel (kummerConds S E invv invR h2 ep hWc) n) :
    (selH1Equiv S E h2 ep invv invR hWc n x : DiscMod.H1 (towerA S E n)) =
      ext1Equiv (GS S) (towerA S E n)
        (extMap (trivialZDisc (GS S)) 1 (weilIsoS S E ep n).inv x.1) :=
  rfl

include hWc in
/-- The square of the tower: `uDₙ ≫ w_{n+1}⁻¹ = w_n⁻¹ ≫ towerIₙ`, from
`wₙ ≫ uDₙ = towerIₙ ≫ w_{n+1}` (`WeilTowerCompat`). -/
lemma uD_weilIso_inv (n : ℕ) :
    (gsTowerS S E invv invR).uD n ≫ (weilIsoS S E ep (n + 1)).inv =
      (weilIsoS S E ep n).inv ≫ towerI S E n := by
  refine (Iso.eq_inv_comp _).mpr ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun f : towerA S E n ⟶ (gsTowerS S E invv invR).AD (n + 1) =>
    f ≫ (weilIsoS S E ep (n + 1)).inv) (hWc n)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (fun f => towerI S E n ≫ f)
    (weilIsoS S E ep (n + 1)).hom_inv_id).trans (Category.comp_id _))

/-- **Compatibility with the transitions**: `selH1Equiv (n+1) ∘ selMap = H¹(towerI) ∘
selH1Equiv n`. Under the Weil transport the dual transition `uDₙ` becomes the inclusion
`towerIₙ` (`uD_weilIso_inv`), and `ext1Equiv` is natural (`ext1Equiv_extMap`). -/
theorem selH1Equiv_selMap (n : ℕ) (x : GSTower.Sel (kummerConds S E invv invR h2 ep hWc) n) :
    (selH1Equiv S E h2 ep invv invR hWc (n + 1)
        (GSTower.selMap (kummerConds S E invv invR h2 ep hWc) n x) :
        DiscMod.H1 (towerA S E (n + 1))) =
      DiscMod.H1Map (towerI S E n)
        (selH1Equiv S E h2 ep invv invR hWc n x : DiscMod.H1 (towerA S E n)) := by
  rw [coe_selH1Equiv, coe_selH1Equiv, ← ext1Equiv_extMap]
  congr 1
  change extMap (trivialZDisc (GS S)) 1 (weilIsoS S E ep (n + 1)).inv
      (extMap (trivialZDisc (GS S)) 1 ((gsTowerS S E invv invR).uD n) x.1) = _
  exact (extMap_comp _ _ _ _ _).symm.trans
    ((congrArg (fun f => extMap (trivialZDisc (GS S)) 1 f x.1)
      (uD_weilIso_inv S E ep invv invR hWc n)).trans (extMap_comp _ _ _ _ _))

end Compare

end ZInQ.Contrib.GaloisPT
