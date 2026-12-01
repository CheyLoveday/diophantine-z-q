import ZInQKernel.Contrib.OneProof.GaloisX1Local
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarE2

/-!
# App E, lane (d): the local cohomology at `2` is independent of `S`, and so is `e₂`

The six-term objects at the place `2` are built from the `K_S`-points: `H¹(G₂, E[2ⁿ](K_S))` with
`G₂ = Gal(ℚ̄₂/ℚ₂)` acting through `G₂ → G_S`. Under the Milne hypotheses the comparison
`E[2ⁿ](K_S) ≅ E[2ⁿ](ℚ̄₂)` (`towerIso`) identifies them with the `S`-independent groups
`H¹(G₂, E[2ⁿ](ℚ̄₂))`. This file builds the `S`-independent system `sysΩ2 E hfin`
(`n ↦ H¹(G₂, E[2ⁿ](ℚ̄₂))`, transitions multiplication by `2`) with its Kummer submodule `KΩ2`, and
proves (PROVED, native):

* `compareLocal`: the `ℤ₂`-linear isomorphism `lim_n H¹(G₂, E[2ⁿ](K_S)) ≃ lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))`
  for every `S` satisfying the Milne hypotheses;
* `map_K₂_compareLocal`: it carries the six-term Kummer image `K₂` onto `KΩ2`;
* `e2Of_K₂_eq`: for `dexp = dexpΩ ∘ compareLocal`, `e2Of K₂ dexp = e2Of KΩ2 dexpΩ`, the same for every
  such `S`;
* `finite_ext_torsΩ2`: the levelwise finiteness of the `S`-independent system, from any one `S`.
-/

universe u v w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT WeierstrassCurve

/-- `Ext` exists for discrete modules over the local Galois group at `2`. -/
theorem hasExt_gp2 : HasExt.{0} (DiscMod (Gp 2)) := hasExt_discMod (Gp 2)

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

/-- `extMap` of an isomorphism, followed by `extMap` of its inverse, is the identity. -/
theorem extMap_inv_hom_apply {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (X : C) (n : ℕ)
    {A B : C} (e : A ≅ B) (x : Ext X A n) : extMap X n e.inv (extMap X n e.hom x) = x := by
  rw [← extMap_comp, e.hom_inv_id, extMap_id]

/-- `extMap` of the inverse of an isomorphism, followed by `extMap` of it, is the identity. -/
theorem extMap_hom_inv_apply {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (X : C) (n : ℕ)
    {A B : C} (e : A ≅ B) (y : Ext X B n) : extMap X n e.hom (extMap X n e.inv y) = y := by
  rw [← extMap_comp, e.inv_hom_id, extMap_id]

/-- `extMap` respects commutative squares. -/
theorem extMap_square {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (X : C) (n : ℕ)
    {A B B' D : C} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ B') (g' : B' ⟶ D) (h : f ≫ g = f' ≫ g')
    (x : Ext X A n) : extMap X n g (extMap X n f x) = extMap X n g' (extMap X n f' x) := by
  rw [← extMap_comp, ← extMap_comp, h]

/-- Stabilizers in `Gal(ℚ̄₂/ℚ₂)` are open. -/
theorem isOpenStab2 (z : Ωp 2) :
    IsOpen ((MonoidHom.id (Gp 2)) ⁻¹'
      (MulAction.stabilizer (Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2) z : Set (Ωp 2 ≃ₐ[ℚ_[2]] Ωp 2))) :=
  (stabilizer_isOpen_of_isIntegral (K := ℚ_[2]) z).preimage continuous_id

section Omega

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

omit [E.IsElliptic] in
/-- `E[2ⁿ](ℚ̄₂)` is killed by `2ⁿ`. -/
theorem torsΩ2_kill (n : ℕ) (x : ↑(torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n).obj.V) :
    (2 ^ n : ℕ) • x = 0 := by
  let y : ellTorsion E (Ωp 2) n := x
  show (2 ^ n : ℕ) • y = 0
  apply Subtype.ext
  have h := (Submodule.mem_torsionBy_iff _ _).mp y.2
  have h' : (2 ^ n : ℕ) • (y : ellPoints E (Ωp 2)) = 0 := by
    rw [← natCast_zsmul]
    exact_mod_cast h
  simpa using h'

omit [E.IsElliptic] in
/-- `H¹(G₂, E[2ⁿ](ℚ̄₂))` is killed by `2ⁿ`. -/
theorem extΩ2_kill (n : ℕ)
    (y : Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1) :
    (2 ^ n : ℕ) • y = 0 :=
  ext_nsmul_eq_zero _ 1 _ (sum_id_eq_zero _ (torsΩ2_kill E n)) y

/-- **The `S`-independent local system at `2`**: `n ↦ H¹(G₂, E[2ⁿ](ℚ̄₂))`, transitions induced by
multiplication by `2`, given the levelwise finiteness (`finite_ext_torsΩ2`). -/
def sysΩ2 (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)) : FinSys where
  X n := Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
  t n := extMap (trivialZDisc (Gp 2)) 1 (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n)
  k n := n
  hk n := extΩ2_kill E n
  fin := hfin

variable (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

/-- **The Kummer submodule** of `lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))`: the compatible families of Kummer
classes `δₙ(E(ℚ̄₂)^{G₂})`, i.e. `H¹_f(ℚ₂, T)`. -/
def KΩ2 : Submodule ℤ_[2] (sysΩ2 E hfin).L where
  carrier := {y | ∀ n, (y : ∀ n, (sysΩ2 E hfin).X n) n ∈
    kummerRange E (MonoidHom.id (Gp 2)) isOpenStab2 n}
  add_mem' {a b} ha hb n := (kummerRange E _ _ n).add_mem (ha n) (hb n)
  zero_mem' n := (kummerRange E _ _ n).zero_mem
  smul_mem' r y hy n := by
    have h1 : ((r • y : (sysΩ2 E hfin).L) : ∀ n, (sysΩ2 E hfin).X n) n =
        r • (y : ∀ n, (sysΩ2 E hfin).X n) n := rfl
    change ((r • y : (sysΩ2 E hfin).L) : ∀ n, (sysΩ2 E hfin).X n) n ∈ _
    rw [h1, @smul_eq_nsmul_toZModPow_of_torsion _ _ ((sysΩ2 E hfin).md n) n (extΩ2_kill E n) r]
    exact (kummerRange E _ _ n).nsmul_mem (hy n) _

end Omega

section Compare

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (hloc : (gsDataS S invv invR).FiniteCohLocal) (h2 : 2 ∈ S)

/-- The levelwise comparison `H¹(G₂, E[2ⁿ](K_S)) → H¹(G₂, E[2ⁿ](ℚ̄₂))`. -/
def compareLevel (n : ℕ) :
    (sysLoc S E invv invR hloc (placeTwo S h2)).X n →+
      Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1 :=
  extMap (trivialZDisc (GvS S (placeTwo S h2))) 1
    (torsCompare S E (MonoidHom.id (GvS S (placeTwo S h2))) (isOpen_stab_finite S (placeTwo S h2))
      (φvS S (placeTwo S h2)) (fun _ => rfl) n)

/-- The comparison is bijective at every level (Milne hypotheses, `towerIso`). -/
theorem compareLevel_bijective (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (n : ℕ) : Function.Bijective (compareLevel S E invv invR hloc h2 n) := by
  set e := towerIso S E (MonoidHom.id (GvS S (placeTwo S h2))) (isOpen_stab_finite S (placeTwo S h2))
    (φvS S (placeTwo S h2)) (fun _ => rfl) hM W hW h2 hgood n
  have he : e.hom = torsCompare S E (MonoidHom.id (GvS S (placeTwo S h2)))
      (isOpen_stab_finite S (placeTwo S h2)) (φvS S (placeTwo S h2)) (fun _ => rfl) n :=
    towerIso_hom _ _ _ _ _ _ hM W hW h2 hgood n
  have hc : ∀ x, compareLevel S E invv invR hloc h2 n x =
      extMap (trivialZDisc (GvS S (placeTwo S h2))) 1 e.hom x := by
    intro x
    unfold compareLevel
    rw [he]
    exact rfl
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · have hab' : extMap (trivialZDisc (GvS S (placeTwo S h2))) 1 e.hom a =
        extMap (trivialZDisc (GvS S (placeTwo S h2))) 1 e.hom b :=
      ((hc a).symm.trans hab).trans (hc b)
    exact ((@extMap_inv_hom_apply.{1, 0, 0} _ _ _ (gvS_hasExt S (placeTwo S h2))
      (trivialZDisc (GvS S (placeTwo S h2))) 1 _ _ e a).symm.trans
      (congrArg (extMap (trivialZDisc (GvS S (placeTwo S h2))) 1 e.inv) hab')).trans
      (@extMap_inv_hom_apply.{1, 0, 0} _ _ _ (gvS_hasExt S (placeTwo S h2))
        (trivialZDisc (GvS S (placeTwo S h2))) 1 _ _ e b)
  · exact ⟨extMap (trivialZDisc (GvS S (placeTwo S h2))) 1 e.inv y,
      (hc _).trans (@extMap_hom_inv_apply.{1, 0, 0} _ _ _ (gvS_hasExt S (placeTwo S h2))
        (trivialZDisc (GvS S (placeTwo S h2))) 1 _ _ e y)⟩

/-- The comparison as a morphism of systems (it intertwines `towerU` and `torsU`). -/
def compareHom (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)) :
    FinSys.Hom (sysLoc S E invv invR hloc (placeTwo S h2)) (sysΩ2 E hfin) where
  f n := compareLevel S E invv invR hloc h2 n
  comm n x := by
    change extMap (trivialZDisc (GvS S (placeTwo S h2))) 1
        (torsU E (MonoidHom.id (GvS S (placeTwo S h2))) (isOpen_stab_finite S (placeTwo S h2)) n)
        (extMap (trivialZDisc (GvS S (placeTwo S h2))) 1
          (torsCompare S E (MonoidHom.id (GvS S (placeTwo S h2)))
            (isOpen_stab_finite S (placeTwo S h2)) (φvS S (placeTwo S h2)) (fun _ => rfl) (n + 1)) x) =
      extMap (trivialZDisc (GvS S (placeTwo S h2))) 1
        (torsCompare S E (MonoidHom.id (GvS S (placeTwo S h2)))
          (isOpen_stab_finite S (placeTwo S h2)) (φvS S (placeTwo S h2)) (fun _ => rfl) n)
        (extMap (trivialZDisc (GvS S (placeTwo S h2))) 1
          ((pullbackDisc (φvS S (placeTwo S h2))).map (towerU S E n)) x)
    exact extMap_square.{1, 0, 0} (trivialZDisc (GvS S (placeTwo S h2))) 1 _ _ _ _
      (torsCompare_towerU S E (MonoidHom.id (GvS S (placeTwo S h2)))
        (isOpen_stab_finite S (placeTwo S h2)) (φvS S (placeTwo S h2)) (fun _ => rfl) n).symm
      (x : Ext.{0} (trivialZDisc (GvS S (placeTwo S h2)))
        ((pullbackDisc (φvS S (placeTwo S h2))).obj (towerA S E (n + 1))) 1)

/-- **`lim_n H¹(G₂, E[2ⁿ](K_S)) ≃ lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))`** (PROVED; Milne hypotheses). -/
def compareLocal (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)) :
    (sysLoc S E invv invR hloc (placeTwo S h2)).L ≃ₗ[ℤ_[2]] (sysΩ2 E hfin).L :=
  LinearEquiv.ofBijective (compareHom S E invv invR hloc h2 hfin).lim
    ⟨FinSys.Hom.injective _ fun n => (compareLevel_bijective S E invv invR hloc h2 hM W hW hgood n).1,
      FinSys.Hom.surjective _ fun n =>
        (compareLevel_bijective S E invv invR hloc h2 hM W hW hgood n).2⟩

/-- **The comparison carries `K₂` onto `KΩ2`** (PROVED). -/
theorem map_K₂_compareLocal (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)) :
    (K₂ S E invv invR hloc h2).map
        ((compareLocal S E invv invR hloc h2 hM W hW hgood hfin) :
          (sysLoc S E invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] (sysΩ2 E hfin).L) =
      KΩ2 E hfin := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ n
    exact (mem_K₂ S E invv invR hloc h2 x).mp hx n
  · intro hy
    obtain ⟨x, rfl⟩ := (compareLocal S E invv invR hloc h2 hM W hW hgood hfin).surjective y
    exact ⟨x, (mem_K₂ S E invv invR hloc h2 x).mpr fun n => hy n, rfl⟩

/-- **`e₂` does not depend on `S`** (PROVED): for `dexp = dexpΩ ∘ compareLocal`,
`e2Of K₂ dexp = e2Of KΩ2 dexpΩ`. -/
theorem e2Of_K₂_eq (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (dexpΩ : (sysΩ2 E hfin).L →ₗ[ℤ_[2]] ℚ_[2]) (hK : KΩ2 E hfin ≤ LinearMap.ker dexpΩ) :
    e2Of (K₂ S E invv invR hloc h2)
        (dexpΩ ∘ₗ ((compareLocal S E invv invR hloc h2 hM W hW hgood hfin) :
          (sysLoc S E invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] (sysΩ2 E hfin).L)) =
      e2Of (KΩ2 E hfin) dexpΩ := by
  have hmap := map_K₂_compareLocal S E invv invR hloc h2 hM W hW hgood hfin
  refine e2Of_congr ?_ hK (compareLocal S E invv invR hloc h2 hM W hW hgood hfin) hmap 1
    (fun x => by simp)
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  apply hK
  rw [← hmap]
  exact ⟨x, hx, rfl⟩

include invv invR hloc h2 in
/-- **Levelwise finiteness of the `S`-independent system**, from any `S` with the Milne hypotheses
and finite local cohomology (PROVED). -/
theorem finite_ext_torsΩ2 (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
    (n : ℕ) :
    Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1) := by
  exact @Finite.of_surjective _ _ (finH1_of_finiteCohLocal S E invv invR hloc (placeTwo S h2) n) _
    (compareLevel_bijective S E invv invR hloc h2 hM W hW hgood n).2

end Compare

/-! ## The concrete family of local data at `2` -/

section Family

variable (Eh : ℤ → WeierstrassCurve ℚ) [hE : ∀ h, (Eh h).IsElliptic]
  (hfin : ∀ h n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod (Eh h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  (dexpΩ : ∀ h, (sysΩ2 (Eh h) (hfin h)).L →ₗ[ℤ_[2]] ℚ_[2])

/-- **The `S`-independent family of local data at `2`** for the twists `E^h = Eh h`:
`H h = lim_n H¹(G₂, E^h[2ⁿ](ℚ̄₂))`, `K h` its Kummer submodule, `dexp h` the dual exponential. -/
def omegaFamily : LocalExpStarFamily.{0} where
  H h := (sysΩ2 (Eh h) (hfin h)).L
  K h := KΩ2 (Eh h) (hfin h)
  dexp := dexpΩ

/-- **The six-term `e₂` of every admissible `S` is the family's `e₂`** (PROVED): for any `S`
satisfying the Milne hypotheses for `E^h`, with the six-term `dexp = dexpΩ h ∘ compareLocal`,
`e2Of K₂ dexp = (omegaFamily Eh hfin dexpΩ).e2Fam h`. -/
theorem e2Of_K₂_eq_e2Fam (h : ℤ) (S : Finset ℕ)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hloc : (gsDataS S invv invR).FiniteCohLocal) (h2 : 2 ∈ S)
    (hM : MilneEC2Prop81C (Eh h) S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = Eh h)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (Eh h).Δ = 0)
    (hK : KΩ2 (Eh h) (hfin h) ≤ LinearMap.ker (dexpΩ h)) :
    e2Of (K₂ S (Eh h) invv invR hloc h2)
        (dexpΩ h ∘ₗ ((compareLocal S (Eh h) invv invR hloc h2 hM W hW hgood (hfin h)) :
          (sysLoc S (Eh h) invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] (sysΩ2 (Eh h) (hfin h)).L)) =
      (omegaFamily Eh hfin dexpΩ).e2Fam h :=
  e2Of_K₂_eq S (Eh h) invv invR hloc h2 hM W hW hgood (hfin h) (dexpΩ h) hK

end Family

end ZInQ.Manuscript.RC.Even.ExpStar
