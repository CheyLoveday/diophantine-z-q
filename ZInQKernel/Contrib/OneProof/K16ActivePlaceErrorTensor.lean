import ZInQKernel.Contrib.OneProof.DiscreteModuleTensorHom

/-! # Functoriality of `M ⊗_ℤ X` in the second variable

For discrete `G`-modules, `tensObj M X` (diagonal action) is functorial in `M` through
`tensMap` (the existing `tensFunctor X`). This file adds the second variable:

* `tensMapSnd M g : tensObj M X ⟶ tensObj M Y` for `g : X ⟶ Y` (`m ⊗ x ↦ m ⊗ g x`),
  additive and functorial in `g`;
* `tensMapSndRingHom M X : End X →+* End (tensObj M X)`, so a ring acting on `X` by
  `G`-endomorphisms acts on `M ⊗ X`;
* `tensMapBoth f g = tensMap f X ≫ tensMapSnd N g`, the map `f ⊗ g`, and the interchange
  law `tensMap_comp_tensMapSnd`.

These are used for the coefficient reduction `N_{n+1} ⊗ P_{n+1} → N_n ⊗ P_n` and the
`[γ]`-action on the group-ring factor `P_n`.
-/

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor

noncomputable section

universe u

namespace ZInQ.Contrib.K16LocalCone

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map `M ⊗ g : M ⊗ X ⟶ M ⊗ Y`. -/
def tensMapSnd (M : DiscMod G) {X Y : DiscMod G} (g : X ⟶ Y) : tensObj M X ⟶ tensObj M Y :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (g.hom.hom.hom.toIntLinearMap.lTensor M.obj.V).toAddMonoidHom
      comm := fun σ => tens_hom_ext (A := M.obj.V) (B := X.obj.V) (fun m x => by
        change (M.obj.ρ σ).asHom.hom m ⊗ₜ g.hom.hom.hom ((X.obj.ρ σ).asHom.hom x) =
          (M.obj.ρ σ).asHom.hom m ⊗ₜ (Y.obj.ρ σ).asHom.hom (g.hom.hom.hom x)
        rw [hom_ρ_apply g.hom σ x]) }

lemma tensMapSnd_tmul (M : DiscMod G) {X Y : DiscMod G} (g : X ⟶ Y) (m : M.obj.V)
    (x : X.obj.V) : (tensMapSnd M g).hom.hom.hom (m ⊗ₜ x) = m ⊗ₜ g.hom.hom.hom x := rfl

lemma tensMapSnd_id (M X : DiscMod G) : tensMapSnd M (𝟙 X) = 𝟙 (tensObj M X) :=
  tensObj_hom_ext (fun _ _ => rfl)

lemma tensMapSnd_comp (M : DiscMod G) {X Y Z : DiscMod G} (g : X ⟶ Y) (h : Y ⟶ Z) :
    tensMapSnd M (g ≫ h) = tensMapSnd M g ≫ tensMapSnd M h :=
  tensObj_hom_ext (fun _ _ => rfl)

lemma tensMapSnd_add (M : DiscMod G) {X Y : DiscMod G} (g h : X ⟶ Y) :
    tensMapSnd M (g + h) = tensMapSnd M g + tensMapSnd M h :=
  tensObj_hom_ext (fun m x => by
    change m ⊗ₜ (g + h).hom.hom.hom x = m ⊗ₜ g.hom.hom.hom x + m ⊗ₜ h.hom.hom.hom x
    rw [DiscMod.add_apply, TensorProduct.tmul_add])

lemma tensMapSnd_zero (M : DiscMod G) (X Y : DiscMod G) :
    tensMapSnd M (0 : X ⟶ Y) = 0 := by
  have h := tensMapSnd_add M (0 : X ⟶ Y) 0
  rw [add_zero] at h
  simpa using h

/-- The ring map `End X → End (M ⊗ X)`, `g ↦ M ⊗ g`. -/
def tensMapSndRingHom (M X : DiscMod G) : End X →+* End (tensObj M X) where
  toFun g := End.of (tensMapSnd M g.asHom)
  map_one' := End.ext (tensMapSnd_id M X)
  map_mul' g h := End.ext (tensMapSnd_comp M h.asHom g.asHom)
  map_zero' := End.ext (tensMapSnd_zero M X X)
  map_add' g h := End.ext (tensMapSnd_add M g.asHom h.asHom)

lemma tensMapSndRingHom_apply (M X : DiscMod G) (g : End X) :
    (tensMapSndRingHom M X g).asHom = tensMapSnd M g.asHom := rfl

/-- The interchange law: `(f ⊗ X) ≫ (N ⊗ g) = (M ⊗ g) ≫ (f ⊗ Y)`. -/
lemma tensMap_comp_tensMapSnd {M N X Y : DiscMod G} (f : M ⟶ N) (g : X ⟶ Y) :
    tensMap f X ≫ tensMapSnd N g = tensMapSnd M g ≫ tensMap f Y :=
  tensObj_hom_ext (fun _ _ => rfl)

/-- The map `f ⊗ g : M ⊗ X ⟶ N ⊗ Y`. -/
def tensMapBoth {M N X Y : DiscMod G} (f : M ⟶ N) (g : X ⟶ Y) : tensObj M X ⟶ tensObj N Y :=
  tensMap f X ≫ tensMapSnd N g

lemma tensMapBoth_tmul {M N X Y : DiscMod G} (f : M ⟶ N) (g : X ⟶ Y) (m : M.obj.V)
    (x : X.obj.V) : (tensMapBoth f g).hom.hom.hom (m ⊗ₜ x) = f.hom.hom.hom m ⊗ₜ g.hom.hom.hom x :=
  rfl

/-- `f ⊗ g` commutes with the action of endomorphisms `a` of `X`, `b` of `Y` with
`a ≫ g = g ≫ b`. -/
lemma tensMapBoth_comm_tensMapSnd {M N X Y : DiscMod G} (f : M ⟶ N) (g : X ⟶ Y)
    (a : X ⟶ X) (b : Y ⟶ Y) (h : a ≫ g = g ≫ b) :
    tensMapSnd M a ≫ tensMapBoth f g = tensMapBoth f g ≫ tensMapSnd N b :=
  tensObj_hom_ext (fun m x => by
    change f.hom.hom.hom m ⊗ₜ g.hom.hom.hom (a.hom.hom.hom x) =
      f.hom.hom.hom m ⊗ₜ b.hom.hom.hom (g.hom.hom.hom x)
    have hx := congrArg (fun φ : X ⟶ Y => φ.hom.hom.hom x) h
    change g.hom.hom.hom (a.hom.hom.hom x) = b.hom.hom.hom (g.hom.hom.hom x) at hx
    rw [hx])

end ZInQ.Contrib.K16LocalCone
