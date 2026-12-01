import ZInQKernel.Contrib.OneProof.GaloisSixTermHypW

/-! # Scaling the Weil pairing scales the local cup products

If two Weil pairing data at level `n` differ by an integer scalar, `e' = k • e`, then the local
cup products `weilCupLoc` (finite places) and `weilCupR` (the real place) built from them differ by
the same scalar. Integer multiples commute with every group action, so `k • e` is again
Galois-equivariant (`smul_equivariant`).
-/

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent Abelian

/-- **Integer scalars preserve Galois equivariance** of a pairing. -/
theorem smul_equivariant {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic] (n : ℕ)
    (e : WeilPairingData S E n) (k : ℤ) (g : GS S) (x y : (towerA S E n).obj.V) :
    (k • e.1) ((towerA S E n).obj.ρ g |>.asHom.hom x) ((towerA S E n).obj.ρ g |>.asHom.hom y) =
      ((μS S).obj.ρ g).asHom.hom ((k • e.1) x y) := by
  rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.smul_apply, e.2.2 g x y, map_zsmul]

theorem weilIsoS_hom_zsmul {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (ep ep' : ∀ n, WeilPairingData S E n) (n : ℕ) (k : ℤ)
    (h : ∀ x y, (ep' n).1 x y = k • (ep n).1 x y) :
    (weilIsoS S E ep' n).hom = k • (weilIsoS S E ep n).hom := by
  apply DiscMod.hom_ext
  intro x
  apply ZInQ.Contrib.DiscreteTensor.ihom_ext
  intro y
  exact h x y

theorem pullbackDisc_map_zsmul {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G) {M N : DiscMod G} (f : M ⟶ N) (k : ℤ) :
    (pullbackDisc φ).map (k • f) = k • (pullbackDisc φ).map f :=
  DiscMod.hom_ext fun _ => rfl

theorem extMap_zsmul {C : Type*} [Category C] [Abelian C] [HasExt C] (X : C) (n : ℕ) {M N : C}
    (f : M ⟶ N) (k : ℤ) (z : Ext X M n) : extMap X n (k • f) z = k • extMap X n f z :=
  map_zsmul (AddMonoidHom.mk' (fun f : M ⟶ N => extMap X n f z) fun f g => extMap_add X n f g z) k f

theorem pair₁₁_zsmul_right {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {μ : DiscMod G} [HasExt (DiscMod G)] {A : DiscMod G} [Module.Finite ℤ A.obj.V]
    (x : Ext (trivialZDisc G) A 1) (k : ℤ)
    (y : Ext (trivialZDisc G) (ZInQ.Contrib.DiscreteTensor.ihomObj A μ) 1) :
    pair₁₁ μ x (k • y) = k • pair₁₁ μ x y :=
  map_zsmul (AddMonoidHom.mk' (pair₁₁ μ x) (pair₁₁_add_right x)) k y

/-- **Scaling the pairing scales the local cup product** at a finite place. -/
theorem weilCupLoc_zsmul {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (ep ep' : ∀ n, WeilPairingData S E n) (v : placesS S) (n : ℕ) (k : ℤ)
    (h : ∀ x y, (ep' n).1 x y = k • (ep n).1 x y) (x y) :
    weilCupLoc S E ep' v n x y = k • weilCupLoc S E ep v n x y := by
  unfold weilCupLoc wLoc
  rw [weilIsoS_hom_zsmul ep ep' n k h, pullbackDisc_map_zsmul, extMap_zsmul]
  exact (congrArg _ (map_zsmul _ k _)).trans (pair₁₁_zsmul_right _ _ _)

/-- **Scaling the pairing scales the local cup product** at the real place. -/
theorem weilCupR_zsmul {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (ep ep' : ∀ n, WeilPairingData S E n) (n : ℕ) (k : ℤ)
    (h : ∀ x y, (ep' n).1 x y = k • (ep n).1 x y) (x y) :
    weilCupR S E ep' n x y = k • weilCupR S E ep n x y := by
  unfold weilCupR wR
  rw [weilIsoS_hom_zsmul ep ep' n k h, pullbackDisc_map_zsmul, extMap_zsmul]
  exact (congrArg _ (map_zsmul _ k _)).trans (pair₁₁_zsmul_right _ _ _)

end ZInQ.Contrib.GaloisPT
