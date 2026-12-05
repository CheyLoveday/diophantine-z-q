import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.LocalTame

/-!
# The comparison `j` of a change of local conditions and its δ-inverse in degrees `≤ 1`

Manuscript `diophantine_zq.tex`, tex 3837–3848 (over `S`, `j : C_{U^⊥} → τ^*C_U` differs from an
isomorphism only at the old places, where the local contractions of tex 3729–3735, 3756–3779
give a δ-inverse). Frame-generic: for local conditions `Δ → Δ'` over the same local complexes with
a morphism `F` compatible with the inclusions, and at every place a `LocDelta` (a δ-inverse of
`F v` in degrees `0, 1` up to the correction `h1` into the local cochains), the comparison
`condMap Δ Δ' F` of Selmer complexes has a cochain-level δ-inverse `kZero`, `kOne` with a
homotopy `hOne` on cycles (`kOne_d`, `kOne_cycle`, `kZero_j`, `kOne_j`, `delta_sub_jk`).
`LocDelta.ofId` (identity places) and `LocDelta.ofZeroFull` (zero into full, from a
`LocalContraction`) are the two place kinds.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex

universe u

variable {k : Type u} [CommRing k] {GS : Type u} [Group GS] [TopologicalSpace GS]
  [IsTopologicalGroup GS] {ι : Type u} {Gv : ι → Type u} [∀ v, Group (Gv v)]
  [∀ v, TopologicalSpace (Gv v)] [∀ v, IsTopologicalGroup (Gv v)] {loc : ∀ v, Gv v →ₜ* GS}
  {M : Type u} [AddCommGroup M] [Module k M] [DistribMulAction GS M] [SMulCommClass GS k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul GS M]

omit [IsTopologicalGroup GS] in
/-- The local cochains vanish in degree `-1`. PROVED (`rfl`). -/
theorem localCx_d_neg (v : ι) (h : (0 : ℤ) - 1 + 1 = 1 - 1)
    (x : ↑((localCx k GS Gv loc M v).X (0 - 1))) :
    (localCx k GS Gv loc M v).d (0 - 1) (1 - 1) h x = 0 :=
  rfl

/-- **A δ-inverse of a morphism of local conditions at one place, in degrees `0, 1`**: for
conditions `i : U → L`, `i' : U' → L` into the local complex `L` and `F : U → U'` over `L`. -/
structure LocDelta {k : Type u} [CommRing k] (U U' L : GCx k) (i : GHom U L) (i' : GHom U' L)
    (F : GHom U U') (δ : k) where
  /-- degree `0` -/
  g0 : ↑(U'.X 0) →ₗ[k] ↑(U.X 0)
  /-- degree `1` -/
  g1 : ↑(U'.X 1) →ₗ[k] ↑(U.X 1)
  /-- the correction into the local cochains -/
  h1 : ↑(U'.X 1) →ₗ[k] ↑(L.X (1 - 1))
  /-- the homotopy on the target condition -/
  e1 : ↑(U'.X 1) →ₗ[k] ↑(U'.X 0)
  hg : ∀ u, g1 (U'.d 0 1 rfl u) = U.d 0 1 rfl (g0 u)
  hC0 : ∀ u, δ • i'.f 0 (1 - 1) rfl u = i.f 0 (1 - 1) rfl (g0 u) + h1 (U'.d 0 1 rfl u)
  hC1a : ∀ u, U'.d 1 2 rfl u = 0 → U.d 1 2 rfl (g1 u) = 0
  hC1b : ∀ u, U'.d 1 2 rfl u = 0 →
    δ • i'.f 1 (2 - 1) rfl u = i.f 1 (2 - 1) rfl (g1 u) + L.d (1 - 1) (2 - 1) rfl (h1 u)
  hC2a : ∀ u, U'.d 1 2 rfl u = 0 → U'.d 0 1 rfl (e1 u) = δ • u - F.f 1 1 rfl (g1 u)
  hC2b : ∀ u, U'.d 1 2 rfl u = 0 → i'.f 0 (1 - 1) rfl (e1 u) = h1 u
  hgF0 : ∀ u, g0 (F.f 0 0 rfl u) = δ • u
  hgF1 : ∀ u, g1 (F.f 1 1 rfl u) = δ • u
  hhF : ∀ u, h1 (F.f 1 1 rfl u) = 0

variable {Δ Δ' : LocalConditions k GS Gv loc M} {F : ∀ v, GHom (Δ.U v) (Δ'.U v)} {δ : k}
  (L : ∀ v, LocDelta (Δ.U v) (Δ'.U v) (localCx k GS Gv loc M v) (Δ.i v) (Δ'.i v) (F v) δ)

/-- `k⁰`. -/
def kZero : selT (selData k GS Gv loc M Δ') 0 →ₗ[k] selT (selData k GS Gv loc M Δ) 0 where
  toFun c := (δ • c.1, fun v => (L v).g0 (c.2.1 v), δ • c.2.2)
  map_add' c c' := by
    refine Prod.ext (smul_add _ _ _) (Prod.ext (funext fun v => map_add _ _ _) (smul_add _ _ _))
  map_smul' r c := by
    refine Prod.ext ?_ (Prod.ext (funext fun v => map_smul _ _ _) ?_)
    · change δ • (r • c.1) = r • (δ • c.1)
      rw [smul_smul, smul_smul, mul_comm]
    · change δ • (r • c.2.2) = r • (δ • c.2.2)
      rw [smul_smul, smul_smul, mul_comm]

/-- `k¹`. -/
def kOne : selT (selData k GS Gv loc M Δ') 1 →ₗ[k] selT (selData k GS Gv loc M Δ) 1 where
  toFun c := (δ • c.1, fun v => (L v).g1 (c.2.1 v), fun v => δ • c.2.2 v + (L v).h1 (c.2.1 v))
  map_add' c c' := by
    refine Prod.ext (smul_add _ _ _) (Prod.ext (funext fun v => map_add _ _ _) ?_)
    funext v
    change δ • (c.2.2 v + c'.2.2 v) + (L v).h1 (c.2.1 v + c'.2.1 v) =
      (δ • c.2.2 v + (L v).h1 (c.2.1 v)) + (δ • c'.2.2 v + (L v).h1 (c'.2.1 v))
    rw [smul_add, map_add]
    abel
  map_smul' r c := by
    refine Prod.ext ?_ (Prod.ext (funext fun v => map_smul _ _ _) ?_)
    · change δ • (r • c.1) = r • (δ • c.1)
      rw [smul_smul, smul_smul, mul_comm]
    funext v
    change δ • (r • c.2.2 v) + (L v).h1 (r • c.2.1 v) = r • (δ • c.2.2 v + (L v).h1 (c.2.1 v))
    rw [map_smul, smul_add, smul_smul, smul_smul, mul_comm]

/-- `H¹`. -/
def hOne : selT (selData k GS Gv loc M Δ') 1 →ₗ[k] selT (selData k GS Gv loc M Δ') 0 where
  toFun c := (0, fun v => (L v).e1 (c.2.1 v), 0)
  map_add' c c' := by
    refine Prod.ext (add_zero 0).symm (Prod.ext (funext fun v => map_add _ _ _) (add_zero 0).symm)
  map_smul' r c := by
    refine Prod.ext (smul_zero r).symm (Prod.ext (funext fun v => map_smul _ _ _) (smul_zero r).symm)

/-- **`k` is a chain map from degree `0` to `1`.** PROVED. -/
theorem kOne_d (z : selT (selData k GS Gv loc M Δ') 0) :
    kOne L ((selCx (selData k GS Gv loc M Δ')).d 0 1 rfl z) =
      (selCx (selData k GS Gv loc M Δ)).d 0 1 rfl (kZero L z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (map_smul _ δ z.1).symm
  · funext v
    exact (L v).hg (z.2.1 v)
  · funext v
    change δ • ((resS k GS Gv loc M).f 0 (1 - 1) rfl (show ↑((globalCx k GS M).X 0) from z.1) v -
        (Δ'.i v).f 0 (1 - 1) rfl (z.2.1 v) -
        (localCx k GS Gv loc M v).d (0 - 1) (1 - 1) rfl (z.2.2 v)) +
        (L v).h1 ((Δ'.U v).d 0 1 rfl (z.2.1 v)) =
      δ • (resS k GS Gv loc M).f 0 (1 - 1) rfl (show ↑((globalCx k GS M).X 0) from z.1) v -
        (Δ.i v).f 0 (1 - 1) rfl ((L v).g0 (z.2.1 v)) -
        (localCx k GS Gv loc M v).d (0 - 1) (1 - 1) rfl (δ • z.2.2 v)
    rw [localCx_d_neg, localCx_d_neg, smul_sub, smul_sub, (L v).hC0, smul_zero]
    abel

/-- **`k¹` maps cycles to cycles.** PROVED. -/
theorem kOne_cycle (z : selT (selData k GS Gv loc M Δ') 1)
    (hz : (selCx (selData k GS Gv loc M Δ')).d 1 2 rfl z = 0) :
    (selCx (selData k GS Gv loc M Δ)).d 1 2 rfl (kOne L z) = 0 := by
  have hG := congrArg Prod.fst hz
  have hU : ∀ v, (Δ'.U v).d 1 2 rfl (z.2.1 v) = 0 := fun v => congrArg (fun c => c.2.1 v) hz
  have hL := fun v => congrArg (fun c => c.2.2 v) hz
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (globalCx k GS M).d 1 2 rfl (δ • (show ↑((globalCx k GS M).X 1) from z.1)) = 0
    rw [map_smul]
    rw [show (globalCx k GS M).d 1 2 rfl (show ↑((globalCx k GS M).X 1) from z.1) = 0 from hG,
      smul_zero]
  · funext v
    exact (L v).hC1a _ (hU v)
  · funext v
    have h3 : (resS k GS Gv loc M).f 1 (2 - 1) rfl (show ↑((globalCx k GS M).X 1) from z.1) v -
        (Δ'.i v).f 1 (2 - 1) rfl (z.2.1 v) -
        (localCx k GS Gv loc M v).d (1 - 1) (2 - 1) rfl (z.2.2 v) = 0 := hL v
    change (resS k GS Gv loc M).f 1 (2 - 1) rfl (δ • (show ↑((globalCx k GS M).X 1) from z.1)) v -
        (Δ.i v).f 1 (2 - 1) rfl ((L v).g1 (z.2.1 v)) -
        (localCx k GS Gv loc M v).d (1 - 1) (2 - 1) rfl (δ • z.2.2 v + (L v).h1 (z.2.1 v)) = 0
    rw [map_smul, map_add, map_smul]
    change δ • (resS k GS Gv loc M).f 1 (2 - 1) rfl (show ↑((globalCx k GS M).X 1) from z.1) v -
        (Δ.i v).f 1 (2 - 1) rfl ((L v).g1 (z.2.1 v)) -
        (δ • (localCx k GS Gv loc M v).d (1 - 1) (2 - 1) rfl (z.2.2 v) +
          (localCx k GS Gv loc M v).d (1 - 1) (2 - 1) rfl ((L v).h1 (z.2.1 v))) = 0
    have h4 := (L v).hC1b _ (hU v)
    have h5 : (resS k GS Gv loc M).f 1 (2 - 1) rfl (show ↑((globalCx k GS M).X 1) from z.1) v -
        (localCx k GS Gv loc M v).d (1 - 1) (2 - 1) rfl (z.2.2 v) =
        (Δ'.i v).f 1 (2 - 1) rfl (z.2.1 v) := by
      rw [← sub_eq_zero, ← h3]
      abel
    rw [← sub_eq_zero.mpr h4, ← h5, smul_sub]
    abel

variable (hF : ∀ v (i : ℤ) (u : (Δ.U v).X i),
  (Δ'.i v).f i i rfl ((F v).f i i rfl u) = (Δ.i v).f i i rfl u)

/-- **`k j = δ` in degree `0`.** PROVED. -/
theorem kZero_j (y : selT (selData k GS Gv loc M Δ) 0) :
    kZero L ((condMap Δ Δ' F hF).f 0 0 rfl y) = δ • y := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext v
  exact (L v).hgF0 (y.2.1 v)

/-- **`k j = δ` in degree `1`.** PROVED. -/
theorem kOne_j (y : selT (selData k GS Gv loc M Δ) 1) :
    kOne L ((condMap Δ Δ' F hF).f 1 1 rfl y) = δ • y := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext v
    exact (L v).hgF1 (y.2.1 v)
  · funext v
    change δ • y.2.2 v + (L v).h1 ((F v).f 1 1 rfl (y.2.1 v)) = δ • y.2.2 v
    rw [(L v).hhF, add_zero]

/-- **`δ − j k` is a boundary on cycles, `d H`.** PROVED. -/
theorem delta_sub_jk (z : selT (selData k GS Gv loc M Δ') 1)
    (hz : (selCx (selData k GS Gv loc M Δ')).d 1 2 rfl z = 0) :
    δ • z - (show selT (selData k GS Gv loc M Δ') 1 from
      (condMap Δ Δ' F hF).f 1 1 rfl (kOne L z)) =
      (selCx (selData k GS Gv loc M Δ')).d 0 1 rfl (hOne L z) := by
  have hU : ∀ v, (Δ'.U v).d 1 2 rfl (z.2.1 v) = 0 := fun v => congrArg (fun c => c.2.1 v) hz
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change δ • z.1 - δ • z.1 = (globalCx k GS M).d 0 1 rfl 0
    rw [sub_self, map_zero]
    rfl
  · funext v
    change δ • z.2.1 v - (F v).f 1 1 rfl ((L v).g1 (z.2.1 v)) = (Δ'.U v).d 0 1 rfl ((L v).e1 (z.2.1 v))
    rw [(L v).hC2a _ (hU v)]
  · funext v
    change δ • z.2.2 v - (δ • z.2.2 v + (L v).h1 (z.2.1 v)) =
      (resS k GS Gv loc M).f 0 (1 - 1) rfl (0 : ↑((globalCx k GS M).X 0)) v -
        (Δ'.i v).f 0 (1 - 1) rfl ((L v).e1 (z.2.1 v)) -
        (localCx k GS Gv loc M v).d (0 - 1) (1 - 1) rfl 0
    rw [map_zero, (L v).hC2b _ (hU v), localCx_d_neg]
    change _ = (0 : ↑((localCx k GS Gv loc M v).X (1 - 1))) - _ - 0
    abel

/-- **The δ-inverse at a place with the same condition on both sides** (the identity). -/
def LocDelta.ofId {k : Type u} [CommRing k] (U L : GCx k) (i : GHom U L) (δ : k) :
    LocDelta U U L i i (idGHom U) δ where
  g0 := δ • LinearMap.id
  g1 := δ • LinearMap.id
  h1 := 0
  e1 := 0
  hg u := by
    change δ • U.d 0 1 rfl u = U.d 0 1 rfl (δ • u)
    rw [map_smul]
  hC0 u := by
    change δ • i.f 0 (1 - 1) rfl u = i.f 0 (1 - 1) rfl (δ • u) + 0
    rw [map_smul, add_zero]
  hC1a u hu := by
    change U.d 1 2 rfl (δ • u) = 0
    rw [map_smul, hu, smul_zero]
  hC1b u _ := by
    change δ • i.f 1 (2 - 1) rfl u = i.f 1 (2 - 1) rfl (δ • u) + L.d (1 - 1) (2 - 1) rfl 0
    rw [map_smul, map_zero, add_zero]
  hC2a u _ := by
    change U.d 0 1 rfl 0 = δ • u - δ • u
    rw [map_zero, sub_self]
  hC2b u _ := map_zero _
  hgF0 _ := rfl
  hgF1 _ := rfl
  hhF _ := rfl

/-- **The δ-inverse at an old place** (zero condition into the full one), from a local
contraction of the full local complex. -/
def LocDelta.ofZeroFull {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Type} [AddCommGroup N] [Module k N] [DistribMulAction G N]
    [SMulCommClass G k N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul k N]
    [ContinuousSMul G N] {δ : k} (LC : LocalContraction G N δ) :
    LocDelta (zeroCx k) (natCx (contCochains k G N)) (natCx (contCochains k G N))
      (zeroGHom _ _) (idGHom _) (zeroGHom _ _) δ where
  g0 := 0
  g1 := 0
  h1 := LC.h1
  e1 := LC.h1
  hg _ := rfl
  hC0 u := (LC.hd0 u).symm.trans (zero_add _).symm
  hC1a _ _ := rfl
  hC1b u hu := (LC.hd1 u hu).trans (zero_add _).symm
  hC2a u hu := (LC.hd1 u hu).symm.trans (sub_zero _).symm
  hC2b _ _ := rfl
  hgF0 _ := rfl
  hgF1 _ := rfl
  hhF _ := map_zero _

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
