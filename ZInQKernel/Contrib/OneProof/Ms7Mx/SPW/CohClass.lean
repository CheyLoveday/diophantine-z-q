import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.PoitouTate
import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge

/-!
# Cohomology classes, `H⁰` of a trivial module, and the `ℤ`-to-`R` bridge (S2, lane a1-T)

Helpers for the stage trace (`SPW/StageTrace.lean`):

* `cyc C n`, `cls C n` (definitions): the degree-`n` cycles of a relation-indexed complex and their
  classes in Mathlib's homology; `cyc_iff`, `cls_surjective`, `cls_eq_zero_iff` (a class vanishes
  exactly on coboundaries) and `cls_natural` (naturality under chain maps) (PROVED);
* `h0Equiv` (definition): `H⁰(G, N) ≅ N` for a trivial action (a linear equivalence);
* `exists_coboundary_of_int` (PROVED): if `H³` of the `ℤ`-cochains vanishes, every `3`-cocycle of
  the `R`-cochains (same underlying functions) is a coboundary — the bridge from
  `MilneGlobalDimensionTwo` (stated over `ℤ`) to `R`-cochains.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.SelmerDuality

section Classes

variable {R : Type} [CommRing R] (C : GCx R) (n : ℤ)

/-- The degree-`n` cycles, as Mathlib's short complex at `n` sees them. -/
abbrev cyc : Submodule R (C.X n) := LinearMap.ker (C.toCC.sc n).g.hom

/-- **The cohomology class of a cycle**, in Mathlib's homology. -/
def cls : cyc C n →ₗ[R] C.toCC.homology n :=
  (C.toCC.sc n).homologyπ.hom ∘ₗ (C.toCC.sc n).moduleCatCyclesIso.inv.hom

theorem cyc_iff (x : C.X n) : x ∈ cyc C n ↔ C.d n (n + 1) rfl x = 0 := by
  change (C.toCC.d n ((ComplexShape.up ℤ).next n)).hom x = 0 ↔ _
  rw [CochainComplex.next ℤ n, GCx.toCC_d_hom C n (n + 1) rfl]
  exact Iff.rfl

theorem range_sc_f (x : C.X n) : x ∈ LinearMap.range (C.toCC.sc n).f.hom ↔
    ∃ y : C.X (n - 1), C.d (n - 1) n (by omega) y = x := by
  change x ∈ LinearMap.range (C.toCC.d ((ComplexShape.up ℤ).prev n) n).hom ↔ _
  rw [CochainComplex.prev ℤ n]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (GCx.toCC_d_hom C (n - 1) n (by omega) y).symm.trans hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (GCx.toCC_d_hom C (n - 1) n (by omega) y).trans hy⟩

theorem cls_surjective : Function.Surjective (cls C n) := by
  have h1 : Function.Surjective (C.toCC.sc n).homologyπ.hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have h2 : Function.Surjective (C.toCC.sc n).moduleCatCyclesIso.inv.hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  exact h1.comp h2

theorem cls_eq_zero_iff (x : cyc C n) :
    cls C n x = 0 ↔ ∃ y : C.X (n - 1), C.d (n - 1) n (by omega) y = x.1 := by
  have e := congrArg (fun f => f.hom x) (C.toCC.sc n).moduleCatCyclesIso_inv_π
  simp only [ModuleCat.hom_comp] at e
  have hinj : Function.Injective (C.toCC.sc n).moduleCatHomologyIso.inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  change (C.toCC.sc n).homologyπ.hom ((C.toCC.sc n).moduleCatCyclesIso.inv.hom x) = 0 ↔ _
  have e' : (C.toCC.sc n).homologyπ.hom ((C.toCC.sc n).moduleCatCyclesIso.inv.hom x) =
      (C.toCC.sc n).moduleCatHomologyIso.inv.hom
        ((C.toCC.sc n).moduleCatLeftHomologyData.π.hom x) := e
  rw [e', map_eq_zero_iff _ hinj]
  change Submodule.Quotient.mk (p := LinearMap.range (C.toCC.sc n).moduleCatToCycles) x = 0 ↔ _
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [← range_sc_f]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

theorem cls_natural {D : GCx R} (φ : GHom C D) (x : cyc C n)
    (hx : ((GHom.toCC φ).f n).hom x.1 ∈ cyc D n) :
    (HomologicalComplex.homologyMap (GHom.toCC φ) n).hom (cls C n x) = cls D n ⟨_, hx⟩ := by
  let c := (C.toCC.sc n).moduleCatCyclesIso.inv.hom x
  have e1 : (HomologicalComplex.homologyMap (GHom.toCC φ) n).hom ((C.toCC.homologyπ n).hom c) =
      (D.toCC.homologyπ n).hom ((HomologicalComplex.cyclesMap (GHom.toCC φ) n).hom c) :=
    congrArg (fun f => f.hom c) (HomologicalComplex.homologyπ_naturality (GHom.toCC φ) n)
  change (HomologicalComplex.homologyMap (GHom.toCC φ) n).hom ((C.toCC.homologyπ n).hom c) =
    (D.toCC.homologyπ n).hom ((D.toCC.sc n).moduleCatCyclesIso.inv.hom ⟨_, hx⟩)
  rw [e1]
  congr 1
  apply (ModuleCat.mono_iff_injective (D.toCC.iCycles n)).1 inferInstance
  have e2 : (D.toCC.iCycles n).hom ((HomologicalComplex.cyclesMap (GHom.toCC φ) n).hom c) =
      ((GHom.toCC φ).f n).hom ((C.toCC.iCycles n).hom c) :=
    congrArg (fun f => f.hom c) (HomologicalComplex.cyclesMap_i (GHom.toCC φ) n)
  have e3 : (C.toCC.iCycles n).hom c = x.1 :=
    congrArg (fun f => f.hom x) (C.toCC.sc n).moduleCatCyclesIso_inv_iCycles
  have e4 : (D.toCC.iCycles n).hom ((D.toCC.sc n).moduleCatCyclesIso.inv.hom ⟨_, hx⟩) =
      ((GHom.toCC φ).f n).hom x.1 :=
    congrArg (fun f => f.hom ⟨_, hx⟩) (D.toCC.sc n).moduleCatCyclesIso_inv_iCycles
  rw [e2, e3, e4]

end Classes

section H0

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : Type} [AddCommGroup N] [Module R N] [DistribMulAction G N] [SMulCommClass G R N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]

/-- The value of a `0`-cochain. -/
def ev0 : (natCx (contCochains R G N)).X 0 →ₗ[R] N where
  toFun c := cFun (show (contCochains R G N).X 0 from c) Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev0_bijective : Function.Bijective (ev0 (R := R) (G := G) (N := N)) := by
  refine ⟨fun a b h => ?_, fun m => ⟨⟨fun _ => m, continuous_const⟩, rfl⟩⟩
  exact Subtype.ext (funext fun g => by rw [Subsingleton.elim g Fin.elim0]; exact h)

theorem cyc0_eq_top (htriv : ∀ (g : G) (m : N), g • m = m) :
    cyc (natCx (contCochains R G N)) 0 = ⊤ := by
  refine eq_top_iff.2 fun c _ => (cyc_iff _ 0 c).2 ?_
  change ((contCochains R G N).d 0 1).hom c = 0
  apply Subtype.ext
  funext g
  have h := contCochains_d_apply (k := R) (G := G) (M := N) 0 c g
  rw [htriv, Fin.sum_univ_one,
    Subsingleton.elim (Fin.contractNth 0 (· * ·) g) (fun i => g i.succ)] at h
  refine h.trans ?_
  change _ = (0 : N)
  simp

theorem cls0_injective :
    Function.Injective (cls (natCx (contCochains R G N)) 0) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, hy⟩ := (cls_eq_zero_iff _ 0 x).1 hx
  have : Subsingleton ((natCx (contCochains R G N)).X (0 - 1)) :=
    ZInQ.Contrib.RC53Assist.CalibrationShape.natCx_negative_term _ _ (by norm_num)
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact Subtype.ext hy.symm

/-- **`H⁰(G, N) ≅ N` for a trivial action** (the value of a `0`-cocycle). -/
def h0Equiv (htriv : ∀ (g : G) (m : N), g • m = m) :
    ↑((natCx (contCochains R G N)).toCC.homology 0) ≃ₗ[R] N :=
  (LinearEquiv.ofBijective (cls (natCx (contCochains R G N)) 0)
      ⟨cls0_injective, cls_surjective _ _⟩).symm ≪≫ₗ
    LinearEquiv.ofTop _ (cyc0_eq_top htriv) ≪≫ₗ LinearEquiv.ofBijective ev0 ev0_bijective

end H0

section Bridge

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- A `k`-cochain read as a `ℤ`-cochain (the same function). -/
def toIntCochain (n : ℕ) (c : (contCochains k G M).X n) : (contCochains ℤ G M).X n :=
  let g0 : (Fin n → G) → M := cFun c
  let f : (groupCohomology.inhomogeneousCochains (rep ℤ G M)).X n := g0
  ⟨f, mem_contCochain.2 (c : contCochain k G M n).2⟩

/-- A `ℤ`-cochain read as a `k`-cochain (the same function). -/
def ofIntCochain (n : ℕ) (c : (contCochains ℤ G M).X n) : (contCochains k G M).X n :=
  let g0 : (Fin n → G) → M := cFun c
  let f : (groupCohomology.inhomogeneousCochains (rep k G M)).X n := g0
  ⟨f, mem_contCochain.2 (c : contCochain ℤ G M n).2⟩

/-- The differentials agree on underlying functions. PROVED. -/
theorem toIntCochain_d (n : ℕ) (c : (contCochains k G M).X n) :
    toIntCochain (n + 1) (((contCochains k G M).d n (n + 1)).hom c) =
      ((contCochains ℤ G M).d n (n + 1)).hom (toIntCochain n c) := by
  apply Subtype.ext
  funext g
  have h1 := contCochains_d_apply (k := k) (G := G) (M := M) n c g
  have h2 := contCochains_d_apply (k := ℤ) (G := G) (M := M) n (toIntCochain n c) g
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul k ((-1 : ℤ) ^ ((j : ℕ) + 1))]
  push_cast
  rfl

/-- **`H³` vanishing over `ℤ` gives it over `k`**: every degree-three cocycle of the `k`-cochains
is a coboundary when the `ℤ`-cochains have no `H³`. PROVED. -/
theorem exists_coboundary_of_int
    (hZ : Subsingleton ((natCx (contCochains ℤ G M)).toCC.homology 3))
    (a : (natCx (contCochains k G M)).X 3) (ha : (natCx (contCochains k G M)).d 3 4 rfl a = 0) :
    ∃ b : (natCx (contCochains k G M)).X 2, (natCx (contCochains k G M)).d 2 3 rfl b = a := by
  let a' : (contCochains k G M).X 3 := a
  have ha' : ((contCochains k G M).d 3 4).hom a' = 0 := ha
  have hz : (show (natCx (contCochains ℤ G M)).X 3 from toIntCochain 3 a') ∈
      cyc (natCx (contCochains ℤ G M)) 3 := by
    refine (cyc_iff _ 3 _).2 ?_
    change ((contCochains ℤ G M).d 3 4).hom (toIntCochain 3 a') = 0
    rw [← toIntCochain_d, ha']
    rfl
  have h0 : cls (natCx (contCochains ℤ G M)) 3 ⟨_, hz⟩ = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := (cls_eq_zero_iff _ 3 _).1 h0
  have hy' : ((contCochains ℤ G M).d 2 3).hom y = toIntCochain 3 a' := hy
  refine ⟨ofIntCochain 2 y, ?_⟩
  change ((contCochains k G M).d 2 3).hom (ofIntCochain 2 y) = a'
  have H := toIntCochain_d 2 (ofIntCochain (k := k) 2 y)
  have H' : toIntCochain (k := k) 2 (ofIntCochain 2 y) = y := Subtype.ext rfl
  rw [H', hy'] at H
  exact Subtype.ext (congrArg Subtype.val H)

end Bridge

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
