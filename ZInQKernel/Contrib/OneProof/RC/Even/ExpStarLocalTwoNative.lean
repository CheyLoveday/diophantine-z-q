import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarLocalTwoII5
import ZInQKernel.Contrib.PAdicHodge.ExpStar

/-! # The local data at `2` on the native objects (`loc2Native`)

For a topological `ℤ₂`-lattice `T` in a topological `ℚ₂`-representation `V` of `G_{ℚ₂}`, an identification
`β` of the six-term limit `lim_n H¹(G₂, E[2ⁿ])` with `H¹_cont(G_{ℚ₂}, T)`, the input `hK` of the native dual
exponential, and a coordinate `coord` on `Fil⁰ D_dR(V)` (with zero kernel, i.e. a basis of the line), the structure
`EllLocalTwoII5` is built from the native objects:

* `HV := H¹_cont(G_{ℚ₂}, V)`, `rat := (H¹(T) → H¹(V)) ∘ β` (`rat_smul` by construction, `rat_ker` from the
  kernel of `H¹(T) → H¹(V)` being torsion);
* `expStarV := coord ∘ exp*` with `exp*` Kato's composite (`expStar`), `dexpΩ := expStarV ∘ rat` (`hdexp` by
  `rfl`);
* `Hg := H¹_g(G_{ℚ₂}, V)` (Bloch–Kato (3.7.2), a definition), and `hB : ker expStarV = H¹_g` PROVED from
  `ker exp* = H¹_g` (`ker_expStar`) and `ker coord = 0`;
* `He`, `Hf`: placeholders set to `H¹_g`. No field of `EllLocalTwoII5` and no consumer reads them; for `V₂` of an
  abelian variety Bloch–Kato p. 352 shows `H¹_e = H¹_f = H¹_g`.

The remaining input is the `g`-form of Bloch–Kato p. 352 on these objects (`hP352`). -/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT
open scoped TensorProduct

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

section Native

/-- `ℤ₂`-torsion is preserved by a linear equivalence. -/
theorem mem_torsion_of_linearEquiv {M M' : Type*} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup M']
    [Module ℤ_[2] M'] (e : M ≃ₗ[ℤ_[2]] M') {y : M} (hy : e y ∈ Submodule.torsion ℤ_[2] M') :
    y ∈ Submodule.torsion ℤ_[2] M := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff (e y)).1 hy
  refine (Submodule.mem_torsion_iff y).2 ⟨a, e.injective ?_⟩
  rw [map_zero, ← ha]
  exact e.map_smul (a : ℤ_[2]) y

variable {E : WeierstrassCurve ℚ}
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  {T : TopRep.{0} ℤ_[2] (ZInQ.Contrib.PAdicHodge.GK 2 ⊥)}
  {V : TopRep.{0} ℚ_[2] (ZInQ.Contrib.PAdicHodge.GK 2 ⊥)} (ι : T →+ V)
  (hι : ∀ (c : ℤ_[2]) (t : T), ι (c • t) = (c : ℚ_[2]) • ι t) (hιc : Continuous ι)
  (hιe : ∀ g t, ι (T.ρ g t) = V.ρ g (ι t)) (hιinj : Function.Injective ι)
  (hιspan : ∀ v : V, ∃ (n : ℕ) (t : T), ((2 : ℕ) : ℚ_[2]) ^ n • v = ι t)
  (β : (sysΩ2 E hfin).L ≃ₗ[ℤ_[2]] ZInQ.Contrib.PAdicHodge.H1Z T)
  {ψ : ZInQ.Contrib.PAdicHodge.GK 2 ⊥ →* Multiplicative ℚ_[2]}
  (hK : ZInQ.Contrib.PAdicHodge.KatoFormulaInput ψ V)
  (coord : ZInQ.Contrib.PAdicHodge.Fil V 0 →ₗ[ℚ_[2]] ℚ_[2])

/-- **Bloch–Kato's local data on the native objects** (definitions; `He`, `Hf` are placeholders, see the
module docstring). -/
def bkNative : BlochKatoLocalData.{0, 0} (sysΩ2 E hfin).L where
  HV := ZInQ.Contrib.PAdicHodge.H1 V
  rat := (ZInQ.Contrib.PAdicHodge.rat ι hι hιc hιe).comp β.toLinearMap.toAddMonoidHom
  rat_smul c y := by
    show ZInQ.Contrib.PAdicHodge.rat ι hι hιc hιe (β (c • y)) = _
    rw [LinearEquiv.map_smul, ZInQ.Contrib.PAdicHodge.rat_smul]
    rfl
  rat_ker y hy := mem_torsion_of_linearEquiv β
    (ZInQ.Contrib.PAdicHodge.rat_ker_mem_torsion ι hι hιc hιe hιinj hιspan (β y) hy)
  expStarV := coord ∘ₗ ZInQ.Contrib.PAdicHodge.expStar V hK
  He := ZInQ.Contrib.PAdicHodge.H1g V
  Hf := ZInQ.Contrib.PAdicHodge.H1g V
  Hg := ZInQ.Contrib.PAdicHodge.H1g V

theorem bkNative_rat (y : (sysΩ2 E hfin).L) :
    (bkNative hfin ι hι hιc hιe hιinj hιspan β hK coord).rat y =
      ZInQ.Contrib.PAdicHodge.rat ι hι hιc hιe (β y) := rfl

/-- **The kernel of `exp*` in the coordinate is `H¹_g`** (PROVED: `ker exp* = H¹_g` and `ker coord = 0`). -/
theorem bkNative_bergerKernelRemark (hcoord : LinearMap.ker coord = ⊥) :
    (bkNative hfin ι hι hιc hιe hιinj hιspan β hK coord).BergerKernelRemark := by
  show LinearMap.ker (coord ∘ₗ ZInQ.Contrib.PAdicHodge.expStar V hK) = ZInQ.Contrib.PAdicHodge.H1g V
  rw [LinearMap.ker_comp, hcoord, Submodule.comap_bot, ZInQ.Contrib.PAdicHodge.ker_expStar hK]

/-- **The dual exponential on the six-term limit**: `expStarV ∘ rat`, a `ℤ₂`-linear map. -/
def dexpNative : (sysΩ2 E hfin).L →ₗ[ℤ_[2]] ℚ_[2] where
  toFun y := (bkNative hfin ι hι hιc hιe hιinj hιspan β hK coord).expStarV
    ((bkNative hfin ι hι hιc hιe hιinj hιspan β hK coord).rat y)
  map_add' y y' := by rw [map_add, map_add]
  map_smul' c y := by
    rw [(bkNative hfin ι hι hιc hιe hιinj hιspan β hK coord).rat_smul, LinearMap.map_smul, RingHom.id_apply]
    rfl

/-- **`loc2` on the native objects** (definitions; `hB` PROVED; `hP352` the `g`-form of Bloch–Kato p. 352 on
these objects). -/
def loc2Native {hE : E.IsElliptic} (hcoord : LinearMap.ker coord = ⊥)
    (hP352 : ∀ y, y ∈ KΩ2 E hfin ↔
      ZInQ.Contrib.PAdicHodge.rat ι hι hιc hιe (β y) ∈ ZInQ.Contrib.PAdicHodge.H1g V) :
    EllLocalTwoII5 E hE where
  hfin := hfin
  dexpΩ := dexpNative hfin ι hι hιc hιe hιinj hιspan β hK coord
  BK := bkNative hfin ι hι hιc hιe hιinj hιspan β hK coord
  hdexp _ := rfl
  hB := bkNative_bergerKernelRemark hfin ι hι hιc hιe hιinj hιspan β hK coord hcoord
  hP352 := hP352

end Native

end ZInQ.Manuscript.RC.Even.ExpStar
