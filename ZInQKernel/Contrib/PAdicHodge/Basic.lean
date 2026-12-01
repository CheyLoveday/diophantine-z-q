import ZInQKernel.Contrib.G9.I4Layer
import ZInQKernel.Contrib.G9.BdREmb
import ZInQKernel.Contrib.OneProof.DeRhamPrintTDict
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import Mathlib.RepresentationTheory.Continuous.TopRep

/-!
# Local `p`-adic Hodge objects: the interface

Definitions, with the stability facts for the period subrings and the basic facts on `t`. Everything is stated for a
finite extension `K` of `ℚ_p` inside `ℚ̄_p`, its absolute Galois group `G_K ≤ G_{ℚ_p}`, and a
topological `ℚ_p`-representation `V` of `G_K` (Mathlib's `TopRep`).

* `GK p K = Gal(ℚ̄_p/K)`, a subgroup of `G_{ℚ_p}` with the subspace of the Krull topology.
* `GStable B`: a `ℚ_p`-subalgebra `B ⊆ B_dR` stable under `G_{ℚ_p}`; `⊤` and `bdRPlusSub` (the image
  of `B_dR⁺`) are stable (`gStable_top`, `gStable_bdRPlusSub`). `B_cris` and `H¹_f` are in the optional
  file `PAdicHodge/Cris.lean`.
* `bdRTensorAct V`, `subTensorAct B hB V`: the diagonal action on `B_dR ⊗_{ℚ_p} V` and on `B ⊗_{ℚ_p} V`;
  `tensorSubIncl B V : B ⊗ V → B_dR ⊗ V`.
* `IsCycUniformizer p t`: `t` generates the maximal ideal of `B_dR⁺` and `σ t = χ(σ) t`.
* `ℚ_p`-structures: the canonical one on `B_dR` is main's `Algebra ℚ_[p] (BdR p)`; `qpPlusAlgebra p` (a def) on
  `B_dR⁺`; `smul_viaPlus` / `bdRModuleViaPlus_eq` / `isScalarTower_qpPlus` relate the module structure that
  `qpPlusAlgebra` induces on `B_dR` to the canonical one.
* `tB p = t = log [ε]` and `tPow p i = tⁱ`: a unit of `B_dR` lying in `B_dR⁺`, `ξ` times a unit of
  `B_dR⁺` (`isUnit_tPow`, `tPow_one_mem_bdRPlusSub`, `tPow_add_one`, `tB_eq_xi_mul_unit`), and every
  element of `B_dR ⊗ V` lies in `t⁻ⁿ B_dR⁺ ⊗ V` for some `n` (`exists_mem_tPow_neg_tensor`).
* `DdR V = (B_dR ⊗ V)^{G_K}` and its filtration `Fil V i` (elements of `D_dR(V)` lying in the image of
  `tⁱ B_dR⁺ ⊗ V`), Bloch–Kato, *L-functions and Tamagawa numbers of motives*, (3.5)–(3.6), p. 353;
  `IsDeRham V`: `dim_{ℚ_p} D_dR(V) = [K : ℚ_p] · dim_{ℚ_p} V`.
* Continuous `H¹` by inhomogeneous cochains: `Z1 V` (continuous crossed homomorphisms
  `c (g h) = c g + g · c h`), `B1 V` (those of the form `g ↦ g · v − v`), `H1 V = Z1 V ⧸ B1 V`, a
  `ℚ_p`-module; the same over `ℤ_p` (`Z1Z`, `B1Z`, `H1Z`) for a topological `ℤ_p`-representation `T`.
* `H1KerOf ρM f hf`: the classes `[c]` whose image under an equivariant `f : V → M` is a coboundary
  `g ↦ ρM g m − m` (the coboundary criterion for `ker (H¹(G_K, V) → H¹(G_K, M))`);
  `H1g V` (`M = B_dR ⊗ V`), Bloch–Kato (3.7.2), p. 353.
* `KatoRel ψ V c d` and `KatoFormulaInput ψ V`, for an additive character `ψ` of `G_K` (to be
  `log χ_cyc`): Kato's relation between a cocycle `c` and `d ∈ Fil⁰ D_dR(V)`,
  `1 ⊗ c(g) − ψ(g) d = g b − b` for some `b ∈ B_dR⁺ ⊗ V` (Kato, Astérisque 295, §9.3; Berger II.5),
  and the input `exp*` is built from.

The action of `G_K` on `V` enters only through `V.ρ g`; continuity of `g ↦ g · v` is not part of
Mathlib's `TopRep` and, where needed, is assumed separately (`IsContAct V`). Cocycles are continuous,
coboundaries are described by the existence of `v`, so `B1 V ≤ Z1 V` needs no continuity of the action.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- `G_K = Gal(ℚ̄_p/K) ≤ G_{ℚ_p}`. -/
abbrev GK : Subgroup (GQp p) := K.fixingSubgroup

/-- A `ℚ_p`-subalgebra of `B_dR` stable under `G_{ℚ_p}`. -/
def GStable (B : Subalgebra ℚ_[p] (BdR p)) : Prop :=
  ∀ (σ : GQp p) (b : BdR p), b ∈ B → bdrAct p σ b ∈ B

/-- `B_dR⁺ ⊆ B_dR`: the image of `BDeRhamPlus 𝓞_ℂ_p p`, a `ℚ_p`-subalgebra through `ℚ_p ⊆ B_dR⁺`. -/
def bdRPlusSub : Subalgebra ℚ_[p] (BdR p) :=
  { (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)).range with
    algebraMap_mem' := fun r => ⟨ZInQ.Contrib.G9.qpToPlus p r, (ZInQ.Contrib.G9.qpToBdR_eq p r).symm⟩ }

theorem gStable_top : GStable p ⊤ := fun _ _ _ => Algebra.mem_top

theorem gStable_bdRPlusSub : GStable p (bdRPlusSub p) := by
  rintro σ _ ⟨y, rfl⟩
  refine ⟨DR.bdrPlusMap p (oAct p σ) y, ?_⟩
  change _ = bdrAct p σ (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) y)
  rw [bdrAct, DR.bdrMap, IsLocalization.map_eq]

variable {p K}

/-- The diagonal action of `G_K` on `B_dR ⊗_{ℚ_p} V`: `g (b ⊗ v) = g b ⊗ g v`. -/
def bdRTensorAct (V : TopRep.{u} ℚ_[p] (GK p K)) :
    Representation ℚ_[p] (GK p K) (BdR p ⊗[ℚ_[p]] V) :=
  Representation.tprod ((ZInQ.Contrib.G9.bdrActHom p).comp (GK p K).subtype) V.ρ.toRepresentation

/-- The action of `G_K` on a `G_{ℚ_p}`-stable subalgebra `B ⊆ B_dR`. -/
def subAct (B : Subalgebra ℚ_[p] (BdR p)) (hB : GStable p B) :
    Representation ℚ_[p] (GK p K) B where
  toFun g :=
    { toFun := fun b => ⟨bdrAct p (g : GQp p) b, hB _ _ b.2⟩
      map_add' := fun b b' => Subtype.ext (map_add (bdrAct p (g : GQp p)) (b : BdR p) (b' : BdR p))
      map_smul' := fun c b => Subtype.ext (bdrAct_smul p (g : GQp p) c (b : BdR p)) }
  map_one' := LinearMap.ext fun b => Subtype.ext (by
    change bdrAct p 1 b = b
    rw [ZInQ.Contrib.G9.bdrAct_one]
    rfl)
  map_mul' g h := LinearMap.ext fun b => Subtype.ext (by
    change bdrAct p ((g : GQp p) * h) b = bdrAct p g (bdrAct p h b)
    rw [ZInQ.Contrib.G9.bdrAct_mul]
    rfl)

/-- The diagonal action of `G_K` on `B ⊗_{ℚ_p} V` for a `G_{ℚ_p}`-stable `B ⊆ B_dR`. -/
def subTensorAct (B : Subalgebra ℚ_[p] (BdR p)) (hB : GStable p B) (V : TopRep.{u} ℚ_[p] (GK p K)) :
    Representation ℚ_[p] (GK p K) (B ⊗[ℚ_[p]] V) :=
  Representation.tprod (subAct B hB) V.ρ.toRepresentation

/-- `B ⊗ V → B_dR ⊗ V`, induced by the inclusion `B ⊆ B_dR`. -/
def tensorSubIncl (B : Subalgebra ℚ_[p] (BdR p)) (V : TopRep.{u} ℚ_[p] (GK p K)) :
    B ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] BdR p ⊗[ℚ_[p]] V :=
  TensorProduct.map B.val.toLinearMap LinearMap.id

/-- `D_dR(V) = (B_dR ⊗_{ℚ_p} V)^{G_K}`. -/
def DdR (V : TopRep.{u} ℚ_[p] (GK p K)) : Submodule ℚ_[p] (BdR p ⊗[ℚ_[p]] V) :=
  (bdRTensorAct V).invariants

variable (p) in
/-- **`t = log [ε] ∈ B_dR`** for the compatible system `ε` of `p`-power roots of unity fixed on main
(`DeRhamPrint.TDict.rootSystem`), the image of `DeRhamPrint.TDict.tt` in `B_dR`. -/
def tB : BdR p :=
  algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (DeRhamPrint.TDict.tt p (DeRhamPrint.TDict.rootSystem p))

variable (p) in
/-- The integer powers of `t` (`t⁻¹ = Ring.inverse t`). -/
def tPow : ℤ → BdR p
  | (n : ℕ) => tB p ^ n
  | Int.negSucc n => Ring.inverse (tB p) ^ (n + 1)

/-- `t` is a uniformizer of `B_dR⁺` on which `G_{ℚ_p}` acts through the cyclotomic character:
it generates the maximal ideal and `σ t = χ(σ) t`. Fontaine's `t = log [ε]` is one. -/
def IsCycUniformizer (p : ℕ) [Fact p.Prime] (t : BDeRhamPlus 𝓞_ℂ_[p] p) : Prop :=
  IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t} ∧
    ∀ σ : ZInQ.Contrib.G9.PkgI4.GQp p,
      ZInQ.Contrib.G9.PkgI4.DR.bdrPlusMap p (ZInQ.Contrib.G9.PkgI4.oAct p σ) t =
        ZInQ.Contrib.G9.qpToPlus p (ZInQ.Contrib.G9.PkgI4.cycPow p σ 1) * t

variable (p) in
/-- `Filⁱ B_dR = tⁱ B_dR⁺`. -/
def FilB (i : ℤ) : Submodule ℚ_[p] (BdR p) :=
  Submodule.map (LinearMap.mulLeft ℚ_[p] (tPow p i)) (Subalgebra.toSubmodule (bdRPlusSub p))

section TPow

variable (p)

/-- `t ≠ 0` in `B_dR` (`B_dR⁺ ⊆ B_dR` is injective, `B_dR` being its fraction field). -/
theorem tB_ne_zero : tB p ≠ 0 := by
  have : IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) := ZInQ.Contrib.G9.BdrKer.Cp.isFractionRing_BDeRham p
  intro h0
  exact DeRhamPrint.TDict.tt_ne_zero (DeRhamPrint.TDict.rootSystem p)
    ((IsFractionRing.injective (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)) (h0.trans (map_zero _).symm))

/-- `t` is a unit of the field `B_dR`. -/
theorem isUnit_tB : IsUnit (tB p) := by
  obtain ⟨y, hy⟩ := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham p).mul_inv_cancel (tB_ne_zero p)
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

/-- **`t = ξ · unit`**, `ξ` the generator of `ker θ` (`t` is a uniformizer of `B_dR⁺`). -/
theorem tB_eq_xi_mul_unit : ∃ u : BDeRhamPlus 𝓞_ℂ_[p] p, IsUnit u ∧
    tB p = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (DeRhamPrint.TDict.varpi p * u) := by
  obtain ⟨u, hu, h⟩ := DeRhamPrint.TDict.tt_eq_varpi_mul_unit (DeRhamPrint.TDict.rootSystem p)
  exact ⟨u, hu, congrArg (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)) h⟩

/-- `t` comes from the maximal ideal of `B_dR⁺`. -/
theorem tB_mem_maxIdeal_preimage : ∃ y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p),
    algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) y = tB p :=
  ⟨_, DeRhamPrint.TDict.tt_mem (DeRhamPrint.TDict.rootSystem p), rfl⟩

/-- `t = tPow p 1` is a unit. -/
theorem isUnit_tPow_one : IsUnit (tPow p 1) := (isUnit_tB p).pow 1

/-- `t ∈ B_dR⁺`. -/
theorem tPow_one_mem_bdRPlusSub : tPow p 1 ∈ bdRPlusSub p := ⟨_, (pow_one _).symm⟩

/-- `t⁰ = 1`. -/
theorem tPow_zero : tPow p 0 = 1 := pow_zero _

/-- `t^{i+1} = tⁱ · t` for every `i : ℤ`. -/
theorem tPow_add_one (i : ℤ) : tPow p (i + 1) = tPow p i * tPow p 1 := by
  cases i with
  | ofNat n =>
    change tB p ^ (n + 1) = tB p ^ n * tB p ^ 1
    rw [pow_one, pow_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change tB p ^ 0 = Ring.inverse (tB p) ^ (0 + 1) * tB p ^ 1
      rw [pow_zero, zero_add, pow_one, pow_one, Ring.inverse_mul_cancel _ (isUnit_tB p)]
    | succ n =>
      change Ring.inverse (tB p) ^ (n + 1) = Ring.inverse (tB p) ^ (n + 1 + 1) * tB p ^ 1
      rw [pow_one, pow_succ _ (n + 1), mul_assoc, Ring.inverse_mul_cancel _ (isUnit_tB p), mul_one]

/-- Every `tⁱ` is a unit. -/
theorem isUnit_tPow (i : ℤ) : IsUnit (tPow p i) := by
  cases i with
  | ofNat n => exact (isUnit_tB p).pow n
  | negSucc n => exact ((isUnit_tB p).ringInverse).pow (n + 1)

/-- `t⁻ⁿ · tⁿ = 1`. -/
theorem tPow_neg_mul_tPow (n : ℕ) : tPow p (-(n : ℤ)) * tPow p n = 1 := by
  cases n with
  | zero => exact (mul_one _).trans (tPow_zero p)
  | succ n =>
    change Ring.inverse (tB p) ^ (n + 1) * tB p ^ (n + 1) = 1
    rw [← mul_pow, Ring.inverse_mul_cancel _ (isUnit_tB p), one_pow]

/-- Every element of `B_dR` is `t⁻ⁿ b` for some `n` and some `b ∈ B_dR⁺` (`B_dR = B_dR⁺[1/t]`). -/
theorem exists_mem_FilB_neg (x : BdR p) : ∃ n : ℕ, x ∈ FilB p (-(n : ℤ)) := by
  have : IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) := ZInQ.Contrib.G9.BdrKer.Cp.isFractionRing_BDeRham p
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (nonZeroDivisors (BDeRhamPlus 𝓞_ℂ_[p] p)) x
  obtain ⟨k, v, hv, hs⟩ := ZInQ.Contrib.G9.BdrKer.Cp.eq_xi_pow_mul_unit p (s : BDeRhamPlus 𝓞_ℂ_[p] p)
    (nonZeroDivisors.ne_zero s.2)
  obtain ⟨u, -, hu⟩ := DeRhamPrint.TDict.tt_eq_varpi_mul_unit (DeRhamPrint.TDict.rootSystem p)
  set w : BDeRhamPlus 𝓞_ℂ_[p] p := (↑hv.unit⁻¹ : BDeRhamPlus 𝓞_ℂ_[p] p) * u ^ k with hw
  have hts : DeRhamPrint.TDict.tt p (DeRhamPrint.TDict.rootSystem p) ^ k = (s : BDeRhamPlus 𝓞_ℂ_[p] p) * w := by
    rw [hu, hs, hw, mul_pow]
    have : (v : BDeRhamPlus 𝓞_ℂ_[p] p) * ↑hv.unit⁻¹ = 1 := hv.mul_val_inv
    calc DeRhamPrint.TDict.varpi p ^ k * u ^ k
        = DeRhamPrint.TDict.varpi p ^ k * (v * ↑hv.unit⁻¹) * u ^ k := by rw [this, mul_one]
      _ = _ := by ring
  refine ⟨k, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (a * w), ⟨a * w, rfl⟩, ?_⟩
  have hx : x * tB p ^ k = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (a * w) := by
    rw [tB, ← map_pow, hts, map_mul, ← mul_assoc, ha, ← map_mul]
  change tPow p (-(k : ℤ)) * algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (a * w) = x
  rw [← hx, mul_comm x, ← mul_assoc]
  change tPow p (-(k : ℤ)) * tPow p k * x = x
  rw [tPow_neg_mul_tPow, one_mul]

/-- `Fil⁻ᵐ B_dR ⊆ Fil⁻ⁿ B_dR` for `m ≤ n`. -/
theorem FilB_neg_le_neg {m n : ℕ} (h : m ≤ n) : FilB p (-(m : ℤ)) ≤ FilB p (-(n : ℤ)) := by
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨tPow p k * b, (bdRPlusSub p).mul_mem ?_ hb, ?_⟩
  · change tB p ^ k ∈ bdRPlusSub p
    exact (bdRPlusSub p).pow_mem (by simpa [tPow] using tPow_one_mem_bdRPlusSub p) k
  · change tPow p (-((m + k : ℕ) : ℤ)) * (tPow p k * b) = tPow p (-(m : ℤ)) * b
    rw [← mul_assoc]
    congr 1
    have hk : tPow p (-((m + k : ℕ) : ℤ)) * tPow p (m + k : ℕ) = 1 := tPow_neg_mul_tPow p (m + k)
    have hm : tPow p (-(m : ℤ)) * tPow p m = 1 := tPow_neg_mul_tPow p m
    have hmk : tPow p ((m + k : ℕ) : ℤ) = tPow p m * tPow p k := by
      change tB p ^ (m + k) = tB p ^ m * tB p ^ k
      rw [pow_add]
    have hu : IsUnit (tPow p m) := isUnit_tPow p m
    calc tPow p (-((m + k : ℕ) : ℤ)) * tPow p k
        = tPow p (-((m + k : ℕ) : ℤ)) * tPow p k * (tPow p m * tPow p (-(m : ℤ))) := by
          rw [mul_comm (tPow p m), hm, mul_one]
      _ = tPow p (-((m + k : ℕ) : ℤ)) * tPow p ((m + k : ℕ) : ℤ) * tPow p (-(m : ℤ)) := by
          rw [hmk]; ring
      _ = tPow p (-(m : ℤ)) := by rw [hk, one_mul]

/-- **Every element of `B_dR ⊗ V` lies in `Fil⁻ⁿ B_dR ⊗ V` for some `n`.** -/
theorem exists_mem_tPow_neg_tensor {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (x : BdR p ⊗[ℚ_[p]] V) : ∃ n : ℕ,
      x ∈ LinearMap.range (TensorProduct.map (FilB p (-(n : ℤ))).subtype (LinearMap.id : V →ₗ[ℚ_[p]] V)) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    obtain ⟨n, hn⟩ := exists_mem_FilB_neg p b
    exact ⟨n, ⟨⟨b, hn⟩ ⊗ₜ v, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    have hle : ∀ {a c : ℕ}, a ≤ c →
        LinearMap.range (TensorProduct.map (FilB p (-(a : ℤ))).subtype (LinearMap.id : V →ₗ[ℚ_[p]] V)) ≤
          LinearMap.range (TensorProduct.map (FilB p (-(c : ℤ))).subtype (LinearMap.id : V →ₗ[ℚ_[p]] V)) := by
      intro a c hac
      rintro _ ⟨y, rfl⟩
      refine ⟨TensorProduct.map (Submodule.inclusion (FilB_neg_le_neg p hac)) LinearMap.id y, ?_⟩
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      rfl
    exact ⟨max m n, Submodule.add_mem _ (hle (le_max_left m n) hm) (hle (le_max_right m n) hn)⟩

end TPow

section QpStructure

/-! ### The `ℚ_p`-structures on `B_dR⁺` and `B_dR`

The canonical `ℚ_p`-structure on `B_dR` is main's `Algebra ℚ_[p] (BdR p)`, with `algebraMap = qpToBdR p`;
every interface file uses it. `B_dR⁺` carries no `ℚ_p`-algebra instance: use `qpToPlus p` explicitly, or the
`ℚ_p`-subalgebra `bdRPlusSub p` of `B_dR`. Where a `ℚ_p`-algebra structure on `B_dR⁺` is needed locally, use
`qpPlusAlgebra p`. With it in scope, instance search builds a second `ℚ_p`-module structure on `B_dR` through
the localization (`bdRModuleViaPlus p`), which is not instance-defeq to the canonical one; `smul_viaPlus` and
`bdRModuleViaPlus_eq` convert it by rewriting. -/

variable (p)

/-- The `ℚ_p`-algebra structure on `B_dR⁺` through `qpToPlus p` (a definition, not an instance). -/
@[instance_reducible]
def qpPlusAlgebra : Algebra ℚ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p) :=
  (ZInQ.Contrib.G9.qpToPlus p).toAlgebra

theorem algebraMap_qpPlusAlgebra (c : ℚ_[p]) :
    (letI := qpPlusAlgebra p; algebraMap ℚ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p) c) = ZInQ.Contrib.G9.qpToPlus p c :=
  rfl

/-- The `ℚ_p`-module structure on `B_dR` that instance search builds from `qpPlusAlgebra p` through the
localization `B_dR = Frac B_dR⁺`. -/
@[instance_reducible]
def bdRModuleViaPlus : Module ℚ_[p] (BdR p) :=
  letI := qpPlusAlgebra p
  inferInstance

/-- **The scalar action through `qpPlusAlgebra` is the canonical one**, as multiplication (PROVED). -/
theorem smul_viaPlus_eq_mul (c : ℚ_[p]) (x : BdR p) :
    (letI := qpPlusAlgebra p; c • x) = algebraMap ℚ_[p] (BdR p) c * x := by
  let _ := qpPlusAlgebra p
  rw [← smul_one_smul (BDeRhamPlus 𝓞_ℂ_[p] p) c x, Algebra.smul_def (A := BdR p)]
  congr 1
  rw [Algebra.smul_def, mul_one]
  exact (ZInQ.Contrib.G9.qpToBdR_eq p c).symm

/-- **The scalar action through `qpPlusAlgebra` is the canonical one** (PROVED). -/
theorem smul_viaPlus (c : ℚ_[p]) (x : BdR p) : (letI := qpPlusAlgebra p; c • x) = c • x :=
  (smul_viaPlus_eq_mul p c x).trans (Algebra.smul_def c x).symm

/-- **The two `ℚ_p`-module structures on `B_dR` are equal** (PROVED). -/
theorem bdRModuleViaPlus_eq : bdRModuleViaPlus p = (Algebra.toModule : Module ℚ_[p] (BdR p)) :=
  Module.ext (funext fun c => funext fun x => smul_viaPlus p c x)

/-- `qpPlusAlgebra p`, `B_dR⁺ → B_dR` and the canonical `ℚ_p`-action on `B_dR` form a scalar tower (PROVED). -/
theorem isScalarTower_qpPlus :
    @IsScalarTower ℚ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (qpPlusAlgebra p).toSMul _ _ := by
  refine @IsScalarTower.mk _ _ _ (qpPlusAlgebra p).toSMul _ _ fun c b x => ?_
  change (ZInQ.Contrib.G9.qpToPlus p c * b) • x = c • (b • x)
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, ← ZInQ.Contrib.G9.qpToBdR_eq, mul_assoc]
  rfl

end QpStructure

/-- `Filⁱ D_dR(V)`: the elements of `D_dR(V)` in the image of `tⁱ B_dR⁺ ⊗ V`. -/
def Fil (V : TopRep.{u} ℚ_[p] (GK p K)) (i : ℤ) : Submodule ℚ_[p] (DdR V) :=
  (LinearMap.range (TensorProduct.map (FilB p i).subtype (LinearMap.id : V →ₗ[ℚ_[p]] V))).comap
    (DdR V).subtype

/-- `V` is de Rham: `dim_{ℚ_p} D_dR(V) = [K : ℚ_p] · dim_{ℚ_p} V`. -/
def IsDeRham (V : TopRep.{u} ℚ_[p] (GK p K)) [FiniteDimensional ℚ_[p] V] : Prop :=
  Module.finrank ℚ_[p] (DdR V) = Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V

section Cochains

variable {R : Type} [CommRing R] [TopologicalSpace R]

/-- Joint continuity of the action `G_K × V → V`. It is not part of Mathlib's `TopRep` (whose
`ContRepresentation` makes each `g` act continuously); packages that need it assume it as a hypothesis. -/
def IsContAct (V : TopRep.{u} R (GK p K)) : Prop :=
  Continuous fun x : GK p K × V => V.ρ x.1 x.2

/-- Continuous inhomogeneous `1`-cocycles `c (g h) = c g + g · c h`, over any topological ring. -/
def Z1R (V : TopRep.{u} R (GK p K)) : Submodule R (GK p K → V) where
  carrier := {c | Continuous c ∧ ∀ g h, c (g * h) = c g + V.ρ g (c h)}
  add_mem' {c c'} hc hc' := ⟨hc.1.add hc'.1, fun g h => by
    simp only [Pi.add_apply, hc.2 g h, hc'.2 g h, map_add]
    abel⟩
  zero_mem' := ⟨continuous_const, fun g h => by simp⟩
  smul_mem' r c hc := ⟨hc.1.const_smul r, fun g h => by
    simp only [Pi.smul_apply, hc.2 g h, smul_add, map_smul]⟩

/-- Coboundaries `g ↦ g · v − v` among the continuous cocycles. -/
def B1R (V : TopRep.{u} R (GK p K)) : Submodule R (Z1R V) where
  carrier := {c | ∃ v : V, ∀ g, (c : GK p K → V) g = V.ρ g v - v}
  add_mem' {c c'} := by
    rintro ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + v', fun g => ?_⟩
    change (c : GK p K → V) g + (c' : GK p K → V) g = _
    rw [hv g, hv' g, map_add]
    abel
  zero_mem' := ⟨0, fun g => by simp⟩
  smul_mem' r c := by
    rintro ⟨v, hv⟩
    refine ⟨r • v, fun g => ?_⟩
    change r • (c : GK p K → V) g = _
    rw [hv g, map_smul, smul_sub]

end Cochains

/-- Continuous `1`-cocycles of `G_K` with values in `V`. -/
abbrev Z1 (V : TopRep.{u} ℚ_[p] (GK p K)) : Submodule ℚ_[p] (GK p K → V) := Z1R V

/-- Coboundaries `g ↦ g · v − v`. -/
abbrev B1 (V : TopRep.{u} ℚ_[p] (GK p K)) : Submodule ℚ_[p] (Z1 V) := B1R V

/-- `H¹_cont(G_K, V) = Z1 V ⧸ B1 V`. -/
abbrev H1 (V : TopRep.{u} ℚ_[p] (GK p K)) := Z1 V ⧸ B1 V

/-- Continuous `1`-cocycles with values in a topological `ℤ_p`-representation `T`. -/
abbrev Z1Z (T : TopRep.{u} ℤ_[p] (GK p K)) : Submodule ℤ_[p] (GK p K → T) := Z1R T

/-- Coboundaries with values in `T`. -/
abbrev B1Z (T : TopRep.{u} ℤ_[p] (GK p K)) : Submodule ℤ_[p] (Z1Z T) := B1R T

/-- `H¹_cont(G_K, T)` for a topological `ℤ_p`-representation `T`. -/
abbrev H1Z (T : TopRep.{u} ℤ_[p] (GK p K)) := Z1Z T ⧸ B1Z T

/-- The classes `[c] ∈ H¹(G_K, V)` with `f ∘ c = (g ↦ ρM g m − m)` for some `m`, for an equivariant
`f : V → M` (the coboundary criterion for the kernel of `H¹(G_K, V) → H¹(G_K, M)`). -/
def H1KerOf {V : TopRep.{u} ℚ_[p] (GK p K)} {M : Type*} [AddCommGroup M] [Module ℚ_[p] M]
    (ρM : Representation ℚ_[p] (GK p K) M) (f : V →ₗ[ℚ_[p]] M)
    (_hf : ∀ g v, f (V.ρ g v) = ρM g (f v)) : Submodule ℚ_[p] (H1 V) :=
  Submodule.map (B1 V).mkQ
    { carrier := {c | ∃ m : M, ∀ g, f ((c : GK p K → V) g) = ρM g m - m}
      add_mem' := by
        rintro c c' ⟨m, hm⟩ ⟨m', hm'⟩
        refine ⟨m + m', fun g => ?_⟩
        change f ((c : GK p K → V) g + (c' : GK p K → V) g) = _
        rw [map_add, hm g, hm' g, map_add]
        abel
      zero_mem' := ⟨0, fun g => by simp⟩
      smul_mem' := by
        rintro r c ⟨m, hm⟩
        refine ⟨r • m, fun g => ?_⟩
        change f (r • (c : GK p K → V) g) = _
        rw [map_smul, hm g, map_smul, smul_sub] }

theorem tensorMk_equivariant (V : TopRep.{u} ℚ_[p] (GK p K)) (g : GK p K) (v : V) :
    TensorProduct.mk ℚ_[p] (BdR p) V 1 (V.ρ g v) =
      bdRTensorAct V g (TensorProduct.mk ℚ_[p] (BdR p) V 1 v) := by
  change (1 : BdR p) ⊗ₜ V.ρ g v = ZInQ.Contrib.G9.bdrActHom p (g : GQp p) 1 ⊗ₜ V.ρ g v
  congr 1
  exact (map_one (bdrAct p (g : GQp p))).symm

theorem subTensorMk_equivariant (B : Subalgebra ℚ_[p] (BdR p)) (hB : GStable p B)
    (V : TopRep.{u} ℚ_[p] (GK p K)) (g : GK p K) (v : V) :
    TensorProduct.mk ℚ_[p] B V 1 (V.ρ g v) =
      subTensorAct B hB V g (TensorProduct.mk ℚ_[p] B V 1 v) := by
  change (1 : B) ⊗ₜ V.ρ g v = subAct B hB g 1 ⊗ₜ V.ρ g v
  congr 1
  exact Subtype.ext (map_one (bdrAct p (g : GQp p))).symm

/-- `H¹_g(K, V) = ker (H¹(G_K, V) → H¹(G_K, B_dR ⊗ V))` (Bloch–Kato (3.7.2)). -/
def H1g (V : TopRep.{u} ℚ_[p] (GK p K)) : Submodule ℚ_[p] (H1 V) :=
  H1KerOf (bdRTensorAct V) (TensorProduct.mk ℚ_[p] (BdR p) V 1) (tensorMk_equivariant V)

/-- **Kato's relation** between a cocycle `c` and `d ∈ Fil⁰ D_dR(V)`, for an additive character `ψ`:
`1 ⊗ c(g) − ψ(g) · d = g b − b` for some `b ∈ B_dR⁺ ⊗ V`. -/
def KatoRel (ψ : GK p K →* Multiplicative ℚ_[p]) (V : TopRep.{u} ℚ_[p] (GK p K)) (c : Z1 V)
    (d : Fil V 0) : Prop :=
  ∃ b : bdRPlusSub p ⊗[ℚ_[p]] V, ∀ g,
    (1 : BdR p) ⊗ₜ (c : GK p K → V) g - (ψ g).toAdd • ((d : DdR V) : BdR p ⊗[ℚ_[p]] V) =
      bdRTensorAct V g (tensorSubIncl _ V b) - tensorSubIncl _ V b

/-- **The input of `exp*`**: every cocycle has a Kato relation, and `d ↦ [g ↦ ψ(g) d]` is injective on
`D_dR(V)` into `H¹(G_K, B_dR ⊗ V)` (coboundary form). -/
structure KatoFormulaInput (ψ : GK p K →* Multiplicative ℚ_[p]) (V : TopRep.{u} ℚ_[p] (GK p K)) :
    Prop where
  exists_d : ∀ c : Z1 V, ∃ d, KatoRel ψ V c d
  kappa_inj : ∀ d : DdR V, (∃ b : BdR p ⊗[ℚ_[p]] V, ∀ g,
    (ψ g).toAdd • (d : BdR p ⊗[ℚ_[p]] V) = bdRTensorAct V g b - b) → d = 0

end ZInQ.Contrib.PAdicHodge

end
