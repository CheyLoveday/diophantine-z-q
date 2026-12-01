import ZInQKernel.Contrib.OneProof.Ms7E5.Torsion.Adapter

/-!
# Lane E5: the ring-instance calibration inputs over the genuine objects `𝒜`, `ℬ`

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), the
determinant and isogeny bookkeeping (tex 4083–4141), at the ring instances `(h, k')`
(tex 2418–2446) where Proposition `ex:limits-uniform-lower-bound` uses it (tex 4909–4972).

MS6 reads the ring-instance calibration through the field `hin` of
`Ms3Interface.Eq35InputsAll`: at every ring instance `r`, a `Ms3Eq35.CalRIInputs W vL G₀ r.h r.k u`.
Its isogeny values `Ms3Eq35.IsogenyNumbers` are free numbers (`|Ш(𝒜)[2^∞]|`, `|𝒜(ℚ)_tors[2^∞]|`,
`|ℬ(ℚ)_tors[2^∞]|`, …): "the tree has no Lean objects for `𝒜`, `ℬ`". Here the objects are built
and the orders are read off them:

* `riKummerData` (definition): the genuine Kummer data of the instance over `K = ℚ(√k')`
  (`Ms3Calibration.genuineKummerDataAt` with `m = 1`), whose central twist is `E^{(h)}_K`;
* `APoints` (definition): `𝒜(ℚ) = Res_{K/ℚ}(E^{(h)}_K)(ℚ) = E^{(h)}(K)`, the points of the central
  twist over `K`;
* `BPoints` (definition): `ℬ(ℚ) = E^{(h)}(ℚ) × E^{(hk')}(ℚ)`;
* `tAOf` (definition): `|𝒜(ℚ)[2^∞]|`, the order of the two-primary part of `APoints`;
* `tB` (the tree's `Ms3Calibration.tB`): `|E^{(h)}(ℚ)[2^∞]| · |E^{(hk')}(ℚ)[2^∞]|`, and
  `card_primaryComponent_prod` (PROVED): it is the order of the two-primary part of `BPoints`;
* `CalRIInputsG` (data): the calibration inputs with `tA`, `tB` the genuine orders, `|Ш(𝒜)[2^∞]|`
  tied to the Selmer sequence of the genuine Kummer complex (`SelH1Selmer`, as in the address
  inputs), and the remaining isogeny values (component numbers, indices, regulators, pullbacks,
  real kernels) with the six properties of the tree;
* `CalRIInputsG.toCalRI` (PROVED adapter): a `CalRIInputs W vL 8 h k' u`, with `tA ≠ 0` from the
  Mordell–Weil print, `tB ≠ 0` and the torsion bound `v₂ tB ≤ 8` from Mazur's theorem
  (`Torsion.MazurTorsionPrint`);
* `hin_of_inputsG` (PROVED adapter): the field `hin` of `Eq35InputsAll` with `G₀ = 8` (at an
  instance with `h = 0`, if any, the tree's inputs are kept).

The coordinate valuation `coord : CoordinateNet …` (tex 4050–4080) stays the core gap of the
ring-instance calibration; it is now stated on the genuine orders `v₂ tA`, `v₂ |Ш(𝒜)[2^∞]|`.

Kinds: definitions, PROVED adapters.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.RingInstance

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- **The genuine Kummer data of a ring instance** `(h, k')` over `K = ℚ(√k')`: the support of
the places above `6 h ℓ`, the base change of `E_ℓ`, `√h ∈ K_S`, the full two-power torsion.
Kind: definition. -/
def riKummerData (hℓ : 0 < ℓ) (h k : ℤ) (hh : h ≠ 0) :
    ZInQ.Contrib.RC53Assist.Calibration.GenuineKummerData (QuadraticField k)
      (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) h :=
  genuineKummerDataAt (K := QuadraticField k) ℓ h 1 hℓ hh one_ne_zero

/-- **`𝒜(ℚ) = E^{(h)}(K)`**, `𝒜 = Res_{K/ℚ}(E^{(h)}_K)` (tex 4085–4086). Kind: definition. -/
abbrev APoints (hℓ : 0 < ℓ) (h k : ℤ) (hh : h ≠ 0) : Type :=
  (centralCurve (riKummerData hℓ h k hh)).toAffine.Point

/-- **`ℬ(ℚ) = E^{(h)}(ℚ) × E^{(hk')}(ℚ)`**, `ℬ = E^{(h)} × E^{(hk')}` (tex 4086). Kind:
definition. -/
abbrev BPoints (ℓ : ℕ) (h k : ℤ) : Type :=
  (Etw ℓ h).toAffine.Point × (Etw ℓ (h * k)).toAffine.Point

/-- **`|𝒜(ℚ)_tors[2^∞]|`**: the order of the two-primary part of `E^{(h)}(K)`. Kind:
definition. -/
def tAOf (hℓ : 0 < ℓ) (h k : ℤ) (hh : h ≠ 0) : ℕ :=
  Nat.card (AddCommGroup.primaryComponent (APoints hℓ h k hh) 2)

/-- `|𝒜(ℚ)_tors[2^∞]| ≠ 0`, from the Mordell–Weil print (finite torsion over number fields).
Kind: PROVED. -/
theorem tAOf_ne_zero (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (hℓ : 0 < ℓ) (h k : ℤ) (hh : h ≠ 0) : tAOf hℓ h k hh ≠ 0 := by
  classical
  have := ZInQ.Contrib.RC53Assist.DiskOrders.finite_central_torsion hMW (riKummerData hℓ h k hh)
  unfold tAOf
  exact Nat.card_pos.ne'

/-- **The two-primary part of a product is the product of the two-primary parts**: the order
of `ℬ(ℚ)[2^∞]` is `|E^{(h)}(ℚ)[2^∞]| · |E^{(hk')}(ℚ)[2^∞]|`, the tree's `tB`. Kind: PROVED. -/
theorem card_primaryComponent_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (p : ℕ) :
    Nat.card (AddCommGroup.primaryComponent (A × B) p) =
      Nat.card (AddCommGroup.primaryComponent A p) *
        Nat.card (AddCommGroup.primaryComponent B p) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨x.1.1, ?_⟩, ⟨x.1.2, ?_⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · obtain ⟨n, hn⟩ := x.2
    exact ⟨n, by simpa using congrArg Prod.fst hn⟩
  · obtain ⟨n, hn⟩ := x.2
    exact ⟨n, by simpa using congrArg Prod.snd hn⟩
  · obtain ⟨n, hn⟩ := y.1.2
    obtain ⟨m, hm⟩ := y.2.2
    refine ⟨n + m, ?_⟩
    ext
    · change p ^ (n + m) • y.1.1 = 0
      rw [pow_add, mul_comm, mul_smul, hn, smul_zero]
    · change p ^ (n + m) • y.2.1 = 0
      rw [pow_add, mul_smul, hm, smul_zero]

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- The tree's `tB ℓ h k` is the order of `ℬ(ℚ)[2^∞]`. Kind: PROVED. -/
theorem tB_eq_card_BPoints (h k : ℤ) :
    tB ℓ h k = Nat.card (AddCommGroup.primaryComponent (BPoints ℓ h k) 2) := by
  rw [card_primaryComponent_prod]; rfl

/-- **The values of the isogeny invariants that are not orders of `𝒜`, `ℬ`** (tex 4082–4113):
the primes carrying component numbers and the component numbers of `𝒜`, `ℬ`, the indices
`I`, `J`, the regulators, the pullback coefficients `a`, `b`, and `|coker φ_ℝ|`, `|ker φ_ℝ|`.
Kind: definition (data). -/
structure IsogenyValues : Type where
  Scomp : Finset ℕ
  cA : ℕ → ℕ
  cB : ℕ → ℕ
  alpha : ℤ
  beta : ℤ
  RegA : ℝ
  RegB : ℝ
  aPull : ℤ
  bPull : ℤ
  gam : ℕ
  kap : ℕ

/-- The isogeny numbers with `tA`, `tB` the genuine orders and `shaA` given. Kind: definition. -/
def numbersOf (hℓ : 0 < ℓ) (h k : ℤ) (hh : h ≠ 0) (shaA : ℕ) (V : IsogenyValues) :
    IsogenyNumbers where
  shaA := shaA
  tA := tAOf hℓ h k hh
  tB := tB ℓ h k
  Scomp := V.Scomp
  cA := V.cA
  cB := V.cB
  alpha := V.alpha
  beta := V.beta
  RegA := V.RegA
  RegB := V.RegB
  aPull := V.aPull
  bPull := V.bPull
  gam := V.gam
  kap := V.kap

/-- **The ring-instance calibration inputs over the genuine objects** (tex 3987–4141): `|Ш(𝒜)[2^∞]|`
tied to the Selmer sequence of the genuine Kummer complex of `E^{(h)}_K` (tex 4011–4014; the
statement `SelH1Selmer` of the address inputs), the remaining isogeny values with the
properties `ComponentCount`, `IsogenyIndices`, `PullbackPeriods`, `MilneIdentity` of the tree,
and the coordinate valuation `CoordinateNet` (tex 4050–4080) on the genuine orders. The orders
`tA`, `tB` are not inputs. Kind: definition (data). -/
structure CalRIInputsG (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (hℓ : 0 < ℓ) (vL : ℤ) (h k : ℤ)
    (hh : h ≠ 0) (u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda) : Type where
  /-- `|Ш(𝒜)[2^∞]|` -/
  shaA : ℕ
  /-- `H¹(C_i) = Sel_{2^i} ⊗ A_i` and the Selmer sequence with `|Ш| = shaA` (tex 4011–4014) -/
  hSel : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelH1Selmer (riKummerData hℓ h k hh) shaA
  /-- finiteness of `Ш(𝒜)[2^∞]` (tex 4003–4006) -/
  shaA_ne : shaA ≠ 0
  /-- the other isogeny values -/
  V : IsogenyValues
  comp : ComponentCount k (numbersOf hℓ h k hh shaA V)
  idx : IsogenyIndices (numbersOf hℓ h k hh shaA V)
  per : PullbackPeriods (numbersOf hℓ h k hh shaA V)
  milne : MilneIdentity ℓ h k (numbersOf hℓ h k hh shaA V)
  /-- the coordinate valuation (4.6) in net form, on the genuine orders (tex 4050–4080) -/
  coord : CoordinateNet W vL h k u (numbersOf hℓ h k hh shaA V)

/-- **The tree's ring-instance calibration inputs from the genuine ones**, with `G₀ = 8`: `tA ≠ 0`
from the Mordell–Weil print, `tB ≠ 0` and `v₂ tB ≤ 8` from Mazur. Kind: PROVED (definition). -/
def CalRIInputsG.toCalRI {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ}
    {hh : h ≠ 0} {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda}
    (I : CalRIInputsG W hℓ vL h k hh u) (hM : Torsion.MazurTorsionPrint)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint) (hk : k ≠ 0) :
    CalRIInputs W vL 8 h k u where
  N := numbersOf hℓ h k hh I.shaA I.V
  fin := ⟨I.shaA_ne, tAOf_ne_zero hMW hℓ h k hh, Torsion.tB_ne_zero_of_mazur hM ℓ hh hk⟩
  comp := I.comp
  idx := I.idx
  per := I.per
  milne := I.milne
  tors := Torsion.torsionB_le_of_mazur hM ℓ hh hk
  coord := I.coord

/-- **The field `hin` of the (3.5) inputs from the genuine ring-instance inputs** (`G₀ = 8`):
at every ring instance with `h ≠ 0` the genuine inputs (`k' < 0` is part of `IsRoughCompanion`);
at an instance with `h = 0` (not excluded by the type `RingInstance`, whose filter `prepared` is
abstract) the tree's inputs themselves, unchanged. Kind: PROVED. -/
theorem hin_of_inputsG {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} (hℓ : 0 < ℓ) {vL : ℤ}
    (hM : Torsion.MazurTorsionPrint)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint)
    (uOf : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W →
      FractionRing ZInQ.Manuscript.RC.Uniform.Lambda)
    (hin : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, ∀ hne : r.h ≠ 0,
      Nonempty (CalRIInputsG W hℓ vL r.h r.k hne (uOf r)))
    (hin0 : ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W, r.h = 0 →
      Nonempty (CalRIInputs W vL 8 r.h r.k (uOf r))) :
    ∀ r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W,
      Nonempty (CalRIInputs W vL 8 r.h r.k (uOf r)) := fun r => by
  by_cases hne : r.h = 0
  · exact hin0 r hne
  · exact ⟨(hin r hne).some.toCalRI hM hMW (ne_of_lt r.rough.1)⟩

end ZInQ.Contrib.OneProof.Ms7E5.RingInstance
