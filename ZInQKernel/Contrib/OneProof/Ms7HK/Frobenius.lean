import ZInQKernel.Contrib.TauCeti.Algebra.Module.Torsion.TateModule
import ZInQKernel.Contrib.OneProof.Ms7HK.TraceQuadratic

/-!
# The `2`-adic Tate module of an elliptic curve over a finite field, and its Frobenius

For a finite field `k` with `q` elements and a Weierstrass curve `Ẽ / k` (written `Er` in the
code):

* `RedPts k Ẽ`: the points of `Ẽ` over an algebraic closure `k̄` of `k`;
* `frobPts k Ẽ`: the `q`-power Frobenius `π`, the map of points induced by the `k`-algebra map
  `x ↦ x ^ q` of `k̄` (`Point.map`);
* `T2Red k Ẽ`: the `2`-adic Tate module of `Ẽ(k̄)` (`TauCeti.TateModule`), and `frobT k Ẽ`, the
  endomorphism of it induced by `π`;
* `traceTarget k Ẽ = q + 1 - #Ẽ(k)`.

Two printed inputs, stated on these objects:

* **`HasseFrobeniusQuadratic`** (Hasse III): `π² - (q + 1 - #Ẽ(k)) π + q = 0` on `Ẽ(k̄)`;
* **`KatzMazurEtale`** (Katz–Mazur 2.3.1): `#Ẽ(k̄)[2ⁿ] = 4ⁿ` for `q` odd.

One glue statement, not printed in either source: **`FrobNonScalarPrime`**, `π` is not a scalar
on `T₂Ẽ` when `q` is prime (for square `q` it can be: see its docstring).

From them: `frobT_quadratic` (`π` satisfies Hasse's relation on `T₂Ẽ`), `t2RedBasis` (`T₂Ẽ` is
free of rank `2`), and **`trace_det_frobT`**: for `q` prime, `tr(π | T₂Ẽ) = q + 1 - #Ẽ(k)` and
`det(π | T₂Ẽ) = q`. All theorems are PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7HK

open TauCeti

attribute [local instance] Classical.propDecidable

variable (k : Type) [Field k] [Fintype k]

/-- The points of `Ẽ` over an algebraic closure of `k`. -/
abbrev RedPts (Er : WeierstrassCurve k) : Type :=
  (Er.toAffine.baseChange (AlgebraicClosure k)).Point

/-- **The `q`-power Frobenius `π` on `Ẽ(k̄)`**: the map of points induced by the `k`-algebra
endomorphism `x ↦ x ^ q` of `k̄`. -/
def frobPts (Er : WeierstrassCurve k) : RedPts k Er →+ RedPts k Er :=
  WeierstrassCurve.Affine.Point.map (W' := Er.toAffine)
    (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))

/-- The `2`-adic Tate module `T₂Ẽ` of `Ẽ(k̄)`. -/
abbrev T2Red (Er : WeierstrassCurve k) : Type :=
  TateModule 2 (RedPts k Er)

/-- The Frobenius endomorphism of `T₂Ẽ`. -/
def frobT (Er : WeierstrassCurve k) : T2Red k Er →ₗ[ℤ_[2]] T2Red k Er :=
  TateModule.mapLinearMap (frobPts k Er)

/-- The integer `q + 1 - #Ẽ(k)`, `q = #k`. -/
def traceTarget (Er : WeierstrassCurve k) : ℤ :=
  (Fintype.card k : ℤ) + 1 - (Nat.card Er.toAffine.Point : ℤ)

/-- **Hasse's quadratic relation for the Frobenius endomorphism** (PRINT; H. Hasse, "Zur Theorie
der abstrakten elliptischen Funktionenkörper III", *J. reine angew. Math.* 175 (1936),
pp. 202–208: the Frobenius endomorphism `π` of an elliptic function field over `𝔽_q` satisfies
`π² - (π + π̂) π + q = 0` with `π + π̂ = q + 1 - N₁`, `N₁` the number of rational points including
the origin), read on the points over `𝔽̄_q`: for every elliptic `Ẽ` over a finite field `k` and
every `P ∈ Ẽ(k̄)`, `π(π P) - (q + 1 - #Ẽ(k)) • π P + q • P = 0`. -/
def HasseFrobeniusQuadratic : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (Er : WeierstrassCurve k) [Er.IsElliptic]
    (P : RedPts k Er),
    frobPts k Er (frobPts k Er P) - traceTarget k Er • frobPts k Er P + Fintype.card k • P = 0

/-- **The `2ⁿ`-torsion of an elliptic curve over `𝔽̄_q`, `q` odd, has `4ⁿ` points** (PRINT;
N. M. Katz, B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Ann. of Math. Stud. 108 (1985),
Thm 2.3.1: for `N` invertible on the base, `E[N]` is finite étale of rank `N²`), read on the
geometric fibre over `𝔽̄_q` at `N = 2ⁿ`. -/
def KatzMazurEtale : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
    ∀ (Er : WeierstrassCurve k) [Er.IsElliptic] (n : ℕ),
      Nat.card (TateModuleLevel 2 (RedPts k Er) n) = (2 ^ n) ^ 2

/-- **`π` is not a scalar on `T₂Ẽ` over a prime field** (GLUE, not printed in Hasse III or
Katz–Mazur 2.3.1): for every elliptic `Ẽ` over a finite field `k` of odd characteristic whose
cardinality `q` is **prime**, the Frobenius endomorphism of `T₂Ẽ` is not `c • 1` for any
`c ∈ ℤ₂`. (Classically: `End(Ẽ) ⊗ ℤ₂` acts faithfully on `T₂Ẽ`, and `π ∉ ℤ` because
`deg π = q` is not a square. The primality hypothesis is needed: over `𝔽₉` the supersingular
curve `y² = x³ + x` has `π₉ = π₃² = [-3]`, a scalar on `T₂`.) -/
def FrobNonScalarPrime : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], (Fintype.card k).Prime → ringChar k ≠ 2 →
    ∀ (Er : WeierstrassCurve k) [Er.IsElliptic] (c : ℤ_[2]),
      frobT k Er ≠ c • (1 : T2Red k Er →ₗ[ℤ_[2]] T2Red k Er)

section Map

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- `TateModule.map` is additive in the map. -/
theorem tateMap_add (f g : A →+ B) :
    TateModule.map (p := 2) (f + g) = TateModule.map f + TateModule.map g := by
  ext x
  simp [TateModule.proj_map, TateModule.levelMap_apply]

/-- `TateModule.map` commutes with `ℤ`-multiples of the map. -/
theorem tateMap_zsmul (c : ℤ) (f : A →+ B) :
    TateModule.map (p := 2) (c • f) = c • TateModule.map f := by
  ext x
  simp [TateModule.proj_map, TateModule.levelMap_apply]

end Map

section Frobenius

variable {k}

/-- **`π` satisfies Hasse's relation on `T₂Ẽ`**: from `HasseFrobeniusQuadratic`,
`π² - (q + 1 - #Ẽ(k)) π + q = 0` as an endomorphism of the Tate module. PROVED. -/
theorem frobT_quadratic (hH : HasseFrobeniusQuadratic) (Er : WeierstrassCurve k)
    [Er.IsElliptic] :
    frobT k Er * frobT k Er - (traceTarget k Er : ℤ_[2]) • frobT k Er +
      (Fintype.card k : ℤ_[2]) • (1 : T2Red k Er →ₗ[ℤ_[2]] T2Red k Er) = 0 := by
  rw [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
  ext x n
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, LinearMap.zero_apply, map_add, map_sub, map_zsmul, map_nsmul, map_zero,
    AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, AddSubgroup.coe_nsmul,
    AddSubgroup.coe_zero, frobT, TateModule.mapLinearMap_apply, TateModule.proj_map,
    TateModule.levelMap_apply]
  exact hH k Er _

/-- **`T₂Ẽ` is free of rank `2`** (from `KatzMazurEtale`, by `nonempty_linearEquiv_of_natCard`):
a basis indexed by `Fin 2`. -/
def t2RedBasis (hK : KatzMazurEtale) (hk : ringChar k ≠ 2) (Er : WeierstrassCurve k)
    [Er.IsElliptic] : Module.Basis (Fin 2) ℤ_[2] (T2Red k Er) :=
  (Pi.basisFun ℤ_[2] (Fin 2)).map
    (TateModule.nonempty_linearEquiv_of_natCard (hK k hk Er)).some.symm

/-- **`tr(π | T₂Ẽ) = q + 1 - #Ẽ(k)` and `det(π | T₂Ẽ) = q`** over a prime field of odd
characteristic: from Hasse's relation (`HasseFrobeniusQuadratic`), the rank (`KatzMazurEtale`)
and `π` not a scalar (`FrobNonScalarPrime`), by the rank-two Cayley–Hamilton argument
(`trace_det_of_quadratic`). PROVED. -/
theorem trace_det_frobT (hH : HasseFrobeniusQuadratic) (hK : KatzMazurEtale)
    (hNS : FrobNonScalarPrime) (hq : (Fintype.card k).Prime) (hk : ringChar k ≠ 2)
    (Er : WeierstrassCurve k) [Er.IsElliptic] :
    LinearMap.trace ℤ_[2] (T2Red k Er) (frobT k Er) = (traceTarget k Er : ℤ_[2]) ∧
      LinearMap.det (frobT k Er) = (Fintype.card k : ℤ_[2]) :=
  trace_det_of_quadratic (t2RedBasis hK hk Er) (frobT k Er) _ _ (frobT_quadratic hH Er)
    (hNS k hq hk Er)

end Frobenius

end ZInQ.Contrib.OneProof.Ms7HK
