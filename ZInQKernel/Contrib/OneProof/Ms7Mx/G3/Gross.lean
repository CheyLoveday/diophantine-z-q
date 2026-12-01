import ZInQKernel.Contrib.OneProof.Ms7E9.BaseZero.Local

/-!
# The orientation statement, narrowed to imaginary quadratic fields of odd discriminant

Manuscript `diophantine_zq.tex`, the fixed orientations at `N` (tex 2914–2936) and base zero
(tex 4330–4376).

`Ms2Heegner.GrossHeegnerOrbitOrientation K E p ι κ` is stated for every number field `K`. The
statement it records is printed for an imaginary quadratic field `K` of odd discriminant:
Gross–Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), Ch. I §3,
p. 227 (the Heegner points of discriminant `D` are permuted simply transitively by
`W × Gal(H/K)`; "we shall assume throughout that D is odd"), and Ch. II §1, pp. 233–236 (p. 235:
`Gal(H/K)` acts on the ideal class `𝒜` and trivially on the orientation `𝔫`; p. 236, (1.3)–(1.5):
`B mod 2N` determines `𝔫`). These pages state it as background without a proof; they refer to
Gross, *Heegner points on X₀(N)*, 1984, pp. 87–106. These page readings are AI readings. Over a
general number field the statement can fail, so the row is narrowed to the hypotheses of the
print.

The manuscript also cites Cai–Chen–Liu, Thm. 2.15, near this statement (tex 2914–2936). That
theorem is the norm relation between Heegner points of conductors `mℓ` and `m`; it does not state
the orbit and is not a source for this row.

## Main results

* `GrossOddField K` (definition): `finrank ℚ K = 2`, `discr K < 0`, and `discr K` is odd.
* `GrossHeegnerOrbitOrientationOdd K E p ι κ` (definition; the printed input): the orientation
  statement for such fields, `GrossOddField K → GrossHeegnerOrbitOrientation K E p ι κ`. Its
  parameters are those of `GrossHeegnerOrbitOrientation`, with the same types (they are not
  restated: the definition is a function of them).
* `grossOddField_of_address` (PROVED): the coefficient field of an address package at the
  address `0` is an imaginary quadratic field of odd discriminant (`K = ℚ(√k)` with `k < 0`, so
  `finrank ℚ K = 2` by `Wiring.finrank_of_sqrt`; `D_K = k` by `Ms7E9.discr_eqL`; `k ≡ 1 mod 4`).
* **`gross_of_odd`** (PROVED): the narrowed statement gives the orientation statement at the
  coefficient field of an address package, the form consumed by the field `gross` of
  `Ms7E9.BaseZeroInputs4L` and `Ms75Final.BaseZeroInputs4LAt`.

Kinds: definitions and PROVED; one hypothesis predicate (`GrossHeegnerOrbitOrientationOdd`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3

open Filter NumberField
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.BaseZeroLeaf
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.Ms2Heegner (GrossHeegnerOrbitOrientation)

/-! ### The narrowed statement -/

/-- **An imaginary quadratic field of odd discriminant** (the hypotheses of the print). Definition. -/
def GrossOddField (K : Type) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 2 ∧ discr K < 0 ∧ Odd (discr K)

/-- Hypothesis predicate (Gross–Zagier, Invent. Math. 84 (1986), Ch. I §3, p. 227, and Ch. II §1,
pp. 233–236; background there, proof in Gross, *Heegner points on X₀(N)*, 1984, pp. 87–106;
tex 2914–2936). **The orientation statement for an imaginary quadratic field of odd
discriminant**: for such `K`, the Heegner points of discriminant `D_K` with a fixed orientation at
`N` form one `Gal(H_1/K)`-orbit, in the form of `GrossHeegnerOrbitOrientation`. It is a function
of the parameters `E`, `p`, `ι`, `κ` of `GrossHeegnerOrbitOrientation K`, with their types. -/
def GrossHeegnerOrbitOrientationOdd (K : Type) [Field K] [NumberField K] :=
  fun E p ι κ => GrossOddField K → GrossHeegnerOrbitOrientation K E p ι κ

/-! ### The coefficient field of an address package -/

section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The coefficient field of an address package is an imaginary quadratic field of odd
discriminant** (tex 2595–2603, 2720): `K = ℚ(√k)` with `k < 0` (the presentation and a retained
stage), so `[K : ℚ] = 2`; `D_K = k` (`Ms7E9.discr_eqL`); and `k ≡ 1 mod 4`. PROVED. -/
theorem grossOddField_of_address (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI) :
    GrossOddField C.K := by
  have hd := ZInQ.Contrib.OneProof.Ms7E9.discr_eqL A
  have hk0 := (ZInQ.Contrib.OneProof.Ms7E9.retainedIL A).hk0
  have hk4 := (ZInQ.Contrib.OneProof.Ms7E9.retainedIL A).hk4
  refine ⟨finrank_of_sqrt A.P.hr A.P.hgen hk0, ?_, ?_⟩
  · rw [hd]
    exact hk0
  · rw [hd]
    exact Int.odd_iff.2 (by omega)

/-- **The adapter**: the narrowed statement gives the orientation statement at the coefficient
field of an address package, as asked by the field `gross` of `Ms7E9.BaseZeroInputs4L` and of
`Ms75Final.BaseZeroInputs4LAt`. PROVED. -/
theorem gross_of_odd (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI) :
    ∀ {p ι κ}, GrossHeegnerOrbitOrientationOdd C.K (Ecurve ℓ) p ι κ →
      GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) p ι κ :=
  fun g => g (grossOddField_of_address A)

end Address

end ZInQ.Contrib.OneProof.Ms7Mx.G3
