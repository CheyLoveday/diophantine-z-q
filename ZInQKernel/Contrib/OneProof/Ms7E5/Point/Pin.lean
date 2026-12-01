import ZInQKernel.Contrib.OneProof.Ms7E5.Point.Index

/-!
# Lane E5: the central point data pinned to the ring-class point

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-central-specialization` (tex 3895–3986: "Here `P`
is the unaveraged ring-class point and `c_K` is its conjugate-dual transport … both free-line
coefficients consequently have valuation `j_rc(h, k) + v₂(Lm)`"), with the definition of
`j_rc(h, k)` (tex 2411–2416: the index of `P_χ = Σ_t χ(t) σ_t(y)` in its native lattice).

The tree's point data `CalPoint.CentralPointData G hdiv j vL` (the field `pt` of the address
inputs `Ms6Final.EmptyChain.Ms6AddressInputs`) carries a point `P` of `E^{(h)}(K)` that is FREE:
any `P` with `P − n_P · gen` torsion and `v₂ n_P = j` will do (a weak pin), while `j = j_rc(h, k)`
is installed by `base3` from the genus datum's index `GenusOdd.jrcOf`, i.e. from the
`HeegnerDatum`'s point `y ∈ E(H_c)` through `nativeIndex E χ y = twoDivIndex (eigenLattice E χ)
(heegnerSum E χ y)`.

Here `P` is pinned to the ring-class point:

* `RingClassPin G Kc c χ y j` (data): an embedding `τ : K → H_c`, a square root `r` of `τ h` in
  `H_c`, and the twist map `ψ : E^{(h)}(K) → E(H_c)`, injective with image the `χ`-eigen lattice,
  determined by its coordinate formula `(x, y) ↦ (τx/τh, τy/(r τh))` (so `ψ` is not a free
  choice: the formula fixes it on every affine point); the Heegner sum lies in the eigen lattice;
  its index is finite; and `j` is that index (tex 2411–2416, 9422–9427). Kind: I (the twist
  dictionary over the ring class field is not built in the tree) + G (`j` is the selected
  datum's index, which is how `base3` installs `j_rc`);
* `RingClassPin.P` (definition): `P := ψ⁻¹(P_χ)`, the ring-class point in `E^{(h)}(K)`;
* `RingClassPin.exists_nP` (PROVED): for a free generator `gen` of `E^{(h)}(K)`, `P − n_P gen` is
  torsion with `n_P ≠ 0` and `v₂ n_P = j` — DERIVED from the index, no longer asked;
* `RingClassPin.toPointData` (PROVED adapter): a `CentralPointData G hdiv j vL` with this `P`,
  from the fixed multiplier `L` of (4.5) (only `v₂ L = vL` is read), a free generator with its
  free Kummer class (tex 4007–4014), and the conjugate-dual transport `c_K` (an involution,
  tex 3972–3976);
* `jrcOf_eq_of_select` (PROVED): when the genus selector picks a datum at `(h, k)`, `jrcOf` is
  that datum's index, the hypothesis `hj` of the pin for the datum's `χ`, `y`.

The choices `τ` (two embeddings) and `r` (two signs) change `P` by conjugation and sign; neither
changes the index (`Point.twoDivIndex_hom`), and the manuscript fixes them only up to "an
orientation sign" (tex 3978–3979).

Kinds: definitions, PROVED adapters; the pin is an interface input.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.Point

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Height (IsFreeGenerator)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralKummer GlobalDivisionTowers
  IsFreeLineGenerator RetainedPointData)

attribute [local instance] Nat.fact_prime_two


/-- The `χ`-eigen lattice of `E_ℓ(H_c)`. Kind: definition. -/
abbrev eigL (ℓ : ℕ) (Kc : Type) [Field Kc] [NumberField Kc] (c : ℕ) [NeZero c]
    (χ : TauCeti.GlobalNumberFields.Pic (CST.conductorOrder Kc c) →* ℂˣ) :=
  eigenLattice (Ecurve ℓ) χ

/-- The Heegner sum `P_χ`. Kind: definition. -/
abbrev hSum (ℓ : ℕ) (Kc : Type) [Field Kc] [NumberField Kc] (c : ℕ) [NeZero c]
    (χ : TauCeti.GlobalNumberFields.Pic (CST.conductorOrder Kc c) →* ℂˣ)
    (y : ((Ecurve ℓ).baseChange
      ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))).toAffine.Point) :=
  heegnerSum (Ecurve ℓ) χ y

/-- **The pin of the central point to the ring-class point** (tex 2411–2416, 3895–3986): for
genuine Kummer data `G` of `E_ℓ^{(h)}` over `K`, and the ring-class side (`K_c` imaginary
quadratic, conductor `c`, the quadratic ring class character `χ` and the Heegner point
`y ∈ E(H_c)` of a Heegner datum): the embedding `τ : K → H_c`, `r = √(τ h)`, the twist
isomorphism `ψ` onto the `χ`-eigen lattice with its coordinate formula, the Heegner sum in the
eigen lattice, its finite index, and `j` equal to it. Kind: definition (data). -/
structure RingClassPin {K : Type} [Field K] [NumberField K] [DecidableEq K] {ℓ : ℕ} {h : ℤ}
    (G : ZInQ.Contrib.RC53Assist.Calibration.GenuineKummerData K (Ecurve ℓ) h)
    (Kc : Type) [Field Kc] [NumberField Kc] (c : ℕ) [NeZero c]
    (χ : TauCeti.GlobalNumberFields.Pic (CST.conductorOrder Kc c) →* ℂˣ)
    (y : ((Ecurve ℓ).baseChange
      ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))).toAffine.Point)
    (j : ℤ) : Type where
  /-- the embedding `K → H_c` (the datum's field is `K`, tex 2404–2408) -/
  τ : K →+* ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))
  /-- a square root of `h` in `H_c` (`√h ∈ K(√h) ⊆ H_c`) -/
  r : ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))
  hr : r ^ 2 = τ (h : K)
  hr0 : r ≠ 0
  /-- the twist map `E^{(h)}(K) → E(H_c)` -/
  ψ : (centralCurve G).toAffine.Point →+ ((Ecurve ℓ).baseChange
    ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))).toAffine.Point
  /-- `ψ` is the twist map `(x, y) ↦ (τx/τh, τy/(r τh))` on every affine point -/
  hψ : ∀ (x₀ y₀ : K) (hxy : (centralCurve G).toAffine.Nonsingular x₀ y₀),
    ∃ hxy' : ((Ecurve ℓ).baseChange
        ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))).toAffine.Nonsingular
        (τ x₀ / τ (h : K)) (τ y₀ / (r * τ (h : K))),
      ψ (WeierstrassCurve.Affine.Point.some x₀ y₀ hxy) = WeierstrassCurve.Affine.Point.some _ _ hxy'
  /-- `ψ` is injective -/
  hinj : Function.Injective ψ
  /-- its image is the `χ`-eigen lattice: `E^{(h)}(K) ≃ E(H_c)^χ` -/
  himg : ∀ z, z ∈ eigL ℓ Kc c χ ↔ ∃ a, ψ a = z
  /-- the Heegner sum `P_χ` is `χ`-isotypic -/
  hmem : hSum ℓ Kc c χ y ∈ eigL ℓ Kc c χ
  /-- its index is finite (`P_χ` is not torsion) -/
  hfin : nativeIndex (Ecurve ℓ) χ y ≠ ⊤
  /-- `j` is its index (`j_rc`, tex 2416) -/
  hj : j = ((nativeIndex (Ecurve ℓ) χ y).toNat : ℤ)

/-- The index `nativeIndex` does not depend on the decidable equality of `H_c` used for the
eigen lattice and the Heegner sum. Kind: PROVED. -/
theorem nativeIndex_eq_inst {Kc : Type} [Field Kc] [NumberField Kc] {c : ℕ} [NeZero c]
    (E : WeierstrassCurve ℚ) (χ : TauCeti.GlobalNumberFields.Pic (CST.conductorOrder Kc c) →* ℂˣ)
    (y : (E.baseChange
      ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))).toAffine.Point)
    (inst : DecidableEq ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))) :
    nativeIndex E χ y = (letI := inst; twoDivIndex (eigenLattice E χ) (heegnerSum E χ y)) := by
  obtain rfl : inst = Classical.decEq _ := Subsingleton.elim _ _
  rfl

namespace RingClassPin

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {ℓ : ℕ} {h : ℤ}
  {G : ZInQ.Contrib.RC53Assist.Calibration.GenuineKummerData K (Ecurve ℓ) h}
  {Kc : Type} [Field Kc] [NumberField Kc] {c : ℕ} [NeZero c]
  {χ : TauCeti.GlobalNumberFields.Pic (CST.conductorOrder Kc c) →* ℂˣ}
  {y : ((Ecurve ℓ).baseChange
      ↥(TauCeti.ClassFieldTheory.ringClassField (CST.conductorOrder Kc c))).toAffine.Point}
  {j : ℤ}

/-- **The ring-class point in `E^{(h)}(K)`**: `ψ⁻¹(P_χ)`. Kind: definition. -/
def P (pin : RingClassPin G Kc c χ y j) : (centralCurve G).toAffine.Point :=
  ((pin.himg _).mp pin.hmem).choose

/-- `ψ P = P_χ` (and `P` is the only point with this image, `ψ` being injective). Kind:
PROVED. -/
theorem ψ_P (pin : RingClassPin G Kc c χ y j) : pin.ψ pin.P = hSum ℓ Kc c χ y :=
  ((pin.himg _).mp pin.hmem).choose_spec

/-- The index of `P` in `E^{(h)}(K)` is the index of `P_χ` in its native lattice. Kind:
PROVED. -/
theorem index_P (pin : RingClassPin G Kc c χ y j) :
    twoDivIndex (⊤ : AddSubgroup (centralCurve G).toAffine.Point) pin.P =
      nativeIndex (Ecurve ℓ) χ y := by
  have e := twoDivIndex_hom (eigL ℓ Kc c χ) pin.ψ pin.hinj pin.himg pin.P
  rw [ψ_P] at e
  rw [e.symm, nativeIndex_eq_inst (Ecurve ℓ) χ y inferInstance]

/-- **The coefficient of the ring-class point on a free generator**: `P − n_P gen` is torsion,
`n_P ≠ 0` and `v₂ n_P = j` (tex 2416, 3980–3982). Kind: PROVED. -/
theorem exists_nP (pin : RingClassPin G Kc c χ y j) {gen : (centralCurve G).toAffine.Point}
    (hgen : IsFreeGenerator gen) :
    ∃ nP : ℤ, IsOfFinAddOrder (pin.P - nP • gen) ∧ nP ≠ 0 ∧ ((padicValInt 2 nP : ℕ) : ℤ) = j := by
  obtain ⟨n, hn⟩ := hgen.2 pin.P
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply pin.hfin
    rw [← index_P pin]
    exact twoDivIndex_top_of_torsion (by simpa using hn)
  refine ⟨n, hn, hn0, ?_⟩
  have h1 := twoDivIndex_top_eq hgen hn0 hn
  rw [index_P pin] at h1
  rw [pin.hj, h1]
  rfl

/-- **The central point data with the ring-class point** (tex 3895–3986): `P` the ring-class
point, `n_P` and `v₂ n_P = j` derived; the fixed multiplier `L` of (4.5) with `v₂ L = vL`; a free
generator with free Kummer class; the conjugate-dual transport `c_K`. Kind: PROVED
(definition). -/
def toPointData (pin : RingClassPin G Kc c χ y j)
    (hdiv : GlobalDivisionTowers G.S (centralCurve G)) {vL : ℤ} (L : ℤ) (hL : L ≠ 0)
    (hvL : ((padicValInt 2 L : ℕ) : ℤ) = vL) (gen : (centralCurve G).toAffine.Point)
    (hgen : IsFreeGenerator gen)
    (hκ : IsFreeLineGenerator ℤ_[2] (centralKummer G hdiv gen))
    (cK : ↑(HomologicalComplex.homology
        (ZInQ.Contrib.RC53Assist.CalibrationIntegral.compactCentralComplex G) 1) →ₗ[ℤ_[2]]
      ↑(HomologicalComplex.homology
        (ZInQ.Contrib.RC53Assist.CalibrationIntegral.compactCentralComplex G) 1))
    (hcK : ∀ z, cK (cK z) = z) : CentralPointData G hdiv j vL where
  L := L
  hL := hL
  hvL := hvL
  P := pin.P
  gen := gen
  hgen := hgen
  nP := (pin.exists_nP hgen).choose
  hnP := (pin.exists_nP hgen).choose_spec.1
  hnP0 := (pin.exists_nP hgen).choose_spec.2.1
  hj := (pin.exists_nP hgen).choose_spec.2.2
  hκ := hκ
  cK := cK
  hcK := hcK

/-- The point of the produced data is the ring-class point. Kind: PROVED. -/
theorem toPointData_P (pin : RingClassPin G Kc c χ y j)
    (hdiv : GlobalDivisionTowers G.S (centralCurve G)) {vL : ℤ} (L : ℤ) (hL : L ≠ 0)
    (hvL : ((padicValInt 2 L : ℕ) : ℤ) = vL) (gen : (centralCurve G).toAffine.Point)
    (hgen : IsFreeGenerator gen) (hκ : IsFreeLineGenerator ℤ_[2] (centralKummer G hdiv gen))
    (cK) (hcK) :
    (pin.toPointData hdiv L hL hvL gen hgen hκ cK hcK).P = pin.P := rfl

end RingClassPin

/-- **`j_rc` of the selected datum** (tex 2411–2416): when the genus selector picks the datum
`dat` at `(h, k)`, `jrcOf` is `dat`'s index, which is `nativeIndex E dat.χ dat.y` (the
hypothesis `hj` of a pin for `dat.χ`, `dat.y`). Kind: PROVED. -/
theorem jrcOf_eq_of_select {E : WeierstrassCurve ℚ}
    {f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (CongruenceSubgroup.Gamma0 (CST.newformLevel E))) 2} {Lat : PeriodPair} {κ : ℂ}
    (selR : (h k : ℤ) → Option (HeegnerDatum E f Lat κ k h.natAbs h)) (h k : ℤ)
    (dat : HeegnerDatum E f Lat κ k h.natAbs h) (hsel : selR h k = some dat) :
    jrcOf E f Lat κ selR h k = ((dat.index).toNat : ℤ) := by
  simp [jrcOf, hsel]

end ZInQ.Contrib.OneProof.Ms7E5.Point
