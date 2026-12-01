import ZInQKernel.Contrib.OneProof.Ms7E5.Book

/-!
# Lane E5: Milne's local duality in its printed "up to sign" form

Manuscript `diophantine_zq.tex`, tex 4005–4018 (local duality for the Kummer complexes). The book
statement `Wiring.CalibrationBookProps.milneLocalDuality` is `DerivedKummer.MilneLocalDualityPrint`:
for every elliptic curve `B` over a non-archimedean local field of characteristic zero there is a
`MilneCompatiblePairings B`, i.e. a perfect pairing `D : B(F) × H¹(F, B) → ℚ/ℤ` (the two
isomorphisms of Milne, ADT I.3.4) with the EXACT compatibility
`⟨κ_n(p), y⟩_{e_n} = D(p, π_n y)` with the Weil-cup pairing on `H¹(F, B[n])`.

Milne's Remark I.3.5 (p. 44) states only that the pairings "agree with those in (3.4) (up to
sign)". Here:

* `negData` (definition, PROVED fields): the negative of a perfect pairing is perfect;
* `MilneCompatiblePairingsUpToSign B` (Prop): a perfect pairing `D` and a sign `ε = ±1`, the same
  for every `n`, `p`, `y`, with `⟨κ_n(p), y⟩ = ε · D(p, π_n y)` — the printed form;
* `MilneLocalDualityPrintUpToSign` (PRINT + GLUE, Milne I.3.4 with Remark 3.5, as the tree's leaf
  but with the sign);
* **`milneLocalDualityPrint_of_upToSign`** (PROVED): the tree's exact form follows (take
  `ε • D`): the pairing is existential data, so a uniform sign is absorbed and does not matter
  for any consumer;
* `CalibrationBookPropsS`, `CalibrationBookPropsS.toBook` (PROVED): the book statements with this
  field in the up-to-sign form and the two duality fields re-cited to Milne I.4.10(a)–(c).

Kinds: definitions and PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7E5.Duality

open ZInQ.Contrib.RC53Assist.DerivedKummer

variable {P C : Type*} [AddCommGroup P] [AddCommGroup C]

theorem neg_flip_apply (f : P →+ C →+ RationalCircle) (c : C) :
    (-f).flip c = -(f.flip c) := by
  ext p; rfl

/-- **The negative of a perfect pairing is perfect.** Kind: definition (PROVED fields). -/
def negData (D : TateDualityData P C) : TateDualityData P C where
  pairing := -D.pairing
  perfect_left := by
    have : ⇑(-D.pairing) = (Equiv.neg (C →+ RationalCircle)) ∘ ⇑D.pairing := by
      funext p; rfl
    rw [this]
    exact (Equiv.neg _).bijective.comp D.perfect_left
  finite_right := fun c => by
    rw [neg_flip_apply]
    exact neg_mem (D.finite_right c)
  perfect_right := by
    have h : ⇑((-D.pairing).flip.codRestrict (finiteCharacters P) (fun c => by
        rw [neg_flip_apply]; exact neg_mem (D.finite_right c))) =
        (Equiv.neg (finiteCharacters P)) ∘
          ⇑(D.pairing.flip.codRestrict (finiteCharacters P) D.finite_right) := by
      funext c
      apply Subtype.ext
      change (-D.pairing).flip c = -(D.pairing.flip c)
      exact neg_flip_apply _ c
    rw [h]
    exact (Equiv.neg _).bijective.comp D.perfect_right

theorem negData_pairing (D : TateDualityData P C) (p : P) (c : C) :
    (negData D).pairing p c = -(D.pairing p c) := rfl

/-- **Milne's compatible pairings, up to a uniform sign** (Milne, ADT I.3.4 with Remark I.3.5,
p. 44: "these pairings agree with those in (3.4) (up to sign)"). Kind: definition (a
proposition). -/
def MilneCompatiblePairingsUpToSign {F : Type} [Field F] [DecidableEq F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (B : WeierstrassCurve F) [B.IsElliptic] :
    Prop :=
  ∃ D : TateDualityData B.toAffine.Point
      (TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup F) B.PointCoeff),
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (n : ℕ) (hn : IsUnit (n : F)) (p : B.toAffine.Point)
        (y : TauCeti.ContCohomology.H1 (TauCeti.AbsoluteGaloisGroup F) (B.TorsionCoeff n)),
        ZInQ.Contrib.CloudB3RC53.Duality.localTatePairing B n hn (B.kummerMap n hn p) y =
          ε • D.pairing p (ZInQ.Contrib.CloudB3RC53.Duality.kummerProj B n y)

/-- **PRINT + GLUE (Milne, ADT, 2nd ed., I.3.4, p. 43, with the diagram of the proof of I.3.2,
p. 42, and Remark I.3.5, p. 44), in the printed "up to sign" form.** Kind: definition (a
proposition). -/
def MilneLocalDualityPrintUpToSign : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (B : WeierstrassCurve F) [B.IsElliptic],
    MilneCompatiblePairingsUpToSign B

/-- **The exact form from the up-to-sign form**: the sign is absorbed into the pairing. Kind:
PROVED. -/
theorem milneCompatiblePairings_of_upToSign {F : Type} [Field F] [DecidableEq F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {B : WeierstrassCurve F} [B.IsElliptic]
    (h : MilneCompatiblePairingsUpToSign B) : Nonempty (MilneCompatiblePairings B) := by
  obtain ⟨D, ε, hε, hD⟩ := h
  rcases hε with rfl | rfl
  · exact ⟨{ duality := D, adjoint := fun n hn p y => by rw [hD n hn p y, one_smul] }⟩
  · refine ⟨{ duality := negData D, adjoint := fun n hn p y => ?_ }⟩
    rw [hD n hn p y, negData_pairing, neg_one_zsmul]

/-- **The tree's local duality leaf from the printed up-to-sign form.** Kind: PROVED. -/
theorem milneLocalDualityPrint_of_upToSign (h : MilneLocalDualityPrintUpToSign) :
    MilneLocalDualityPrint := fun F _ _ _ _ _ _ B _ => milneCompatiblePairings_of_upToSign (h F B)

/-- **The book statements with the local duality in its printed up-to-sign form** and the two
global duality fields re-cited to Milne I.4.10(a)–(c). Kind: definition. -/
structure CalibrationBookPropsS : Prop where
  milneLocalDuality : MilneLocalDualityPrintUpToSign
  milneFiniteLocalDuality : MilneFiniteLocalDualityPrint
  milneFiniteDegreeBound :
    ZInQ.Contrib.RC53Assist.DerivedKummerActual.FiniteLocalDegreeBound.MilneFiniteDegreeBoundPrint
  milneLocalFiniteness : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness
  milneGlobalFiniteness : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness
  milneGlobalDimensionTwo : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo
  milneLocalDimensionTwo : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo
  compactLocality : Book.MilneCompactLocalityPrint
  globalDuality : Book.MilneGlobalDualityPrint

/-- The tree's book statements from these. Kind: PROVED. -/
theorem CalibrationBookPropsS.toBook (B : CalibrationBookPropsS) :
    ZInQ.Manuscript.RC.Wiring.CalibrationBookProps :=
  Book.CalibrationBookPropsM.toBook
    ⟨milneLocalDualityPrint_of_upToSign B.milneLocalDuality, B.milneFiniteLocalDuality,
      B.milneFiniteDegreeBound, B.milneLocalFiniteness, B.milneGlobalFiniteness,
      B.milneGlobalDimensionTwo, B.milneLocalDimensionTwo, B.compactLocality, B.globalDuality⟩

end ZInQ.Contrib.OneProof.Ms7E5.Duality
