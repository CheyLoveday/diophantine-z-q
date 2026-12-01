import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalFam
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalX3

/-! # E9 global chain: X3 instantiated with the engine

For descents `D k : E9Desc M ((concS E χ hχ).mod (k + 1))` of the cone's coefficient levels, with
transitions and `cycLevel (k + 1)`-actions lifted to morphisms of descents (`tD`, `actN` / `aD`),
the engine gives the level equivalences

  `φ k := (e9Cmp hB (D k)).symm : Ext^q_{G_S}(ℤ, (D k).N) ≃+ (T.E (k + 1)).Hf q`

(`T = katoK16LamTower ℚ M (conc_hc E χ hχ)`; `(katoKOSheaf M).obj ((concS …).mod n)` is `concX … n` by `rfl`),
compatible with the transitions and the actions by `e9Cmp_natural`. Lane (a)'s `e9Eps1` / `e9Eps2` and
`e9EpsAtPrime1` / `e9EpsAtPrime2` then give ε₁, ε₂ at the Iwasawa level and into `Mfull` / `H2full`.

* `e9XTA`, `e9XAct`: the transitions and actions on `Ext^q(ℤ, (D k).N)`;
* `e9XPhi`, `e9XPhi_t`, `e9XPhi_a`: the level equivalences and their compatibilities;
* `e9XCast1`, `e9XCast2`: the engine's domain at `(concS …).mod (k + 1)` is the cone tower's level (identity);
* `e9XEps1`, `e9XEps2` (Iwasawa level) and `e9XEpsAtPrime1`, `e9XEpsAtPrime2` (into `Mfull` / `H2full`).
These four definitions carry a declaration-local recursion-depth option (the defeq check of the action
compatibility against the binder of lane (a)'s `e9Eps1` / `e9Eps2` needs depth above the default).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53

open scoped TensorProduct

variable {M : ℕ} [NeZero M] {q : ℕ}
  (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N q)
  {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (tAm : ∀ k, A (k + 1) ⟶ A k)
  (actAm : ∀ k, cycLevel (k + 1) →+* End (A k))
  (D : ∀ k, E9Desc M (A k))
  (tD : ∀ k, E9DescHom (D (k + 1)) (D k) (tAm k))
  (actN : ∀ k, cycLevel (k + 1) →+* End (D k).N)
  (aD : ∀ k r, E9DescHom (D k) (D k) (actAm k r).asHom)
  (haD : ∀ k r, (aD k r).fN = (actN k r).asHom)
  (hact : ∀ k (r : cycLevel (k + 2)),
    (actN (k + 1) r).asHom ≫ (tD k).fN = (tD k).fN ≫ (actN k (cycTransition (k + 1) r)).asHom)

/-- The transitions on `Ext^q(ℤ, (D k).N)`: composition with `tD`. -/
def e9XTA (k : ℕ) :
    Ext (trivialZS (GS (k16S M))) (D (k + 1)).N q →+ Ext (trivialZS (GS (k16S M))) (D k).N q where
  toFun a := a.comp (Ext.mk₀ (tD k).fN) (add_zero q)
  map_zero' := Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Ext.add_comp _ _ _ _

/-- The `cycLevel (k + 1)`-action on `Ext^q(ℤ, (D k).N)`: composition with `actN`. -/
def e9XAct (k : ℕ) : cycLevel (k + 1) →+* AddMonoid.End (Ext (trivialZS (GS (k16S M))) (D k).N q) where
  toFun r :=
    { toFun := fun a => a.comp (Ext.mk₀ (actN k r).asHom) (add_zero q)
      map_zero' := Ext.zero_comp _ _ _ _ _
      map_add' := fun a b => Ext.add_comp _ _ _ _ }
  map_one' := by
    ext a
    change a.comp (Ext.mk₀ (actN k 1).asHom) (add_zero q) = a
    rw [map_one, End.one_asHom, Ext.comp_mk₀_id]
  map_mul' r s := by
    ext a
    change a.comp (Ext.mk₀ (actN k (r * s)).asHom) (add_zero q) =
      (a.comp (Ext.mk₀ (actN k s).asHom) (add_zero q)).comp (Ext.mk₀ (actN k r).asHom) (add_zero q)
    rw [map_mul, End.mul_asHom, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  map_zero' := by
    ext a
    change a.comp (Ext.mk₀ (actN k 0).asHom) (add_zero q) = 0
    rw [map_zero]
    change a.comp (Ext.mk₀ (0 : (D k).N ⟶ (D k).N)) (add_zero q) = 0
    rw [Ext.mk₀_zero, Ext.comp_zero]
  map_add' r s := by
    ext a
    change a.comp (Ext.mk₀ (actN k (r + s)).asHom) (add_zero q) =
      a.comp (Ext.mk₀ (actN k r).asHom) (add_zero q) + a.comp (Ext.mk₀ (actN k s).asHom) (add_zero q)
    rw [map_add]
    change a.comp (Ext.mk₀ ((actN k r).asHom + (actN k s).asHom)) (add_zero q) = _
    rw [Ext.mk₀_add, Ext.comp_add]

omit [NeZero M] in
include hact in
theorem e9XHAct (k : ℕ) (r : cycLevel (k + 2)) (a : Ext (trivialZS (GS (k16S M))) (D (k + 1)).N q) :
    e9XTA tAm D tD k (e9XAct D actN (k + 1) r a) =
      e9XAct D actN k (cycTransition (k + 1) r) (e9XTA tAm D tD k a) := by
  change (a.comp (Ext.mk₀ (actN (k + 1) r).asHom) (add_zero q)).comp (Ext.mk₀ (tD k).fN) (add_zero q) =
    (a.comp (Ext.mk₀ (tD k).fN) (add_zero q)).comp (Ext.mk₀ (actN k (cycTransition (k + 1) r)).asHom)
      (add_zero q)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, hact k r]

/-- **The level equivalences**: the inverse of the engine. -/
def e9XPhi (k : ℕ) : Ext (trivialZS (GS (k16S M))) (D k).N q ≃+
    (katoK16HqU ℚ M q).obj ((katoKOSheaf M).obj (A k)) :=
  (e9Cmp hB (D k)).symm

theorem e9Cmp_e9XPhi (k : ℕ) (a : Ext (trivialZS (GS (k16S M))) (D k).N q) :
    e9Cmp hB (D k) (e9XPhi hB D k a) = a := by
  unfold e9XPhi
  exact AddEquiv.apply_symm_apply _ _

/-- **Compatibility with the transitions.** -/
theorem e9XPhi_t (k : ℕ) (a : Ext (trivialZS (GS (k16S M))) (D (k + 1)).N q) :
    e9XPhi hB D k (e9XTA tAm D tD k a) =
      ((katoK16HqU ℚ M q).map ((katoKOSheaf M).map (tAm k))).hom
        (e9XPhi hB D (k + 1) a) := by
  apply (e9Cmp hB (D k)).injective
  rw [e9Cmp_e9XPhi, e9Cmp_natural hB (tD k), e9Cmp_e9XPhi]
  rfl

include haD in
/-- **Compatibility with the actions.** -/
theorem e9XPhi_a (k : ℕ) (r : cycLevel (k + 1)) (a : Ext (trivialZS (GS (k16S M))) (D k).N q) :
    e9XPhi hB D k (e9XAct D actN k r a) =
      ((katoK16HqU ℚ M q).map ((katoKOSheaf M).map (actAm k r).asHom)).hom
        (e9XPhi hB D k a) := by
  apply (e9Cmp hB (D k)).injective
  rw [e9Cmp_e9XPhi, e9Cmp_natural hB (aD k r), e9Cmp_e9XPhi, haD]
  rfl

/-- The `q`-th level `Ext^q_{G_S}(ℤ, (D k).N)` of a tower of descents. -/
abbrev e9XLevA (q : ℕ) (D : ∀ k, E9Desc M (A k)) (k : ℕ) : Type 1 :=
  Ext (trivialZS (GS (k16S M))) (D k).N q

section Cone

variable (hB1 : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
  (hB2 : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 2)
  (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
  (DX : ∀ k, E9Desc M ((concS E χ hχ).mod (k + 1)))
  (tDX : ∀ k, E9DescHom (DX (k + 1)) (DX k) ((concS E χ hχ).trans (k + 1)))
  (actNX : ∀ k, cycLevel (k + 1) →+* End (DX k).N)
  (aDX : ∀ k r, E9DescHom (DX k) (DX k) ((concS E χ hχ).act (k + 1) r).asHom)
  (haDX : ∀ k r, (aDX k r).fN = (actNX k r).asHom)
  (hactX : ∀ k (r : cycLevel (k + 2)),
    (actNX (k + 1) r).asHom ≫ (tDX k).fN = (tDX k).fN ≫ (actNX k (cycTransition (k + 1) r)).asHom)

/-- The engine's domain at `(concS …).mod (k + 1)` is the cone tower's `Hf1` level (the identity). -/
def e9XCast1 (k : ℕ) :
    (katoK16HqU ℚ M 1).obj ((katoKOSheaf M).obj ((concS E χ hχ).mod (k + 1))) ≃+
      ((katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ)).E (k + 1)).Hf1 :=
  AddEquiv.refl _

/-- The cast intertwines the coefficient transitions with the cone tower's transitions. -/
theorem e9XCast1_t (k : ℕ)
    (y : (katoK16HqU ℚ M 1).obj ((katoKOSheaf M).obj ((concS E χ hχ).mod (k + 1 + 1)))) :
    e9XCast1 E χ hχ k (((katoK16HqU ℚ M 1).map ((katoKOSheaf M).map ((concS E χ hχ).trans (k + 1)))).hom y) =
      (katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ)).pHf1 (k + 1) (e9XCast1 E χ hχ (k + 1) y) := rfl

/-- The cast intertwines the coefficient actions with the cone tower's `cycIwasawaRing`-action. -/
theorem e9XCast1_a (k : ℕ) (l : cycIwasawaRing)
    (y : (katoK16HqU ℚ M 1).obj ((katoKOSheaf M).obj ((concS E χ hχ).mod (k + 1)))) :
    e9XCast1 E χ hχ k (((katoK16HqU ℚ M 1).map ((katoKOSheaf M).map
        ((concS E χ hχ).act (k + 1) (seqRingLimProj cycTransition (k + 1) l)).asHom)).hom y) =
      l • e9XCast1 E χ hχ k y := rfl

/-- The level equivalences with values in the cone tower's `Hf1`. -/
def e9XPhi1 (k : ℕ) :
    e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 1 DX k ≃+ ((katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ)).E (k + 1)).Hf1 :=
  (e9XPhi (A := fun k => (concS E χ hχ).mod (k + 1)) hB1 DX k).trans (e9XCast1 E χ hχ k)

theorem e9XPhi1_apply (k : ℕ) (a : e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 1 DX k) :
    e9XPhi1 hB1 E χ hχ DX k a = e9XCast1 E χ hχ k (e9XPhi (A := fun k => (concS E χ hχ).mod (k + 1)) hB1 DX k a) := rfl

/-- `e9XPhi1` is compatible with the transitions. -/
theorem e9XPhi1_t (k : ℕ) (a : e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 1 DX (k + 1)) :
    e9XPhi1 hB1 E χ hχ DX k (e9XTA (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 1) (fun k => (concS E χ hχ).trans (k + 1)) DX tDX k a) =
      (katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ)).pHf1 (k + 1) (e9XPhi1 hB1 E χ hχ DX (k + 1) a) :=
  ((e9XPhi1_apply hB1 E χ hχ DX k _).trans (congrArg (e9XCast1 E χ hχ k)
    (e9XPhi_t (A := fun k => (concS E χ hχ).mod (k + 1)) hB1 (fun k => (concS E χ hχ).trans (k + 1)) DX tDX k a))).trans
    (e9XCast1_t E χ hχ k (e9XPhi (A := fun k => (concS E χ hχ).mod (k + 1)) hB1 DX (k + 1) a))

include haDX in
/-- `e9XPhi1` is `cycIwasawaRing`-equivariant. -/
theorem e9XPhi1_a (k : ℕ) (l : cycIwasawaRing) (a : e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 1 DX k) :
    e9XPhi1 hB1 E χ hχ DX k
        (e9XAct (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 1) DX actNX k (seqRingLimProj cycTransition (k + 1) l) a) =
      l • e9XPhi1 hB1 E χ hχ DX k a :=
  ((e9XPhi1_apply hB1 E χ hχ DX k _).trans (congrArg (e9XCast1 E χ hχ k)
    (e9XPhi_a (A := fun k => (concS E χ hχ).mod (k + 1)) hB1 (fun k => (concS E χ hχ).act (k + 1)) DX actNX aDX haDX k
      (seqRingLimProj cycTransition (k + 1) l) a))).trans
    (e9XCast1_a E χ hχ k l (e9XPhi (A := fun k => (concS E χ hχ).mod (k + 1)) hB1 DX k a))

-- The defeq check of the action-compatibility argument against `e9Eps1`'s binder needs depth > 512.
set_option maxRecDepth 1000 in
/-- **ε₁ at the Iwasawa level**: `lim_k Ext¹_{G_S}(ℤ, (DX k).N) ≃ₗ[cycIwasawaRing] limHf1` of the cone's
tower `katoK16LamTower ℚ M (conc_hc E χ hχ)`. -/
def e9XEps1 :=
  e9Eps1 (A := e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 1 DX)
    (e9XTA (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 1) (fun k => (concS E χ hχ).trans (k + 1)) DX tDX)
    (e9XAct (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 1) DX actNX)
    (e9XHAct (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 1) (fun k => (concS E χ hχ).trans (k + 1)) DX tDX actNX hactX)
    (katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ))
    (e9XPhi1 hB1 E χ hχ DX) (e9XPhi1_t hB1 E χ hχ DX tDX) (e9XPhi1_a hB1 E χ hχ DX actNX aDX haDX)

/-- The engine's domain at `(concS …).mod (k + 1)` is the cone tower's `Hf2` level (the identity). -/
def e9XCast2 (k : ℕ) :
    (katoK16HqU ℚ M 2).obj ((katoKOSheaf M).obj ((concS E χ hχ).mod (k + 1))) ≃+
      ((katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ)).E (k + 1)).Hf2 :=
  AddEquiv.refl _

/-- The cast intertwines the coefficient transitions with the cone tower's transitions. -/
theorem e9XCast2_t (k : ℕ)
    (y : (katoK16HqU ℚ M 2).obj ((katoKOSheaf M).obj ((concS E χ hχ).mod (k + 1 + 1)))) :
    e9XCast2 E χ hχ k (((katoK16HqU ℚ M 2).map ((katoKOSheaf M).map ((concS E χ hχ).trans (k + 1)))).hom y) =
      (katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ)).pHf2 (k + 1) (e9XCast2 E χ hχ (k + 1) y) := rfl

/-- The cast intertwines the coefficient actions with the cone tower's `cycIwasawaRing`-action. -/
theorem e9XCast2_a (k : ℕ) (l : cycIwasawaRing)
    (y : (katoK16HqU ℚ M 2).obj ((katoKOSheaf M).obj ((concS E χ hχ).mod (k + 1)))) :
    e9XCast2 E χ hχ k (((katoK16HqU ℚ M 2).map ((katoKOSheaf M).map
        ((concS E χ hχ).act (k + 1) (seqRingLimProj cycTransition (k + 1) l)).asHom)).hom y) =
      l • e9XCast2 E χ hχ k y := rfl

/-- The level equivalences with values in the cone tower's `Hf2`. -/
def e9XPhi2 (k : ℕ) :
    e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 2 DX k ≃+ ((katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ)).E (k + 1)).Hf2 :=
  (e9XPhi (A := fun k => (concS E χ hχ).mod (k + 1)) hB2 DX k).trans (e9XCast2 E χ hχ k)

theorem e9XPhi2_apply (k : ℕ) (a : e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 2 DX k) :
    e9XPhi2 hB2 E χ hχ DX k a = e9XCast2 E χ hχ k (e9XPhi (A := fun k => (concS E χ hχ).mod (k + 1)) hB2 DX k a) := rfl

/-- `e9XPhi2` is compatible with the transitions. -/
theorem e9XPhi2_t (k : ℕ) (a : e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 2 DX (k + 1)) :
    e9XPhi2 hB2 E χ hχ DX k (e9XTA (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 2) (fun k => (concS E χ hχ).trans (k + 1)) DX tDX k a) =
      (katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ)).pHf2 (k + 1) (e9XPhi2 hB2 E χ hχ DX (k + 1) a) :=
  ((e9XPhi2_apply hB2 E χ hχ DX k _).trans (congrArg (e9XCast2 E χ hχ k)
    (e9XPhi_t (A := fun k => (concS E χ hχ).mod (k + 1)) hB2 (fun k => (concS E χ hχ).trans (k + 1)) DX tDX k a))).trans
    (e9XCast2_t E χ hχ k (e9XPhi (A := fun k => (concS E χ hχ).mod (k + 1)) hB2 DX (k + 1) a))

include haDX in
/-- `e9XPhi2` is `cycIwasawaRing`-equivariant. -/
theorem e9XPhi2_a (k : ℕ) (l : cycIwasawaRing) (a : e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 2 DX k) :
    e9XPhi2 hB2 E χ hχ DX k
        (e9XAct (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 2) DX actNX k (seqRingLimProj cycTransition (k + 1) l) a) =
      l • e9XPhi2 hB2 E χ hχ DX k a :=
  ((e9XPhi2_apply hB2 E χ hχ DX k _).trans (congrArg (e9XCast2 E χ hχ k)
    (e9XPhi_a (A := fun k => (concS E χ hχ).mod (k + 1)) hB2 (fun k => (concS E χ hχ).act (k + 1)) DX actNX aDX haDX k
      (seqRingLimProj cycTransition (k + 1) l) a))).trans
    (e9XCast2_a E χ hχ k l (e9XPhi (A := fun k => (concS E χ hχ).mod (k + 1)) hB2 DX k a))

-- The defeq check of the action-compatibility argument against `e9Eps2`'s binder needs depth > 512.
set_option maxRecDepth 1000 in
/-- **ε₂ at the Iwasawa level**: `lim_k Ext²_{G_S}(ℤ, (DX k).N) ≃ₗ[cycIwasawaRing] limHf2` of the cone's
tower `katoK16LamTower ℚ M (conc_hc E χ hχ)`. -/
def e9XEps2 :=
  e9Eps2 (A := e9XLevA (A := fun k => (concS E χ hχ).mod (k + 1)) 2 DX)
    (e9XTA (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 2) (fun k => (concS E χ hχ).trans (k + 1)) DX tDX)
    (e9XAct (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 2) DX actNX)
    (e9XHAct (A := fun k => (concS E χ hχ).mod (k + 1)) (q := 2) (fun k => (concS E χ hχ).trans (k + 1)) DX tDX actNX hactX)
    (katoK16LamTower ℚ M (conc_hc (M := M) E χ hχ))
    (e9XPhi2 hB2 E χ hχ DX) (e9XPhi2_t hB2 E χ hχ DX tDX) (e9XPhi2_a hB2 E χ hχ DX actNX aDX haDX)

end Cone

section AtPrime

variable {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime] [NeZero (ellFamilyM ℓ fam)]
  (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
    EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
  (hB2 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
    EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 2)
  (DX : ∀ k, E9Desc (ellFamilyM ℓ fam) ((concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)))
  (tDX : ∀ k, E9DescHom (DX (k + 1)) (DX k) ((concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).trans (k + 1)))
  (actNX : ∀ k, cycLevel (k + 1) →+* End (DX k).N)
  (aDX : ∀ k r, E9DescHom (DX k) (DX k) ((concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).act (k + 1) r).asHom)
  (haDX : ∀ k r, (aDX k r).fN = (actNX k r).asHom)
  (hactX : ∀ k (r : cycLevel (k + 2)),
    (actNX (k + 1) r).asHom ≫ (tDX k).fN = (tDX k).fN ≫ (actNX k (cycTransition (k + 1) r)).asHom)

-- The defeq check of the action-compatibility argument against the binder needs depth > 512.
set_option maxRecDepth 1000 in
/-- **ε₁ at `𝔭`**: `A_𝔭 ⊗ lim_k Ext¹_{G_S}(ℤ, (DX k).N) ≃ₗ[A_𝔭] (katoK16EllConeData ℓ hℓ fam x 𝔭).Mfull`. -/
def e9XEpsAtPrime1 :=
  e9EpsAtPrime1 (A := e9XLevA (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) 1 DX)
    (e9XTA (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 1) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).trans (k + 1)) DX tDX)
    (e9XAct (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 1) DX actNX)
    (e9XHAct (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 1) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).trans (k + 1)) DX tDX actNX hactX)
    ℓ hℓ fam x 𝔭
    (e9XPhi1 hB1 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) DX) (e9XPhi1_t hB1 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) DX tDX)
    (e9XPhi1_a hB1 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) DX actNX aDX haDX)

-- The defeq check of the action-compatibility argument against the binder needs depth > 512.
set_option maxRecDepth 1000 in
/-- **ε₂ at `𝔭`**: `A_𝔭 ⊗ lim_k Ext²_{G_S}(ℤ, (DX k).N) ≃ₗ[A_𝔭] (katoK16EllConeData ℓ hℓ fam x 𝔭).H2full`. -/
def e9XEpsAtPrime2 :=
  e9EpsAtPrime2 (A := e9XLevA (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) 2 DX)
    (e9XTA (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 2) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).trans (k + 1)) DX tDX)
    (e9XAct (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 2) DX actNX)
    (e9XHAct (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 2) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)).trans (k + 1)) DX tDX actNX hactX)
    ℓ hℓ fam x 𝔭
    (e9XPhi2 hB2 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) DX) (e9XPhi2_t hB2 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) DX tDX)
    (e9XPhi2_a hB2 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) DX actNX aDX haDX)

end AtPrime

end ZInQ.Manuscript.RC.Even.AppE
