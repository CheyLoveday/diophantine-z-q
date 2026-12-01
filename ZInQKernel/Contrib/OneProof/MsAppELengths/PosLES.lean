import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralCalibration
import ZInQKernel.Contrib.OneProof.MsAppELengths.HomologyCompare

/-!
# The long exact sequence of the positive cone at a finite level

Manuscript App. E, tex 7466–7484, 7553–7559 and 7734–7741: "the long exact sequence of the
positive cone". For a finite discrete `G_{ℚ,S}`-module `M`, the positive complex
`C⁺ = Cone(C(G_{ℚ,S}, M) → C(ℝ, M))[−1]` sits in the short exact sequence `posSES`
(`posSES_shortExact`, Nekovář 6.1.3)
`0 → X₁ → C⁺ → X₃ → 0`, `X₁ = Cone(0 → C(ℝ, M))[−1]`, `X₃ = C(G_{ℚ,S}, M)`,
of `ℤ`-indexed complexes. This file identifies Mathlib's homology long exact sequence of
`posSES` with the sequence
`⋯ → H^q(C⁺) → H^q(G_{ℚ,S}, M) --res_∞--> H^q(ℝ, M) → H^{q+1}(C⁺) → ⋯`
of the genuine continuous cohomology groups (`contCohomology`), with the genuine restriction
`realRes` to the real place:

* `globHomIso q : H^q(G_{ℚ,S}, M) ≅ H^q(X₃)` and `realHomIso q : H^q(ℝ, M) ≅ H^{q+1}(X₁)`
  (comparison of the `ℕ`-indexed cochain complexes with their extensions to `ℤ`);
* `delta_eq` — the connecting map of `posSES` is the real restriction up to the sign `(−1)^q`;
  PROVED from Mathlib's `ShortComplex.ShortExact.δ_apply`;
* `gH`, `rH = realRes`, `iH` and the three exactness statements `exact_gH_rH`,
  `exact_rH_iH`, `exact_iH_gH`; PROVED.

Kinds: definitions and PROVED.
-/

open CategoryTheory Limits HomologicalComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.AppEK1
open NumberField IsDedekindDomain

noncomputable section
namespace ZInQ.Manuscript.MsAppELengths

/-- Transport along an equality of degrees in the extension by zero. -/
def castNat (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) {a b : ℤ} (h : a = b) :
    natX K a →ₗ[ℤ] natX K b := h ▸ LinearMap.id

theorem castNat_rfl (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (a : ℤ) (x : natX K a) :
    castNat K (rfl : a = a) x = x := rfl

theorem castNat_castNat (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) {a b : ℤ} (h : a = b)
    (h' : b = a) (x : natX K a) : castNat K h' (castNat K h x) = x := by
  subst h; rfl

theorem natD_castNat (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) {a b a' b' : ℤ} (h : a = b)
    (h' : a' = b') (ha : a + 1 = a') (hb : b + 1 = b') (x : natX K a) :
    natD K b b' hb (castNat K h x) = castNat K h' (natD K a a' ha x) := by
  subst h h'; rfl

theorem toCC_d_apply (A : GCx ℤ) (i j : ℤ) (h : i + 1 = j) (x : A.X i) :
    (A.toCC.d i j).hom x = A.d i j h x := by
  subst h; simp [GCx.toCC]; rfl

/-- The shift-by-one embedding `n ↦ n + 1` of `up ℕ` into `up ℤ`. -/
def embUp1 : ComplexShape.Embedding (ComplexShape.up ℕ) (ComplexShape.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n => (n : ℤ) + 1)
    (fun a b h => by simpa using h) (fun a b => by simp; omega)

@[simp] theorem embUp1_f (n : ℕ) : embUp1.f n = (n : ℤ) + 1 := rfl

instance : embUp1.IsRelIff where
  rel' a b h := by
    change (a : ℤ) + 1 + 1 = (b : ℤ) + 1 at h
    change a + 1 = b
    omega

section
variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))
  (M : Type) [AddCommGroup M] [DistribMulAction (GKS ℚ S) M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (GKS ℚ S) M]

/-- The Selmer data of the positive complex. -/
abbrev PD : SelData ℤ := posData ℤ S M
/-- `C(G_{ℚ,S}, M)`. -/
abbrev KG := contCochains ℤ (GKS ℚ S) M
/-- `C(ℝ, M)`. -/
abbrev KR := contCochains ℤ GR (ResMod (realLocMap S) M)

instance (j : ℤ) : Unique ((PD S M).U.X j) :=
  inferInstanceAs (Unique (Unit → PUnit))

theorem smul_castNat_twice (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) {a b : ℤ}
    (h : a = b) (h' : b = a) (y : natX K a) :
    ((-1 : ℤ) ^ n) • castNat K h' (((-1 : ℤ) ^ n) • castNat K h y) = y := by
  rw [map_zsmul, castNat_castNat, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The underlying `Unit`-indexed family of an element of `X₁^j`. -/
abbrev locSnd {j : ℤ} (c : (locCx (PD S M)).X j) : natX (KR S M) (j - 1) :=
  (show ((PD S M).U.X j) × (Unit → natX (KR S M) (j - 1)) from c).2 ()

/-- `X₁^{n+1} ≅ K_ℝ^n`, `(u, x) ↦ (−1)^n x`. -/
def locRealAdd (n : ℕ) : ((locCx (PD S M)).X ((n : ℤ) + 1)) ≃+ (KR S M).X n where
  toFun c := ((-1 : ℤ) ^ n) • castNat (KR S M) (by omega : (n : ℤ) + 1 - 1 = n) (locSnd S M c)
  invFun x := show ((PD S M).U.X ((n : ℤ) + 1)) × (Unit → natX (KR S M) ((n : ℤ) + 1 - 1)) from
    (default, fun _ => ((-1 : ℤ) ^ n) • castNat (KR S M) (by omega : (n : ℤ) = n + 1 - 1)
      (show natX (KR S M) (n : ℤ) from x))
  left_inv c := by
    refine Prod.ext (Subsingleton.elim _ _) (funext fun v => ?_)
    exact smul_castNat_twice (KR S M) n _ _ _
  right_inv x := smul_castNat_twice (KR S M) n _ _ _
  map_add' c d := by
    change ((-1 : ℤ) ^ n) • castNat (KR S M) _ (locSnd S M c + locSnd S M d) = _
    rw [LinearMap.map_add]
    exact smul_add _ _ _

/-- The differential of `X₁` on the second component: `(u, x) ↦ −dx`. -/
theorem locSnd_d (j : ℤ) (c : (locCx (PD S M)).X j) :
    locSnd S M ((locCx (PD S M)).d j (j + 1) rfl c) =
      -natD (KR S M) (j - 1) (j + 1 - 1) (by omega) (locSnd S M c) := by
  change -((PD S M).ι.f j (j + 1 - 1) _ _ ()) - _ = _
  have : (PD S M).ι.f j (j + 1 - 1) (by omega)
      (show ((PD S M).U.X j) × (Unit → natX (KR S M) (j - 1)) from c).1 = 0 := by
    funext v; rfl
  rw [this]
  change -(0 : natX (KR S M) (j + 1 - 1)) - _ = _
  rw [neg_zero]
  exact zero_sub _

theorem locRealAdd_apply (n : ℕ) (c : (locCx (PD S M)).X ((n : ℤ) + 1)) :
    (locRealAdd S M n c : natX (KR S M) (n : ℤ)) = ((-1 : ℤ) ^ n) •
      castNat (KR S M) (a := (n : ℤ) + 1 - 1) (b := (n : ℤ)) (by omega) (locSnd S M c) := rfl

theorem sign_castNat_natD (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) {a b a' b' : ℤ}
    (h : a = b) (h' : a' = b') (ha : a + 1 = a') (hb : b + 1 = b') (y : natX K a) :
    ((-1 : ℤ) ^ (n + 1)) • castNat K h' (-(natD K a a' ha y)) =
      ((-1 : ℤ) ^ n) • natD K b b' hb (castNat K h y) := by
  rw [natD_castNat K h h' ha hb, map_neg]
  simp [pow_succ]

theorem locRealAdd_d (n : ℕ) (c : (locCx (PD S M)).X ((n : ℤ) + 1)) :
    locRealAdd S M (n + 1) ((locCx (PD S M)).d ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) rfl c) =
      ((KR S M).d n (n + 1)).hom (locRealAdd S M n c) := by
  have e1 := locRealAdd_apply S M (n + 1) ((locCx (PD S M)).d ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) rfl c)
  have e2 := locRealAdd_apply S M n c
  rw [locSnd_d] at e1
  have e3 : ((KR S M).d n (n + 1)).hom (locRealAdd S M n c) =
      natD (KR S M) (n : ℤ) ((n + 1 : ℕ) : ℤ) rfl (locRealAdd S M n c) := rfl
  exact e1.trans ((sign_castNat_natD (KR S M) n (by omega) (by omega) (by omega) rfl _).trans
    ((map_zsmul _ _ _).symm.trans ((congrArg _ e2.symm).trans e3.symm)))

/-- **`C(ℝ, M) ≅ X₁` restricted along `n ↦ n + 1`**, with the signs `(−1)^n`. -/
def realIso : (locCx (PD S M)).toCC.restriction embUp1 ≅ KR S M :=
  Hom.isoOfComponents (fun n => (locRealAdd S M n).toIntLinearEquiv.toModuleIso) (by
    rintro i j (hij : i + 1 = j)
    subst hij
    ext c
    change ((KR S M).d i (i + 1)).hom (locRealAdd S M i c) =
      locRealAdd S M (i + 1) (((locCx (PD S M)).toCC.d ((i : ℤ) + 1) (((i + 1 : ℕ) : ℤ) + 1)).hom c)
    refine (locRealAdd_d S M i c).symm.trans (congrArg (locRealAdd S M (i + 1)) ?_)
    simp [GCx.toCC]
    rfl)

/-- **`C(G_{ℚ,S}, M)` is the restriction of `X₃` along `ℕ ⊆ ℤ`.** -/
def globIso : KG S M ≅ (globalCx ℤ (GKS ℚ S) M).toCC.restriction ComplexShape.embeddingUpNat :=
  Hom.isoOfComponents (fun n => Iso.refl _) (fun i j (hij : i + 1 = j) => by
    subst hij
    ext x
    change _ = ((KG S M).d i (i+1)).hom x
    simp [GCx.toCC]
    rfl)

theorem globalCx_d_prev_zero :
    (globalCx ℤ (GKS ℚ S) M).toCC.d ((ComplexShape.up ℤ).prev
      (ComplexShape.embeddingUpNat.f 0)) (ComplexShape.embeddingUpNat.f 0) = 0 := by
  have h : (ComplexShape.up ℤ).prev (ComplexShape.embeddingUpNat.f 0) = -1 := by simp
  rw [h]
  apply IsZero.eq_of_src
  have : Subsingleton ((globalCx ℤ (GKS ℚ S) M).toCC.X (-1)) :=
    inferInstanceAs (Subsingleton PUnit)
  exact ModuleCat.isZero_of_subsingleton _

/-- `H^q(G_{ℚ,S}, M) ≅ H^q(X₃)`. -/
def globHomIso : ∀ q : ℕ, (KG S M).homology q ≅ (globalCx ℤ (GKS ℚ S) M).toCC.homology q
  | 0 => homIsoZero ComplexShape.embeddingUpNat (globIso S M) (by simp) (globalCx_d_prev_zero S M)
  | m + 1 => homIsoSucc ComplexShape.embeddingUpNat (globIso S M) m (by simp) (by simp; ring)

theorem locCx_d_prev_one :
    (locCx (PD S M)).toCC.d ((ComplexShape.up ℤ).prev (embUp1.f 0)) (embUp1.f 0) = 0 := by
  have h : (ComplexShape.up ℤ).prev (embUp1.f 0) = 0 := by simp
  rw [h]
  apply IsZero.eq_of_src
  have : Subsingleton ((locCx (PD S M)).toCC.X 0) :=
    inferInstanceAs (Subsingleton ((Unit → PUnit) × (Unit → PUnit)))
  exact ModuleCat.isZero_of_subsingleton _

/-- `H^q(ℝ, M) ≅ H^{q+1}(X₁)`. -/
def realHomIso : ∀ q : ℕ, (KR S M).homology q ≅ (locCx (PD S M)).toCC.homology ((q : ℤ) + 1)
  | 0 => homIsoZero embUp1 (realIso S M).symm (by simp) (locCx_d_prev_one S M)
  | m + 1 => homIsoSucc embUp1 (realIso S M).symm m (by simp) (by simp; ring)

theorem globHomIso_exists (q : ℕ) (c : (KG S M).cycles q) :
    ∃ c' : (globalCx ℤ (GKS ℚ S) M).toCC.cycles q,
      ((globalCx ℤ (GKS ℚ S) M).toCC.iCycles q).hom c' = ((KG S M).iCycles q).hom c ∧
      (globHomIso S M q).hom.hom (((KG S M).homologyπ q).hom c) =
        ((globalCx ℤ (GKS ℚ S) M).toCC.homologyπ q).hom c' := by
  cases q with
  | zero =>
    have h := homIsoZero_exists ComplexShape.embeddingUpNat (globIso S M) (by simp) (globalCx_d_prev_zero S M) c
    exact h
  | succ m =>
    have h := homIsoSucc_exists ComplexShape.embeddingUpNat (globIso S M) m (by simp) (by simp; ring) c
    exact h

theorem realHomIso_exists (q : ℕ) (c : (KR S M).cycles q) :
    ∃ c' : (locCx (PD S M)).toCC.cycles ((q : ℤ) + 1),
      ((locCx (PD S M)).toCC.iCycles ((q : ℤ) + 1)).hom c' =
        (locRealAdd S M q).symm (((KR S M).iCycles q).hom c) ∧
      (realHomIso S M q).hom.hom (((KR S M).homologyπ q).hom c) =
        ((locCx (PD S M)).toCC.homologyπ ((q : ℤ) + 1)).hom c' := by
  cases q with
  | zero =>
    have h := homIsoZero_exists embUp1 (realIso S M).symm (by simp) (locCx_d_prev_one S M) c
    exact h
  | succ m =>
    have h := homIsoSucc_exists embUp1 (realIso S M).symm m (by simp) (by simp; ring) c
    exact h

theorem natHom_f_cast {K L : CochainComplex (ModuleCat.{0} ℤ) ℕ} (φ : K ⟶ L) (i j : ℤ)
    (h : i = j) (x : natX K i) : (natHom φ).f i j h x = castNat L h (natF φ i x) := by
  subst h; rfl

/-- `X₃ = C(G_{ℚ,S}, M)` (extended by zero). -/
abbrev X3 := (globalCx ℤ (GKS ℚ S) M).toCC
/-- `X₁ = Cone(0 → C(ℝ, M))[−1]`. -/
abbrev X1 := (locCx (PD S M)).toCC
/-- `X₂ = C⁺`. -/
abbrev X2 := (selCx (PD S M)).toCC

/-- The real localization of a global cochain, as an element of `X₁^{q+1}`. -/
def resToLoc (q : ℕ) (a : (KG S M).X q) : (locCx (PD S M)).X ((q : ℤ) + 1) :=
  show ((PD S M).U.X ((q : ℤ) + 1)) × (Unit → natX (KR S M) ((q : ℤ) + 1 - 1)) from
    (default, fun _ => castNat (KR S M) (by omega : (q : ℤ) = q + 1 - 1)
      (((resCochains (k := ℤ) (M := M) (realLocMap S)).f q).hom a))

theorem delta_apply_glob (q : ℕ) (c₃ : (X3 S M).cycles q) (c₁ : (X1 S M).cycles ((q : ℤ) + 1))
    (h₁ : ((X1 S M).iCycles ((q : ℤ) + 1)).hom c₁ =
      resToLoc S M q (((X3 S M).iCycles q).hom c₃)) :
    ((posSES_shortExact ℤ S M).δ q ((q : ℤ) + 1) rfl).hom (((X3 S M).homologyπ q).hom c₃) =
      ((X1 S M).homologyπ ((q : ℤ) + 1)).hom c₁ := by
  set x₃ : (X3 S M).X q := ((X3 S M).iCycles q).hom c₃ with hx₃def
  have hx₃ : ((X3 S M).d q ((q : ℤ) + 1)).hom x₃ = 0 := by
    change ((X3 S M).iCycles q ≫ (X3 S M).d q ((q : ℤ) + 1)).hom c₃ = 0
    rw [iCycles_d]
    rfl
  have hcyc₃ : c₃ = (X3 S M).cyclesMk (C := ModuleCat ℤ) (i := (q : ℤ)) x₃ ((q : ℤ) + 1) (by simp) hx₃ := by
    apply (ModuleCat.mono_iff_injective ((X3 S M).iCycles q)).1 inferInstance
    exact ((X3 S M).i_cyclesMk (C := ModuleCat ℤ) (i := (q : ℤ)) x₃ ((q : ℤ) + 1) (by simp) hx₃).symm
  let x₂ : (X2 S M).X q := show selT (PD S M) q from (x₃, 0, 0)
  have hx₂ : ((posSES ℤ S M).g.f q).hom x₂ = x₃ := rfl
  let x₁ : (X1 S M).X ((q : ℤ) + 1) := resToLoc S M q x₃
  have hx₁ : ((posSES ℤ S M).f.f ((q : ℤ) + 1)).hom x₁ = ((X2 S M).d q ((q : ℤ) + 1)).hom x₂ := by
    have hd := toCC_d_apply (selCx (PD S M)) q ((q : ℤ) + 1) rfl x₂
    have hd3 : (PD S M).G.d q ((q : ℤ) + 1) rfl x₃ = 0 := by
      exact (toCC_d_apply (PD S M).G q _ rfl x₃).symm.trans hx₃
    rw [hd]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact hd3.symm
    · exact Subsingleton.elim _ _
    · funext v
      change _ = ((PD S M).res.f q ((q : ℤ) + 1 - 1) (by omega) x₃ -
        (PD S M).ι.f q ((q : ℤ) + 1 - 1) (by omega) (0 : (PD S M).U.X q) -
        (PD S M).L.d ((q : ℤ) - 1) ((q : ℤ) + 1 - 1) (by omega) (0 : (PD S M).L.X ((q : ℤ) - 1))) v
      rw [map_zero, map_zero, sub_zero, sub_zero]
      change castNat (KR S M) (a := (q : ℤ)) (b := (q : ℤ) + 1 - 1) (by omega)
          (((resCochains (k := ℤ) (M := M) (realLocMap S)).f q).hom x₃) =
        (natHom (resCochains (k := ℤ) (M := M) (realLocMap S))).f q ((q : ℤ) + 1 - 1) _ x₃
      exact (natHom_f_cast (resCochains (k := ℤ) (M := M) (realLocMap S)) q _ _ x₃).symm
  have key := (posSES_shortExact ℤ S M).δ_apply q ((q : ℤ) + 1) rfl x₃ hx₃ x₂ hx₂ x₁ hx₁
    ((q : ℤ) + 1 + 1) (by simp)
  have hcyc₁ : c₁ = (X1 S M).cyclesMk (C := ModuleCat ℤ) (i := (q : ℤ) + 1) x₁ ((q : ℤ) + 1 + 1)
      (by simp) (ShortComplex.ShortExact.d_eq_zero_of_f_eq_d_apply (posSES_shortExact ℤ S M) _ _
        x₂ x₁ hx₁ _) := by
    apply (ModuleCat.mono_iff_injective ((X1 S M).iCycles ((q : ℤ) + 1))).1 inferInstance
    exact h₁.trans ((X1 S M).i_cyclesMk (C := ModuleCat ℤ) (i := (q : ℤ) + 1) x₁ _ _ _).symm
  rw [hcyc₃, hcyc₁]
  exact key

theorem smul_locRealAdd_symm (q : ℕ) (a : (KG S M).X q) :
    ((-1 : ℤ) ^ q) • (locRealAdd S M q).symm
      (((resCochains (k := ℤ) (M := M) (realLocMap S)).f q).hom a) = resToLoc S M q a := by
  refine Prod.ext (Subsingleton.elim _ _) (funext fun v => ?_)
  change ((-1 : ℤ) ^ q) • (((-1 : ℤ) ^ q) • castNat (KR S M) (a := (q : ℤ)) (b := (q : ℤ) + 1 - 1)
    (by omega) (((resCochains (k := ℤ) (M := M) (realLocMap S)).f q).hom a)) =
      castNat (KR S M) (a := (q : ℤ)) (b := (q : ℤ) + 1 - 1) (by omega)
        (((resCochains (k := ℤ) (M := M) (realLocMap S)).f q).hom a)
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **The connecting map of the positive-cone sequence is the real restriction** (up to the sign
`(−1)^q`): `δ ∘ (H^q(G_{ℚ,S},M) ≅ H^q(X₃)) = (−1)^q · (H^q(ℝ,M) ≅ H^{q+1}(X₁)) ∘ res_∞`. PROVED. -/
theorem delta_eq (q : ℕ) (h : (KG S M).homology q) :
    ((posSES_shortExact ℤ S M).δ q ((q : ℤ) + 1) rfl).hom ((globHomIso S M q).hom.hom h) =
      ((-1 : ℤ) ^ q) • (realHomIso S M q).hom.hom ((realRes S M q).hom h) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((KG S M).homologyπ q)).1 inferInstance h
  obtain ⟨c₃, hc₃i, hc₃⟩ := globHomIso_exists S M q c
  have hR : (realRes S M q).hom (((KG S M).homologyπ q).hom c) =
      ((KR S M).homologyπ q).hom ((cyclesMap (resCochains (k := ℤ) (M := M) (realLocMap S)) q).hom c) := by
    have := homologyπ_naturality (resCochains (k := ℤ) (M := M) (realLocMap S)) q
    have := congrArg (fun f => ModuleCat.Hom.hom f c) this
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
    exact this
  obtain ⟨c₁, hc₁i, hc₁⟩ := realHomIso_exists S M q
    ((cyclesMap (resCochains (k := ℤ) (M := M) (realLocMap S)) q).hom c)
  rw [hc₃, hR, hc₁, ← map_zsmul]
  apply delta_apply_glob S M q c₃
  rw [map_zsmul, hc₁i]
  have e := cyclesMap_i_apply (resCochains (k := ℤ) (M := M) (realLocMap S)) q c
  exact (congrArg (fun z => ((-1 : ℤ) ^ q) • (locRealAdd S M q).symm z) e).trans
    ((smul_locRealAdd_symm S M q _).trans (congrArg (resToLoc S M q) hc₃i.symm))

/-! ### The long exact sequence of the positive cone in terms of `H^q(G_{ℚ,S}, M)`, `H^q(ℝ, M)` -/

/-- `H^q(C⁺) → H^q(G_{ℚ,S}, M)`. -/
def gH (q : ℕ) : (X2 S M).homology q →ₗ[ℤ] (KG S M).homology q :=
  (homologyMap (posSES ℤ S M).g q ≫ (globHomIso S M q).inv).hom

/-- `res_∞ : H^q(G_{ℚ,S}, M) → H^q(ℝ, M)`. -/
abbrev rH (q : ℕ) : (KG S M).homology q →ₗ[ℤ] (KR S M).homology q := (realRes S M q).hom

/-- `H^q(ℝ, M) → H^{q+1}(C⁺)`. -/
def iH (q : ℕ) : (KR S M).homology q →ₗ[ℤ] (X2 S M).homology ((q : ℤ) + 1) :=
  ((realHomIso S M q).hom ≫ homologyMap (posSES ℤ S M).f ((q : ℤ) + 1)).hom

theorem sign_smul_eq_zero_iff {A : Type*} [AddCommGroup A] (q : ℕ) (a : A) :
    ((-1 : ℤ) ^ q) • a = 0 ↔ a = 0 := by
  rcases neg_one_pow_eq_or ℤ q with h | h <;> simp [h]

theorem iso_hom_inv_apply {X Y : ModuleCat.{0} ℤ} (e : X ≅ Y) (x : X) :
    e.inv.hom (e.hom.hom x) = x := by
  change (e.hom ≫ e.inv).hom x = x
  rw [e.hom_inv_id]; rfl

theorem iso_inv_hom_apply {X Y : ModuleCat.{0} ℤ} (e : X ≅ Y) (y : Y) :
    e.hom.hom (e.inv.hom y) = y := by
  change (e.inv ≫ e.hom).hom y = y
  rw [e.inv_hom_id]; rfl

theorem iso_hom_injective {X Y : ModuleCat.{0} ℤ} (e : X ≅ Y) : Function.Injective e.hom.hom :=
  fun a b h => by rw [← iso_hom_inv_apply e a, h, iso_hom_inv_apply]

theorem rH_eq_zero_iff (q : ℕ) (y : (KG S M).homology q) :
    rH S M q y = 0 ↔
      ((posSES_shortExact ℤ S M).δ q ((q : ℤ) + 1) rfl).hom ((globHomIso S M q).hom.hom y) = 0 := by
  rw [delta_eq]
  constructor
  · intro h
    simp only [rH] at h
    simp only [h, map_zero]
    exact zsmul_zero _
  · intro h
    have h' := (sign_smul_eq_zero_iff (A := (locCx (PD S M)).toCC.homology ((q : ℤ) + 1)) q _).1 h
    exact iso_hom_injective (realHomIso S M q) (h'.trans (map_zero _).symm)

/-- **Exactness at `H^q(G_{ℚ,S}, M)`**: `H^q(C⁺) → H^q(G_{ℚ,S}, M) → H^q(ℝ, M)`. PROVED. -/
theorem exact_gH_rH (q : ℕ) : Function.Exact (gH S M q) (rH S M q) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((posSES_shortExact ℤ S M).homology_exact₃ q ((q : ℤ) + 1) rfl)
  intro y
  rw [rH_eq_zero_iff]
  refine (h ((globHomIso S M q).hom.hom y)).trans ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change (globHomIso S M q).inv.hom ((homologyMap (posSES ℤ S M).g q).hom z) = y
    have hz' : (homologyMap (posSES ℤ S M).g q).hom z = (globHomIso S M q).hom.hom y := hz
    exact (congrArg (globHomIso S M q).inv.hom hz').trans (iso_hom_inv_apply _ y)
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hz' : (globHomIso S M q).inv.hom ((homologyMap (posSES ℤ S M).g q).hom z) = y := hz
    have := congrArg (globHomIso S M q).hom.hom hz'
    exact (iso_inv_hom_apply _ _).symm.trans this

theorem sign_sq_smul {A : Type*} [AddCommGroup A] (q : ℕ) (a : A) :
    ((-1 : ℤ) ^ q) • ((-1 : ℤ) ^ q) • a = a := by
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul]; simp

/-- **Exactness at `H^q(ℝ, M)`**: `H^q(G_{ℚ,S}, M) → H^q(ℝ, M) → H^{q+1}(C⁺)`. PROVED. -/
theorem exact_rH_iH (q : ℕ) : Function.Exact (rH S M q) (iH S M q) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((posSES_shortExact ℤ S M).homology_exact₁ q ((q : ℤ) + 1) rfl)
  intro z
  have hz : iH S M q z = (homologyMap (posSES ℤ S M).f ((q : ℤ) + 1)).hom
      ((realHomIso S M q).hom.hom z) := rfl
  rw [hz]
  refine (h ((realHomIso S M q).hom.hom z)).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    set v := (globHomIso S M q).inv.hom w
    refine ⟨((-1 : ℤ) ^ q) • v, ?_⟩
    have e := delta_eq S M q v
    have e1 : ((posSES_shortExact ℤ S M).δ q ((q : ℤ) + 1) rfl).hom w =
        ((-1 : ℤ) ^ q) • (realHomIso S M q).hom.hom (rH S M q v) :=
      (congrArg ((posSES_shortExact ℤ S M).δ q ((q : ℤ) + 1) rfl).hom
        (iso_inv_hom_apply (globHomIso S M q) w)).symm.trans e
    have hw' : ((posSES_shortExact ℤ S M).δ q ((q : ℤ) + 1) rfl).hom w =
      (realHomIso S M q).hom.hom z := hw
    apply iso_hom_injective (realHomIso S M q)
    have e2 : (realHomIso S M q).hom.hom (rH S M q (((-1 : ℤ) ^ q) • v)) =
        ((-1 : ℤ) ^ q) • (realHomIso S M q).hom.hom (rH S M q v) := by
      simp only [map_zsmul]
    exact e2.trans (e1.symm.trans hw')
  · rintro ⟨y, rfl⟩
    refine ⟨(globHomIso S M q).hom.hom (((-1 : ℤ) ^ q) • y), ?_⟩
    have e := delta_eq S M q (((-1 : ℤ) ^ q) • y)
    have e2 : ((-1 : ℤ) ^ q) • (realHomIso S M q).hom.hom (rH S M q (((-1 : ℤ) ^ q) • y)) =
        (realHomIso S M q).hom.hom (rH S M q y) := by
      simp only [map_zsmul]
      exact sign_sq_smul q _
    exact e.trans e2

/-- **Exactness at `H^{q+1}(C⁺)`**: `H^q(ℝ, M) → H^{q+1}(C⁺) → H^{q+1}(G_{ℚ,S}, M)`. PROVED. -/
theorem exact_iH_gH (q : ℕ) : Function.Exact (iH S M q) (gH S M (q + 1)) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((posSES_shortExact ℤ S M).homology_exact₂ ((q : ℤ) + 1))
  intro x
  have hx : gH S M (q + 1) x = (globHomIso S M (q + 1)).inv.hom
      ((homologyMap (posSES ℤ S M).g ((q : ℤ) + 1)).hom x) := rfl
  rw [hx]
  have e0 : (globHomIso S M (q + 1)).inv.hom ((homologyMap (posSES ℤ S M).g ((q : ℤ) + 1)).hom x) = 0
      ↔ (homologyMap (posSES ℤ S M).g ((q : ℤ) + 1)).hom x = 0 :=
    ⟨fun h0 => iso_hom_injective (globHomIso S M (q + 1)).symm (h0.trans (map_zero _).symm),
      fun h0 => by rw [h0]; exact map_zero _⟩
  rw [e0]
  refine (h x).trans ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(realHomIso S M q).inv.hom w, by
      change (homologyMap (posSES ℤ S M).f ((q : ℤ) + 1)).hom
        ((realHomIso S M q).hom.hom ((realHomIso S M q).inv.hom w)) = _
      exact congrArg _ (iso_inv_hom_apply _ w)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl⟩

end
end ZInQ.Manuscript.MsAppELengths
