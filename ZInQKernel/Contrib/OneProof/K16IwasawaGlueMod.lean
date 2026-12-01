import ZInQKernel.Contrib.OneProof.K16IwasawaGlueCurve
import ZInQKernel.Contrib.OneProof.K16PCoeffModBad
import ZInQKernel.Contrib.OneProof.K16BadTwistBasisGeom

/-! # K16 cone data with coefficients mod `2ⁿ` (route (i) of L4 edition 8)

The concrete coefficient modules `P_{v,n}` are `ℤ/2ⁿ[Γ_n]` (not `ℤ`-free). Following L4 edition 8,
they are replaced by their integral deck lifts `ℤ[Γ_n]` (`deckLiftFam`, `ℤ`-free and finite), and
`N ⊗ P_int ≅ N ⊗ P_mod` (`levelTwistModIso`, `N` killed by `2ⁿ`).

* `deckIntRMul`: right multiplication by `[g]` on the integral deck lift; `deckIntToMod_rmul`: it lifts
  a right multiplication `rmulMod` on `P_mod`.
* `iso_square_transport`: a commuting square transported along isomorphisms.
* `katoK16ConeDataMod`: the K16 cone data for the closed Gap A instance, every deleted odd place a
  cone place, from: the coefficient sheaves `X` with `ιs`, `hτ`, `hg` in `ℤ/2ⁿ` form; a lattice `T_v`
  with level reductions to `N_{v,n}` (L4's T-level route, `InvLift`, `IsTwoAdicDiscrete`,
  `k16Place_conjInv_mem_N'`); and the `ℤ/2ⁿ`-coordinates of `P_{v,n}` (`IsModDeckAction`, `hcPmod`,
  `hPmod`, `hrmulMod`). No `FinitenessLiterature`, no `ℤ`-freeness of `P`.
* `isTwoAdicContinuous_twist`: `2`-adic continuity of `g ↦ ε(g) • ρ(g)` for `ε` with open kernel.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Twist

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {T : Type}
  [AddCommGroup T]

/-- The twist `g ↦ ε(g) • ρ(g)`. -/
def twistRep (ρ : D →* AddMonoid.End T) (ε : D →* ℤˣ) : D →* AddMonoid.End T where
  toFun g := ((ε g : ℤˣ) : ℤ) • (ρ g : T →+ T)
  map_one' := by
    ext t
    change ((ε 1 : ℤˣ) : ℤ) • ρ 1 t = t
    rw [map_one, map_one, Units.val_one, one_smul]
    rfl
  map_mul' g h := by
    ext t
    change ((ε (g * h) : ℤˣ) : ℤ) • ρ (g * h) t =
      ((ε g : ℤˣ) : ℤ) • ρ g (((ε h : ℤˣ) : ℤ) • ρ h t)
    rw [map_mul, map_mul, Units.val_mul, map_zsmul, mul_smul]
    rfl

omit [TopologicalSpace D] [IsTopologicalGroup D] in
theorem twistRep_apply (ρ : D →* AddMonoid.End T) (ε : D →* ℤˣ) (g : D) (t : T) :
    twistRep ρ ε g t = ((ε g : ℤˣ) : ℤ) • ρ g t := rfl

/-- **`2`-adic continuity of a twist** by a character with open kernel. -/
theorem isTwoAdicContinuous_twist (ρ : D →* AddMonoid.End T) (hρ : IsTwoAdicContinuous ρ)
    (ε : D →* ℤˣ) (hε : IsOpen (ε.ker : Set D)) : IsTwoAdicContinuous (twistRep ρ ε) := by
  intro n x
  rw [isOpen_iff_forall_mem_open]
  intro g0 hg0
  refine ⟨(fun h => g0 * h) '' ((ε.ker : Set D) ∩ {h | ρ h x - x ∈ twoPowSub T n}), ?_, ?_, ?_⟩
  · rintro _ ⟨h, ⟨hk, hh⟩, rfl⟩
    change twistRep ρ ε (g0 * h) x - x ∈ twoPowSub T n
    have hk' : ε h = 1 := hk
    have e1 : twistRep ρ ε (g0 * h) x - x =
        twistRep ρ ε g0 (ρ h x - x) + (twistRep ρ ε g0 x - x) := by
      rw [map_mul]
      change twistRep ρ ε g0 (twistRep ρ ε h x) - x = _
      rw [twistRep_apply ρ ε h, hk', Units.val_one, one_smul, map_sub]
      abel
    rw [e1]
    refine (twoPowSub T n).add_mem ?_ hg0
    obtain ⟨s, hs⟩ := mem_twoPowSub.mp hh
    rw [← hs, map_nsmul]
    exact mem_twoPowSub.mpr ⟨_, rfl⟩
  · exact (Homeomorph.mulLeft g0).isOpenMap _ (hε.inter (hρ n x))
  · refine ⟨1, ⟨one_mem _, ?_⟩, mul_one g0⟩
    change ρ 1 x - x ∈ twoPowSub T n
    rw [map_one, AddMonoid.End.one_apply, sub_self]
    exact zero_mem _

end Twist

section Transport

variable {C : Type*} [Category C]

/-- A commuting square transported along isomorphisms. -/
theorem iso_square_transport {X X' Y Y' Z Z' : C} (u : X ⟶ X') (i : X ≅ Y) (i' : X' ≅ Y')
    (j : Z ≅ Y) (j' : Z' ≅ Y') (s : Y ⟶ Y') (t : Z ⟶ Z') (h1 : u ≫ i'.hom = i.hom ≫ s)
    (h2 : t ≫ j'.hom = j.hom ≫ s) : u ≫ (i' ≪≫ j'.symm).hom = (i ≪≫ j.symm).hom ≫ t := by
  rw [← cancel_mono j'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, h2,
    Iso.inv_hom_id_assoc, h1]

end Transport

section DeckRMul

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ}

/-- Right multiplication by `[g]` on `ULift ℤ[Γ_n]`. -/
def deckIntRMulHom (g : CycGroup n) :
    ULift.{0} (MonoidAlgebra ℤ (CycGroup n)) →+ ULift.{0} (MonoidAlgebra ℤ (CycGroup n)) where
  toFun x := ⟨x.down * MonoidAlgebra.single g 1⟩
  map_zero' := ULift.ext (zero_mul _)
  map_add' x y := ULift.ext (add_mul x.down y.down _)

/-- Right multiplication by `[g]` on the integral deck lift `ℤ[Γ_n]`. -/
def deckIntRMul (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) (g : CycGroup n) :
    deckIntLift n γ hγ ⟶ deckIntLift n γ hγ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (deckIntRMulHom g)
      comm := fun h => AddCommGrpCat.ext fun (x : ULift.{0} (MonoidAlgebra ℤ (CycGroup n))) => by
        apply ULift.ext
        change MonoidAlgebra.single (γ h)⁻¹ 1 * x.down * MonoidAlgebra.single g 1 =
          MonoidAlgebra.single (γ h)⁻¹ 1 * (x.down * MonoidAlgebra.single g 1)
        rw [mul_assoc] }

theorem deckIntRMul_apply (γ : G →* CycGroup n) (hγ : IsOpen (γ.ker : Set G)) (g : CycGroup n)
    (p : (deckIntLift n γ hγ).obj.V) :
    deckIntLiftEquiv n γ hγ ((deckIntRMul γ hγ g).hom.hom.hom p) =
      deckIntLiftEquiv n γ hγ p * MonoidAlgebra.single g 1 := rfl

/-- The integral right multiplication lifts a right multiplication on `P_mod`. -/
theorem deckIntToMod_rmul {Pmod : DiscMod G} {ePmod : Pmod.obj.V ≃+ cycLevel n}
    {γ : G → CycGroup n} (hdeck : IsModDeckAction Pmod ePmod γ) (g : CycGroup n)
    (rmulMod : Pmod ⟶ Pmod)
    (hrmul : ∀ p, ePmod (rmulMod.hom.hom.hom p) = ePmod p * MonoidAlgebra.single g 1) :
    deckIntRMul _ (isOpen_ker_pcoeffDeckGamma hdeck) g ≫ deckIntToMod hdeck =
      deckIntToMod hdeck ≫ rmulMod := by
  apply DiscMod.hom_ext
  intro (x : ULift.{0} (MonoidAlgebra ℤ (CycGroup n)))
  apply ePmod.injective
  have h1 := deckIntToMod_apply hdeck (deckIntRMulHom g x)
  have h2 := deckIntToMod_apply hdeck x
  have h3 := hrmul ((deckIntToMod hdeck).hom.hom.hom x)
  change ePmod ((deckIntToMod hdeck).hom.hom.hom (deckIntRMulHom g x)) =
    ePmod (rmulMod.hom.hom.hom ((deckIntToMod hdeck).hom.hom.hom x))
  rw [h1, h3, h2]
  change intToLevel n (x.down * MonoidAlgebra.single g 1) = _
  rw [map_mul, intToLevel_single, Int.cast_one]

end DeckRMul

section TensRight

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- `N ⊗ a` followed by `N ⊗ b` is `N ⊗ (a ≫ b)`, in the form of a square. -/
theorem tensMapRight_square (N : DiscMod D) {P₁ P₂ P₃ P₄ : DiscMod (D ⧸ I)} (a : P₁ ⟶ P₂)
    (b : P₂ ⟶ P₄) (c : P₁ ⟶ P₃) (d : P₃ ⟶ P₄) (h : a ≫ b = c ≫ d) :
    tensMapRight N ((inflationFunctor I).map a) ≫ tensMapRight N ((inflationFunctor I).map b) =
      tensMapRight N ((inflationFunctor I).map c) ≫ tensMapRight N ((inflationFunctor I).map d) := by
  apply tensObj_hom_ext
  intro m p
  have hp := congrArg (fun φ : P₁ ⟶ P₄ => φ.hom.hom.hom p) h
  change m ⊗ₜ b.hom.hom.hom (a.hom.hom.hom p) = m ⊗ₜ d.hom.hom.hom (c.hom.hom.hom p)
  exact congrArg (fun z => m ⊗ₜ[ℤ] z) hp

end TensRight

section Mod

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)}

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {Ω : oddClosedSupport K M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing K v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  {Ω' : oddClosedSupport K M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing K v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict K v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict K v (Ω v)) (FractionRing (katoOddPlaceStrict K v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]
  (T : oddClosedSupport K M → Type) [∀ v, AddCommGroup (T v)] [∀ v, Module ℤ_[2] (T v)]
  [∀ v, Module.Free ℤ_[2] (T v)] [∀ v, Module.Finite ℤ_[2] (T v)]
  [∀ v, DistribMulAction (katoOddPlaceD K v (Ω v) (Ω' v)) (T v)]
  [∀ v, SMulCommClass (katoOddPlaceD K v (Ω v) (Ω' v)) ℤ_[2] (T v)]
  (N : ∀ v, ℕ → DiscMod (katoOddPlaceD K v (Ω v) (Ω' v)))
  (πN : ∀ v n, N v (n + 1) ⟶ N v n)
  (red : ∀ v k, T v →+ (N v k).obj.V)
  (hr : ∀ v k, IsLevelReduction (G := katoOddPlaceI K v (Ω v) (Ω' v)) k (red v k))
  (hπr : ∀ v k t, (πN v k).hom.hom.hom (red v (k + 1) t) = red v k t)
  (hred : ∀ v k t, red v k (k16PlaceFrobLift K v (Ω v) (Ω' v) • t) =
    ((N v k).obj.ρ (k16PlaceFrobLift K v (Ω v) (Ω' v))).asHom.hom (red v k t))
  (ρT : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v) →* AddMonoid.End (T v))
  (hcont : ∀ v, IsTwoAdicContinuous (ρT v))
  (hρ : ∀ v (g : katoOddPlaceD K v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)

/-- `h1 v n := badLevelCohZ2Equiv` on `N v n` (`InvLift` discharged). -/
abbrev katoK16ModH1 (v : oddClosedSupport K M) (n : ℕ) :
    (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (N v n)).obj.V ≃+
      katoK16CurveW (Ω := Ω) (Ω' := Ω') T v ⧸ pw (katoK16CurveW (Ω := Ω) (Ω' := Ω') T v) n :=
  badLevelCohZ2Equiv (katoOddPlaceI K v (Ω v) (Ω' v)) (k16Place_hq K v (Ω v) (Ω' v))
    (N v n) (hr v n) (k16Tate_isDiscreteAction _ _)
    (k16Tate_two_torsion_free (katoK16CurveBasis T v))
    (k16Place_invLift K v (Ω v) (Ω' v) (ρT v) (hcont v) (hρ v) (katoK16CurveBasis T v) (hr v n))

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, Module.Finite ℤ_[2] (T v)] [∀ v, SMulCommClass (katoOddPlaceD K v (Ω v) (Ω' v)) ℤ_[2] (T v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)] [∀ v, IsSepClosed (Ω' v)] in
include red hr in
theorem katoK16Mod_twoAdicDiscrete (v : oddClosedSupport K M) :
    IsTwoAdicDiscrete (katoOddPlaceI K v (Ω v) (Ω' v)) (T v) :=
  isTwoAdicDiscrete_of_basis (katoK16CurveBasis T v)
    (fun k => (N v k).obj.V) (red v) (hr v) (fun _ => k16Tate_isDiscreteAction _ _)

/-- `FrW v := badFrobW` for `FrT = frobTOfAction Φ_v`. -/
abbrev katoK16ModFrW (v : oddClosedSupport K M) :
    katoK16CurveW (Ω := Ω) (Ω' := Ω') T v →ₗ[ℤ_[2]] katoK16CurveW (Ω := Ω) (Ω' := Ω') T v :=
  badFrobW (katoOddPlaceI K v (Ω v) (Ω' v)) (k16Place_hq K v (Ω v) (Ω' v))
    (katoK16Mod_twoAdicDiscrete T N red hr v) (k16PlaceFrobLift K v (Ω v) (Ω' v))
    (k16Place_conjInv_mem_N' K v (Ω v) (Ω' v) _)
    (Nat.card (ResidueField (katoOddPlaceLocalRing K v))) (k16Place_q_odd K v (Ω v) (Ω' v))
    (k16Place_htame K v (Ω v) (Ω' v) _ (k16PlaceFrobLift_mk K v (Ω v) (Ω' v)))
    (frobTOfAction (T := T v) (k16PlaceFrobLift K v (Ω v) (Ω' v)))
    (frobTOfAction_equivariant (katoOddPlaceI K v (Ω v) (Ω' v)) _)

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] in
include hred in
theorem katoK16Mod_hFrob (v : oddClosedSupport K M) (n : ℕ)
    (w : (subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (N v n)).obj.V) :
    katoK16ModH1 T N red hr ρT hcont hρ v n
        (((subgroupCoh (katoOddPlaceI K v (Ω v) (Ω' v)) 1 (N v n)).obj.ρ
          (k16PlaceFrobLift K v (Ω v) (Ω' v) :
            katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom w) =
      pwEndo (katoK16ModFrW T N red hr v).toAddMonoidHom n
        (katoK16ModH1 T N red hr ρT hcont hρ v n w) :=
  badLevelCohZ2Equiv_frobW (katoOddPlaceI K v (Ω v) (Ω' v)) (k16Place_hq K v (Ω v) (Ω' v))
    (N v n) (hr v n) (k16Tate_isDiscreteAction _ _)
    (k16Tate_two_torsion_free (katoK16CurveBasis T v))
    (k16Place_invLift K v (Ω v) (Ω' v) (ρT v) (hcont v) (hρ v) (katoK16CurveBasis T v) (hr v n))
    (katoK16Mod_twoAdicDiscrete T N red hr v) (k16PlaceFrobLift K v (Ω v) (Ω' v))
    (k16Place_conjInv_mem_N' K v (Ω v) (Ω' v) _)
    (Nat.card (ResidueField (katoOddPlaceLocalRing K v))) (k16Place_q_odd K v (Ω v) (Ω' v))
    (k16Place_htame K v (Ω v) (Ω' v) _ (k16PlaceFrobLift_mk K v (Ω v) (Ω' v)))
    (frobTOfAction (T := T v) (k16PlaceFrobLift K v (Ω v) (Ω' v)))
    (frobTOfAction_equivariant (katoOddPlaceI K v (Ω v) (Ω' v)) _) (hred v n) w

omit [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] in
include hπr in
theorem katoK16Mod_hh1 (v : oddClosedSupport K M) (n : ℕ) (w) :
    katoK16ModH1 T N red hr ρT hcont hρ v n
        (((subgroupCohFunctor (katoOddPlaceI K v (Ω v) (Ω' v)) 1).map (πN v n)).hom.hom.hom w) =
      pwTrans (katoK16CurveW (Ω := Ω) (Ω' := Ω') T v) n
        (katoK16ModH1 T N red hr ρT hcont hρ v (n + 1) w) :=
  badLevelCohZ2Equiv_trans (katoOddPlaceI K v (Ω v) (Ω' v)) (k16Place_hq K v (Ω v) (Ω' v))
    (πN v n) (hr v (n + 1)) (hr v n)
    (k16Tate_isDiscreteAction _ _) (k16Tate_isDiscreteAction _ _)
    (k16Tate_two_torsion_free (katoK16CurveBasis T v))
    (k16Place_invLift K v (Ω v) (Ω' v) (ρT v) (hcont v) (hρ v) (katoK16CurveBasis T v) (hr v (n + 1)))
    (k16Place_invLift K v (Ω v) (Ω' v) (ρT v) (hcont v) (hρ v) (katoK16CurveBasis T v) (hr v n))
    (hπr v n) w

variable (Pmod : ∀ v, ℕ → DiscMod (katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v)))
  (πPmod : ∀ v n, Pmod v (n + 1) ⟶ Pmod v n)
  (ePmod : ∀ v n, (Pmod v n).obj.V ≃+ cycLevel n)
  (γ : ∀ v n, katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v) → CycGroup n)
  (hdeck : ∀ v n, IsModDeckAction (Pmod v n) (ePmod v n) (γ v n))
  (hcPmod : ∀ v n p, ePmod v n ((πPmod v n).hom.hom.hom p) = cycTransition n (ePmod v (n + 1) p))

/-- The integral deck lifts `P_int v n = ℤ[Γ_n]`. -/
abbrev katoK16Pint (v : oddClosedSupport K M) (n : ℕ) :
    DiscMod (katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v)) :=
  deckLiftFam (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (ePmod v) (γ v) (hdeck v) n

/-- The reduction `P_int v n ⟶ P_mod v n`. -/
abbrev katoK16PintToMod (v : oddClosedSupport K M) (n : ℕ) :
    katoK16Pint Pmod ePmod γ hdeck v n ⟶ Pmod v n :=
  deckIntToMod (hdeck v n)

omit [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)] [∀ v, IsSepClosed (Ω v)]
  [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)] in
include hcPmod in
theorem katoK16Pint_hsq (v : oddClosedSupport K M) (n : ℕ) :
    deckLiftFamRed (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (πPmod v) (ePmod v) (γ v) (hdeck v)
        (hcPmod v) n ≫ katoK16PintToMod Pmod ePmod γ hdeck v n =
      katoK16PintToMod Pmod ePmod γ hdeck v (n + 1) ≫ πPmod v n :=
  deckIntLiftRed_comm (hdeck v n) (hdeck v (n + 1)) _ (πPmod v n) (hcPmod v n)

variable (hNtors : ∀ v n (m : (N v n).obj.V), 2 ^ n • m = 0)

/-- `N ⊗ P_int ≅ N ⊗ P_mod`. -/
abbrev katoK16ModIso (v : oddClosedSupport K M) (n : ℕ) :
    levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (katoK16Pint Pmod ePmod γ hdeck v n) (N v n) ≅
      levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v n) (N v n) :=
  levelTwistModIso (katoOddPlaceI K v (Ω v) (Ω' v)) (katoK16PintToMod Pmod ePmod γ hdeck v n)
    (deckLiftFam_hf (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (ePmod v) (γ v) (hdeck v) n) (N v n)
    (hNtors v n)

/-- **The K16 cone data with coefficients mod `2ⁿ`**: the closed Gap A instance, every deleted odd
place a cone place, L4's level maps on the integral deck lifts, the T-level route for `W`, `h1`,
`FrW`. -/
def katoK16ConeDataMod
    (rmulMod : ∀ v n, CycGroup n → (Pmod v n ⟶ Pmod v n))
    (hrmulMod : ∀ v n g p, ePmod v n ((rmulMod v n g).hom.hom.hom p) =
      ePmod v n p * MonoidAlgebra.single g 1)
    (hPmod : ∀ v n (p : (Pmod v n).obj.V), ePmod v n (((Pmod v n).obj.ρ
        (k16PlaceFrobLift K v (Ω v) (Ω' v) :
          katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom p) =
      seqRingLimProj cycTransition n (((cycFrobUnit (katoK16PlaceQ K v)
          (katoK16PlaceQ_odd K v (Ω v) (Ω' v)))⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        ePmod v n p)
    (ιs : ∀ v n, (katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n) ≅
      levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v n) (N v n))
    (hτ : ∀ v n, (katoGapANFunctor K v (Ω v) (Ω' v)).map (τ n) ≫ (ιs v n).hom =
      (ιs v (n + 1)).hom ≫ levelTwistMap (katoOddPlaceI K v (Ω v) (Ω' v)) (πN v n) (πPmod v n))
    (hg : ∀ v n g, (katoGapANFunctor K v (Ω v) (Ω' v)).map (act n (MonoidAlgebra.single g 1)).asHom ≫
        (ιs v n).hom =
      (ιs v n).hom ≫ tensMapRight (N v n)
        ((inflationFunctor (katoOddPlaceI K v (Ω v) (Ω' v))).map (rmulMod v n g)))
    (hc : IsCompatAction cycTransition X τ act)
    (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
    (hNfin : ∀ v n, Finite ((katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n)).obj.V)
    (hrk : ∀ v, Module.finrank ℤ_[2] (T v) = 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)) :
    K16ConeData R :=
  haveI := fun v => katoK16CurveW_finite (Ω := Ω) (Ω' := Ω') T v
  haveI := fun v n => deckLiftFam_free (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (ePmod v) (γ v)
    (hdeck v) n
  haveI := fun v n => deckLiftFam_finite (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (ePmod v) (γ v)
    (hdeck v) n
  katoK16ConeDataOfGapABad' (X := X) (τ := τ) (act := act)
    (fun v => katoK16CurveW (Ω := Ω) (Ω' := Ω') T v)
    (fun v => katoGapAStrictSectionsDataInst K v (Ω v) (Ω' v))
    (katoK16Pint Pmod ePmod γ hdeck) N
    (fun v n g => deckIntRMul _ (isOpen_ker_pcoeffDeckGamma (hdeck v n)) g) πN
    (fun v n => deckLiftFamRed (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (πPmod v) (ePmod v) (γ v)
      (hdeck v) (hcPmod v) n)
    (katoK16ModH1 T N red hr ρT hcont hρ)
    (fun v n => deckLiftFamEquiv (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (ePmod v) (γ v) (hdeck v) n)
    (katoK16ModFrW T N red hr) (fun v => katoK16PlaceQ K v)
    (fun v => katoK16PlaceQ_odd K v (Ω v) (Ω' v))
    (katoK16Mod_hFrob T N red hr hred ρT hcont hρ)
    (fun v n p => pcoeffMod_hP (katoOddPlaceI K v (Ω v) (Ω' v)) n
      (deckLiftFam_hf (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (ePmod v) (γ v) (hdeck v) n) _ _
      (hPmod v n) p)
    (katoK16Mod_hh1 T N πN red hr hπr ρT hcont hρ)
    (fun v n p => deckLiftFam_hcP (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v) (πPmod v) (ePmod v)
      (γ v) (hdeck v) (hcPmod v) n p)
    (fun v n g p => deckIntRMul_apply _ _ g p)
    (fun v n => ιs v n ≪≫ (katoK16ModIso N Pmod ePmod γ hdeck hNtors v n).symm)
    (fun v n => iso_square_transport _ (ιs v (n + 1)) (ιs v n)
      (katoK16ModIso N Pmod ePmod γ hdeck hNtors v (n + 1))
      (katoK16ModIso N Pmod ePmod γ hdeck hNtors v n) _ _ (hτ v n)
      (by
        rw [levelTwistModIso_hom, levelTwistModIso_hom]
        exact levelTwistMap_tensMapRight (katoOddPlaceI K v (Ω v) (Ω' v))
          (katoK16PintToMod Pmod ePmod γ hdeck v n) (katoK16PintToMod Pmod ePmod γ hdeck v (n + 1))
          (πN v n) _ (πPmod v n) (katoK16Pint_hsq Pmod πPmod ePmod γ hdeck hcPmod v n)))
    (fun v n g => iso_square_transport _ (ιs v n) (ιs v n)
      (katoK16ModIso N Pmod ePmod γ hdeck hNtors v n)
      (katoK16ModIso N Pmod ePmod γ hdeck hNtors v n) _ _ (hg v n g)
      (by
        rw [levelTwistModIso_hom]
        exact tensMapRight_square (katoOddPlaceI K v (Ω v) (Ω' v)) (N v n) _ _ _ _
          (deckIntToMod_rmul (hdeck v n) g (rmulMod v n g) (hrmulMod v n g))))
    hc htors hNfin (fun v => katoK16PlaceQ_sq_ne_one K v (Ω v) (Ω' v))
    (fun v => katoK16CurveW_rank (Ω := Ω) (Ω' := Ω') T v (hrk v)) R hR h2

end Mod

end ZInQ.Manuscript.RC.KatoSupport
