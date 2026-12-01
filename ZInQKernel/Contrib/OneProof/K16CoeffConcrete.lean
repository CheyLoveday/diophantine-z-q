import ZInQKernel.Contrib.OneProof.K16CoeffSheaf
import ZInQKernel.Contrib.OneProof.RC.Even.K16CoeffActions
import Mathlib.RingTheory.TensorProduct.Finite
import ZInQKernel.Contrib.OneProof.K16CoeffInertiaRoots

/-! # The concrete K16 coefficient system `M_n = T/2ⁿ(χ) ⊗ ℤ/2ⁿ[Γ_n]`

Setting: `K = ℚ`, `Ω_K = Qbar = AlgebraicClosure ℚ`, `H = Gal(Qbar/ℚ)`, `π = id`. The data are
an elliptic curve `E/ℚ` and a character `χ : Gal(Qbar/ℚ) →* ℤˣ` with open kernel.

* `discModOfAction`, `discModHomOfEquivariant`: a `DistribMulAction` with open stabilizers as a
  discrete module, and an equivariant additive map as a morphism.
* `concA E χ hχ n` is `A_n = T/2ⁿ(χ)` (`ellTorsionTwist`). `concP n` is `P_n = ℤ/2ⁿ[Γ_n]` with
  the inverse deck action (`cycLevelDeck`).
* `concτA` (`P ↦ 2P`) and `concτP` (`cycTransition`) are the transitions.
* `concActP n : cycLevel n →+* End (P_n)` is multiplication. `concAct = 1 ⊗ concActP`.
  `concRG n γ` is multiplication by `[γ]` (`cycLevelMul`), and `concHact` holds by construction.
* `concCompat`, `concTors`, `concFinite` are the remaining system axioms and the finiteness of
  `M_n`.
* `concS E χ hχ : GaloisCoeffSystem Gal(Qbar/ℚ)` is `GaloisCoeffSystem.ofTensor` of these data.
  `concX` is its coefficient sheaves on `Spec ℤ[1/(2M)]`, and `conc_hc` and `conc_htors` hold.
* At a deleted odd place `v`, for embedding data `Em` (`concEmb = coeffEmbedding` for `Ω_K = Qbar`),
  inertia acts trivially on `res P_n` (`conc_hP`). The proof combines `ρ_v(I_v)` fixing the `2`-power
  roots of unity (`OddPlaceEmbedding.ρ_fix_twoPowRoot`) with `cycCharLevel_eq_one_of_fix`.
* The glue's `ιs`, `hτ`, `hg` and `hNfin` then follow from `coeffLocalIsoOfTensor`,
  `coeffOfTensor_hτloc` and `coeffOfTensor_hgloc`, with `N_n = res A_n`, `P'_n = res P_n`
  descended to `D_v ⧸ I_v`, `πN = res τA`, `πP = descend (res τP)` and
  `rmul = descend (res r_γ)`. These are `concιs`, `conc_hτ`, `conc_hg` and `conc_hNfin`.
* `concιsK16` and `conc_hNfinK16` are the versions with no hypotheses, using `coeffEmbedding` and
  `coeff_hGS`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone

open scoped TensorProduct

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A `G`-module from a `DistribMulAction`. -/
def actionOfDistribMulAction (V : Type) [AddCommGroup V] [DistribMulAction G V] :
    Action AddCommGrpCat G where
  V := AddCommGrpCat.of V
  ρ :=
    { toFun g := End.of (AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom V g))
      map_one' := by
        apply End.ext
        ext x
        exact one_smul G x
      map_mul' g h := by
        apply End.ext
        ext x
        exact mul_smul g h x }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem actionOfDistribMulAction_ρ_apply (V : Type) [AddCommGroup V] [DistribMulAction G V]
    (g : G) (x : V) : ((actionOfDistribMulAction (G := G) V).ρ g).asHom.hom x = g • x := rfl

/-- A `DistribMulAction` with open stabilizers, as a discrete module. -/
def discModOfAction (V : Type) [AddCommGroup V] [DistribMulAction G V]
    (h : ∀ x : V, IsOpen (MulAction.stabilizer G x : Set G)) : DiscMod G :=
  DiscMod.mk (actionOfDistribMulAction V) (fun x => h x)

/-- An equivariant additive map, as a morphism of discrete modules. -/
def discModHomOfEquivariant {V W : Type} [AddCommGroup V] [DistribMulAction G V] [AddCommGroup W]
    [DistribMulAction G W] (hV : ∀ x : V, IsOpen (MulAction.stabilizer G x : Set G))
    (hW : ∀ x : W, IsOpen (MulAction.stabilizer G x : Set G)) (f : V →+ W)
    (hf : ∀ (g : G) (x : V), f (g • x) = g • f x) :
    discModOfAction V hV ⟶ discModOfAction W hW :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom f
      comm := fun g => by
        ext x
        exact hf g x }

omit [IsTopologicalGroup G] in
theorem discModHomOfEquivariant_apply {V W : Type} [AddCommGroup V] [DistribMulAction G V]
    [AddCommGroup W] [DistribMulAction G W] (hV : ∀ x : V, IsOpen (MulAction.stabilizer G x : Set G))
    (hW : ∀ x : W, IsOpen (MulAction.stabilizer G x : Set G)) (f : V →+ W)
    (hf : ∀ (g : G) (x : V), f (g • x) = g • f x) (x : V) :
    (discModHomOfEquivariant hV hW f hf).hom.hom.hom x = f x := rfl

/-- `f ↦ 1 ⊗ f` as a ring homomorphism on endomorphisms. -/
def endTensRight (A P : DiscMod G) : End P →+* End (tensObj A P) where
  toFun f := End.of (tensMapRight A f.asHom)
  map_one' := by
    apply End.ext
    apply tensObj_hom_ext
    intro a x
    rfl
  map_mul' f g := by
    apply End.ext
    apply tensObj_hom_ext
    intro a x
    rfl
  map_zero' := by
    apply End.ext
    apply tensObj_hom_ext
    intro a x
    change a ⊗ₜ (0 : P.obj.V) = 0
    rw [TensorProduct.tmul_zero]
  map_add' f g := by
    apply End.ext
    apply tensObj_hom_ext
    intro a x
    change a ⊗ₜ (f.asHom.hom.hom.hom x + g.asHom.hom.hom.hom x) =
      a ⊗ₜ f.asHom.hom.hom.hom x + a ⊗ₜ g.asHom.hom.hom.hom x
    rw [TensorProduct.tmul_add]

theorem endTensRight_asHom (A P : DiscMod G) (f : End P) :
    (endTensRight A P f).asHom = tensMapRight A f.asHom := rfl

end Generic

section Concrete

/-- `Qbar = AlgebraicClosure ℚ`. -/
abbrev Qb : Type := AlgebraicClosure ℚ

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **`A_n = T/2ⁿ(χ)`** as a discrete `Gal(Qbar/ℚ)`-module. -/
def concA (n : ℕ) : DiscMod Gal(Qb/ℚ) :=
  discModOfAction (ellTorsionTwist E Qb n χ) (isOpen_stabilizer_ellTorsionTwist n χ hχ)

/-- **`P_n = ℤ/2ⁿ[Γ_n]`** with the inverse deck action. -/
def concP (n : ℕ) : DiscMod Gal(Qb/ℚ) :=
  discModOfAction (cycLevelDeck Qb n) (isOpen_stabilizer_cycLevelDeck n)

/-- `τA : A_{n+1} → A_n`, `P ↦ 2P`. -/
def concτA (n : ℕ) : concA E χ hχ (n + 1) ⟶ concA E χ hχ n :=
  discModHomOfEquivariant _ _ (ellTorsionTwistTransition n χ) (ellTorsionTwistTransition_smul n χ)

/-- `τP : P_{n+1} → P_n`, the reduction `cycTransition`. -/
def concτP (n : ℕ) : concP (n + 1) ⟶ concP n :=
  discModHomOfEquivariant _ _ (cycLevelDeckTransition n) (cycLevelDeckTransition_smul n)

/-- Multiplication by `r ∈ ℤ/2ⁿ[Γ_n]` on `P_n`. -/
def cycLevelDeckMul (n : ℕ) (r : cycLevel n) : cycLevelDeck Qb n →+ cycLevelDeck Qb n where
  toFun x := cycLevelDeck.mk (r * x.val)
  map_zero' := cycLevelDeck.ext (by
    rw [cycLevelDeck.val_mk, cycLevelDeck.val_zero, mul_zero])
  map_add' x y := cycLevelDeck.ext (by
    rw [cycLevelDeck.val_mk, cycLevelDeck.val_add, cycLevelDeck.val_add, cycLevelDeck.val_mk,
      cycLevelDeck.val_mk, mul_add])

theorem cycLevelDeckMul_smul (n : ℕ) (r : cycLevel n) (g : Gal(Qb/ℚ)) (x : cycLevelDeck Qb n) :
    cycLevelDeckMul n r (g • x) = g • cycLevelDeckMul n r x := by
  apply cycLevelDeck.ext
  change r * (MonoidAlgebra.single (cycCharLevel Qb n g)⁻¹ 1 * x.val) =
    MonoidAlgebra.single (cycCharLevel Qb n g)⁻¹ 1 * (r * x.val)
  rw [← mul_assoc, ← mul_assoc, mul_comm r]

/-- **The `O_n`-action on `P_n`**: multiplication. -/
def concActP (n : ℕ) : cycLevel n →+* End (concP n) where
  toFun r := End.of (discModHomOfEquivariant _ _ (cycLevelDeckMul n r) (cycLevelDeckMul_smul n r))
  map_one' := by
    apply End.ext
    ext x
    change (cycLevelDeck.mk (1 * x.val) : cycLevelDeck Qb n) = x
    exact cycLevelDeck.ext (one_mul x.val)
  map_mul' r s := by
    apply End.ext
    ext x
    rw [End.mul_asHom]
    change cycLevelDeck.mk ((r * s) * x.val) =
      (cycLevelDeck.mk (r * (cycLevelDeck.mk (Qbar := Qb) (s * x.val)).val) : cycLevelDeck Qb n)
    rw [cycLevelDeck.val_mk, mul_assoc]
  map_zero' := by
    apply End.ext
    ext x
    change (cycLevelDeck.mk (0 * x.val) : cycLevelDeck Qb n) = (0 : cycLevelDeck Qb n)
    exact cycLevelDeck.ext (zero_mul x.val)
  map_add' r s := by
    apply End.ext
    ext x
    change (cycLevelDeck.mk ((r + s) * x.val) : cycLevelDeck Qb n) =
      (cycLevelDeck.mk (r * x.val) : cycLevelDeck Qb n) + cycLevelDeck.mk (s * x.val)
    exact cycLevelDeck.ext (add_mul r s x.val)

/-- **The `O_n`-action on `M_n = A_n ⊗ P_n`**: `1 ⊗ (multiplication)`. -/
def concAct (n : ℕ) :
    cycLevel n →+* End (show DiscreteModCat Gal(Qb/ℚ) from tensObj (concA E χ hχ n) (concP n)) :=
  (endTensRight (concA E χ hχ n) (concP n)).comp (concActP n)

/-- `r_γ`: multiplication by `[γ]` on `P_n` (`cycLevelMul`). -/
def concRG (n : ℕ) (γ : CycGroup n) : concP n ⟶ concP n :=
  discModHomOfEquivariant _ _ (cycLevelMul n γ) (cycLevelMul_smul n γ)

omit [E.IsElliptic] in
/-- **`hact`**: the group element `[γ]` acts by `1 ⊗ r_γ`. -/
theorem concHact (n : ℕ) (γ : CycGroup n) :
    (concAct E χ hχ n (MonoidAlgebra.single γ 1)).asHom =
      tensMapRight (concA E χ hχ n) (concRG n γ) := rfl

omit [E.IsElliptic] in
/-- **`compat`**: the actions commute with the transitions. -/
theorem concCompat :
    IsCompatAction cycTransition
      (fun n => (show DiscreteModCat Gal(Qb/ℚ) from tensObj (concA E χ hχ n) (concP n)))
      (fun n => tensMap (concτA E χ hχ n) (concP (n + 1)) ≫ tensMapRight (concA E χ hχ n) (concτP n))
      (concAct E χ hχ) := by
  intro n r
  apply tensObj_hom_ext
  intro a x
  change ellTorsionTwistTransition n χ a ⊗ₜ cycLevelDeckTransition n (cycLevelDeckMul (n + 1) r x) =
    ellTorsionTwistTransition n χ a ⊗ₜ cycLevelDeckMul n (cycTransition n r) (cycLevelDeckTransition n x)
  congr 1
  apply cycLevelDeck.ext
  change cycTransition n (r * x.val) = cycTransition n r * cycTransition n x.val
  exact map_mul _ _ _

/-- `2ⁿ` kills `P_n`. -/
theorem cycLevelDeck_two_pow_nsmul (n : ℕ) (x : cycLevelDeck Qb n) : (2 ^ n : ℕ) • x = 0 := by
  apply cycLevelDeck.ext
  change (2 ^ n : ℕ) • x.val = 0
  rw [nsmul_eq_mul]
  have h : ((2 ^ n : ℕ) : cycLevel n) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (2 ^ n)) (cycLevel n)), ZMod.natCast_self, map_zero]
  rw [h, zero_mul]

omit [E.IsElliptic] in
/-- **`tors`**: `2ⁿ` kills `M_n`. -/
theorem concTors (n : ℕ) :
    (2 ^ n : ℕ) • 𝟙 (show DiscreteModCat Gal(Qb/ℚ) from tensObj (concA E χ hχ n) (concP n)) = 0 := by
  apply tensObj_hom_ext
  intro a x
  change (2 ^ n : ℕ) • (a ⊗ₜ[ℤ] x) = 0
  rw [← TensorProduct.tmul_smul, show (2 ^ n : ℕ) • x = 0 from cycLevelDeck_two_pow_nsmul n x,
    TensorProduct.tmul_zero]

/-- **The concrete coefficient system** `M_n = T/2ⁿ(χ) ⊗ ℤ/2ⁿ[Γ_n]`. -/
def concS : GaloisCoeffSystem Gal(Qb/ℚ) :=
  GaloisCoeffSystem.ofTensor (concA E χ hχ) concP (concτA E χ hχ) concτP (concAct E χ hχ)
    (concCompat E χ hχ) (concTors E χ hχ)

/-- **`Finite M_n`.** -/
instance concFinite (n : ℕ) :
    Finite (ObjectProperty.FullSubcategory.obj ((concS E χ hχ).mod n)).V := by
  change Finite (ellTorsionTwist E Qb n χ ⊗[ℤ] cycLevelDeck Qb n)
  have : Finite (ellTorsionTwist E Qb n χ) := inferInstanceAs (Finite (ellTorsion E Qb n))
  have : Module.Finite ℤ (ellTorsionTwist E Qb n χ) := Module.Finite.of_finite
  have : Module.Finite ℤ (cycLevelDeck Qb n) := Module.Finite.of_finite
  have htors : ∀ t : ellTorsionTwist E Qb n χ ⊗[ℤ] cycLevelDeck Qb n, (2 ^ n : ℕ) • t = 0 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
      rw [← TensorProduct.tmul_smul, cycLevelDeck_two_pow_nsmul, TensorProduct.tmul_zero]
    | add s t hs ht => rw [smul_add, hs, ht, add_zero]
  have : Module.Finite ℤ (ellTorsionTwist E Qb n χ ⊗[ℤ] cycLevelDeck Qb n) :=
    Module.Finite.tensorProduct ℤ _ _
  refine Module.finite_of_fg_torsion _ (fun t => ⟨⟨((2 ^ n : ℕ) : ℤ), ?_⟩, ?_⟩)
  · exact mem_nonZeroDivisors_of_ne_zero (by positivity)
  · change ((2 ^ n : ℕ) : ℤ) • t = 0
    rw [natCast_zsmul]
    exact htors t

variable {M : ℕ} [NeZero M]

/-- **(A)** The concrete coefficient sheaves `X n = η_* M̃_n` on `Spec ℤ[1/(2M)]`. -/
abbrev concX (n : ℕ) : EtaleAb (k16U ℚ M) :=
  coeffX (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n

omit [E.IsElliptic] in
/-- **`hc`** for the concrete system. -/
theorem conc_hc :
    IsCompatAction cycTransition (concX (M := M) E χ hχ)
      (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ))
      (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) :=
  coeff_hc Qb _ _ _

omit [E.IsElliptic] in
/-- **`htors`** for the concrete system. -/
theorem conc_htors (n : ℕ) : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (concX (M := M) E χ hχ n) = 0 :=
  coeff_htors Qb _ _ _ n

end Concrete

section Place

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
  {M : ℕ} [NeZero M] {v : oddClosedSupport ℚ M}
  {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing ℚ v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (katoOddPlaceStrict ℚ v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict ℚ v Ω) (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω]
  (Em : OddPlaceEmbedding v Ω Ω' Qb)

/-- `res_{D_v}` along `ρ_v` (and `π = id`). -/
abbrev concRes : DiscreteModCat Gal(Qb/ℚ) ⥤ DiscMod (katoOddPlaceD ℚ v Ω Ω') :=
  coeffLocRes Em (MonoidHom.id _) continuous_id

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`κ_n ∘ ρ_v` is trivial on inertia.** -/
theorem conc_cycCharLevel_inertia (n : ℕ) (i : katoOddPlaceD ℚ v Ω Ω')
    (hi : i ∈ katoOddPlaceI ℚ v Ω Ω') : cycCharLevel Qb n (Em.ρ i) = 1 := by
  have : NeZero ((2 ^ (n + 2) : ℕ) : Qb) := ⟨by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ two_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qb (2 ^ (n + 2))
  exact cycCharLevel_eq_one_of_fix n (Em.ρ i) hζ
    (Em.ρ_fix_twoPowRoot i hi (n + 2) ζ hζ.pow_eq_one)

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hP`**: inertia acts trivially on `res_{D_v} P_n`. -/
theorem conc_hP (n : ℕ) :
    ∀ i ∈ katoOddPlaceI ℚ v Ω Ω', (DiscMod.obj ((concRes Em).obj (concP n))).ρ i = 1 := by
  intro i hi
  apply End.ext
  ext x
  change (cycLevelDeck.mk (MonoidAlgebra.single (cycCharLevel Qb n (Em.ρ i))⁻¹ 1 * x.val) :
    cycLevelDeck Qb n) = x
  rw [conc_cycCharLevel_inertia Em n i hi, inv_one, ← MonoidAlgebra.one_def, one_mul]
  rfl

/-- `N_n = res_{D_v} A_n`. -/
abbrev concN (n : ℕ) : DiscMod (katoOddPlaceD ℚ v Ω Ω') := (concRes Em).obj (concA E χ hχ n)

/-- `P'_n = res_{D_v} P_n`, descended to `D_v ⧸ I_v`. -/
abbrev concPd (n : ℕ) : DiscMod (katoOddPlaceD ℚ v Ω Ω' ⧸ katoOddPlaceI ℚ v Ω Ω') :=
  descendDisc _ ((concRes Em).obj (concP n)) (conc_hP Em n)

/-- The local identification `res_{D_v} M_n ≅ levelTwist I P'_n N_n` (definitional). -/
def concEloc (n : ℕ) :
    (concRes Em).obj ((concS E χ hχ).mod n) ≅
      levelTwist (katoOddPlaceI ℚ v Ω Ω') (concPd Em n) (concN E χ hχ Em n) :=
  coeffLocalIsoOfTensor Em (MonoidHom.id _) continuous_id _ (concA E χ hχ n) (concP n) (conc_hP Em n)

/-- `πN = res τA`. -/
abbrev concπN (n : ℕ) : concN E χ hχ Em (n + 1) ⟶ concN E χ hχ Em n := (concRes Em).map (concτA E χ hχ n)

/-- `πP = descend (res τP)`. -/
abbrev concπP (n : ℕ) : concPd Em (n + 1) ⟶ concPd Em n :=
  descendDiscMap _ (conc_hP Em (n + 1)) (conc_hP Em n) ((concRes Em).map (concτP n))

/-- `rmul = descend (res r_γ)`. -/
abbrev concRmul (n : ℕ) (γ : CycGroup n) : concPd Em n ⟶ concPd Em n :=
  descendDiscMap _ (conc_hP Em n) (conc_hP Em n) ((concRes Em).map (concRG n γ))

omit [E.IsElliptic] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
theorem concHτloc (n : ℕ) :
    (concRes Em).map ((concS E χ hχ).trans n) ≫ (concEloc E χ hχ Em n).hom =
      (concEloc E χ hχ Em (n + 1)).hom ≫
        levelTwistMap (katoOddPlaceI ℚ v Ω Ω') (concπN E χ hχ Em n) (concπP Em n) :=
  coeffOfTensor_hτloc Em (MonoidHom.id _) continuous_id _ (concA E χ hχ) concP (concτA E χ hχ) concτP
    (concAct E χ hχ) (concCompat E χ hχ) (concTors E χ hχ) (fun n => conc_hP Em n) n

omit [E.IsElliptic] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
theorem concHgloc (n : ℕ) (γ : CycGroup n) :
    (concRes Em).map (((concS E χ hχ).act n (MonoidAlgebra.single γ 1)).asHom) ≫
        (concEloc E χ hχ Em n).hom =
      (concEloc E χ hχ Em n).hom ≫ tensMapRight (concN E χ hχ Em n)
        ((inflationFunctor (katoOddPlaceI ℚ v Ω Ω')).map (concRmul Em n γ)) :=
  coeffOfTensor_hgloc Em (MonoidHom.id _) continuous_id _ (concA E χ hχ) concP (concτA E χ hχ) concτP
    (concAct E χ hχ) (concCompat E χ hχ) (concTors E χ hχ) (fun n => conc_hP Em n) concRG
    (concHact E χ hχ) n γ

variable (hGS : ∀ G : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat,
    IsIso ((etaleInverseImageAdjunction (coeffEta (K := ℚ) (M := M))).counit.app G))

/-- **`ιs`** for the concrete system. -/
def concιs (n : ℕ) :
    (katoGapANFunctor ℚ v Ω Ω').obj (concX (M := M) E χ hχ n) ≅
      levelTwist (katoOddPlaceI ℚ v Ω Ω') (concPd Em n) (concN E χ hχ Em n) :=
  coeffιs Em hGS (MonoidHom.id _) continuous_id (concS E χ hχ) _ (concPd Em) (concN E χ hχ Em)
    (concEloc E χ hχ Em) n

omit [E.IsElliptic] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hτ`** for the concrete system. -/
theorem conc_hτ (n : ℕ) :
    (katoGapANFunctor ℚ v Ω Ω').map
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n) ≫
        (concιs E χ hχ Em hGS n).hom =
      (concιs E χ hχ Em hGS (n + 1)).hom ≫
        levelTwistMap (katoOddPlaceI ℚ v Ω Ω') (concπN E χ hχ Em n) (concπP Em n) :=
  coeff_hτ Em hGS (MonoidHom.id _) continuous_id (concS E χ hχ) _ (concPd Em) (concN E χ hχ Em)
    (concπN E χ hχ Em) (concπP Em) (concEloc E χ hχ Em) (concHτloc E χ hχ Em) n

omit [E.IsElliptic] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hg`** for the concrete system. -/
theorem conc_hg (n : ℕ) (γ : CycGroup n) :
    (katoGapANFunctor ℚ v Ω Ω').map ((coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id
        (concS E χ hχ) n (MonoidAlgebra.single γ 1)).asHom) ≫ (concιs E χ hχ Em hGS n).hom =
      (concιs E χ hχ Em hGS n).hom ≫ tensMapRight (concN E χ hχ Em n)
        ((inflationFunctor (katoOddPlaceI ℚ v Ω Ω')).map (concRmul Em n γ)) :=
  coeff_hg Em hGS (MonoidHom.id _) continuous_id (concS E χ hχ) _ (concPd Em) (concN E χ hχ Em)
    (concRmul Em) (concEloc E χ hχ Em) (concHgloc E χ hχ Em) n γ

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
include Em hGS in
/-- **`hNfin`** for the concrete system. -/
theorem conc_hNfin (n : ℕ) :
    Finite ((katoGapANFunctor ℚ v Ω Ω').obj (concX (M := M) E χ hχ n)).obj.V :=
  coeff_hNfin Em hGS (MonoidHom.id _) continuous_id (concS E χ hχ) n

end Place

section PlaceK16

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
  {M : ℕ} [NeZero M] (v : oddClosedSupport ℚ M)
  (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing ℚ v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (katoOddPlaceStrict ℚ v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict ℚ v Ω) (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω]
  [IsSepClosed Ω']

/-- The embedding data at `v` for `Ω_K = Qbar` (`coeffEmbedding`). -/
abbrev concEmb : OddPlaceEmbedding v Ω Ω' Qb := coeffEmbedding v Ω Ω' Qb

/-- **`ιs`, with no hypotheses**: `N_v(X n) ≅ levelTwist I_v P'_n N_n`. -/
def concιsK16 (n : ℕ) :
    (katoGapANFunctor ℚ v Ω Ω').obj (concX (M := M) E χ hχ n) ≅
      levelTwist (katoOddPlaceI ℚ v Ω Ω') (concPd (concEmb v Ω Ω') n)
        (concN E χ hχ (concEmb v Ω Ω') n) :=
  concιs E χ hχ (concEmb v Ω Ω') coeff_hGS n

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) Ω] in
/-- **`hNfin`, with no hypotheses.** -/
theorem conc_hNfinK16 (n : ℕ) :
    Finite ((katoGapANFunctor ℚ v Ω Ω').obj (concX (M := M) E χ hχ n)).obj.V :=
  conc_hNfin E χ hχ (concEmb v Ω Ω') coeff_hGS n

end PlaceK16

end ZInQ.Contrib.K16CoeffSheaf
