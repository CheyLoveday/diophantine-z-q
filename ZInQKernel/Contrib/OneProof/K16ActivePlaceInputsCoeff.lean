import ZInQKernel.Contrib.OneProof.K16CycProjBridge
import ZInQKernel.Contrib.OneProof.K16ActivePlaceErrorShape

/-! # The coefficient `P_n = ℤ/2ⁿ[Γ_n]` of the active-place error modules

Let `D` be a topological group (the decomposition group of an active place), and

* `χ : ∀ n, D →* (ℤ/2ⁿ⁺²)ˣ` a family of cyclotomic characters, compatible under reduction
  (`IsCycCharCompat χ`: `χ n = cycUnitReduction n ∘ χ (n + 1)`), each with open kernel;
* `ε : D →* ℤˣ` a sign character with open kernel (the quadratic twist).

Then `P_n = cycLevel n = ℤ/2ⁿ[Γ_n]` is a discrete `D`-module (`deckCoeff χ ε hχ hε n`) with
`g • x = ε(g) [γ_n g]⁻¹ x`, where `γ_n = cycProjHom n ∘ χ n = deckGamma n (χ n)`
(`deckCoeff_ρ_apply`; for `ε = 1` it is `deckAct`, `deckCoeff_ρ_apply_deckAct`).

* `cycProj_reduction`: `cycGroupReduction n (cycProj (n + 1) u) = cycProj n (u mod 2ⁿ⁺²)`, from
  `cycProj_spec` / `cycProj_unique`; hence `deckGamma_reduction`.
* `deckCoeffAct χ ε hχ hε : ∀ n, cycIwasawaRing →+* End (deckCoeff χ ε hχ hε n)`: `Λ` acting by
  multiplication through `seqRingLimProj cycTransition n`, by `D`-endomorphisms (`Γ_n` is
  abelian); `deckCoeffAct_apply`.
* `deckCoeffRed χ ε hχ hε hc : ∀ n, deckCoeff … (n + 1) ⟶ deckCoeff … n`: the morphism of
  discrete modules induced by `cycTransition n`; `deckCoeffRed_apply`.
* `deckCoeffAct_comm`: `(deckCoeffAct (n+1) a).asHom ≫ deckCoeffRed n =
  deckCoeffRed n ≫ (deckCoeffAct n a).asHom` (from `seqRingLimProj_compat`).
* `cycCharOfPadic χ₂`: the compatible family attached to a `2`-adic character
  `χ₂ : D →* ℤ_[2]ˣ`, with `cycCharOfPadic_compat`.
-/

open CategoryTheory ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Manuscript.RC.IwasawaLimit

noncomputable section

universe u

namespace ZInQ.Contrib.K16LocalCone

section CycProj

lemma cycUnit_dvd (n : ℕ) : 2 ^ (n + 2) ∣ 2 ^ (n + 1 + 2) := pow_dvd_pow 2 (by omega)

/-- The reduction `(ℤ/2ⁿ⁺³)ˣ →* (ℤ/2ⁿ⁺²)ˣ`. -/
def cycUnitReduction (n : ℕ) : (ZMod (2 ^ (n + 1 + 2)))ˣ →* (ZMod (2 ^ (n + 2)))ˣ :=
  Units.map (ZMod.castHom (cycUnit_dvd n) (ZMod (2 ^ (n + 2)))).toMonoidHom

lemma cycUnitReduction_coe (n : ℕ) (u : (ZMod (2 ^ (n + 1 + 2)))ˣ) :
    ((cycUnitReduction n u : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) =
      ZMod.castHom (cycUnit_dvd n) (ZMod (2 ^ (n + 2))) (u : ZMod (2 ^ (n + 1 + 2))) := rfl

/-- The value of the reduction `ℤ/2ⁿ⁺¹ → ℤ/2ⁿ` is the value modulo `2ⁿ`. -/
lemma cycCoeffReduction_val (n : ℕ) (x : ZMod (2 ^ (n + 1))) :
    (cycCoeffReduction n x).val = x.val % 2 ^ n := by
  rw [cycCoeffReduction, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

/-- **Compatibility of `cycProj` with reduction**: the image of `cycProj (n + 1) u` in `Γ_n` is
`cycProj n` of the reduction of `u`. -/
theorem cycProj_reduction (n : ℕ) (u : (ZMod (2 ^ (n + 1 + 2)))ˣ) :
    cycGroupReduction n (ZInQ.Manuscript.RC.Even.cycProj (n + 1) u) =
      ZInQ.Manuscript.RC.Even.cycProj n (cycUnitReduction n u) := by
  obtain ⟨ε, hε, h⟩ := ZInQ.Manuscript.RC.Even.cycProj_spec (n + 1) u
  apply ZInQ.Manuscript.RC.Even.cycProj_unique hε
  have h' := congrArg (ZMod.castHom (cycUnit_dvd n) (ZMod (2 ^ (n + 2)))) h
  rw [map_pow, map_ofNat, map_mul, map_intCast] at h'
  rw [cycUnitReduction_coe, ← h']
  change (5 : ZMod (2 ^ (n + 2))) ^ (cycCoeffReduction n (Multiplicative.toAdd
      (ZInQ.Manuscript.RC.Even.cycProj (n + 1) u))).val = _
  rw [cycCoeffReduction_val, ZInQ.Manuscript.RC.Even.five_pow_mod]

/-- The same for `cycProjHom`. -/
theorem cycProjHom_reduction (n : ℕ) (u : (ZMod (2 ^ (n + 1 + 2)))ˣ) :
    cycGroupReduction n (ZInQ.Manuscript.RC.Even.cycProjHom (n + 1) u) =
      ZInQ.Manuscript.RC.Even.cycProjHom n (cycUnitReduction n u) :=
  cycProj_reduction n u

/-- A family of characters `χ n : G →* (ℤ/2ⁿ⁺²)ˣ` compatible under reduction. -/
def IsCycCharCompat {G : Type*} [Group G] (χ : ∀ n, G →* (ZMod (2 ^ (n + 2)))ˣ) : Prop :=
  ∀ n g, χ n g = cycUnitReduction n (χ (n + 1) g)

/-- **`γ_{n+1}` reduces to `γ_n`** for a compatible family of characters. -/
theorem deckGamma_reduction {G : Type*} [Group G] {χ : ∀ n, G →* (ZMod (2 ^ (n + 2)))ˣ}
    (hc : IsCycCharCompat χ) (n : ℕ) (g : G) :
    cycGroupReduction n (deckGamma (n + 1) (χ (n + 1)) g) = deckGamma n (χ n) g := by
  change cycGroupReduction n (ZInQ.Manuscript.RC.Even.cycProjHom (n + 1) (χ (n + 1) g)) =
    ZInQ.Manuscript.RC.Even.cycProjHom n (χ n g)
  rw [cycProjHom_reduction, hc n g]

/-- The compatible family attached to a `2`-adic character `χ₂ : G →* ℤ_[2]ˣ`. -/
def cycCharOfPadic {G : Type*} [Group G] (χ₂ : G →* ℤ_[2]ˣ) (n : ℕ) :
    G →* (ZMod (2 ^ (n + 2)))ˣ :=
  (Units.map (PadicInt.toZModPow (p := 2) (n + 2)).toMonoidHom).comp χ₂

theorem cycCharOfPadic_compat {G : Type*} [Group G] (χ₂ : G →* ℤ_[2]ˣ) :
    IsCycCharCompat (cycCharOfPadic χ₂) := by
  intro n g
  apply Units.ext
  change PadicInt.toZModPow (n + 2) (χ₂ g : ℤ_[2]) =
    ZMod.castHom (cycUnit_dvd n) (ZMod (2 ^ (n + 2)))
      (PadicInt.toZModPow (n + 1 + 2) (χ₂ g : ℤ_[2]))
  rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow _ _ (by omega)]

end CycProj

section Level

/-- The reduction `cycTransition n` on a basis element: `[a] r ↦ [a mod 2ⁿ] (r mod 2ⁿ)`. -/
lemma cycTransition_single (n : ℕ) (a : CycGroup (n + 1)) (r : ZMod (2 ^ (n + 1))) :
    cycTransition n (MonoidAlgebra.single a r) =
      MonoidAlgebra.single (cycGroupReduction n a) (cycCoeffReduction n r) := by
  simp only [cycTransition, RingHom.coe_comp, Function.comp_apply,
    MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]

end Level

section Coeff

variable {D : Type} [Group D] (χ : ∀ n, D →* (ZMod (2 ^ (n + 2)))ˣ) (ε : D →* ℤˣ)

/-- The scalar by which `g` acts on `P_n`: `ε(g) [γ_n g]⁻¹`. -/
def deckTwist (n : ℕ) : D →* cycLevel n where
  toFun g := MonoidAlgebra.single (deckGamma n (χ n) g)⁻¹ (((ε g : ℤˣ) : ℤ) : ZMod (2 ^ n))
  map_one' := by
    rw [map_one, map_one, inv_one, Units.val_one, Int.cast_one, ← MonoidAlgebra.one_def]
  map_mul' g h := by
    rw [MonoidAlgebra.single_mul_single, map_mul, map_mul, mul_inv_rev, mul_comm _ (_)⁻¹,
      Units.val_mul, Int.cast_mul]

lemma deckTwist_apply (n : ℕ) (g : D) :
    deckTwist χ ε n g =
      MonoidAlgebra.single (deckGamma n (χ n) g)⁻¹ (((ε g : ℤˣ) : ℤ) : ZMod (2 ^ n)) := rfl

/-- `P_n = ℤ/2ⁿ[Γ_n]` as a `D`-module, `g • x = ε(g) [γ_n g]⁻¹ x`. -/
def deckCoeffAction (n : ℕ) : Action AddCommGrpCat.{0} D where
  V := AddCommGrpCat.of (cycLevel n)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (deckTwist χ ε n g)))
      map_one' := by
        refine End.ext (AddCommGrpCat.ext fun (x : cycLevel n) => ?_)
        change deckTwist χ ε n 1 * x = x
        rw [map_one, one_mul]
      map_mul' := fun g h => by
        refine End.ext (AddCommGrpCat.ext fun (x : cycLevel n) => ?_)
        change deckTwist χ ε n (g * h) * x = deckTwist χ ε n g * (deckTwist χ ε n h * x)
        rw [map_mul, mul_assoc] }

variable {χ ε} in
lemma deckTwist_eq_one {n : ℕ} {g : D} (hχ : χ n g = 1) (hε : ε g = 1) :
    deckTwist χ ε n g = 1 := by
  have hγ : deckGamma n (χ n) g = 1 := by
    change ZInQ.Manuscript.RC.Even.cycProjHom n (χ n g) = 1
    rw [hχ, map_one]
  rw [deckTwist_apply, hγ, hε, inv_one, Units.val_one, Int.cast_one, ← MonoidAlgebra.one_def]

variable [TopologicalSpace D] [IsTopologicalGroup D]

/-- The action is discrete when `χ n` and `ε` have open kernels. -/
theorem deckCoeffAction_isDiscrete (hχ : ∀ n, IsOpen ((χ n).ker : Set D))
    (hε : IsOpen (ε.ker : Set D)) (n : ℕ) : IsDiscreteAction D (deckCoeffAction χ ε n) := by
  intro (x : cycLevel n)
  refine isOpen_stab_of_le (H := (χ n).ker ⊓ ε.ker) ?_ ?_
  · rw [Subgroup.coe_inf]
    exact (hχ n).inter hε
  · intro g hg
    change deckTwist χ ε n g * x = x
    rw [deckTwist_eq_one (MonoidHom.mem_ker.mp hg.1) (MonoidHom.mem_ker.mp hg.2), one_mul]

variable (hχ : ∀ n, IsOpen ((χ n).ker : Set D)) (hε : IsOpen (ε.ker : Set D))

/-- **The coefficient `P_n = ℤ/2ⁿ[Γ_n]` as a discrete `D`-module**, `g • x = ε(g) [γ_n g]⁻¹ x`
with `γ_n = cycProjHom n ∘ χ n`. -/
def deckCoeff (n : ℕ) : DiscMod D :=
  DiscMod.mk (deckCoeffAction χ ε n) (deckCoeffAction_isDiscrete χ ε hχ hε n)

lemma deckCoeff_V (n : ℕ) : (deckCoeff χ ε hχ hε n).obj.V = AddCommGrpCat.of (cycLevel n) := rfl

lemma deckCoeff_ρ_apply (n : ℕ) (g : D) (x : cycLevel n) :
    ((deckCoeff χ ε hχ hε n).obj.ρ g).asHom.hom x =
      MonoidAlgebra.single (deckGamma n (χ n) g)⁻¹ (((ε g : ℤˣ) : ℤ) : ZMod (2 ^ n)) * x := rfl

/-- On the kernel of `ε` the action is the inverse deck action `deckAct` of `K16CycProjBridge`. -/
lemma deckCoeff_ρ_apply_deckAct (n : ℕ) (g : D) (hg : ε g = 1) (x : cycLevel n) :
    ((deckCoeff χ ε hχ hε n).obj.ρ g).asHom.hom x = deckAct n (χ n) g x := by
  rw [deckCoeff_ρ_apply, hg, Units.val_one, Int.cast_one]
  rfl

/-- Multiplication by `c ∈ cycLevel n`, a `D`-endomorphism of `P_n` (`Γ_n` is abelian). -/
def deckCoeffMul (n : ℕ) (c : cycLevel n) : deckCoeff χ ε hχ hε n ⟶ deckCoeff χ ε hχ hε n :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.mulRight c)
      comm := fun g => AddCommGrpCat.ext fun (x : cycLevel n) => by
        change deckTwist χ ε n g * x * c = deckTwist χ ε n g * (x * c)
        rw [mul_assoc] }

lemma deckCoeffMul_apply (n : ℕ) (c x : cycLevel n) :
    (deckCoeffMul χ ε hχ hε n c).hom.hom.hom x = x * c := rfl

/-- `cycLevel n →+* End P_n`, `c ↦ (x ↦ x c)`. -/
def deckCoeffLevelAct (n : ℕ) : cycLevel n →+* End (deckCoeff χ ε hχ hε n) where
  toFun c := End.of (deckCoeffMul χ ε hχ hε n c)
  map_one' := End.ext (DiscMod.hom_ext fun (x : cycLevel n) => mul_one x)
  map_mul' a b := End.ext (DiscMod.hom_ext fun (x : cycLevel n) => by
    change x * (a * b) = x * b * a
    rw [mul_assoc, mul_comm b a])
  map_zero' := End.ext (DiscMod.hom_ext fun (x : cycLevel n) => mul_zero x)
  map_add' a b := End.ext (DiscMod.hom_ext fun (x : cycLevel n) => by
    change x * (a + b) = x * a + x * b
    rw [mul_add])

/-- **`actP`**: `Λ = cycIwasawaRing` acting on `P_n` through
`seqRingLimProj cycTransition n : Λ →+* cycLevel n`, by `D`-endomorphisms. -/
def deckCoeffAct (n : ℕ) : cycIwasawaRing →+* End (deckCoeff χ ε hχ hε n) :=
  (deckCoeffLevelAct χ ε hχ hε n).comp (seqRingLimProj cycTransition n)

lemma deckCoeffAct_apply (n : ℕ) (a : cycIwasawaRing) (x : cycLevel n) :
    (deckCoeffAct χ ε hχ hε n a).asHom.hom.hom.hom x = x * seqRingLimProj cycTransition n a := rfl

/-- The `Λ`-action commutes with the `D`-action. -/
lemma deckCoeffAct_comm_ρ (n : ℕ) (a : cycIwasawaRing) (g : D) :
    ((deckCoeff χ ε hχ hε n).obj.ρ g).asHom ≫ (deckCoeffAct χ ε hχ hε n a).asHom.hom.hom =
      (deckCoeffAct χ ε hχ hε n a).asHom.hom.hom ≫ ((deckCoeff χ ε hχ hε n).obj.ρ g).asHom :=
  (deckCoeffAct χ ε hχ hε n a).asHom.hom.comm g

variable {χ} (hc : IsCycCharCompat χ)
include hc

omit [TopologicalSpace D] [IsTopologicalGroup D] in
/-- `cycTransition n` maps the scalar `ε(g) [γ_{n+1} g]⁻¹` to `ε(g) [γ_n g]⁻¹`. -/
lemma cycTransition_deckTwist (n : ℕ) (g : D) :
    cycTransition n (deckTwist χ ε (n + 1) g) = deckTwist χ ε n g := by
  rw [deckTwist_apply, cycTransition_single, map_inv, deckGamma_reduction hc, map_intCast,
    deckTwist_apply]

/-- **`rP`**: the reduction `P_{n+1} ⟶ P_n` induced by `cycTransition n`, a morphism of discrete
`D`-modules for a compatible family of characters. -/
def deckCoeffRed (n : ℕ) : deckCoeff χ ε hχ hε (n + 1) ⟶ deckCoeff χ ε hχ hε n :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (cycTransition n).toAddMonoidHom
      comm := fun g => AddCommGrpCat.ext fun (x : cycLevel (n + 1)) => by
        change cycTransition n (deckTwist χ ε (n + 1) g * x) =
          deckTwist χ ε n g * cycTransition n x
        rw [map_mul, cycTransition_deckTwist ε hc] }

lemma deckCoeffRed_apply (n : ℕ) (x : cycLevel (n + 1)) :
    (deckCoeffRed ε hχ hε hc n).hom.hom.hom x = cycTransition n x := rfl

/-- **`hrP`**: the `Λ`-actions commute with the reductions. -/
theorem deckCoeffAct_comm (n : ℕ) (a : cycIwasawaRing) :
    (deckCoeffAct χ ε hχ hε (n + 1) a).asHom ≫ deckCoeffRed ε hχ hε hc n =
      deckCoeffRed ε hχ hε hc n ≫ (deckCoeffAct χ ε hχ hε n a).asHom :=
  DiscMod.hom_ext fun (x : cycLevel (n + 1)) => by
    change cycTransition n (x * seqRingLimProj cycTransition (n + 1) a) =
      cycTransition n x * seqRingLimProj cycTransition n a
    rw [map_mul, seqRingLimProj_compat]

end Coeff

end ZInQ.Contrib.K16LocalCone
