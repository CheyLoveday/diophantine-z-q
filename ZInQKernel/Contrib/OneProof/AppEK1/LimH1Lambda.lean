import ZInQKernel.Contrib.OneProof.AppEK1.LambdaTower

/-!
# The `Λ`-module structure on `lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})`

For a twisted finite coefficient module `B ⊗ E[2^i]` (action `g ↦ β(g) ⊗ g`), multiplication by
`b ∈ B` is a `G_{ℚ,S}`-map, so it acts on `H¹_cont(G_{ℚ,S}, B ⊗ E[2^i])`; this gives a ring map
`mulH1 : B → End_ℤ H¹` (`cohMap_add` supplies additivity). The image of `2^i` is zero
(`mulH1_two_pow`), so a group map `j : Γ → B` extends to `gammaH1 : (ℤ/2^i)[Γ] → End_ℤ H¹`.

For the family modules `M_{n,i} = ℤ[Γ_n × G] ⊗ E[2^i]` of the retained class, with `Γ_n` acting
through `γ ↦ [(γ, 1)]`, these actions commute with the precision and level transition maps
(`precH1_gamma`, `levelH1_gamma`). Hence the compatible families `LimH1` form a module over the
completed group ring `ℤ₂[[Γ]] = CGR` and, through `lamCGR : Λ → ℤ₂[[Γ]]` (`t ↦ [γ₀] - 1`), over the
repository's `Λ = ℤ₂[[t]]` (`Module Lambda (LimH1 E fam hN)`).

The coefficient action of `Γ_n` is the deck action transported by the twisted corestriction
(`cor_deck_eq_gamma`): `cor((g z) ⊗ 1)` is `χ₀(g)[(κ_n g, ψ g)]` times `cor(z ⊗ 1)`, i.e. the deck
action of `g` on `H¹(G_{ℚ(ζ_{F2^n}),S}, E[2^i])` (`deckH1`, equal to `deckH1Quot` of its class)
becomes multiplication by the group element `[κ_n g]`, up to the character and the `G`-part.
Only finite torsion coefficients occur.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

/-! ### Additivity of the maps on cohomology -/

section Additivity

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M N : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M]
  [AddCommGroup N] [DistribMulAction G N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousAdd N] [ContinuousSMul G N]

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul G M] [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N]
  [ContinuousSMul G N] in
theorem addCompat {f g : M →ₗ[ℤ] N}
    (hf : ∀ (x : G) (m : M), f (x • m) = x • f m) (hg : ∀ (x : G) (m : M), g (x • m) = x • g m) :
    ∀ (x : G) (m : M), (f + g) (ContinuousMonoidHom.id G x • m) = x • (f + g) m := fun x m => by
  change (f + g) (x • m) = x • (f + g) m
  rw [LinearMap.add_apply, LinearMap.add_apply, hf, hg, smul_add]

theorem cochainsMap_add (f g : M →ₗ[ℤ] N)
    (hf : ∀ (x : G) (m : M), f (x • m) = x • f m) (hg : ∀ (x : G) (m : M), g (x • m) = x • g m) :
    contCochainsMap (ContinuousMonoidHom.id G) (f + g) continuous_of_discreteTopology
        (addCompat hf hg) =
      contCochainsMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf +
        contCochainsMap (ContinuousMonoidHom.id G) g continuous_of_discreteTopology hg := by
  ext n c
  rw [HomologicalComplex.add_f_apply, ModuleCat.hom_add, LinearMap.add_apply]
  rfl

/-- The map on cohomology is additive in the coefficient map. -/
theorem cohMap_add (f g : M →ₗ[ℤ] N)
    (hf : ∀ (x : G) (m : M), f (x • m) = x • f m) (hg : ∀ (x : G) (m : M), g (x • m) = x • g m)
    (n : ℕ) :
    contCohomologyMap (ContinuousMonoidHom.id G) (f + g) continuous_of_discreteTopology
        (addCompat hf hg) n =
      contCohomologyMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf n +
        contCohomologyMap (ContinuousMonoidHom.id G) g continuous_of_discreteTopology hg n := by
  change HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n + HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_add, cochainsMap_add]

/-- The zero coefficient map induces zero. -/
theorem cohMap_zero (h0 : ∀ (x : G) (m : M), (0 : M →ₗ[ℤ] N) (x • m) = x • (0 : M →ₗ[ℤ] N) m)
    (n : ℕ) :
    contCohomologyMap (ContinuousMonoidHom.id G) (0 : M →ₗ[ℤ] N) continuous_of_discreteTopology
      h0 n = 0 := by
  have h : contCohomologyMap (ContinuousMonoidHom.id G) (0 : M →ₗ[ℤ] N)
      continuous_of_discreteTopology h0 n =
      contCohomologyMap (ContinuousMonoidHom.id G) (0 : M →ₗ[ℤ] N) continuous_of_discreteTopology
        h0 n +
      contCohomologyMap (ContinuousMonoidHom.id G) (0 : M →ₗ[ℤ] N) continuous_of_discreteTopology
        h0 n :=
    (cohMap_congr (add_zero (0 : M →ₗ[ℤ] N)).symm h0 (addCompat h0 h0) n).trans
      (cohMap_add 0 0 h0 h0 n)
  have h' := congrArg (· - contCohomologyMap (ContinuousMonoidHom.id G) (0 : M →ₗ[ℤ] N)
    continuous_of_discreteTopology h0 n) h
  simpa using h'.symm

end Additivity

/-! ### A ring of coefficients acting on `H¹` -/

/-- The additive map `ℤ/n → R` when `n = 0` in `R`. -/
def zmodAddHom {R : Type*} [Ring R] (n : ℕ) (h : (n : R) = 0) : ZMod n →+ R :=
  ZMod.lift n ⟨Int.castAddHom R, by
    change ((n : ℤ) : R) = 0
    rw [Int.cast_natCast]
    exact h⟩

theorem zmodAddHom_intCast {R : Type*} [Ring R] (n : ℕ) (h : (n : R) = 0) (m : ℤ) :
    zmodAddHom n h (m : ZMod n) = (m : R) :=
  ZMod.lift_coe n _ m

/-- A ring map `ℤ/n → R` when `n = 0` in `R`. -/
def zmodRingHom {R : Type*} [Ring R] (n : ℕ) (h : (n : R) = 0) : ZMod n →+* R :=
  { zmodAddHom n h with
    map_one' := by
      change zmodAddHom n h 1 = 1
      rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by simp, zmodAddHom_intCast, Int.cast_one]
    map_mul' := fun x y => by
      change zmodAddHom n h (x * y) = zmodAddHom n h x * zmodAddHom n h y
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
      rw [← Int.cast_mul, zmodAddHom_intCast, zmodAddHom_intCast, zmodAddHom_intCast,
        Int.cast_mul] }

theorem zmodRingHom_intCast {R : Type*} [Ring R] (n : ℕ) (h : (n : R) = 0) (m : ℤ) :
    zmodRingHom n h (m : ZMod n) = (m : R) :=
  zmodAddHom_intCast n h m

section Generic

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} (E : WeierstrassCurve ℚ) {B : Type} [CommRing B]
  (β : GKS ℚ S →* Bˣ) [IsOpenKer β] (i : ℕ)

/-- `H¹_cont(G_{ℚ,S}, B ⊗ E[2^i])` for the twisted action `β`. -/
abbrev CoefH1 : Type :=
  contCohomology ℤ (GKS ℚ S) (CoefMod B β (Lev ℚ S E i)) 1

/-- Multiplication by `b` on `H¹`. -/
abbrev coefMulH1 (b : B) : CoefH1 E β i →ₗ[ℤ] CoefH1 E β i :=
  (contCohomologyMap (ContinuousMonoidHom.id _) (coefMul (T := Lev ℚ S E i) β b)
    continuous_of_discreteTopology (idCompat (coefMul_smul β b)) 1).hom

/-- **The coefficient ring acts on `H¹`**: `b ↦ (multiplication by b)_*`. -/
def mulH1 : B →+* Module.End ℤ (CoefH1 E β i) where
  toFun := coefMulH1 E β i
  map_one' := by
    change (contCohomologyMap _ _ _ _ 1).hom = LinearMap.id
    refine (congrArg ModuleCat.Hom.hom (cohMap_congr (G := GKS ℚ S)
      (coefMul_one (T := Lev ℚ S E i) β) _ (fun _ _ => rfl) 1)).trans ?_
    rw [cohMap_id]
    rfl
  map_mul' b b' := by
    change (contCohomologyMap _ _ _ _ 1).hom =
      (contCohomologyMap _ _ _ _ 1).hom ∘ₗ (contCohomologyMap _ _ _ _ 1).hom
    rw [← ModuleCat.hom_comp]
    exact congrArg ModuleCat.Hom.hom
      ((cohMap_congr (G := GKS ℚ S) (coefMul_mul (T := Lev ℚ S E i) β b b').symm _ _ 1).trans
        (cohMap_comp (G := GKS ℚ S) _ _ _ _ 1).symm)
  map_zero' := by
    change (contCohomologyMap _ _ _ _ 1).hom = 0
    have h0 : coefMul (T := Lev ℚ S E i) β 0 = 0 := by
      ext x
      exact zero_smul B x
    refine (congrArg ModuleCat.Hom.hom (cohMap_congr (G := GKS ℚ S) h0 _
      (fun _ _ => by simp) 1)).trans ?_
    rw [cohMap_zero]
    rfl
  map_add' b b' := by
    change (contCohomologyMap _ _ _ _ 1).hom =
      (contCohomologyMap _ _ _ _ 1).hom + (contCohomologyMap _ _ _ _ 1).hom
    have ha : coefMul (T := Lev ℚ S E i) β (b + b') = coefMul β b + coefMul β b' := by
      ext x
      exact add_smul b b' x
    refine (congrArg ModuleCat.Hom.hom (cohMap_congr (G := GKS ℚ S) ha _
      (addCompat (coefMul_smul β b) (coefMul_smul β b')) 1)).trans ?_
    rw [cohMap_add _ _ (coefMul_smul β b) (coefMul_smul β b'), ModuleCat.hom_add]

theorem mulH1_apply (b : B) (z : CoefH1 E β i) : mulH1 E β i b z = coefMulH1 E β i b z :=
  rfl

omit [IsOpenKer β] in
/-- `2^i` kills `B ⊗ E[2^i]`. -/
theorem coefMul_two_pow : coefMul (T := Lev ℚ S E i) β ((2 : B) ^ i) = 0 := by
  apply TensorProduct.ext'
  intro a t
  change coefMul β _ (CoefMod.equiv B β _ (a ⊗ₜ t)) = 0
  rw [coefMul_tmul]
  change ((2 : B) ^ i * a) ⊗ₜ[ℤ] t = 0
  have h2 : (2 : B) ^ i * a = ((2 ^ i : ℕ) : ℤ) • a := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have ht : ((2 ^ i : ℕ) : ℤ) • t = 0 := Subtype.ext t.2
  rw [h2, TensorProduct.smul_tmul, ht, TensorProduct.tmul_zero]

theorem mulH1_two_pow : mulH1 E β i ((2 : B) ^ i) = 0 := by
  change (contCohomologyMap _ _ _ _ 1).hom = 0
  refine (congrArg ModuleCat.Hom.hom (cohMap_congr (G := GKS ℚ S) (coefMul_two_pow E β i) _
    (fun _ _ => by simp) 1)).trans ?_
  rw [cohMap_zero]
  rfl

theorem natCast_two_pow_end : ((2 ^ i : ℕ) : Module.End ℤ (CoefH1 E β i)) = 0 := by
  rw [← map_natCast (mulH1 E β i)]
  push_cast
  exact mulH1_two_pow E β i

/-- **The group ring `(ℤ/2^i)[Γ]` acts on `H¹`** through a group map `j : Γ → B`. -/
def gammaH1 {Γ : Type} [CommGroup Γ] (j : Γ →* B) :
    MonoidAlgebra (ZMod (2 ^ i)) Γ →+* Module.End ℤ (CoefH1 E β i) :=
  MonoidAlgebra.liftNCRingHom (zmodRingHom (2 ^ i) (natCast_two_pow_end E β i))
    ((mulH1 E β i).toMonoidHom.comp j) fun x _ => by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      rw [zmodRingHom_intCast]
      exact Int.cast_commute a _

theorem gammaH1_single_one {Γ : Type} [CommGroup Γ] (j : Γ →* B) (γ : Γ) :
    gammaH1 E β i j (MonoidAlgebra.single γ 1) = mulH1 E β i (j γ) := by
  rw [gammaH1, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

theorem gammaH1_single {Γ : Type} [CommGroup Γ] (j : Γ →* B) (γ : Γ) (m : ℤ) :
    gammaH1 E β i j (MonoidAlgebra.single γ (m : ZMod (2 ^ i))) =
      (m : Module.End ℤ (CoefH1 E β i)) * mulH1 E β i (j γ) := by
  rw [gammaH1, MonoidAlgebra.liftNCRingHom_single, zmodRingHom_intCast]
  rfl

variable {E β i}

/-- A coefficient map commuting with multiplications commutes with their actions on `H¹`. -/
theorem cohMap_comm_mulH1 {B' : Type} [CommRing B'] {β' : GKS ℚ S →* B'ˣ} [IsOpenKer β'] {i' : ℕ}
    (f : CoefMod B β (Lev ℚ S E i) →ₗ[ℤ] CoefMod B' β' (Lev ℚ S E i'))
    (hf : ∀ (g : GKS ℚ S) (m : CoefMod B β (Lev ℚ S E i)), f (g • m) = g • f m) (b : B) (b' : B')
    (h : f ∘ₗ coefMul β b = coefMul β' b' ∘ₗ f) :
    (contCohomologyMap (ContinuousMonoidHom.id _) f continuous_of_discreteTopology (idCompat hf)
        1).hom ∘ₗ mulH1 E β i b =
      mulH1 E β' i' b' ∘ₗ
        (contCohomologyMap (ContinuousMonoidHom.id _) f continuous_of_discreteTopology (idCompat hf)
          1).hom := by
  change _ ∘ₗ (contCohomologyMap _ _ _ _ 1).hom = (contCohomologyMap _ _ _ _ 1).hom ∘ₗ _
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
  exact congrArg ModuleCat.Hom.hom (cohMap_comp_eq (coefMul β b) f f (coefMul β' b')
    (coefMul_smul β b) hf hf (coefMul_smul β' b') h 1)

/-- A map of `H¹`'s commuting with the group elements commutes with the group-ring actions. -/
theorem gammaH1_intertwine {B' : Type} [CommRing B'] {β' : GKS ℚ S →* B'ˣ} [IsOpenKer β']
    {i' : ℕ} {Γ Γ' : Type} [CommGroup Γ] [CommGroup Γ'] (j : Γ →* B) (j' : Γ' →* B')
    (F : CoefH1 E β i →ₗ[ℤ] CoefH1 E β' i') (ρΓ : Γ →* Γ')
    (ρ : MonoidAlgebra (ZMod (2 ^ i)) Γ →+* MonoidAlgebra (ZMod (2 ^ i')) Γ')
    (hρ : ∀ (γ : Γ) (m : ℤ), ρ (MonoidAlgebra.single γ (m : ZMod (2 ^ i))) =
      MonoidAlgebra.single (ρΓ γ) (m : ZMod (2 ^ i')))
    (hF : ∀ γ : Γ, F ∘ₗ mulH1 E β i (j γ) = mulH1 E β' i' (j' (ρΓ γ)) ∘ₗ F)
    (r : MonoidAlgebra (ZMod (2 ^ i)) Γ) :
    F ∘ₗ gammaH1 E β i j r = gammaH1 E β' i' j' (ρ r) ∘ₗ F := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add r s hr hs =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hr, hs]
  | single γ c =>
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    rw [hρ, gammaH1_single, gammaH1_single]
    ext z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul, ← LinearMap.comp_apply, hF,
      LinearMap.comp_apply]

end Generic

/-! ### The family modules: `Λ` acts on `lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})` -/

section Family

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)

/-- `Γ_n → ℤ[Γ_n × G]`, `γ ↦ [(γ, 1)]`. -/
abbrev famGamma (k : ℕ) : GammaLevel (k + 2) →* MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam) :=
  (MonoidAlgebra.of ℤ _).comp (MonoidHom.inl _ _)

variable (E) in
/-- The action of `(ℤ/2^i)[Γ_n]` on `H¹(G_{ℚ,S}, M_{n,i})`, `n = k + 2`. -/
abbrev famGH1 (k i : ℕ) : GRing k i →+* Module.End ℤ (CoefH1 E (famAction fam hN k) i) :=
  gammaH1 E (famAction fam hN k) i (famGamma fam k)

theorem precMap_coefMul (k i : ℕ) (b : MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)) :
    precMap E (famAction fam hN k) i ∘ₗ coefMul (famAction fam hN k) b =
      coefMul (famAction fam hN k) b ∘ₗ precMap E (famAction fam hN k) i := by
  apply TensorProduct.ext'
  intro a t
  change precMap E (famAction fam hN k) i (coefMul (famAction fam hN k) b
      (CoefMod.equiv _ (famAction fam hN k) _ (a ⊗ₜ t))) =
    coefMul (famAction fam hN k) b (precMap E (famAction fam hN k) i
      (CoefMod.equiv _ (famAction fam hN k) _ (a ⊗ₜ t)))
  rw [coefMul_tmul, precMap_tmul, precMap_tmul, coefMul_tmul]

/-- The precision transition commutes with the group-ring action. -/
theorem precH1_gamma (k i : ℕ) (r : GRing k (i + 1)) :
    (precH1 E fam hN k i).hom ∘ₗ famGH1 E fam hN k (i + 1) r =
      famGH1 E fam hN k i (precRed k i r) ∘ₗ (precH1 E fam hN k i).hom := by
  refine gammaH1_intertwine _ _ _ (MonoidHom.id _) _ (fun γ m => ?_) (fun γ => ?_) r
  · rw [precRed_single, map_intCast]
    rfl
  · exact cohMap_comm_mulH1 _ (precMap_smul E (famAction fam hN k) i) _ _
      (precMap_coefMul fam hN k i _)

/-- The level transition commutes with the group-ring action. -/
theorem levelH1_gamma (k i : ℕ) (r : GRing (k + 1) i) :
    (levelH1 E fam hN k i).hom ∘ₗ famGH1 E fam hN (k + 1) i r =
      famGH1 E fam hN k i (levRed k i r) ∘ₗ (levelH1 E fam hN k i).hom := by
  refine gammaH1_intertwine _ _ _ (gammaRed (k + 2)) _ (fun γ m => levRed_single k i γ _)
    (fun γ => ?_) r
  refine cohMap_comm_mulH1 _ (coefChange_smul _ _ _ (levelRing_famAction fam hN k)) _ _ ?_
  rw [coefChange_coefMul]
  congr 2
  change levelRing (k + 2) (FamG fam) (MonoidAlgebra.single (γ, 1) 1) =
    MonoidAlgebra.single (gammaRed (k + 2) γ, 1) 1
  rw [levelRing_single]

/-- `ℤ₂[[Γ]]` acting on compatible families. -/
instance : SMul CGR (LimH1 E fam hN) where
  smul r x := ⟨fun k i => famGH1 E fam hN k i ((r : ∀ k i, GRing k i) k i) (x.1 k i), fun k i =>
    ⟨by
      rw [← LinearMap.comp_apply, precH1_gamma, LinearMap.comp_apply, (r.2 k i).1, (x.2 k i).1],
     by
      rw [← LinearMap.comp_apply, levelH1_gamma, LinearMap.comp_apply, (r.2 k i).2, (x.2 k i).2]⟩⟩

theorem cgr_smul_apply (r : CGR) (x : LimH1 E fam hN) (k i : ℕ) :
    (r • x).1 k i = famGH1 E fam hN k i ((r : ∀ k i, GRing k i) k i) (x.1 k i) :=
  rfl

/-- **`lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})` is a `ℤ₂[[Γ]]`-module.** -/
instance : Module CGR (LimH1 E fam hN) where
  one_smul x := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply]
    change famGH1 E fam hN k i 1 _ = _
    rw [map_one]
    rfl
  mul_smul r s x := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply, cgr_smul_apply, cgr_smul_apply]
    change famGH1 E fam hN k i ((r : ∀ k i, GRing k i) k i * (s : ∀ k i, GRing k i) k i) _ = _
    rw [map_mul]
    rfl
  smul_zero r := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply]
    exact map_zero _
  smul_add r x y := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply]
    exact map_add _ _ _
  add_smul r s x := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply]
    change famGH1 E fam hN k i ((r : ∀ k i, GRing k i) k i + (s : ∀ k i, GRing k i) k i) _ = _
    rw [map_add]
    rfl
  zero_smul x := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_apply]
    change famGH1 E fam hN k i 0 _ = _
    rw [map_zero]
    rfl

/-- **`lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})` is a `Λ`-module**, `Λ = ℤ₂[[t]]` acting through
`t ↦ [γ₀] - 1`. -/
instance : Module Lambda (LimH1 E fam hN) := Module.compHom _ lamCGR

theorem lambda_smul_apply (f : Lambda) (x : LimH1 E fam hN) (k i : ℕ) :
    (f • x).1 k i = famGH1 E fam hN k i (lamLevel k i f) (x.1 k i) :=
  rfl

/-- `t` acts at level `(n, i)` as `[γ₀] - 1`. -/
theorem X_smul_apply (x : LimH1 E fam hN) (k i : ℕ) :
    ((PowerSeries.X : Lambda) • x).1 k i = famGH1 E fam hN k i (genU k i) (x.1 k i) := by
  rw [lambda_smul_apply, lamLevel_X]

/-- `Λ` acts through `ℤ₂[[Γ]]`. -/
theorem lambda_smul_eq (f : Lambda) (x : LimH1 E fam hN) : f • x = lamCGR f • x :=
  rfl

/-! ### The coefficient action is the transported deck action -/

theorem famAction_inv_val (k : ℕ) (g : GKS ℚ (familyPlaces fam)) :
    (((famAction fam hN k g)⁻¹ : (MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam))ˣ) :
        MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)) =
      famGamma fam k (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2))) g) *
        MonoidAlgebra.single (1, famPsi fam hN g) (famChar fam hN 0 g : ℤ) := by
  have h := famAction_apply fam hN k g
  have hu : (((famAction fam hN k g)⁻¹ : (MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam))ˣ) :
      MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)) * (famAction fam hN k g : _) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [h] at hu
  have hc : ((famChar fam hN 0 g : ℤ) * (famChar fam hN 0 g : ℤ)) = 1 := by
    rw [← Units.val_mul, ← sq, Int.units_sq, Units.val_one]
  have hval : famGamma fam k (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2)))
      g) * MonoidAlgebra.single (1, famPsi fam hN g) (famChar fam hN 0 g : ℤ) *
      MonoidAlgebra.single (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2))) g,
        famPsi fam hN g)⁻¹ (famChar fam hN 0 g : ℤ) = 1 := by
    change MonoidAlgebra.single _ 1 * _ * _ = _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, hc,
      MonoidAlgebra.one_def]
    congr 1
    ext <;> simp
  calc _ = (((famAction fam hN k g)⁻¹ : (MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam))ˣ) :
          MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)) *
        (MonoidAlgebra.single (kappaLevel (hasRootsOfUnity_of_primes
          (twoPow_places fam hN (k + 2))) g, famPsi fam hN g)⁻¹ (famChar fam hN 0 g : ℤ) *
          (famGamma fam k (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2))) g) *
            MonoidAlgebra.single (1, famPsi fam hN g) (famChar fam hN 0 g : ℤ))) := by
        rw [mul_comm (MonoidAlgebra.single _ _), hval, mul_one]
    _ = _ := by rw [← mul_assoc, hu, one_mul]

/-- **The deck action becomes the group-element action** (manuscript paragraph 4,
`cor((g z) ⊗ e) = χ(g)⁻¹ g cor(z ⊗ e)`, at the family level): for a class `w` over
`G_{ℚ(ζ_{F2^n}),S}`, the twisted corestriction of its deck translate `deckH1 g w` is
`[κ_n g] ∈ Γ_n` acting on the twisted corestriction of `w`, followed by multiplication by the
`G`-part `χ₀(g)[ψ(g)]`. -/
theorem cor_deck_eq_gamma (k i : ℕ) (g : GKS ℚ (familyPlaces fam))
    (w : subgroupH1 (cycS (famRoots fam hN (k + 2))).ker (Lev ℚ (familyPlaces fam) E i)) :
    ((famTransversal fam hN k).corCohomology (k := ℤ) (M := FamMod E fam hN k i)
        (IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))) 1).hom
        ((famUnitH1 E fam hN k i).hom
          ((deckH1 (cycS (famRoots fam hN (k + 2))).ker g).hom w)) =
      mulH1 E (famAction fam hN k) i
          (MonoidAlgebra.single (1, famPsi fam hN g) (famChar fam hN 0 g : ℤ))
        (famGH1 E fam hN k i (MonoidAlgebra.single
          (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2))) g) 1)
          (((famTransversal fam hN k).corCohomology (k := ℤ) (M := FamMod E fam hN k i)
            (IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))) 1).hom
            ((famUnitH1 E fam hN k i).hom w))) := by
  rw [cor_unitCoef_deckH1 (M := Lev ℚ (familyPlaces fam) E i) (famAction fam hN k) _
    (IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))) (famAction_trivial fam hN k)
    (famTransversal fam hN k) g w]
  have h1 := gammaH1_single_one E (famAction fam hN k) i (famGamma fam k)
    (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2))) g)
  rw [h1, ← Module.End.mul_apply, ← map_mul]
  have hb := (famAction_inv_val fam hN k g).trans (mul_comm _ _)
  exact congrArg (fun b => mulH1 E (famAction fam hN k) i b
    (((famTransversal fam hN k).corCohomology (k := ℤ) (M := FamMod E fam hN k i)
      (IsOpenKer.isOpen_ker (α := cycS (famRoots fam hN (k + 2)))) 1).hom
      ((famUnitH1 E fam hN k i).hom w))) hb

end Family

end ZInQ.Manuscript.AppEK1
