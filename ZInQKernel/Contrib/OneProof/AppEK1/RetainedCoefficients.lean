import ZInQKernel.Contrib.OneProof.AppEK1.RetainedPrint

/-!
# Coefficient maps for the retained class (App. E, steps 11–13)

Maps between the finite twisted coefficient modules `B ⊗ E[2^i]` (with an action `g ↦ β(g) ⊗ g`
of `G_{ℚ,S}`) used to assemble the retained class of (K1) from finite-level classes:

* `coefChange f α β`: change of the coefficient ring along `f : A →+* B` when `f ∘ α = β`
  (the actions match on the nose, so no transport of types is needed);
* `coefMul b`: multiplication by `b ∈ B` (a `G`-map because `B` is commutative);
* `precMap`: the precision reduction `B ⊗ E[2^{i+1}] → B ⊗ E[2^i]`, `b ⊗ P ↦ b ⊗ 2P`;
* `gammaRed n : Γ_{n+1} → Γ_n` and the level map `levelRing` on `ℤ[Γ_{n+1} × G] → ℤ[Γ_n × G]`.

All coefficient modules are discrete torsion modules; no rational coefficients occur.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef
open scoped TensorProduct

section Change

variable {G A B T : Type} [Group G] [CommRing A] [CommRing B] [AddCommGroup T]
  [DistribMulAction G T]

/-- Change of the coefficient ring along `f`, between the twisted modules for actions `α`, `β`
with `f (α g) = β g`. -/
def coefChange (f : A →+* B) (α : G →* Aˣ) (β : G →* Bˣ) : CoefMod A α T →ₗ[ℤ] CoefMod B β T :=
  TensorProduct.map f.toAddMonoidHom.toIntLinearMap LinearMap.id

omit [DistribMulAction G T] in
theorem coefChange_tmul (f : A →+* B) (α : G →* Aˣ) (β : G →* Bˣ) (a : A) (t : T) :
    coefChange f α β (CoefMod.equiv A α T (a ⊗ₜ t)) = CoefMod.equiv B β T (f a ⊗ₜ t) :=
  TensorProduct.map_tmul _ _ _ _

/-- `coefChange` is equivariant when the actions match. -/
theorem coefChange_smul (f : A →+* B) (α : G →* Aˣ) (β : G →* Bˣ)
    (h : ∀ g, f (α g : A) = (β g : B)) (g : G) (z : CoefMod A α T) :
    coefChange f α β (g • z) = g • coefChange f α β z := by
  refine TensorProduct.inductionOn (motive := fun v : A ⊗[ℤ] T =>
    coefChange f α β (g • (show CoefMod A α T from v)) =
      g • coefChange f α β (show CoefMod A α T from v)) (show A ⊗[ℤ] T from z) ?_ ?_
  · intro a t
    change coefChange f α β (g • CoefMod.equiv A α T (a ⊗ₜ t)) =
      g • coefChange f α β (CoefMod.equiv A α T (a ⊗ₜ t))
    rw [CoefMod.smul_tmul, coefChange_tmul, coefChange_tmul, CoefMod.smul_tmul, map_mul, h]
  · intro a b ha hb
    let a' : CoefMod A α T := a
    let b' : CoefMod A α T := b
    change coefChange f α β (g • (a' + b')) = g • coefChange f α β (a' + b')
    rw [smul_add, map_add, map_add, smul_add, ha, hb]

omit [DistribMulAction G T] in
/-- Composition of coefficient changes. -/
theorem coefChange_comp {C : Type} [CommRing C] (f : A →+* B) (f' : B →+* C) (α : G →* Aˣ)
    (β : G →* Bˣ) (γ : G →* Cˣ) :
    (coefChange (T := T) f' β γ).comp (coefChange f α β) = coefChange (f'.comp f) α γ := by
  apply TensorProduct.ext'
  intro a t
  exact (congrArg (coefChange f' β γ) (coefChange_tmul f α β a t)).trans
    ((coefChange_tmul f' β γ (f a) t).trans (coefChange_tmul (f'.comp f) α γ a t).symm)

omit [DistribMulAction G T] in
/-- The identity change. -/
theorem coefChange_id (α : G →* Aˣ) :
    coefChange (T := T) (RingHom.id A) α α = LinearMap.id := by
  apply TensorProduct.ext'
  intro a t
  exact coefChange_tmul _ α α a t

omit [DistribMulAction G T] in
/-- `tensorCoeffMap` is a coefficient change. -/
theorem tensorCoeffMap_eq_coefChange (f : A →+* B) (α : G →* Aˣ) :
    tensorCoeffMap (T := T) f α = coefChange f α (mapAction f α) :=
  rfl

/-- Multiplication by `b ∈ B` on the twisted module. -/
def coefMul (β : G →* Bˣ) (b : B) : CoefMod B β T →ₗ[ℤ] CoefMod B β T where
  toFun x := b • x
  map_add' x y := smul_add b x y
  map_smul' n x := smul_comm b n x

omit [DistribMulAction G T] in
theorem coefMul_tmul (β : G →* Bˣ) (b b' : B) (t : T) :
    coefMul β b (CoefMod.equiv B β T (b' ⊗ₜ t)) = CoefMod.equiv B β T ((b * b') ⊗ₜ t) := by
  change b • (b' ⊗ₜ[ℤ] t : B ⊗[ℤ] T) = (b * b') ⊗ₜ t
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- Multiplication by a coefficient commutes with the action. -/
theorem coefMul_smul (β : G →* Bˣ) (b : B) (g : G) (x : CoefMod B β T) :
    coefMul β b (g • x) = g • coefMul β b x :=
  (smul_comm g b x).symm

omit [DistribMulAction G T] in
theorem coefMul_mul (β : G →* Bˣ) (b b' : B) :
    (coefMul (T := T) β b).comp (coefMul β b') = coefMul β (b * b') := by
  ext x
  exact (mul_smul b b' x).symm

omit [DistribMulAction G T] in
theorem coefMul_one (β : G →* Bˣ) : coefMul (T := T) β 1 = LinearMap.id := by
  ext x
  exact one_smul B x

omit [DistribMulAction G T] in
/-- A coefficient change carries multiplication by `a` to multiplication by `f a`. -/
theorem coefChange_coefMul (f : A →+* B) (α : G →* Aˣ) (β : G →* Bˣ) (a : A) :
    (coefChange (T := T) f α β).comp (coefMul α a) = (coefMul β (f a)).comp (coefChange f α β) := by
  apply TensorProduct.ext'
  intro a' t
  change coefChange f α β (coefMul α a (CoefMod.equiv A α T (a' ⊗ₜ t))) =
    coefMul β (f a) (coefChange f α β (CoefMod.equiv A α T (a' ⊗ₜ t)))
  rw [coefMul_tmul, coefChange_tmul, coefChange_tmul, coefMul_tmul, map_mul]

end Change

/-! ### Precision reduction on twisted modules -/

section Precision

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} (E : WeierstrassCurve ℚ)

theorem transLev_smul (i : ℕ) (g : GKS ℚ S) (P : Lev ℚ S E (i + 1)) :
    transLev ℚ S E i (g • P) = g • transLev ℚ S E i P := by
  apply Subtype.ext
  rw [coe_transLev, smul_lev_coe, smul_lev_coe, coe_transLev, map_nsmul]

variable {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ)

/-- The precision reduction `B ⊗ E[2^{i+1}] → B ⊗ E[2^i]`. -/
def precMap (i : ℕ) : CoefMod B β (Lev ℚ S E (i + 1)) →ₗ[ℤ] CoefMod B β (Lev ℚ S E i) :=
  TensorProduct.map LinearMap.id (transLev ℚ S E i).toIntLinearMap

theorem precMap_tmul (i : ℕ) (b : B) (P : Lev ℚ S E (i + 1)) :
    precMap E β i (CoefMod.equiv B β _ (b ⊗ₜ P)) =
      CoefMod.equiv B β _ (b ⊗ₜ transLev ℚ S E i P) :=
  TensorProduct.map_tmul _ _ _ _

theorem precMap_smul (i : ℕ) (g : GKS ℚ S) (z : CoefMod B β (Lev ℚ S E (i + 1))) :
    precMap E β i (g • z) = g • precMap E β i z := by
  refine TensorProduct.inductionOn (motive := fun v : B ⊗[ℤ] Lev ℚ S E (i + 1) =>
    precMap E β i (g • (show CoefMod B β (Lev ℚ S E (i + 1)) from v)) =
      g • precMap E β i (show CoefMod B β (Lev ℚ S E (i + 1)) from v)) (show B ⊗[ℤ] _ from z)
    ?_ ?_
  · intro b P
    change precMap E β i (g • CoefMod.equiv B β _ (b ⊗ₜ P)) =
      g • precMap E β i (CoefMod.equiv B β _ (b ⊗ₜ P))
    rw [CoefMod.smul_tmul, precMap_tmul, precMap_tmul, CoefMod.smul_tmul, transLev_smul]
  · intro a b ha hb
    let a' : CoefMod B β (Lev ℚ S E (i + 1)) := a
    let b' : CoefMod B β (Lev ℚ S E (i + 1)) := b
    change precMap E β i (g • (a' + b')) = g • precMap E β i (a' + b')
    rw [smul_add, map_add, map_add, smul_add, ha, hb]

end Precision

/-! ### The level maps `Γ_{n+1} → Γ_n` -/

section Level

theorem two_pow_dvd_succ (n : ℕ) : 2 ^ n ∣ 2 ^ (n + 1) := pow_dvd_pow 2 (Nat.le_succ n)

/-- Reduction `(ℤ/2^{n+1})ˣ → (ℤ/2^n)ˣ`. -/
abbrev unitsRed (n : ℕ) : (ZMod (2 ^ (n + 1)))ˣ →* (ZMod (2 ^ n))ˣ :=
  Units.map (ZMod.castHom (two_pow_dvd_succ n) (ZMod (2 ^ n))).toMonoidHom

theorem unitsRed_neg_one (n : ℕ) : unitsRed n (-1) = -1 := by
  apply Units.ext
  change (ZMod.castHom (two_pow_dvd_succ n) (ZMod (2 ^ n))) (-1) = -1
  rw [map_neg, map_one]

/-- **`Γ_{n+1} → Γ_n`**, induced by reduction modulo `2^n`. -/
def gammaRed (n : ℕ) : GammaLevel (n + 1) →* GammaLevel n :=
  QuotientGroup.map _ _ (unitsRed n) (by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by simp only [map_zpow, unitsRed_neg_one]⟩)

theorem gammaRed_gammaProj (n : ℕ) (u : (ZMod (2 ^ (n + 1)))ˣ) :
    gammaRed n (gammaProj (n + 1) u) = gammaProj n (unitsRed n u) :=
  rfl

/-- The level map `ℤ[Γ_{n+1} × G] → ℤ[Γ_n × G]` on group bases. -/
def levelRing (n : ℕ) (Gr : Type) [CommGroup Gr] :
    MonoidAlgebra ℤ (GammaLevel (n + 1) × Gr) →+* MonoidAlgebra ℤ (GammaLevel n × Gr) :=
  MonoidAlgebra.mapDomainRingHom ℤ ((gammaRed n).prodMap (MonoidHom.id Gr))

theorem levelRing_single (n : ℕ) {Gr : Type} [CommGroup Gr] (a : GammaLevel (n + 1) × Gr)
    (r : ℤ) :
    levelRing n Gr (MonoidAlgebra.single a r) = MonoidAlgebra.single (gammaRed n a.1, a.2) r := by
  simp [levelRing]
  rfl

end Level

end ZInQ.Manuscript.AppEK1
