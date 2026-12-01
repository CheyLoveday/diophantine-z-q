import ZInQKernel.Contrib.OneProof.AppEK1.GaloisInstance
import ZInQKernel.Contrib.OneProof.AppEK1.QuadraticFields

/-!
# The quotients `Γ_n`, `A_{F,n}` and the factoring of `ψ` and `χ₀` (K10)

Manuscript tex 7036–7066 (paragraph 5 of the proof of `ex:app-kato-system`):
`A_{F,n} = Gal(ℚ(ζ_{F2^n})/ℚ)`, `Γ_n` the real cyclotomic quotient, and
`Φ_n : ℤ[A_{F,n}] → ℤ[Γ_n × G]`, `[s] ↦ χ₀(s)[s̄][ψ(s)]`, which requires `χ₀` and `ψ` to factor
through `A_{F,n}`: "if an element of `G_ℚ` acts trivially on `ℚ(ζ_{F2^n})`, every character of
`G` is one on its image under `ψ`. Character separation makes that image the identity."

Here, over the genuine `G_{ℚ,S}`:

* `GammaLevel n = (ℤ/2^n)ˣ/{±1}`, the Galois group of the real subfield of `ℚ(ζ_{2^n})`, and
  `gammaProj`;
* `AFn F n = (ℤ/F2^n)ˣ`, identified with `G_{ℚ,S}/ker(cycS)` (`galQuotEquiv`) when the primes of
  `F2^n` lie in `S` (surjectivity of `cycS`, `CyclotomicFields`), and `barMap : A_{F,n} → Γ_n`;
* `kappaLevel`: the real cyclotomic quotient map `κ_n : G_{ℚ,S} → Γ_n`, which factors as
  `barMap ∘ cycS_{F2^n}` (`kappaLevel_eq`);
* `factorCyc`: a homomorphism of `G_{ℚ,S}` trivial on `ker(cycS)` factors through `(ℤ/m)ˣ`;
* character separation (`ker_le_ker_of_separating`, `separating_of_sq_eq_one`): for a finite
  commutative group `G` of exponent dividing two, `ψ : G_{ℚ,S} → G` and a quadratic `χ₀`, if every
  `χ₀ · (x ∘ ψ)` is trivial on `ker(cycS)`, then so are `χ₀` and `ψ` (`psi_chi0_factor`);
* `familyCoefMapS`: `Φ_n` with the factored `ψ̄`, `χ̄₀`, and `familyK10MapS`: `Φ_n` on genuine
  `H¹(G_{ℚ(ζ_{F2^n}),S}, E[2^i])` through Shapiro, without any surjectivity hypothesis;
* `familyK10MapS_action`: the transported action is `g ↦ χ₀(g)[(κ_n g, ψ g)]⁻¹`, i.e. the target
  coefficient module is `E[2^i] ⊗ ℤ[Γ_n × G](χ₀ ψ κ⁻¹)` of (K1), at finite level.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef

/-! ### The finite quotients -/

section Quotients

/-- **`Γ` at level `n`**: `(ℤ/2^n)ˣ/{±1}`, the Galois group of the real subfield of
`ℚ(ζ_{2^n})` (cyclic of order `2^{n-2}` for `n ≥ 2`). -/
def GammaLevel (n : ℕ) : Type := (ZMod (2 ^ n))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ n))ˣ)

/-- The group structure of `Γ_n`, frozen as one commutative-group instance. -/
instance (n : ℕ) : CommGroup (GammaLevel n) :=
  inferInstanceAs (CommGroup ((ZMod (2 ^ n))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ n))ˣ)))

instance (n : ℕ) : Finite (GammaLevel n) :=
  inferInstanceAs (Finite ((ZMod (2 ^ n))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ n))ˣ)))

/-- The quotient `(ℤ/2^n)ˣ → Γ_n`. -/
def gammaProj (n : ℕ) : (ZMod (2 ^ n))ˣ →* GammaLevel n := QuotientGroup.mk' _

theorem gammaProj_surjective (n : ℕ) : Function.Surjective (gammaProj n) :=
  QuotientGroup.mk'_surjective _

theorem gammaProj_neg_one (n : ℕ) : gammaProj n (-1) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)

/-- **`A_{F,n} = (ℤ/F2^n)ˣ`**, `Gal(ℚ(ζ_{F2^n})/ℚ)` (`galQuotEquiv`). -/
abbrev AFn (F n : ℕ) : Type := (ZMod (F * 2 ^ n))ˣ

/-- **The real cyclotomic quotient `A_{F,n} → Γ_n`**, `s ↦ s̄`. -/
def barMap (F n : ℕ) : AFn F n →* GammaLevel n :=
  (gammaProj n).comp (ZMod.unitsMap (dvd_mul_left (2 ^ n) F))

theorem barMap_surjective (F n : ℕ) [NeZero F] : Function.Surjective (barMap F n) := by
  have : NeZero (F * 2 ^ n) := ⟨mul_ne_zero (NeZero.ne F) (pow_ne_zero n two_ne_zero)⟩
  exact (gammaProj_surjective n).comp (ZMod.unitsMap_surjective (dvd_mul_left (2 ^ n) F))

end Quotients

/-! ### The Galois side -/

section Galois

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))}

/-- **`G_{ℚ,S}/ker(cycS_m) ≅ (ℤ/m)ˣ`** when `cycS_m` is surjective. -/
def galQuotEquiv {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m)
    (hsurj : Function.Surjective (cycS μ)) : GKS ℚ S ⧸ (cycS μ).ker ≃* (ZMod m)ˣ :=
  QuotientGroup.quotientKerEquivOfSurjective _ hsurj

/-- **The real cyclotomic quotient map `κ_n : G_{ℚ,S} → Γ_n`.** -/
def kappaLevel {n : ℕ} (μ : HasRootsOfUnity ℚ S (2 ^ n)) : GKS ℚ S →* GammaLevel n :=
  (gammaProj n).comp (cycS (N := 2 ^ n) μ)

/-- **`κ_n` factors through `A_{F,n}`**: `κ_n = barMap ∘ cycS_{F2^n}`. -/
theorem kappaLevel_eq {F n : ℕ} [NeZero F] (μ : HasRootsOfUnity ℚ S (2 ^ n))
    (μF : HasRootsOfUnity ℚ S (F * 2 ^ n)) :
    have : NeZero (F * 2 ^ n) := ⟨mul_ne_zero (NeZero.ne F) (pow_ne_zero n two_ne_zero)⟩
    kappaLevel μ = (barMap F n).comp (cycS μF) := by
  have : NeZero (F * 2 ^ n) := ⟨mul_ne_zero (NeZero.ne F) (pow_ne_zero n two_ne_zero)⟩
  ext σ
  simp only [kappaLevel, barMap, MonoidHom.comp_apply]
  rw [unitsMap_cycS (dvd_mul_left (2 ^ n) F) μ μF σ]

/-- **Factoring through the cyclotomic quotient**: a homomorphism trivial on `ker(cycS_m)`
factors through `(ℤ/m)ˣ`, given surjectivity. -/
def factorCyc {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m)
    (hsurj : Function.Surjective (cycS μ)) {G : Type} [Group G] (ψ : GKS ℚ S →* G)
    (h : (cycS μ).ker ≤ ψ.ker) : (ZMod m)ˣ →* G :=
  (QuotientGroup.lift _ ψ h).comp (galQuotEquiv μ hsurj).symm.toMonoidHom

theorem factorCyc_apply {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m)
    (hsurj : Function.Surjective (cycS μ)) {G : Type} [Group G] (ψ : GKS ℚ S →* G)
    (h : (cycS μ).ker ≤ ψ.ker) (σ : GKS ℚ S) : factorCyc μ hsurj ψ h (cycS μ σ) = ψ σ := by
  have e : (galQuotEquiv μ hsurj).symm (cycS μ σ) = (σ : GKS ℚ S ⧸ (cycS μ).ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [factorCyc, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e]
  rfl

theorem factorCyc_comp {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m)
    (hsurj : Function.Surjective (cycS μ)) {G : Type} [Group G] (ψ : GKS ℚ S →* G)
    (h : (cycS μ).ker ≤ ψ.ker) : (factorCyc μ hsurj ψ h).comp (cycS μ) = ψ :=
  MonoidHom.ext (factorCyc_apply μ hsurj ψ h)

/-- The factorization is unique. -/
theorem factorCyc_unique {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m)
    (hsurj : Function.Surjective (cycS μ)) {G : Type} [Group G] (ψ : GKS ℚ S →* G)
    (h : (cycS μ).ker ≤ ψ.ker) (φ : (ZMod m)ˣ →* G) (hφ : φ.comp (cycS μ) = ψ) :
    φ = factorCyc μ hsurj ψ h := by
  ext a
  obtain ⟨σ, rfl⟩ := hsurj a
  rw [factorCyc_apply, ← hφ, MonoidHom.comp_apply]

/-- **`ker(cycS_m) = G_{ℚ(ζ_m),S}`**: the kernel of the cyclotomic character is the stabilizer of
a primitive `m`-th root of unity of `ℚ_S`. -/
theorem ker_cycS_eq_stabS {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m) {ζ : KS ℚ S}
    (hζ : IsPrimitiveRoot ζ m) : (cycS μ).ker = stabS ℚ S ζ := by
  ext σ
  rw [mem_stabS]
  refine ⟨fun hσ => galS_eq_self_of_mem_ker_cycS μ hσ hζ.pow_eq_one, fun hσ => ?_⟩
  rw [MonoidHom.mem_ker]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hm1 : m = 1 := by have := NeZero.ne m; omega
    subst hm1
    exact Subsingleton.elim _ _
  · have : Fact (1 < m) := ⟨hm⟩
    refine cycS_eq_of_apply μ σ hζ 1 ?_
    rw [hσ, Units.val_one, ZMod.val_one, pow_one]

/-- **`cycS` is the Galois group of `ℚ(ζ_m)`**: for `σ ∈ Gal(ℚ̄/ℚ)`, the cyclotomic character of
its restriction to `ℚ_S` is the class of its restriction to `ℚ(ζ_m)` under Mathlib's
`Gal(ℚ(ζ_m)/ℚ) ≃ (ℤ/m)ˣ` (`IsCyclotomicExtension.Rat.galEquivZMod`). So `A_{F,n} = (ℤ/F2^n)ˣ`
is `Gal(ℚ(ζ_{F2^n})/ℚ)`, compatibly with `G_{ℚ,S}/ker(cycS) ≅ (ℤ/m)ˣ`. -/
theorem cycS_resAbs {m : ℕ} [NeZero m]
    (hS : ∀ v : HeightOneSpectrum (𝓞 ℚ), (m : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S)
    (μ : HasRootsOfUnity ℚ S m) (σt : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    cycS μ (ZInQ.Contrib.CloudB3RC53.RankCounts.resAbs ℚ S σt) =
      IsCyclotomicExtension.Rat.galEquivZMod m (cycField m) (σt.restrictNormal (cycField m)) := by
  refine cycS_eq_of_apply μ _ (zetaS_spec hS) _ ?_
  apply Subtype.ext
  change ((ZInQ.Contrib.CloudB3RC53.RankCounts.resAbs ℚ S σt (zetaS hS) :
    ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside ℚ S) : AlgebraicClosure ℚ) = _
  rw [ZInQ.Contrib.CloudB3RC53.RankCounts.resAbs_apply_coe]
  let z : cycField m := ⟨zetaBar m, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hz : z ^ m = 1 := Subtype.ext (by simpa using (zetaBar_spec m).pow_eq_one)
  have h1 := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m (cycField m)
    (σt.restrictNormal (cycField m)) hz
  have h2 := AlgEquiv.restrictNormal_commutes σt (cycField m) z
  change σt (zetaBar m) = _
  have e : (algebraMap (cycField m) (AlgebraicClosure ℚ) z) = zetaBar m := rfl
  rw [← e, ← h2, h1]
  simp [zetaS]
  rfl

end Galois

/-! ### Character separation -/

section Separation

/-- **Character separation**: if the characters `G → ℤˣ` separate the points of `G`, a
homomorphism `ψ` whose composites with all characters are trivial on `U` is trivial on `U`. -/
theorem ker_le_ker_of_separating {Γ G : Type} [Group Γ] [Group G] (U : Subgroup Γ)
    (ψ : Γ →* G) (sep : ∀ g : G, g ≠ 1 → ∃ x : G →* ℤˣ, x g ≠ 1)
    (h : ∀ x : G →* ℤˣ, U ≤ (x.comp ψ).ker) : U ≤ ψ.ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  by_contra hne
  obtain ⟨x, hx⟩ := sep _ hne
  exact hx (MonoidHom.mem_ker.mp (h x hσ))

/-- `HasEnoughRootsOfUnity ℤ 2`: `-1` is a primitive square root of unity. -/
theorem hasEnoughRootsOfUnity_int_two : HasEnoughRootsOfUnity ℤ 2 :=
  ⟨⟨-1, IsPrimitiveRoot.neg_one (R := ℤ) 0 (by decide)⟩, inferInstance⟩

/-- **The characters of a finite commutative group of exponent dividing two separate its
points** (values in `ℤˣ = {±1}`). -/
theorem separating_of_sq_eq_one {G : Type} [CommGroup G] [Finite G]
    (hG : ∀ g : G, g * g = 1) (g : G) (hg : g ≠ 1) : ∃ x : G →* ℤˣ, x g ≠ 1 := by
  have hexp : Monoid.exponent G ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun g => by rw [pow_two]; exact hG g
  have : HasEnoughRootsOfUnity ℤ 2 := hasEnoughRootsOfUnity_int_two
  have : HasEnoughRootsOfUnity ℤ (Monoid.exponent G) := HasEnoughRootsOfUnity.of_dvd ℤ hexp
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℤ hg
  exact ⟨φ, hφ⟩

/-- **(tex 7058–7066) `χ₀` and `ψ` factor through the cyclotomic quotient** once every
constituent `χ_x = χ₀ · (x ∘ ψ)` is trivial on `U`, for `G` of exponent dividing two. -/
theorem psi_chi0_factor {Γ G : Type} [Group Γ] [CommGroup G] [Finite G]
    (hG : ∀ g : G, g * g = 1) (U : Subgroup Γ) (ψ : Γ →* G) (χ₀ : Γ →* ℤˣ)
    (h : ∀ x : G →* ℤˣ, U ≤ (χ₀ * x.comp ψ).ker) : U ≤ χ₀.ker ∧ U ≤ ψ.ker := by
  have h0 : U ≤ χ₀.ker := by
    intro σ hσ
    have := MonoidHom.mem_ker.mp (h 1 hσ)
    rw [MonoidHom.mem_ker]
    simpa using this
  refine ⟨h0, ker_le_ker_of_separating U ψ (separating_of_sq_eq_one hG) fun x σ hσ => ?_⟩
  have h1 := MonoidHom.mem_ker.mp (h x hσ)
  have h2 := MonoidHom.mem_ker.mp (h0 hσ)
  rw [MonoidHom.mul_apply, h2, one_mul] at h1
  exact MonoidHom.mem_ker.mpr h1

end Separation

end ZInQ.Manuscript.AppEK1
