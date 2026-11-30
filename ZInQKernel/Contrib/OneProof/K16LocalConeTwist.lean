import ZInQKernel.Contrib.OneProof.K16LocalConeDeterminant

/-!
# K16 lane L4d (algebraic part): the cone determinant at a good prime

Manuscript (Deicyde/diophantine-z-q, commit fd94625): (K16), tex 7258–7262, defines
`D_q = det(1 - σ_q⁻¹ Fr_{W_q} | W_q ⊗ A)`; ¶8, tex 7272–7275: "At a good inactive prime,
`W_q = Vχ(-1)`, so `D_q = E_q(χ)` with exactly the convention of (K9). At a good active prime,
ramified quadratic inertia acts by `-1`; its rational cohomology vanishes and `D_q = 1`."

Here `W` is any module identified with `V` by a linear isomorphism `e` under which the
Frobenius of `W` becomes `χ(q) q⁻¹ Fr` (the arithmetic Frobenius of `Vχ(-1)`, see the
convention notes of `K16LocalConeDeterminant`). The coefficient ring of the cone is the group
ring `R[G]`; the integration step specialises `R`, `G` and `σ`.

Hypothesis kept explicit: the characteristic polynomial of `Fr` on `V` is `X² - a X + q`
(for `V = V₂E`, `E` with good reduction at `q ≠ 2`, `a = a_q`). The book page for this fact was
not read in this lane, so the hypothesis is not attributed to a printed locator here.
-/

universe u v w x

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open Polynomial

section Twist

variable {R : Type u} [CommRing R] [Nontrivial R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- The characteristic polynomial of a scalar multiple `c • Fr` of a rank-two endomorphism with
characteristic polynomial `X² - a X + q`. -/
theorem charpoly_smul_of_charpoly (b : Module.Basis (Fin 2) R V) (Fr : V →ₗ[R] V) (a q c : R)
    (h : Fr.charpoly = X ^ 2 - C a * X + C q) :
    (c • Fr).charpoly = X ^ 2 - C (c * a) * X + C (c ^ 2 * q) := by
  obtain ⟨htr, hdet⟩ := trace_det_of_charpoly (LinearMap.toMatrix b b Fr) a q
    (by rw [LinearMap.charpoly_toMatrix]; exact h)
  rw [← LinearMap.charpoly_toMatrix (c • Fr) b, LinearEquiv.map_smul, Matrix.charpoly_fin_two,
    Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin, htr, hdet, smul_eq_mul]

variable {W : Type w} [AddCommGroup W] [Module R W]

omit [Nontrivial R] in
/-- Transport of the characteristic polynomial along a linear isomorphism intertwining the two
endomorphisms. -/
theorem charpoly_of_intertwine (e : W ≃ₗ[R] V) (FrW : W →ₗ[R] W) (F : V →ₗ[R] V)
    (hW : ∀ w, e (FrW w) = F (e w)) :
    haveI : Module.Free R W := Module.Free.of_equiv e.symm
    haveI : Module.Finite R W := Module.Finite.equiv e.symm
    FrW.charpoly = F.charpoly := by
  have : Module.Free R W := Module.Free.of_equiv e.symm
  have : Module.Finite R W := Module.Finite.equiv e.symm
  have hconj : FrW = e.symm.conj F := by
    ext w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, ← hW, LinearEquiv.symm_apply_apply]
  rw [hconj, LinearEquiv.charpoly_conj]

variable {G : Type x} [CommGroup G]

/-- **L4d, the good inactive prime (algebraic assembly).** Let `Fr` on `V` (free of rank two)
have characteristic polynomial `X² - a X + q`, let `q · qinv = 1` and `χq² = 1`, and let `W`
be identified with `V` so that `Fr_W` corresponds to `χq · qinv · Fr` (the Frobenius of
`Vχ(-1)`). Then the cone determinant `D_q = det(1 - σ⁻¹ Fr_W | R[G] ⊗ W)` is
`E_q(χ) = 1 - (a χ(q)/q) σ⁻¹ + (1/q) σ⁻²`, i.e. (K9). -/
theorem coneDet_inactive (b : Module.Basis (Fin 2) R V) (Fr : V →ₗ[R] V) (a q : R)
    (h : Fr.charpoly = X ^ 2 - C a * X + C q) (χq qinv : R) (hχ : χq ^ 2 = 1)
    (hq : q * qinv = 1) (e : W ≃ₗ[R] V) (FrW : W →ₗ[R] W)
    (hW : ∀ w, e (FrW w) = (χq * qinv) • Fr (e w)) (σ : G) :
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : R) • FrW.baseChange (MonoidAlgebra R G)) =
      1 - MonoidAlgebra.single σ⁻¹ (a * χq * qinv) + MonoidAlgebra.single (σ⁻¹ ^ 2) qinv := by
  have : Module.Free R W := Module.Free.of_equiv e.symm
  have : Module.Finite R W := Module.Finite.equiv e.symm
  have hcW : FrW.charpoly = X ^ 2 - C ((χq * qinv) * a) * X + C ((χq * qinv) ^ 2 * q) := by
    rw [charpoly_of_intertwine e FrW ((χq * qinv) • Fr) (fun w => by rw [hW]; rfl)]
    exact charpoly_smul_of_charpoly b Fr a q (χq * qinv) h
  rw [det_one_sub_smul_baseChange (b.map e.symm) FrW _ _ hcW]
  simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_mul,
    mul_one, one_pow]
  rw [show χq * qinv * a = a * χq * qinv by ring,
    show (χq * qinv) ^ 2 * q = qinv by linear_combination (qinv ^ 2 * q) * hχ + qinv * hq]

/-- **L4d in the repository's Euler-factor convention**, twisted polynomial form:
`D_q = eulerFactor (1 - a χ(q) t + q t²) (q⁻¹) σ`. -/
theorem coneDet_inactive_eq_eulerFactorL4 (b : Module.Basis (Fin 2) R V) (Fr : V →ₗ[R] V)
    (a q : R) (h : Fr.charpoly = X ^ 2 - C a * X + C q) (χq qinv : R) (hχ : χq ^ 2 = 1)
    (hq : q * qinv = 1) (e : W ≃ₗ[R] V) (FrW : W →ₗ[R] W)
    (hW : ∀ w, e (FrW w) = (χq * qinv) • Fr (e w)) (σ : G) :
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : R) • FrW.baseChange (MonoidAlgebra R G)) =
      eulerFactorL4 (revCharPoly (a * χq) q) qinv σ := by
  rw [coneDet_inactive b Fr a q h χq qinv hχ hq e FrW hW σ, eulerFactorL4_eq_aeval,
    aeval_revCharPoly]
  simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_mul]
  congr 2
  rw [pow_two, ← mul_assoc, hq, one_mul]

/-- **L4d in the repository's Euler-factor convention**, untwisted polynomial with twisted
inverse: `D_q = eulerFactor (1 - a t + q t²) (χ(q) q⁻¹) σ`. -/
theorem coneDet_inactive_eq_eulerFactorL4_twistInv (b : Module.Basis (Fin 2) R V)
    (Fr : V →ₗ[R] V) (a q : R) (h : Fr.charpoly = X ^ 2 - C a * X + C q) (χq qinv : R)
    (hχ : χq ^ 2 = 1) (hq : q * qinv = 1) (e : W ≃ₗ[R] V) (FrW : W →ₗ[R] W)
    (hW : ∀ w, e (FrW w) = (χq * qinv) • Fr (e w)) (σ : G) :
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : R) • FrW.baseChange (MonoidAlgebra R G)) =
      eulerFactorL4 (revCharPoly a q) (χq * qinv) σ := by
  rw [coneDet_inactive b Fr a q h χq qinv hχ hq e FrW hW σ, eulerFactorL4_eq_aeval,
    aeval_revCharPoly]
  simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_mul]
  rw [show a * (χq * qinv) = a * χq * qinv by ring,
    show q * (χq * qinv) ^ 2 = qinv by linear_combination (qinv ^ 2 * q) * hχ + qinv * hq]

/-- **L4d with the repository's `katoP`/`invNat` data** (`a : ℤ`, `q : ℕ` a unit of `R`,
`χq : ℤ` with `χq² = 1`): `D_q = eulerFactor (katoP with a_q χ(q)) (invNat q) σ`. For
`χq = 1` this is literally `eulerFactor (katoP E q) (invNat _ q) σ` after
`katoP E q = katoPL4 ℤ_[2] (E.LFunction q) q`. -/
theorem coneDet_inactive_eq_eulerFactorL4_katoPL4 (b : Module.Basis (Fin 2) R V)
    (Fr : V →ₗ[R] V) (a : ℤ) (q : ℕ) (hqu : IsUnit (q : R))
    (h : Fr.charpoly = X ^ 2 - C ((a : ℤ) : R) * X + C (q : R)) (χq : ℤ) (hχ : χq ^ 2 = 1)
    (e : W ≃ₗ[R] V) (FrW : W →ₗ[R] W)
    (hW : ∀ w, e (FrW w) = ((χq : R) * invNatL4 R q) • Fr (e w)) (σ : G) :
    LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : R) • FrW.baseChange (MonoidAlgebra R G)) =
      eulerFactorL4 (katoPL4 R (a * χq) q) (invNatL4 R q) σ := by
  rw [katoPL4_eq_revCharPoly, Int.cast_mul]
  exact coneDet_inactive_eq_eulerFactorL4 b Fr _ _ h _ _
    (by rw [← Int.cast_pow, hχ, Int.cast_one]) (natCast_mul_invNatL4 hqu) e FrW hW σ

end Twist

section Active

variable {R : Type u} [CommRing R] {W : Type w} [AddCommGroup W] [Module R W]

scoped instance (priority := 100) instSubsingletonTensorL4 (B : Type v) [CommRing B] [Algebra R B]
    [Subsingleton W] : Subsingleton (TensorProduct R B W) := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : TensorProduct R B W, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b w => rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hz x, hz y]

/-- **L4d, the good active prime (algebraic part).** If `W_q = 0` (as given by L4c), the cone
determinant is `1`, for any coefficient algebra `B` and any `t`. -/
theorem coneDet_active {B : Type v} [CommRing B] [Algebra R B] [Subsingleton W]
    (FrW : W →ₗ[R] W) (t : B) :
    LinearMap.det (1 - t • FrW.baseChange B) = 1 :=
  LinearMap.det_eq_one_of_subsingleton _

end Active

end ZInQ.Contrib.K16LocalCone
