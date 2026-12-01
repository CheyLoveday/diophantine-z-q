import ZInQKernel.Contrib.OneProof.IwasawaLimitConeDataCyc
import ZInQKernel.Contrib.OneProof.K16LocalConeRational
import ZInQKernel.Contrib.OneProof.K16CycFrobLink

/-!
# K16 lane L4, edition 3: per-place inputs of `K16ConeData.ofEtaleCyc`

Lane L3's `K16ConeData.ofEtaleCyc` (edition 5) takes, at each deleted odd place `q`, a finite free
`ℤ₂`-module `W_q` with basis `b q`, its Frobenius `Fr q`, the unit `σ q ∈ Λ^×`, and `hφ q`.
This file supplies them.

* **Good inactive place.** `W_q = T` (by edition 2, `T ≃+ lim_n H¹(I_q, T/2ⁿ)`, `tateH1Equiv`, with
  the Frobenius `(χq · qinv) • Fr₀` of `T(-1)χ`: `tateH1Equiv_frob`), `Fr = inactiveFr`,
  `σ = cycFrobUnit q hq`:
  - `inactiveFr_charpoly`: `X² - (a χq qinv) X + qinv`;
  - `inactive_cycCone_det`: `det (cycCone Fr σ) = 1 - (a χq qinv) σ⁻¹ + qinv σ⁻² = E_q(χ)`;
  - `inactive_cycCone_det_level`: its level-`n` image is `eulerFactorL4 (1 - a χq t + q t²)
    (qinv mod 2ⁿ) (cycFrob q hq n)`, the polynomial of `coneDet_rational_inactive`;
  - `inactive_hφ`: `hφ` from `cycFrob_hφ` (`q` odd, `q² ≠ 1`, `Λ → R` injective, `R` a domain).
* **Old bad place.** `W_q = lim H¹(I_q, T/2ⁿ)` with a basis and its Frobenius are inputs (inertia acts
  nontrivially; freeness is an explicit hypothesis); `ofEtaleCyc` is used as is.
* **Active place.** The integral `W_q` is killed by `2` (editions 1–2); rationally `W_q = 0` and
  `D_q = 1`. Either the place is left out of `ι`, or it is included with `W_q = 0` (`κι q` empty):
  `zero_hφ` gives `hφ` there.
* `K16ConeData.ofEtaleCycInactive`: `ofEtaleCyc` with every place good inactive, `hφ` discharged.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16Finiteness ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Manuscript.RC.Even

namespace ZInQ.Contrib.K16LocalCone

section Inactive

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T]
  [Module.Finite ℤ_[2] T] (b : Module.Basis (Fin 2) ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T)

/-- The Frobenius of `T(-1)χ` at a good inactive place: `χ(q) q⁻¹ Fr₀`. -/
def inactiveFr (χq qinv : ℤ_[2]) : T →ₗ[ℤ_[2]] T := (χq * qinv) • Fr₀

include b in
theorem inactiveFr_charpoly (a : ℤ_[2]) (q : ℕ)
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X + C (q : ℤ_[2])) (χq qinv : ℤ_[2])
    (hχ : χq ^ 2 = 1) (hqinv : (q : ℤ_[2]) * qinv = 1) :
    (inactiveFr Fr₀ χq qinv).charpoly = X ^ 2 - C (a * χq * qinv) * X + C qinv := by
  rw [inactiveFr, charpoly_smul_of_charpoly b Fr₀ a q (χq * qinv) hchar,
    show χq * qinv * a = a * χq * qinv by ring,
    show (χq * qinv) ^ 2 * (q : ℤ_[2]) = qinv by
      linear_combination (qinv ^ 2 * (q : ℤ_[2])) * hχ + qinv * hqinv]

include b in
/-- **`det ψ_q = E_q(χ)` in `Λ`** for lane L3's cone `cycCone`. -/
theorem inactive_cycCone_det (a : ℤ_[2]) (q : ℕ)
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X + C (q : ℤ_[2])) (χq qinv : ℤ_[2])
    (hχ : χq ^ 2 = 1) (hqinv : (q : ℤ_[2]) * qinv = 1) (σ : cycIwasawaRingˣ) :
    LinearMap.det (cycCone (inactiveFr Fr₀ χq qinv) σ) =
      1 - algebraMap ℤ_[2] cycIwasawaRing (a * χq * qinv) * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing qinv * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :=
  cycCone_det _ σ b _ _ (inactiveFr_charpoly b Fr₀ a q hchar χq qinv hχ hqinv)

include b in
/-- **Level `n` of `det ψ_q`** at `σ_q = cycFrobUnit q hq`: the repository-style Euler factor
over `ℤ/2ⁿ[Γ_n]` with `σ = cycFrob q hq n`. -/
theorem inactive_cycCone_det_level (a : ℤ_[2]) (q : ℕ)
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X + C (q : ℤ_[2])) (χq qinv : ℤ_[2])
    (hχ : χq ^ 2 = 1) (hqinv : (q : ℤ_[2]) * qinv = 1) (hq : Odd (q : ℤ)) (n : ℕ) :
    seqRingLimProj cycTransition n
        (LinearMap.det (cycCone (inactiveFr Fr₀ χq qinv) (cycFrobUnit (q : ℤ) hq))) =
      eulerFactorL4 (revCharPoly (PadicInt.toZModPow n (a * χq)) (PadicInt.toZModPow n q))
        (PadicInt.toZModPow n qinv) (cycFrob (q : ℤ) hq n) := by
  rw [inactive_cycCone_det b Fr₀ a q hchar χq qinv hχ hqinv]
  simp only [map_add (seqRingLimProj cycTransition n), map_sub (seqRingLimProj cycTransition n),
    map_one (seqRingLimProj cycTransition n), map_mul (seqRingLimProj cycTransition n),
    map_pow (seqRingLimProj cycTransition n), cycProj_algebraMap, proj_cycFrobUnit_inv,
    MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_mul, mul_one, one_pow]
  rw [eulerFactorL4_eq_aeval, aeval_revCharPoly]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.coe_algebraMap,
    Function.comp_apply, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_mul]
  rw [← map_mul, ← map_pow, ← map_mul,
    show (q : ℤ_[2]) * qinv ^ 2 = qinv by rw [pow_two, ← mul_assoc, hqinv, one_mul]]

include b in
/-- **`hφ` at a good inactive place** (`q` odd, `q² ≠ 1`). -/
theorem inactive_hφ (a : ℤ_[2]) (q : ℕ)
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X + C (q : ℤ_[2])) (χq qinv : ℤ_[2])
    (hχ : χq ^ 2 = 1) (hqinv : (q : ℤ_[2]) * qinv = 1) (hq : Odd (q : ℤ))
    (hq1 : (q : ℤ) ^ 2 ≠ 1) (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) :
    Function.Injective
      ((cycCone (inactiveFr Fr₀ χq qinv) (cycFrobUnit (q : ℤ) hq)).baseChange R) :=
  cycFrob_hφ b _ _ _ (inactiveFr_charpoly b Fr₀ a q hchar χq qinv hχ hqinv) (q : ℤ) hq hq1 R hR

end Inactive

section Zero

/-- **`hφ` at a place with `W_q = 0`** (an active place kept in `ι`). -/
theorem zero_hφ {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [Subsingleton W]
    (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ) (R : Type) [CommRing R]
    [Algebra cycIwasawaRing R] : Function.Injective ((cycCone Fr σ).baseChange R) := by
  intro x y _
  exact Subsingleton.elim x y

end Zero

section Assembly

variable (K : Type) [Field K] [NumberField K] (M : ℕ) {X : ℕ → EtaleAb (k16U K M)}
  {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, cycLevel n →+* End (X n)}
  (hc : IsCompatAction cycTransition X τ act)

/-- **`K16ConeData.ofEtaleCyc` with every deleted place good inactive**: `W_q = T_q`,
`Fr_q = χ(q) q⁻¹ Fr₀`, `σ_q = cycFrobUnit q`, and `hφ` discharged by `inactive_hφ`. -/
def K16ConeData.ofEtaleCycInactive (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    [Module.Flat cycIwasawaRing R] (hR : Function.Injective (algebraMap cycIwasawaRing R))
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → Type) [∀ q, AddCommGroup (T q)]
    [∀ q, Module ℤ_[2] (T q)] [∀ q, Module.Free ℤ_[2] (T q)] [∀ q, Module.Finite ℤ_[2] (T q)]
    (b : ∀ q, Module.Basis (Fin 2) ℤ_[2] (T q)) (Fr₀ : ∀ q, T q →ₗ[ℤ_[2]] T q)
    (a : ι → ℤ_[2]) (qn : ι → ℕ)
    (hchar : ∀ q, (Fr₀ q).charpoly =
      Polynomial.X ^ 2 - C (a q) * Polynomial.X + C ((qn q : ℕ) : ℤ_[2]))
    (χq qinv : ι → ℤ_[2]) (hχ : ∀ q, χq q ^ 2 = 1)
    (hqinv : ∀ q, ((qn q : ℕ) : ℤ_[2]) * qinv q = 1) (hodd : ∀ q, Odd ((qn q : ℕ) : ℤ))
    (hq1 : ∀ q, ((qn q : ℕ) : ℤ) ^ 2 ≠ 1)
    (eOne : ∀ n, ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
      ∀ q, LinearMap.ker (cycConeN (b q) (inactiveFr (Fr₀ q) (χq q) (qinv q))
        (cycFrobUnit (qn q : ℤ) (hodd q)) n))
    (heOne : ∀ n x, eOne n ((katoK16LamTower K M hc).pHc1 n x) =
      piTrans (P := fun q n => LinearMap.ker (cycConeN (b q) (inactiveFr (Fr₀ q) (χq q) (qinv q))
          (cycFrobUnit (qn q : ℤ) (hodd q)) n))
        (fun q => kerTrans (cycConeTrans (Fin 2))
          (cycConeN (b q) (inactiveFr (Fr₀ q) (χq q) (qinv q)) (cycFrobUnit (qn q : ℤ) (hodd q)))
          (cycConeN_isSeqHom (b q) (inactiveFr (Fr₀ q) (χq q) (qinv q))
            (cycFrobUnit (qn q : ℤ) (hodd q)))) n (eOne (n + 1) x))
    (eTwo : ∀ n, ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
      ∀ q, cokFam (cycConeN (b q) (inactiveFr (Fr₀ q) (χq q) (qinv q))
        (cycFrobUnit (qn q : ℤ) (hodd q))) n)
    (heTwo : ∀ n x, eTwo n ((katoK16LamTower K M hc).pHc2 n x) =
      piTrans (P := fun q n => cokFam (cycConeN (b q) (inactiveFr (Fr₀ q) (χq q) (qinv q))
          (cycFrobUnit (qn q : ℤ) (hodd q))) n)
        (fun q => cokTrans (cycConeTrans (Fin 2))
          (cycConeN (b q) (inactiveFr (Fr₀ q) (χq q) (qinv q)) (cycFrobUnit (qn q : ℤ) (hodd q)))
          (cycConeN_isSeqHom (b q) (inactiveFr (Fr₀ q) (χq q) (qinv q))
            (cycFrobUnit (qn q : ℤ) (hodd q)))) n (eTwo (n + 1) x)) :
    K16ConeData R :=
  K16ConeData.ofEtaleCyc K M hc hL hM hloc R (fun _ => Fin 2) T b
    (fun q => inactiveFr (Fr₀ q) (χq q) (qinv q)) (fun q => cycFrobUnit (qn q : ℤ) (hodd q))
    (fun q => inactive_hφ (b q) (Fr₀ q) (a q) (qn q) (hchar q) (χq q) (qinv q) (hχ q) (hqinv q)
      (hodd q) (hq1 q) R hR) eOne heOne eTwo heTwo

end Assembly

end ZInQ.Contrib.K16LocalCone
