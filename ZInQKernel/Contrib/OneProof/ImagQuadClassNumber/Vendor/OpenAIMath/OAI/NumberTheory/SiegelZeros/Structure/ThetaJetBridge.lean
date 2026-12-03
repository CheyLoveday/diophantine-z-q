/-
Vendored from openai/math (https://github.com/openai/math), commit
301488868beec11bfd897168433b0a64f5258559, file lean/OAI/NumberTheory/SiegelZeros/Structure/ThetaJetBridge.lean, Apache-2.0.
Upstream module: OAI.NumberTheory.SiegelZeros.Structure.ThetaJetBridge
Received as lean/vendor/openai-math/OAI/NumberTheory/SiegelZeros/Structure/ThetaJetBridge.lean in iwaokimura/cln-imq-2k,
commit ebe695355f8e8d519264040819309fb6152030fd, whose lean/vendor/check.sh re-creates the copy from the origin.
Change: import paths are relocated below `ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor`;
nothing else is changed unless a "Modified for the Z-in-Q kernel" line follows.
License: ZInQKernel/Contrib/OneProof/ImagQuadClassNumber/Vendor/OpenAIMath/LICENSE.
-/
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.Vendor.OpenAIMath.OAI.NumberTheory.SiegelZeros.Determinants.ThetaDivisibility

namespace OAI

namespace SiegelZeros


namespace SiegelZerosAwei.W60

variable {R : Type*} [CommRing R]

theorem theta_eq_eigenvalue (u v : R) (n : Fin 4 →₀ ℕ) :
    Awei.W39.theta u v (fun i => (n i : ℤ)) =
      WeightedTorusJets.W18.eigenvalue ![1, u, v, u * v] n := by
  simp [Awei.W39.theta, WeightedTorusJets.W18.eigenvalue, Fin.sum_univ_succ]
  ring

def thetaDirections (u v : R) : Fin 3 → Fin 4 → R :=
  ![![1, u, v, u * v], ![1, -u, v, -u * v], ![1, -u, -v, (-u) * (-v)]]

theorem theta_row_eq_actual_jet (u v : R) (n : Fin 4 →₀ ℕ) (a : Fin 3 → ℕ) :
    WeightedTorusJets.W40.rowEntry
      (Awei.W39.theta u v (fun i => (n i : ℤ)))
      (Awei.W39.theta (-u) v (fun i => (n i : ℤ)))
      (Awei.W39.theta (-u) (-v) (fun i => (n i : ℤ))) (a 0) (a 1) (a 2) =
      MvPolynomial.eval (fun _ => (1 : R))
        (WeightedTorusJets.W19.mixedInvariant (thetaDirections u v) a
          (MvPolynomial.monomial n 1)) := by
  rw [WeightedTorusJets.W19.derivative_row_at_one]
  simp only [thetaDirections, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, theta_eq_eigenvalue,
    WeightedTorusJets.W40.rowEntry]

theorem map_theta (f : R →+* R) (u v : R) (n : Fin 4 → ℤ) :
    f (Awei.W39.theta u v n) = Awei.W39.theta (f u) (f v) n := by
  simp [Awei.W39.theta]

open scoped BigOperators

theorem actual_jet_determinant_dvd
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CommRing K]
    (f : R →+* K) (hf : Function.Injective f)
    (H p : ℕ) [Fact p.Prime] (hpH : H < p) (hp2 : p ≠ 2)
    (u v : R) (d : ℤ) (hu : u ^ 2 = (d : R)) (hv : v ^ 2 = 2)
    (hd : legendreSym p d = -1) (n : ι → Fin 4 →₀ ℕ) (a : ι → Fin 3 → ℕ)
    (hearlier : EarlierSpan f H
      (fun j => Awei.W39.theta u v (fun i => (n j i : ℤ)))
      (fun j => Awei.W39.theta (-u) v (fun i => (n j i : ℤ)))
      (fun j => Awei.W39.theta (-u) (-v) (fun i => (n j i : ℤ)))
      (fun i => a i 0) (fun i => a i 1) (fun i => a i 2)) :
    (p : R) ^ (∑ i, a i 0 / p) ∣
      Matrix.det (fun i j => MvPolynomial.eval (fun _ => (1 : R))
        (WeightedTorusJets.W19.mixedInvariant (thetaDirections u v) (a i)
          (MvPolynomial.monomial (n j) 1)) : Matrix ι ι R) := by
  have hmatrix :
      (fun i j => MvPolynomial.eval (fun _ => (1 : R))
        (WeightedTorusJets.W19.mixedInvariant (thetaDirections u v) (a i)
          (MvPolynomial.monomial (n j) 1)) : Matrix ι ι R) =
      rows (fun j => Awei.W39.theta u v (fun i => (n j i : ℤ)))
        (fun j => Awei.W39.theta (-u) v (fun i => (n j i : ℤ)))
        (fun j => Awei.W39.theta (-u) (-v) (fun i => (n j i : ℤ)))
        (fun i => a i 0) (fun i => a i 1) (fun i => a i 2) := by
    ext i j
    exact (theta_row_eq_actual_jet u v (n j) (a i)).symm
  rw [hmatrix]
  exact theta_determinant_dvd f hf H p hpH hp2 u v d hu hv hd
    (fun j i => (n j i : ℤ)) (fun i => a i 0) (fun i => a i 1)
    (fun i => a i 2) hearlier

end SiegelZerosAwei.W60


end SiegelZeros

end OAI
