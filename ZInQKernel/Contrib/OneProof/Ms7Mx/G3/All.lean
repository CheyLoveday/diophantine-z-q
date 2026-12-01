import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Gross
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.GKZ
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.GrossSplit
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Sqrt
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Nos

/-!
# Three inputs of Theorem 5.3: the orientation statement, the square roots, the torsion

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446), the fixed orientations at `N`
(tex 2914–2936), and the inertia at the moving primes (tex 4774–4777).

* `Gross`: `Ms2Heegner.GrossHeegnerOrbitOrientation` narrowed to imaginary quadratic fields of
  odd discriminant (`GrossHeegnerOrbitOrientationOdd`), with the adapter `gross_of_odd` at the
  coefficient field of an address package;
* `GKZ`: the `Γ₀(N)`-classes of binary quadratic forms with fixed first coefficient and orientation
  (`GKZOrientationClassification`, Gross–Kohnen–Zagier, Ch. I §1, the injectivity half of the
  Proposition on p. 505), PROVED (`gkzOrientationClassification`);
* `GrossSplit`: the narrowed orientation statement from the Galois action on the classes of
  oriented Heegner points (`GrossGaloisClassActionOdd`), PROVED (`grossOdd_of_gkz`);
* `Sqrt`: `Ms7E6.SqrtInertiaFixed`, PROVED (`sqrtInertiaFixed_proved`);
* `Nos`: `Ms7E6.NOSInertiaTwoPower`, PROVED at an admissible `ℓ` from the division-point leaf for
  every tower (`nosInertiaTwoPower_of_divTowers`).
-/
