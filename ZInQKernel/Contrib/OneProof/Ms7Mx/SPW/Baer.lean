import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Ideal.Maps
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.SelfInjective
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate15Leaf

/-!
# Self-injectivity of the stage rings (S2, shared a1 file)

* `baer_of_ringEquiv` (PROVED): Baer's criterion for a ring over itself transports along a ring
  isomorphism.
* `stageRing_baer` (PROVED): `Module.Baer (StageRing s) (StageRing s)`, from main's
  `acoef_selfInjective`.

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

/-- **Baer's criterion for a ring over itself transports along a ring isomorphism.** PROVED. -/
theorem baer_of_ringEquiv {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R')
    (h : Module.Baer R R) : Module.Baer R' R' := by
  intro I' g'
  let I : Ideal R := Ideal.comap e.toRingHom I'
  let g : I →ₗ[R] R :=
    { toFun := fun x => e.symm (g' ⟨e x.1, x.2⟩)
      map_add' := fun x y => by
        change e.symm (g' ⟨e (x.1 + y.1), (x + y).2⟩) =
          e.symm (g' ⟨e x.1, x.2⟩) + e.symm (g' ⟨e y.1, y.2⟩)
        rw [← map_add, ← map_add]
        congr 2
        exact Subtype.ext (by exact map_add e x.1 y.1)
      map_smul' := fun r x => by
        change e.symm (g' ⟨e (r * x.1), _⟩) = r * e.symm (g' ⟨e x.1, x.2⟩)
        have hx : (⟨e (r * x.1), (r • x).2⟩ : I') = e r • (⟨e x.1, x.2⟩ : I') :=
          Subtype.ext (map_mul e r x.1)
        rw [hx, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply] }
  obtain ⟨G, hG⟩ := h I g
  refine ⟨{ toFun := fun y => e (G (e.symm y))
            map_add' := fun y z => by rw [map_add, map_add, map_add]
            map_smul' := fun r y => by
              change e (G (e.symm (r * y))) = r * e (G (e.symm y))
              rw [map_mul, ← smul_eq_mul (e.symm r), map_smul, smul_eq_mul, map_mul,
                RingEquiv.apply_symm_apply] }, fun y hy => ?_⟩
  have hy' : e.symm y ∈ I := by
    change e (e.symm y) ∈ I'
    rw [RingEquiv.apply_symm_apply]
    exact hy
  change e (G (e.symm y)) = g' ⟨y, hy⟩
  rw [hG (e.symm y) hy']
  change e (e.symm (g' ⟨e (e.symm y), _⟩)) = _
  rw [RingEquiv.apply_symm_apply]
  congr 1
  exact Subtype.ext (RingEquiv.apply_symm_apply e y)

/-- **The stage rings are self-injective** (`A_s = (ℤ/2^s)[t]/t^s`, through `stageEquiv`): main's
PROVED `SelmerDuality.acoef_selfInjective` (Frobenius form) transported to
`StageRing s = Λ / (2^s, t^s)`. PROVED. -/
theorem stageRing_baer (s : ℕ) :
    Module.Baer (ZInQ.Manuscript.RC.Wiring.StageRing s) (ZInQ.Manuscript.RC.Wiring.StageRing s) :=
  baer_of_ringEquiv (ZInQ.Manuscript.RC.Limits.stageEquiv s).symm
    (Module.Baer.of_injective (ZInQ.Contrib.CloudB3RC53.SelmerDuality.acoef_selfInjective s))

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
