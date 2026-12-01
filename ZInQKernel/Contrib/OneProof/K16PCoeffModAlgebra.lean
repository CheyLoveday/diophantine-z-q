import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCycAlgebra
import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxCore

/-!
# P-coefficients modulo `2ⁿ`: algebra

Pure algebra behind the adapter from the integral group ring `ℤ[Γ_n]` to the mod-`2ⁿ` group ring
`ℤ/2ⁿ[Γ_n] = cycLevel n` in the K16 local cones.

* `pcoeffMod_single_one_injective`: `[a] = [b]` in `ℤ/2ⁿ[Γ_n]` forces `a = b` (all `n`; for
  `n = 0` the group `Γ_0` is trivial).
* `pcoeffMod_intToLevel_surjective`, `pcoeffMod_intToLevel_eq_zero`: the reduction
  `intToLevel n : ℤ[Γ_n] → ℤ/2ⁿ[Γ_n]` is surjective with kernel `2ⁿ ℤ[Γ_n]`.
* `pcoeffMod_lTensor_bijective`: if `A` is killed by `2ⁿ` and `f : B →+ B'` is the reduction in
  coordinates `eB : B ≃+ ℤ[Γ_n]`, `eB' : B' ≃+ ℤ/2ⁿ[Γ_n]`, then `A ⊗ f : A ⊗ B → A ⊗ B'` is
  bijective (right exactness of `A ⊗ −`).
* `ApproxConeIso.pcoeffModPrecomp`: an approximate identification of cones transported along
  level-wise linear equivalences of the source tower that commute with the transitions and the
  endomorphisms.
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

section Single

/-- **`[a] = [b]` in `ℤ/2ⁿ[Γ_n]` forces `a = b`.** For `n = 0` the group `Γ_0` is trivial; for
`n ≥ 1` the coefficient `1` is nonzero. -/
theorem pcoeffMod_single_one_injective (n : ℕ) {a b : CycGroup n}
    (h : (MonoidAlgebra.single a 1 : cycLevel n) = MonoidAlgebra.single b 1) : a = b := by
  rcases n with _ | k
  · have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero 2)
    exact Multiplicative.toAdd.injective (Subsingleton.elim _ _)
  · have : Nontrivial (ZMod (2 ^ (k + 1))) :=
      ZMod.nontrivial_iff.mpr (Nat.one_lt_two_pow (Nat.succ_ne_zero k)).ne'
    exact MonoidAlgebra.single_left_injective (one_ne_zero : (1 : ZMod (2 ^ (k + 1))) ≠ 0) h

/-- `[a]⁻¹`-form: `[a⁻¹] = [b⁻¹]` forces `a = b`. -/
theorem pcoeffMod_single_inv_one_injective (n : ℕ) {a b : CycGroup n}
    (h : (MonoidAlgebra.single a⁻¹ 1 : cycLevel n) = MonoidAlgebra.single b⁻¹ 1) : a = b :=
  inv_injective (pcoeffMod_single_one_injective n h)

end Single

section Reduction

/-- **The reduction `ℤ[Γ_n] → ℤ/2ⁿ[Γ_n]` is surjective.** -/
theorem pcoeffMod_intToLevel_surjective (n : ℕ) : Function.Surjective (intToLevel n) := by
  intro z
  obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective (fun r : ℤ => (r : ZMod (2 ^ n)))
    Int.cast_zero ZMod.intCast_surjective z.coeff
  refine ⟨MonoidAlgebra.coeffAddEquiv.symm c, ?_⟩
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [intToLevel_coeff, ← hc, Finsupp.mapRange_apply]
  rfl

/-- **The kernel of the reduction is `2ⁿ ℤ[Γ_n]`.** -/
theorem pcoeffMod_intToLevel_eq_zero (n : ℕ) (x : MonoidAlgebra ℤ (CycGroup n))
    (hx : intToLevel n x = 0) : ∃ y : MonoidAlgebra ℤ (CycGroup n), 2 ^ n • y = x := by
  have hdvd : ∀ g, ((2 ^ n : ℕ) : ℤ) ∣ x.coeff g := by
    intro g
    have h := congrArg (fun z : cycLevel n => z.coeff g) hx
    simp only [intToLevel_coeff] at h
    rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  refine ⟨MonoidAlgebra.coeffAddEquiv.symm
    (Finsupp.mapRange (fun r : ℤ => r / ((2 ^ n : ℕ) : ℤ)) (Int.zero_ediv _) x.coeff), ?_⟩
  apply MonoidAlgebra.coeff_injective
  ext g
  have e1 : (2 ^ n • MonoidAlgebra.coeffAddEquiv.symm
      (Finsupp.mapRange (fun r : ℤ => r / ((2 ^ n : ℕ) : ℤ)) (Int.zero_ediv _) x.coeff) :
        MonoidAlgebra ℤ (CycGroup n)).coeff =
      2 ^ n • Finsupp.mapRange (fun r : ℤ => r / ((2 ^ n : ℕ) : ℤ)) (Int.zero_ediv _) x.coeff :=
    map_nsmul MonoidAlgebra.coeffAddEquiv _ _
  rw [e1, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (hdvd g)

variable {A : Type u} {B : Type v} {B' : Type w} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup B']

/-- **`A ⊗ ℤ[Γ_n] ≅ A ⊗ ℤ/2ⁿ[Γ_n]` for `A` killed by `2ⁿ`**: if `f : B →+ B'` is the reduction in
the coordinates `eB`, `eB'`, then `A ⊗ f` is bijective. -/
theorem pcoeffMod_lTensor_bijective (n : ℕ) (hA : ∀ a : A, 2 ^ n • a = 0)
    (eB : B ≃+ MonoidAlgebra ℤ (CycGroup n)) (eB' : B' ≃+ cycLevel n) (f : B →+ B')
    (hf : ∀ b, eB' (f b) = intToLevel n (eB b)) :
    Function.Bijective (f.toIntLinearMap.lTensor A) := by
  have hfs : Function.Surjective f := by
    intro b'
    obtain ⟨y, hy⟩ := pcoeffMod_intToLevel_surjective n (eB' b')
    refine ⟨eB.symm y, eB'.injective ?_⟩
    rw [hf, AddEquiv.apply_symm_apply, hy]
  have hex : Function.Exact ((2 ^ n : ℕ) • (LinearMap.id : B →ₗ[ℤ] B)) f.toIntLinearMap := by
    intro b
    constructor
    · intro hb
      have h0 : intToLevel n (eB b) = 0 := by
        rw [← hf]
        change eB' (f.toIntLinearMap b) = 0
        rw [hb, map_zero]
      obtain ⟨y, hy⟩ := pcoeffMod_intToLevel_eq_zero n (eB b) h0
      refine ⟨eB.symm y, ?_⟩
      change (2 ^ n : ℕ) • eB.symm y = b
      apply eB.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, hy]
    · rintro ⟨y, rfl⟩
      change f ((2 ^ n : ℕ) • y) = 0
      apply eB'.injective
      rw [map_nsmul, map_nsmul, hf, map_zero]
      apply MonoidAlgebra.coeff_injective
      ext g
      have e1 : ((2 ^ n : ℕ) • intToLevel n (eB y)).coeff =
          (2 ^ n : ℕ) • (intToLevel n (eB y)).coeff :=
        map_nsmul MonoidAlgebra.coeffAddEquiv _ _
      rw [e1, Finsupp.smul_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_ofNat (R := ZMod (2 ^ n)),
        ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  refine ⟨?_, LinearMap.lTensor_surjective A hfs⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro t ht
  have hex' := lTensor_exact A hex hfs
  obtain ⟨s, rfl⟩ := (hex' t).mp ht
  clear ht
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    have key : ∀ k : ℕ, k • (a ⊗ₜ[ℤ] b) = (k • a) ⊗ₜ[ℤ] b := by
      intro k
      induction k with
      | zero => rw [zero_smul, zero_smul, TensorProduct.zero_tmul]
      | succ k ih => rw [succ_nsmul, succ_nsmul, ih, TensorProduct.add_tmul]
    rw [LinearMap.lTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.tmul_smul,
      key, hA, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

end Reduction

section Precomp

variable {O : Type u} [CommRing O] {A A' : ℕ → Type v} {B : ℕ → Type w}
  [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)] [∀ n, AddCommGroup (A' n)]
  [∀ n, Module O (A' n)] [∀ n, AddCommGroup (B n)] [∀ n, Module O (B n)]
  {vA : ∀ n, A (n + 1) →ₗ[O] A n} {vA' : ∀ n, A' (n + 1) →ₗ[O] A' n}
  {vB : ∀ n, B (n + 1) →ₗ[O] B n} {ψ : ∀ n, A n →ₗ[O] A n} {ψ' : ∀ n, A' n →ₗ[O] A' n}
  {φ : ∀ n, B n →ₗ[O] B n} {c : Oˣ} {a b : ℕ}

/-- **Transport of an approximate identification of cones along level isomorphisms**: if
`g n : A' n ≃ A n` commute with the transitions and the endomorphisms, then
`e.f n ∘ g n` is an approximate identification of `(A', vA', ψ')` with `(B, vB, φ)`, with the
same unit and exponents. -/
def ApproxConeIso.pcoeffModPrecomp (e : ApproxConeIso vA vB ψ φ c a b)
    (g : ∀ n, A' n ≃ₗ[O] A n) (hgv : ∀ n x, g n (vA' n x) = vA n (g (n + 1) x))
    (hgψ : ∀ n x, g n (ψ' n x) = ψ n (g n x)) :
    ApproxConeIso vA' vB ψ' φ c a b where
  f n := e.f n ∘ₗ (g n).toLinearMap
  natural n x := by
    change e.f n (g n (vA' n x)) = vB n (e.f (n + 1) (g (n + 1) x))
    rw [hgv]
    exact e.natural n _
  ker_two_pow n x hx := by
    have h := e.ker_two_pow n (g n x) hx
    apply (g n).injective
    rw [map_nsmul, h, map_zero]
  coker_two_pow n y := by
    obtain ⟨x, hx⟩ := e.coker_two_pow n y
    refine ⟨(g n).symm x, ?_⟩
    change e.f n (g n ((g n).symm x)) = _
    rw [LinearEquiv.apply_symm_apply, hx]
  cone n x := by
    change e.f n (g n (ψ' n x)) = (c : O) • φ n (e.f n (g n x))
    rw [hgψ]
    exact e.cone n _

theorem ApproxConeIso.pcoeffModPrecomp_f (e : ApproxConeIso vA vB ψ φ c a b)
    (g : ∀ n, A' n ≃ₗ[O] A n) (hgv : ∀ n x, g n (vA' n x) = vA n (g (n + 1) x))
    (hgψ : ∀ n x, g n (ψ' n x) = ψ n (g n x)) (n : ℕ) (x : A' n) :
    (e.pcoeffModPrecomp g hgv hgψ).f n x = e.f n (g n x) := rfl

end Precomp

end ZInQ.Contrib.K16LocalCone
