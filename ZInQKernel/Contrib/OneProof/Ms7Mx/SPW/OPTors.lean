import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Pres
import ZInQKernel.Contrib.RC53Assist.StrictSymmFull.LocalContractions
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeCount

/-!
# S2-OP: `ρ_E(g) ≡ 1 (mod 2)` on `E[2^s]` (M3)

Manuscript `diophantine_zq.tex`, tex 2836–2838 (full rational `2`-torsion of
`E_ℓ : y² = x(x + 3ℓ)(x − ℓ)`) and tex 3729–3735 (`ρ_E(φ) ≡ 1 (mod 2)` at the active places).

* `torsS_two_fixed`: every `g ∈ G_{K,S}` fixes the `2`-torsion of `E_ℓ(K_S)` (its three nonzero
  points have coordinates in `ℚ`);
* `zmod_two_pow_dvd`: in `ℤ/2^{k+1}`, `2^k z = 0` gives `z ∈ 2 (ℤ/2^{k+1})`;
* **M3** `torsS_smul_sub_two`: on `E(K_S)[2^{k+1}]`, `g Q − Q ∈ 2 E(K_S)[2^{k+1}]`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.SelmerComplex (GKS)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.RankCounts (resAbs resAbs_surjective resAbs_apply_coe)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- **`G_{K,S}` fixes the `2`-torsion of `E_ℓ`**: `E_ℓ = y² = x(x + 3ℓ)(x − ℓ)` has its
`2`-torsion rational over `ℚ`. -/
theorem torsS_two_fixed (ℓ : ℕ) [((Ecurve ℓ).baseChange K).IsElliptic] (N : ℕ) [NeZero N]
    (g : GKS K S) (Q : TorsS K S ((Ecurve ℓ).baseChange K) N) (hQ : 2 • Q = 0) : g • Q = Q := by
  classical
  apply inclTors_injective ((Ecurve ℓ).baseChange K) N
  apply Subtype.ext
  rw [coe_inclTors, coe_inclTors, coe_smul_torsS, Affine.Point.map_map]
  obtain ⟨τ, hτ⟩ := resAbs_surjective K S g
  have hcomp : (inclS K S).comp (galS K S g).toAlgHom =
      τ.toAlgHom.comp (inclS K S) := by
    ext x
    have h := resAbs_apply_coe K S τ x
    rw [hτ] at h
    exact h
  rw [hcomp, ← Affine.Point.map_map]
  have h2 : 2 • Affine.Point.map (inclS K S)
      (Q : (((Ecurve ℓ).baseChange K).baseChange (KS K S)).toAffine.Point) = 0 := by
    have hQ' := congrArg (fun R : TorsS K S ((Ecurve ℓ).baseChange K) N =>
      (R : (((Ecurve ℓ).baseChange K).baseChange (KS K S)).toAffine.Point)) hQ
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at hQ'
    rw [← map_nsmul, hQ', map_zero]
  obtain ⟨P₀, hP₀⟩ := ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree.twoTorsion_rational
    ((Ecurve ℓ).baseChange K) (by simp [Ecurve, ZInQ.Manuscript.curve])
    (by simp [Ecurve, ZInQ.Manuscript.curve]) 0 (-3 * (ℓ : K)) (ℓ : K)
    (by simp [Ecurve, ZInQ.Manuscript.curve]; ring)
    (by simp [Ecurve, ZInQ.Manuscript.curve]; ring)
    (by simp [Ecurve, ZInQ.Manuscript.curve])
    (Affine.Point.map (inclS K S)
      (Q : (((Ecurve ℓ).baseChange K).baseChange (KS K S)).toAffine.Point)) h2
  rw [← hP₀]
  exact smul_basePt τ P₀

/-- In `ℤ/2^{k+1}`, `2^k z = 0` gives `z = 2 w`. -/
theorem zmod_two_pow_dvd {k : ℕ} {z : ZMod (2 ^ (k + 1))} (h : 2 ^ k • z = 0) :
    ∃ w, z = 2 * w := by
  have hz : z = ((z.val : ℕ) : ZMod (2 ^ (k + 1))) := (ZMod.natCast_zmod_val z).symm
  rw [hz, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have h' : 2 ^ k * 2 ∣ 2 ^ k * z.val := by rwa [← pow_succ]
  obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity) h'
  exact ⟨(m : ZMod (2 ^ (k + 1))), by rw [hz, hm]; push_cast; ring⟩

/-- **M3, `ρ_E(g) ≡ 1 (mod 2)`**: on `E(K_S)[2^{k+1}]` (full), `g Q − Q ∈ 2 E(K_S)[2^{k+1}]`. -/
theorem torsS_smul_sub_two (ℓ : ℕ) [((Ecurve ℓ).baseChange K).IsElliptic] (k : ℕ)
    (hFull : FullTorsion K S ((Ecurve ℓ).baseChange K) (2 ^ (k + 1))) (g : GKS K S)
    (Q : TorsS K S ((Ecurve ℓ).baseChange K) ((2 ^ (k + 1) : ℕ) : ℤ)) :
    ∃ Q', g • Q - Q = 2 • Q' := by
  obtain ⟨e⟩ := torsS_addEquiv_prod ((Ecurve ℓ).baseChange K) hFull
  have hk : 2 ^ k • (g • Q - Q) = 0 := by
    have h2 : 2 • (2 ^ k • Q) = 0 := by
      rw [smul_smul, ← pow_succ']
      apply Subtype.ext
      have hQ := (Submodule.mem_torsionBy_iff _ _).mp Q.2
      simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
      rw [← natCast_zsmul]
      exact_mod_cast hQ
    rw [smul_sub, ← smul_comm, torsS_two_fixed ℓ (2 ^ (k + 1)) g (2 ^ k • Q) h2, sub_self]
  have he : 2 ^ k • e (g • Q - Q) = 0 := by rw [← map_nsmul, hk, map_zero]
  obtain ⟨w₁, hw₁⟩ := zmod_two_pow_dvd (congrArg Prod.fst he)
  obtain ⟨w₂, hw₂⟩ := zmod_two_pow_dvd (congrArg Prod.snd he)
  refine ⟨e.symm (w₁, w₂), e.injective ?_⟩
  rw [map_nsmul, e.apply_symm_apply]
  ext
  · rw [hw₁]; simp [two_mul]
  · rw [hw₂]; simp [two_mul]

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP
