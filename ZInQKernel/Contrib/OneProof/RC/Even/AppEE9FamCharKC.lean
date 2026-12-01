import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9FamChar
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1
import ZInQKernel.Contrib.OneProof.K16KatoE1EllFinal

/-! # The standard `Ψ` against the world's constituent characters (KC2 / KC3 discharges)

* `famRad_eq_katoEllF`: `famRad fam = katoEllF fam` (`∏_{q ∈ support} q = lcm_x |h_x|`, the `h_x` squarefree);
* `ellψ₂_eq_famPsi2`: the world's dyadic part `ellψ₂ fam x` is `famPsi2 fam` for every `x`;
* `famKC_h2`, `famKC_h1`: for `χo = ψo ∘ κ_D`, `ε_x`, and the family characters `ψ`,
  `χo · χ_{ψ₂} · ε_x ∘ ψ = familyChar x` and `χo · ε_x ∘ ψ = katoEllChiO fam x (ellψ fam x)`.
-/

noncomputable section

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even.FamilyCharFac
  ZInQ.Manuscript.RC.Even.Assembled

namespace ZInQ.Manuscript.RC.Even.AppE

variable {N : ℕ} (fam : BinaryFamily N)

/-- **The two family levels agree**: `famRad fam = katoEllF fam`. -/
theorem famRad_eq_katoEllF : famRad fam = katoEllF fam := by
  apply PNat.eq
  change ∏ q ∈ fam.support, q = Finset.univ.lcm fun x => (fam.h x).natAbs
  apply Nat.dvd_antisymm
  · refine Finset.prod_primes_dvd _ (fun q hq => ?_) (fun q hq => ?_)
    · simp only [BinaryFamily.support, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
      obtain ⟨x, hx⟩ := hq
      exact (Nat.prime_of_mem_primeFactors hx).prime
    · simp only [BinaryFamily.support, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
      obtain ⟨x, hx⟩ := hq
      exact (Nat.dvd_of_mem_primeFactors hx).trans (Finset.dvd_lcm (Finset.mem_univ x))
  · exact Finset.lcm_dvd fun x _ => famH_natAbs_dvd_famRad fam x

/-- **The world's dyadic part is the family's**: `ellψ₂ fam x = famPsi2 fam`. -/
theorem ellψ₂_eq_famPsi2 (x : Fin fam.b → ZMod 2) : ellψ₂ fam x = famPsi2 fam := by
  have : NeZero (fam.h x).natAbs := ⟨famH_natAbs_ne_zero fam x⟩
  have hodd : Odd (fam.h x).natAbs := Int.natAbs_odd.mpr (fam.odd x)
  obtain ⟨ψx, hψx⟩ := familyChar_famDyOf fam x
  have h := (fac_unique hodd (ψ := ellψ fam x) (ψ' := ψx) (ψ₂ := ellψ₂ fam x)
    (ψ₂' := famDyOf (fam.h x)) fun σ => (ellψ_spec fam x σ).symm.trans (hψx σ)).2
  rw [h, famPsi2, famDyOf_eq]

variable (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin fam.b → ZMod 2))
  (hψ : ∀ x σ, familyChar katoGTOmega fam x σ =
    familyChar katoGTOmega fam 0 σ * (-1 : ℤˣ) ^ (x ⬝ᵥ Multiplicative.toAdd (ψ σ)).val)

include hψ in
/-- **`h2`**: `χo · χ_{ψ₂} · ε_x ∘ ψ = familyChar x` with `χo = ψo ∘ κ_D`, `ψ₂ = ellψ₂ fam x`. -/
theorem famKC_h2 (x : Fin fam.b → ZMod 2) :
    (famPsiO fam).comp (katoCycD (famRad fam : ℕ)) * katoDyChar (ellψ₂ fam x) *
        (famEpsX fam x).comp ψ = familyChar katoGTOmega fam x := by
  ext σ
  rw [ellψ₂_eq_famPsi2, familyChar_famFac fam ψ hψ x σ]
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply]
  rw [famPsiG_spec fam ψ hψ σ]
  exact congrArg Units.val (mul_right_comm _ _ _)

include hψ in
/-- **`h1`**: `χo · ε_x ∘ ψ = katoEllChiO fam x (ellψ fam x)`. -/
theorem famKC_h1 (x : Fin fam.b → ZMod 2) :
    (famPsiO fam).comp (katoCycD (famRad fam : ℕ)) * (famEpsX fam x).comp ψ =
      katoEllChiO fam x (ellψ fam x) := by
  ext σ
  have h2 := congrArg (fun f => f σ) (famKC_h2 fam ψ hψ x)
  have hs := ellψ_spec fam x σ
  simp only [MonoidHom.mul_apply] at h2
  have e : ((famPsiO fam).comp (katoCycD (famRad fam : ℕ)) σ * (famEpsX fam x).comp ψ σ) *
      katoDyChar (ellψ₂ fam x) σ = katoEllChiO fam x (ellψ fam x) σ * katoDyChar (ellψ₂ fam x) σ := by
    rw [mul_right_comm, h2, hs]
    rfl
  exact congrArg Units.val (by simpa using mul_right_cancel e)

end ZInQ.Manuscript.RC.Even.AppE
