import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.LGTrans

/-!
# The row `LocalGlobalDecomp p` is PROVED (carayolE, part (6))

For every prime `p`, the printed statement `LocalGlobalDecomp p` holds: for every place `v` of `ℚ̄`
above `p` there is `g ∈ G_ℚ` such that every `σ` in the decomposition group of `v` is
`g · decomp_p(σ_loc) · g⁻¹` for some `σ_loc ∈ G_{ℚ_p}`, with `σ_loc` in the local inertia set when
`σ` is in the inertia group of `v`, and `σ_loc` a local arithmetic Frobenius when `σ` is an
arithmetic Frobenius at `v`.

Proof: `v = g • v0 p` (`exists_eq_smul_v0`, part (5)); `g⁻¹ σ g` lies in the decomposition group of
`v0 p` (`conj_mem_decomp`) and so lifts to `τ ∈ G_{ℚ_p}` compatibly with `embP p`
(`exists_gqp_of_mem_decomp`, parts (2)–(3)); the inertia and Frobenius conditions transport along
`g` (`conj_sub_mem_nonunits_of_inertia`, `conj_frob_sub_mem_nonunits`) and pass from the residue
field of `v0 p` to the norm form on `ℚ̄_p` (`mem_inertiaSet_of`, `isLocalArithFrob_of`, part (4)).

## Main results

* `localGlobalDecomp_proved p : LocalGlobalDecomp p` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

open PkgI4 HDec.UnramTate
open scoped Pointwise

/-- **The row `LocalGlobalDecomp p`, PROVED** for every prime `p`. -/
theorem localGlobalDecomp_proved (p : ℕ) [Fact p.Prime] : LocalGlobalDecomp p := by
  intro v hv
  obtain ⟨g, rfl⟩ := exists_eq_smul_v0 p v hv
  refine ⟨g, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, hτx⟩ := exists_gqp_of_mem_decomp (conj_mem_decomp g hσ)
  refine ⟨τ, hτ, fun h hI => ?_, fun hF => ?_⟩
  · exact mem_inertiaSet_of p hτx (fun x hx => conj_sub_mem_nonunits_of_inertia g h hI hx)
  · exact isLocalArithFrob_of p hτx (fun x hx => conj_frob_sub_mem_nonunits g hF.2 hx)

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE
