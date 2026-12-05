import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OldAction
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPAlg
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPTors
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPLocalGal

/-!
# S2-OP: the coefficient action and the active-place datum

Manuscript `diophantine_zq.tex`, tex 2724–2727 (`M(α^{-1}) = A ⊗ E[2^s]`, `g` acting by
`α^{-1}(g) ⊗ ρ_E(g)`), tex 3729–3735 (the Frobenius contraction at an active place).

* `coefMod_charpoly`, `coefMod_smul_of_fix`: on `CoefMod A α T`, integer Cayley–Hamilton for
  `g` on `T` gives `g² − α(g) a g + α(g)² d = 0`; an element fixing `T` acts by `α(g)`;
* `stageEquiv_stX`: the stage ring's `X` is the class of `X` in `A_s`;
* `famMD_smul_eq`, `famMD_scalar_eq`: the actions on `famMD` read on `CoefMod` (definitional);
* **`activeData`**: a3-i's `ActiveData N s' v` at an active place, from an Iwasawa triple at `v`,
  the sign `χ_{h_x}(σ) = −1` (M1 route), `ψ_s(φ) = ±1` (orientation), full `2`-power torsion over a
  support avoiding `v`, and `v ∉ Sr(s)`;
* **`activeData_hσ`** (ActiveDataP): `σ` acts by `−1` on the dual coefficient module.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageEquiv stageIdeal stageMap)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Local (IsIwasawaTriple)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.SPW.A3i
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (ActiveData stX)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### The coefficient action -/

section Coef

variable {G : Type} [Group G] (A : Type) [CommRing A] (α : G →* Aˣ) (T : Type) [AddCommGroup T]
  [DistribMulAction G T]

/-- **Cayley–Hamilton on `CoefMod`**: if `g² − a g + d = 0` on `T`, then
`g² − α(g) a g + α(g)² d = 0` on `A ⊗ T (α)`. -/
theorem coefMod_charpoly (g : G) (a d : ℤ) (hT : ∀ t : T, g • g • t - a • g • t + d • t = 0)
    (x : CoefMod A α T) :
    g • g • x - ((α g : A) * a) • g • x + ((α g : A) ^ 2 * d) • x = 0 := by
  obtain ⟨y, rfl⟩ := (CoefMod.equiv A α T).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul b t =>
    rw [CoefMod.smul_tmul, CoefMod.smul_tmul, ← map_smul, ← map_smul,
      ← map_sub, ← map_add, ← map_zero (CoefMod.equiv A α T)]
    congr 1
    simp only [TensorProduct.smul_tmul', smul_eq_mul]
    have h1 : ((α g : A) * a * ((α g : A) * b)) ⊗ₜ[ℤ] (g • t) =
        ((α g : A) * ((α g : A) * b)) ⊗ₜ[ℤ] (a • g • t) := by
      rw [show ((α g : A) * a * ((α g : A) * b)) = a • ((α g : A) * ((α g : A) * b)) by
        rw [zsmul_eq_mul]; ring, TensorProduct.smul_tmul]
    have h2 : ((α g : A) ^ 2 * d * b) ⊗ₜ[ℤ] t = ((α g : A) * ((α g : A) * b)) ⊗ₜ[ℤ] (d • t) := by
      rw [show ((α g : A) ^ 2 * d * b) = d • ((α g : A) * ((α g : A) * b)) by
        rw [zsmul_eq_mul]; ring, TensorProduct.smul_tmul]
    rw [h1, h2, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add, hT, TensorProduct.tmul_zero]
  | add y z hy hz =>
    rw [map_add]
    simp only [smul_add]
    rw [show g • g • (CoefMod.equiv A α T) y + g • g • (CoefMod.equiv A α T) z -
        (((α g : A) * a) • g • (CoefMod.equiv A α T) y +
          ((α g : A) * a) • g • (CoefMod.equiv A α T) z) +
        (((α g : A) ^ 2 * d) • (CoefMod.equiv A α T) y +
          ((α g : A) ^ 2 * d) • (CoefMod.equiv A α T) z) =
        (g • g • (CoefMod.equiv A α T) y - ((α g : A) * a) • g • (CoefMod.equiv A α T) y +
          ((α g : A) ^ 2 * d) • (CoefMod.equiv A α T) y) +
        (g • g • (CoefMod.equiv A α T) z - ((α g : A) * a) • g • (CoefMod.equiv A α T) z +
          ((α g : A) ^ 2 * d) • (CoefMod.equiv A α T) z) by abel, hy, hz, add_zero]

/-- An element fixing `T` acts on `A ⊗ T (α)` by the scalar `α(g)`. -/
theorem coefMod_smul_of_fix (g : G) (hT : ∀ t : T, g • t = t) (x : CoefMod A α T) :
    g • x = (α g : A) • x := by
  obtain ⟨y, rfl⟩ := (CoefMod.equiv A α T).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul b t => rw [CoefMod.smul_tmul, hT, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul]
  | add y z hy hz => rw [map_add, smul_add, smul_add, hy, hz]

end Coef

/-- The stage ring's `X` is the class of `X` in `A_s`. -/
theorem stageEquiv_stX (s : ℕ) :
    stageEquiv s (stX s) = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ s}) Polynomial.X := by
  rw [stX, ZInQ.Manuscript.RC.Limits.stageEquiv_mk]
  change Ideal.Quotient.mk _ (PowerSeries.trunc s (PowerSeries.map _ PowerSeries.X)) = _
  rw [PowerSeries.map_X, Ideal.Quotient.eq, ← neg_sub, Ideal.neg_mem_iff,
    Ideal.mem_span_singleton]
  have h := ZInQ.Manuscript.RC.Limits.X_pow_dvd_sub_trunc (A := ZMod (2 ^ s)) s Polynomial.X
  rwa [Polynomial.coe_X] at h

/-- Membership in `(2)` transported back along `stageEquiv`. -/
theorem mem_two_of_stageEquiv {s : ℕ} {x : StageRing s}
    (h : stageEquiv s x ∈ Ideal.span {(2 : HeegnerAlgebra.Acoef s)}) :
    x ∈ Ideal.span {(2 : StageRing s)} := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h
  rw [Ideal.mem_span_singleton]
  refine ⟨(stageEquiv s).symm y, ?_⟩
  apply (stageEquiv s).injective
  rw [hy, map_mul, map_ofNat, RingEquiv.apply_symm_apply]

/-! ### The no-chain dual module -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- The local action on the dual module, read on `CoefMod` (definitional). -/
theorem famMD_smul_eq (s : ℕ) (v : Places C.K (N.S₀ s)) (σ : Gloc C.K v.1)
    (m : ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s s)) :
    σ • m = @HSMul.hSMul (GKS C.K (N.S₀ s))
      (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaD N s s))
      (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaD N s s)) _
      (locMap C.K (N.S₀ s) v.1 σ) m := by
  have h : σ • m = @HSMul.hSMul (GKS C.K (N.S₀ s))
      (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaD N s s))
      (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaD N s s)) _
      (inflMap C.K (Set.Subset.refl (N.S₀ s)) (locMap C.K (N.S₀ s) v.1 σ)) m := rfl
  rw [h, locMap_compat]

omit [(Ecurve ℓ).IsElliptic] in
/-- The stage-ring scalars on the dual module, read on `A_s` (definitional). -/
theorem famMD_scalar_eq (s : ℕ) (v : Places C.K (N.S₀ s)) (c : StageRing s)
    (m : ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s s)) :
    c • m = (stageEquiv s c) •
      (show Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaD N s s) from m) := rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- `α^{-1}(g)` in terms of the quadratic character and the moving exponent. -/
theorem alphaD_eq (s : ℕ) (g : GKS C.K (N.S₀ s)) :
    alphaD N s s g =
      (intUnitsTo (HeegnerAlgebra.Acoef s) (quadChar (N.sh s) (N.hs s) (N.hs0 s) g) *
        expU s (N.ξ s g))⁻¹ := by
  rw [← N.hψf s]
  rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- `2^s` kills the dual module. -/
theorem famMD_two_pow (s : ℕ) (v : Places C.K (N.S₀ s))
    (m : ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s s)) : (2 ^ s) • m = 0 := by
  have h0 : ((2 ^ s : ℕ) : StageRing s) = 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← map_ofNat (Ideal.Quotient.mk (stageIdeal s)), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  rw [← Nat.cast_smul_eq_nsmul (StageRing s), h0]
  exact zero_smul (StageRing s) m

/-! ### The active place -/

section Active

variable {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))}

omit [(Ecurve ℓ).IsElliptic] in
/-- An element whose image fixes the torsion acts on the dual module by `α^{-1}`. -/
theorem famMD_smul_of_fixT (g : Gloc C.K v.1)
    (hT : ∀ Q : TorsS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ),
      locMap C.K (N.S₀ (s' + 1)) v.1 g • Q = Q)
    (m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) :
    g • m = (stageEquiv (s' + 1)).symm
      (alphaD N (s' + 1) (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 g) :
        HeegnerAlgebra.Acoef (s' + 1)) • m := by
  rw [famMD_smul_eq, famMD_scalar_eq, RingEquiv.apply_symm_apply]
  exact coefMod_smul_of_fix _ _ _ _ hT _

/-- Inertia at a place outside a support with full `2`-power torsion fixes the torsion. -/
theorem inertia_fixes_torsS {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)] (hvS' : v.1 ∉ S') (g : Gloc C.K v.1)
    (hg : g ∈ TauCeti.inertiaSubgroup (v.1.adicCompletion C.K))
    (Q : TorsS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ)) :
    locMap C.K (N.S₀ (s' + 1)) v.1 g • Q = Q :=
  ZInQ.Contrib.RC53Assist.StrictSymmFull.LocalContractions.torsion_fixed_outside_coefficient_support
    ((Ecurve ℓ).baseChange C.K) (2 ^ (s' + 1))
    (HasFullTwoTorsion.full (K := C.K) (S := S') (W := (Ecurve ℓ).baseChange C.K) (s' + 1))
    v.1 hvS' g hg Q

omit [(Ecurve ℓ).IsElliptic] in
/-- The moving exponent is trivial on inertia at a place outside the moving support. -/
theorem xi_inertia_one (hvSr : v.1 ∉ Ψ.Sr (s' + 1)) (g : Gloc C.K v.1)
    (hg : g ∈ TauCeti.inertiaSubgroup (v.1.adicCompletion C.K)) :
    N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 g) = 1 :=
  ZInQ.Contrib.RC53Assist.StrictSymmFull.LocalContractions.inflated_character_inertia_one
    (N.hSr (s' + 1)) (Ψ.ψ (s' + 1)) v.1 hvSr g hg

/-- The integer trace lift of `R` on `T ≃+ (ℤ/N)²`. -/
abbrev chA {N₀ : ℕ} {T : Type} [AddCommGroup T] (e : T ≃+ ZMod N₀ × ZMod N₀) (R : T →+ T) : ℤ :=
  (((e (R (e.symm (1, 0)))).1.val + (e (R (e.symm (0, 1)))).2.val : ℕ) : ℤ)

/-- The integer determinant lift of `R` on `T ≃+ (ℤ/N)²`. -/
abbrev chD {N₀ : ℕ} {T : Type} [AddCommGroup T] (e : T ≃+ ZMod N₀ × ZMod N₀) (R : T →+ T) : ℤ :=
  (((e (R (e.symm (1, 0)))).1.val * (e (R (e.symm (0, 1)))).2.val : ℕ) : ℤ) -
    (((e (R (e.symm (0, 1)))).1.val * (e (R (e.symm (1, 0)))).2.val : ℕ) : ℤ)

variable (s') in
/-- The torsion coordinates at the stage. -/
noncomputable def torsE : TorsS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ)
    ≃+ ZMod (2 ^ (s' + 1)) × ZMod (2 ^ (s' + 1)) :=
  (torsS_addEquiv_prod ((Ecurve ℓ).baseChange C.K)
    (HasFullTwoTorsion.full (K := C.K) (S := N.S₀ (s' + 1)) (W := (Ecurve ℓ).baseChange C.K)
      (s' + 1))).some

/-- The action of `g ∈ G_{K,S₀}` on the torsion, as an additive map. -/
abbrev torsAct (g : GKS C.K (N.S₀ (s' + 1))) :
    TorsS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ) →+
      TorsS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ) :=
  DistribSMul.toAddMonoidHom _ g

/-- **Cayley–Hamilton for `φ` on the dual module**, with the stage-ring scalars
`t = α^{-1}(g) a`, `n = α^{-1}(g)² d`. -/
theorem famMD_charpoly (φ : Gloc C.K v.1)
    (m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) :
    φ • φ • m -
      (stageEquiv (s' + 1)).symm
        ((alphaD N (s' + 1) (s' + 1) (inflMap C.K (Set.Subset.refl _)
          (locMap C.K (N.S₀ (s' + 1)) v.1 φ)) : HeegnerAlgebra.Acoef (s' + 1)) *
          (chA (torsE N s') (torsAct N (inflMap C.K (Set.Subset.refl _)
            (locMap C.K (N.S₀ (s' + 1)) v.1 φ))) : HeegnerAlgebra.Acoef (s' + 1))) • φ • m +
      (stageEquiv (s' + 1)).symm
        ((alphaD N (s' + 1) (s' + 1) (inflMap C.K (Set.Subset.refl _)
          (locMap C.K (N.S₀ (s' + 1)) v.1 φ)) : HeegnerAlgebra.Acoef (s' + 1)) ^ 2 *
          (chD (torsE N s') (torsAct N (inflMap C.K (Set.Subset.refl _)
            (locMap C.K (N.S₀ (s' + 1)) v.1 φ))) : HeegnerAlgebra.Acoef (s' + 1))) • m = 0 := by
  have hCH := exists_charpoly_two (torsE N s') (torsAct N (inflMap C.K (Set.Subset.refl _)
    (locMap C.K (N.S₀ (s' + 1)) v.1 φ)))
  rw [famMD_scalar_eq, famMD_scalar_eq, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  exact coefMod_charpoly (HeegnerAlgebra.Acoef (s' + 1)) (alphaD N (s' + 1) (s' + 1))
    (TorsS C.K (N.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ))
    (inflMap C.K (Set.Subset.refl _) (locMap C.K (N.S₀ (s' + 1)) v.1 φ)) _ _ hCH m

end Active

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP
