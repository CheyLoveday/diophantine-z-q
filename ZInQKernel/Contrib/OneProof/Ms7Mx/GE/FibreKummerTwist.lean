import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreKummer

/-!
# G-E, E4.5 (C): the `χ`-twisted class map of the fibre `t = 0` and its exactness

Manuscript `diophantine_zq.tex`, (4.5) in the fibre `t = 0` (tex 3895–3925, 3912–3916), at an
address with `h_x ≠ 1`. The coefficient character `χ_{h_x}(1 + t)^ξ` reduces at `t = 0` to the
quadratic character `χ = χ_{h_x}` (`alphaF_reducesχ`), so the Galois action on the fibre
`E[2^s]` is twisted by `χ`. Main's `Ms2Heegner.FibreKummer` treats `h_x = 1`; here:

* `cobHomχ`, `kumBχ`, `KumH1χ`, `kumClsχ` (definitions), `kumClsχ_torsion`, `kumClsχ_eq_of`
  (PROVED): cochains modulo the `χ`-twisted coboundaries `g ↦ χ(g) g m − m` of `n`-torsion
  points (containing `H¹(G, E[n](χ))`); **`kummerMapχ`** (definition), `kummerMapχ_eq` (PROVED):
  the twisted Kummer map `δ^χ(P) = [g ↦ χ(g) g Q − Q]`, `n Q = P`;
* `intCast_val_nsmul` (PROVED); **`fibT_galoisχ`** (PROVED): `fibT (g • m) = ε · g · fibT m` if
  `c0 (α g) = ε`;
* `chiS`, `chiG` (definitions: `χ_{h_x}` on `G_{K,S₀}` and on `G_{K,S}`); **`alphaF_reducesχ`**
  (PROVED): `c0 (α_s(g)) = χ(g)`, with no hypothesis on `h_x`;
* `fibCochain1_d_const0χ` (PROVED), `fibClsχ` (definition), **`fibCls_exactχ`** (PROVED, from
  main's `FibreCochainComparison`): a cocycle of the fibre complex with zero twisted class is a
  coboundary.

At `h_x = 1` (`χ = 1`) these are main's `cobHom`, `kummerMap`, `fibT_galois`, `alphaF_reduces`,
`fibCochain1_d_const0`, `fibCls` and `fibCls_exact`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Contrib.OneProof.Ms2Heegner
open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

/-! ### Cochains modulo twisted torsion coboundaries; the twisted Kummer map -/

section Kummer

variable (G Pt : Type) [Group G] [AddCommGroup Pt] [DistribMulAction G Pt] (χ : G →* ℤˣ)
  (n : ℕ)

/-- The twisted coboundary `m ↦ (g ↦ χ(g) g m − m)` (definition). -/
def cobHomχ : Pt →+ (G → Pt) where
  toFun m g := ((χ g : ℤˣ) : ℤ) • (g • m) - m
  map_zero' := by funext g; simp
  map_add' m m' := by funext g; simp only [smul_add, Pi.add_apply]; abel

theorem cobHomχ_apply (m : Pt) (g : G) :
    cobHomχ G Pt χ m g = ((χ g : ℤˣ) : ℤ) • (g • m) - m := rfl

/-- **The twisted coboundaries of the `n`-torsion points** (definition). -/
def kumBχ : AddSubgroup (G → Pt) :=
  (AddSubgroup.torsionBy Pt (n : ℤ)).map (cobHomχ G Pt χ)

/-- **`1`-cochains modulo twisted torsion coboundaries** (containing `H¹(G, Pt[n](χ))`;
definition). -/
abbrev KumH1χ : Type := (G → Pt) ⧸ kumBχ G Pt χ n

/-- **The class of `g ↦ χ(g) g Q − Q`** (definition). -/
def kumClsχ : Pt →+ KumH1χ G Pt χ n :=
  (QuotientAddGroup.mk' (kumBχ G Pt χ n)).comp (cobHomχ G Pt χ)

theorem kumClsχ_torsion {t : Pt} (ht : (n : ℤ) • t = 0) : kumClsχ G Pt χ n t = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨t, ht, rfl⟩

/-- **The class depends only on `n Q`** (PROVED). -/
theorem kumClsχ_eq_of {Q Q' : Pt} (h : (n : ℤ) • Q = (n : ℤ) • Q') :
    kumClsχ G Pt χ n Q = kumClsχ G Pt χ n Q' := by
  rw [← sub_eq_zero, ← map_sub]
  exact kumClsχ_torsion G Pt χ n (by rw [smul_sub, h, sub_self])

variable {G Pt χ n} {Gp : Type} [AddCommGroup Gp] (incl : Gp →+ Pt)
  (hdiv : ∀ P : Gp, ∃ Q : Pt, (n : ℤ) • Q = incl P)

/-- **The twisted Kummer map** `δ^χ(P) = [g ↦ χ(g) g Q − Q]` for `n Q = incl P` (definition). -/
def kummerMapχ : Gp →+ KumH1χ G Pt χ n where
  toFun P := kumClsχ G Pt χ n (Classical.choose (hdiv P))
  map_zero' := by
    rw [kumClsχ_eq_of G Pt χ n (Q' := 0)
      (by rw [Classical.choose_spec (hdiv 0), map_zero, smul_zero]), map_zero]
  map_add' P P' := by
    rw [← map_add]
    apply kumClsχ_eq_of
    rw [Classical.choose_spec (hdiv (P + P')), smul_add, Classical.choose_spec (hdiv P),
      Classical.choose_spec (hdiv P'), map_add]

/-- **Any division point computes the twisted Kummer class** (PROVED). -/
theorem kummerMapχ_eq (P : Gp) (Q : Pt) (hQ : (n : ℤ) • Q = incl P) :
    kummerMapχ incl hdiv P = kumClsχ G Pt χ n Q :=
  kumClsχ_eq_of G Pt χ n (by rw [Classical.choose_spec (hdiv P), hQ])

end Kummer

/-! ### The fibre of the coefficient module under a sign -/

section Coef

/-- `(z : ℤ/2^i).val • X = z • X` on a point killed by `2^i` (PROVED). -/
theorem intCast_val_nsmul {P : Type} [AddCommGroup P] (i : ℕ) [NeZero i] {X : P}
    (hX : (2 ^ i : ℕ) • X = 0) (z : ℤ) : ((z : ZMod (2 ^ i)).val) • X = z • X := by
  have h1 : (((z : ZMod (2 ^ i)).val : ℕ) : ℤ) = z % ((2 ^ i : ℕ) : ℤ) := ZMod.val_intCast z
  have hX' : ((2 ^ i : ℕ) : ℤ) • X = 0 := by rw [natCast_zsmul]; exact hX
  rw [← natCast_zsmul, h1]
  rw [Int.emod_def, sub_zsmul, mul_comm, ← smul_smul, hX', smul_zero, neg_zero, add_zero]

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (i : ℕ) [NeZero i] (α : GKS K S₀ →* (Acoef i)ˣ)

/-- **The fibre is `χ`-twisted equivariant**: `fibT (g • m) = ε · g · fibT m` if
`c0 (α g) = ε` (PROVED). -/
theorem fibT_galoisχ (g : GKS K S₀) (ε : ℤ) (hg : c0 i (α g : Acoef i) = (ε : ZMod (2 ^ i)))
    (m : Mcoef K S₀ W i α) : fibT W i α (g • m) = ε • (g • fibT W i α m) := by
  obtain ⟨x, rfl⟩ := (CoefMod.equiv (Acoef i) α (TorsT S₀ W i)).surjective m
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    rw [CoefMod.smul_tmul, fibT_tmul, fibT_tmul, map_mul, hg,
      val_mul_nsmul i (tors_kill W i (g • t))]
    have hk : (2 ^ i : ℕ) • ((c0 i a).val • (g • t)) = 0 := by
      rw [smul_comm, tors_kill, smul_zero]
    rw [intCast_val_nsmul i hk ε]
    congr 1
    exact ((DistribSMul.toAddMonoidHom (TorsT S₀ W i) g).map_nsmul _ t).symm
  | add x y hx hy => rw [map_add, smul_add, map_add, hx, hy, map_add, smul_add, smul_add]

end Coef

/-! ### The character at `t = 0` and the twisted class map -/

section Package

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- `χ_{h_x}` on `G_{K,S₀}` (definition). -/
def chiS (s : ℕ) : GKS C.K (P.S₀ s) →* ℤˣ := quadChar (P.sh s) (P.hs s) (P.hs0 s)

/-- `χ_{h_x}` on `G_{K,S}` (definition). -/
def chiG (s : ℕ) : GKS C.K (P.S s) →* ℤˣ := (chiS P s).comp (inflMap C.K (P.hS s))

omit [(Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The character `χ_{h_x}(1 + t)^{ξ_s}` reduces to `χ_{h_x}` at `t = 0`** (PROVED; tex 2726,
2781–2783, 3912–3916), for every `h_x`. -/
theorem alphaF_reducesχ (s : ℕ) [NeZero s] (g : GKS C.K (P.S₀ s)) :
    c0 s (P.alphaF s s g : Acoef s) = (((chiS P s g : ℤˣ) : ℤ) : ZMod (2 ^ s)) := by
  have h2 : c0 s ((P.ψf s s (P.ξ s g) : (Acoef s)ˣ) : Acoef s) = 1 := by
    rw [P.hψf s]
    change c0 s (((onePlusT s) ^ (Multiplicative.toAdd (P.ξ s g)).val : (Acoef s)ˣ) : Acoef s) = 1
    rw [Units.val_pow_eq_pow_val, map_pow, c0_onePlusT, one_pow]
  change c0 s (((intUnitsTo (Acoef s)) (quadChar (P.sh s) (P.hs s) (P.hs0 s) g) *
    P.ψf s s (P.ξ s g) : (Acoef s)ˣ) : Acoef s) = _
  rw [Units.val_mul, map_mul, h2, mul_one]
  change c0 s ((intUnitsTo (Acoef s) (chiS P s g) : (Acoef s)ˣ) : Acoef s) = _
  rcases Int.units_eq_one_or (chiS P s g) with h | h <;> rw [h] <;> simp [intUnitsTo]

/-- **The comparison commutes with the twisted `d⁰`** (PROVED; tex 3912–3916): the fibre of
`d(const m)` is the twisted coboundary of the fibre of `m`. -/
theorem fibCochain1_d_const0χ (s : ℕ) [NeZero s] (m : famM P s s) :
    letI := (fib0 s).toAlgebra
    fibCochain1 P s ((stageFibreData P s).G.d 0 1 rfl ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
      (const0 m : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 0))) =
      cobHomχ (GKS C.K (P.S s)) (PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K)) (chiG P s)
        (fibPt P s m) := by
  let _ := (fib0 s).toAlgebra
  funext g
  change fibCochain1 P s (((globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).d 0 1
    rfl).baseChange (ℤ_[2] ⧸ twoAdicStage s) ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
      (const0 m : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 0))) g = _
  rw [LinearMap.baseChange_tmul]
  erw [fibCochain1_tmul]
  rw [map_one, val_one_nsmul, gval_d_const0, map_sub, cobHomχ_apply]
  congr 1
  change (torsInclS (P.hS s) ((Ecurve ℓ).baseChange C.K) s) (fibT _ s (P.alphaF s s)
    (inflMap C.K (P.hS s) g • (show Mcoef C.K (P.S₀ s) _ s (P.alphaF s s) from m))) = _
  rw [fibT_galoisχ _ s _ _ _ (alphaF_reducesχ P s _), map_zsmul]
  congr 1
  exact ptMap_smul (P.hS s) _ g
    (torsIncl C.K (P.S₀ s) _ s (fibT _ s (P.alphaF s s) m))

/-- **The twisted class map of the fibre**: `cls^χ = [·] ∘ fibCochain1` into
`KumH1χ ⊇ H¹(G_{K,S}, E[2^s](χ))` (definition). -/
def fibClsχ (s : ℕ) [NeZero s] :
    (stageFibreData P s).G.X 1 →+
      KumH1χ (GKS C.K (P.S s)) (PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K)) (chiG P s)
        (2 ^ s) :=
  (QuotientAddGroup.mk' _).comp (fibCochain1 P s)

/-- **`hexact` for the twisted class map** (PROVED from main's `FibreCochainComparison`; tex
3917–3918): a cocycle of the fibre global complex with zero twisted class is a coboundary. -/
theorem fibCls_exactχ (s : ℕ) [NeZero s] (hC : FibreCochainComparison P s)
    (c : (stageFibreData P s).G.X 1) (_hc : (stageFibreData P s).G.d 1 2 rfl c = 0)
    (h0 : fibClsχ P s c = 0) :
    ∃ g : (stageFibreData P s).G.X 0, (stageFibreData P s).G.d 0 1 rfl g = c := by
  let _ := (fib0 s).toAlgebra
  obtain ⟨m, hm, hmc⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  obtain ⟨t, rfl⟩ := hC.2 m hm
  set y : famM P s s := (CoefMod.equiv (Acoef s) (P.alphaF s s) _ ((1 : Acoef s) ⊗ₜ t) :
    Mcoef C.K (P.S₀ s) _ s (P.alphaF s s))
  have hy : fibPt P s y = torsInclS (P.hS s) ((Ecurve ℓ).baseChange C.K) s t := by
    change torsInclS (P.hS s) _ s (fibT _ s (P.alphaF s s) (CoefMod.equiv (Acoef s)
      (P.alphaF s s) _ ((1 : Acoef s) ⊗ₜ t))) = _
    rw [fibT_tmul, map_one, val_one_nsmul]
  refine ⟨(1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
    (const0 y : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 0), ?_⟩
  have hd := fibCochain1_d_const0χ P s y
  rw [hy] at hd
  have key : fibCochain1 P s (c - (stageFibreData P s).G.d 0 1 rfl
      ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
        (const0 y : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 0))) = 0 := by
    rw [map_sub, hd]
    exact sub_eq_zero.2 hmc.symm
  exact (sub_eq_zero.1 (hC.1 _ key)).symm

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.GE
