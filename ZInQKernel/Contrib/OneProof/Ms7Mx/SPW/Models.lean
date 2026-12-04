import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CompJNC
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CompJUnit

/-!
# The no-chain stage δ-inverses of `jD` from per-place old contractions (R3: `a₀ = 0`)

Manuscript `diophantine_zq.tex`, tex 3729–3735, 3756–3779, 3837–3842. At every stage, every old
place `v` (outside `2N`) carries a local contraction of the full local complex with scalar
`δ_v ≡ X^{e_v} · unit (mod 2)` (the Frobenius contraction at active places, `δ_v = β_v²` with
`β_v ≡ (c_φ − 1)²`; the inertia contraction at moving places, `δ_v = (c_τ − 1)²`). Their product
`δ_s` is a common scalar; at each old place the contraction is rescaled to it. With a uniform
bound on `Σ e_v`, the ultralimit of `δ_s` is a unit of `𝒪` (`CompJUnit`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.SPW.A3i
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- The image of `X` in the stage ring. -/
abbrev stX (s : ℕ) : StageRing s := Ideal.Quotient.mk (stageIdeal s) PowerSeries.X

/-- **The contraction at one old place of the stage `s'+1`**: a local contraction of the full
local complex of the dual module with scalar `δ ≡ X^e · u (mod 2)`, `u` a unit. -/
structure OldPlace (s' : ℕ) (v : Places C.K (N.S₀ (s' + 1))) where
  /-- the `X`-adic order of the scalar modulo `2` -/
  e : ℕ
  /-- the scalar -/
  δ : StageRing (s' + 1)
  /-- the unit part modulo `2` -/
  u : (StageRing (s' + 1))ˣ
  /-- the scalar modulo `2` -/
  hδ : δ - stX (s' + 1) ^ e * ↑u ∈ Ideal.span {(2 : StageRing (s' + 1))}
  /-- the local contraction -/
  LC : LocalContraction (Gloc C.K v.1)
    (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) δ

variable {N}

section Product

variable {s' : ℕ} [Fintype (Places C.K (N.S₀ (s' + 1)))]
  (OP : ∀ v : Places C.K (N.S₀ (s' + 1)), v.1 ∉ placesTwoN C.K ℓ → OldPlace N s' v)

/-- The per-place scalar, `1` above `2N`. -/
def δAt (v : Places C.K (N.S₀ (s' + 1))) : StageRing (s' + 1) :=
  if h : v.1 ∉ placesTwoN C.K ℓ then (OP v h).δ else 1

/-- The per-place order, `0` above `2N`. -/
def eAt (v : Places C.K (N.S₀ (s' + 1))) : ℕ :=
  if h : v.1 ∉ placesTwoN C.K ℓ then (OP v h).e else 0

/-- The per-place unit, `1` above `2N`. -/
def uAt (v : Places C.K (N.S₀ (s' + 1))) : (StageRing (s' + 1))ˣ :=
  if h : v.1 ∉ placesTwoN C.K ℓ then (OP v h).u else 1

omit [(Ecurve ℓ).IsElliptic] [Fintype (Places C.K (N.S₀ (s' + 1)))] in
theorem δAt_spec (v : Places C.K (N.S₀ (s' + 1))) :
    δAt OP v - stX (s' + 1) ^ eAt OP v * ↑(uAt OP v) ∈ Ideal.span {(2 : StageRing (s' + 1))} := by
  unfold δAt eAt uAt
  by_cases h : v.1 ∉ placesTwoN C.K ℓ
  · simp only [h, not_false_eq_true, dite_true]
    exact (OP v h).hδ
  · simp only [h, dite_false, pow_zero, Units.val_one, mul_one, sub_self]
    exact Ideal.zero_mem _

/-- **The common stage scalar** `δ_s = ∏_v δ_v`. -/
def δProd : StageRing (s' + 1) := ∏ v, δAt OP v

/-- **The rescaled old-place contractions** with the common scalar. Kind: definition. -/
def oldContrOf : OldContr N s' where
  δ := δProd OP
  LC v hv := by
    have hmem : v ∈ (Finset.univ : Finset (Places C.K (N.S₀ (s' + 1)))) := Finset.mem_univ v
    have he : (∏ w ∈ Finset.univ.erase v, δAt OP w) * (OP v hv).δ = δProd OP := by
      rw [mul_comm, δProd, ← Finset.mul_prod_erase _ _ hmem, δAt, dite_eq_left hv]
    exact he ▸ (OP v hv).LC.smul (∏ w ∈ Finset.univ.erase v, δAt OP w)

omit [(Ecurve ℓ).IsElliptic] in
/-- **R3 at the stage**: `δ_s ≡ X^{Σ e_v} · unit (mod 2)`. PROVED. -/
theorem δProd_spec :
    δProd OP - stX (s' + 1) ^ (∑ v, eAt OP v) * ↑(∏ v, uAt OP v) ∈
      Ideal.span {(2 : StageRing (s' + 1))} := by
  rw [← Ideal.Quotient.eq]
  have h : ∀ v, Ideal.Quotient.mk (Ideal.span {(2 : StageRing (s' + 1))}) (δAt OP v) =
      Ideal.Quotient.mk _ (stX (s' + 1) ^ eAt OP v * ↑(uAt OP v)) :=
    fun v => Ideal.Quotient.eq.mpr (δAt_spec OP v)
  rw [δProd, map_prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Units.coe_prod,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end Product

section Stage

variable (OC : ∀ s', OldContr N s')

/-- The stage `k⁰` (`0` at the stage `0`). -/
def kZ : ∀ s, ↑((selCx (SPF.selT N s)).X 0) →ₗ[StageRing s] ↑((selCx (SPF.selD N s)).X 0)
  | 0 => 0
  | s' + 1 => kZero (locDeltaNC N (OC s'))

/-- The stage `k¹` (`0` at the stage `0`). -/
def kO : ∀ s, ↑((selCx (SPF.selT N s)).X 1) →ₗ[StageRing s] ↑((selCx (SPF.selD N s)).X 1)
  | 0 => 0
  | s' + 1 => kOne (locDeltaNC N (OC s'))

/-- The stage homotopy (`0` at the stage `0`). -/
def hO : ∀ s, ↑((selCx (SPF.selT N s)).X 1) →ₗ[StageRing s] ↑((selCx (SPF.selT N s)).X 0)
  | 0 => 0
  | s' + 1 => hOne (locDeltaNC N (OC s'))

/-- The stage scalar (`0` at the stage `0`). -/
def δF : ∀ s, StageRing s
  | 0 => 0
  | s' + 1 => (OC s').δ

theorem kO_d : ∀ s z, kO OC s ((selCx (SPF.selT N s)).d 0 1 rfl z) =
    (selCx (SPF.selD N s)).d 0 1 rfl (kZ OC s z)
  | 0, _ => (map_zero _).symm
  | _ + 1, z => kOne_d _ z

theorem kO_cycle : ∀ s z, (selCx (SPF.selT N s)).d 1 2 rfl z = 0 →
    (selCx (SPF.selD N s)).d 1 2 rfl (kO OC s z) = 0
  | 0, _, _ => map_zero _
  | _ + 1, z, hz => kOne_cycle _ z hz

theorem kO_j : ∀ s y, kO OC s ((jD N s).f 1 1 rfl y) = δF OC s • y
  | 0, y => (zero_smul (StageRing 0) y).symm
  | s' + 1, y => kOne_j _ (presHomDT_compat N (s' + 1)) y

theorem δ_sub_jk : ∀ s z, (selCx (SPF.selT N s)).d 1 2 rfl z = 0 →
    δF OC s • z - (jD N s).f 1 1 rfl (kO OC s z) = (selCx (SPF.selT N s)).d 0 1 rfl (hO OC s z)
  | 0, z, _ => by
    change (0 : StageRing 0) • z - (jD N 0).f 1 1 rfl 0 = (selCx (SPF.selT N 0)).d 0 1 rfl 0
    rw [map_zero, map_zero, sub_zero]
    exact zero_smul (StageRing 0) z
  | s' + 1, z, hz => delta_sub_jk _ (presHomDT_compat N (s' + 1)) z hz

end Stage

section Producers

variable {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))}

/-- **The old-place datum at an active place** (tex 3756–3779): the Frobenius contraction with
scalar `β²`, where `β ≡ X² · u (mod 2)`. Kind: definition. -/
def oldPlace_active (φ σ : Gloc C.K v.1) (I P : Subgroup (Gloc C.K v.1)) (q : ℕ) (hq : Odd q)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤) (hPI : P ≤ I)
    (hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure) (hrel : φ * σ * φ⁻¹ = σ ^ q)
    (hσ : ∀ m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)), σ • m = -m)
    (hP : ∀ f : (cx (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)))).X 1,
      (cx _ _ _).d 1 2 rfl f = 0 → ∀ g ∈ P, ev1 f g = 0)
    (B' : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)) →ₗ[StageRing (s' + 1)]
      ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)))
    (β : StageRing (s' + 1)) (hB1 : ∀ m, B' (φ • m - m) = β • m)
    (hB2 : ∀ m, φ • B' m - B' m = β • m) (u : (StageRing (s' + 1))ˣ)
    (hβ : β - stX (s' + 1) ^ 2 * ↑u ∈ Ideal.span {(2 : StageRing (s' + 1))}) :
    OldPlace N s' v where
  e := 4
  δ := β ^ 2
  u := u ^ 2
  hδ := by
    have : β ^ 2 - stX (s' + 1) ^ 4 * ↑(u ^ 2) =
        (β - stX (s' + 1) ^ 2 * ↑u) * (β + stX (s' + 1) ^ 2 * ↑u) := by
      rw [Units.val_pow_eq_pow_val]
      ring
    rw [this]
    exact Ideal.mul_mem_right _ _ hβ
  LC := frobContraction φ σ I P q hq hgen hPI hI hrel hσ hP B' β hB1 hB2

/-- **The old-place datum at a moving place** (tex 3729–3735): the inertia contraction with
scalar `(c − 1)²`, where `c − 1 ≡ X · u (mod 2)`. Kind: definition. -/
def oldPlace_moving (φ σ : Gloc C.K v.1) (I P : Subgroup (Gloc C.K v.1)) (q : ℕ)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤) (hPI : P ≤ I)
    (hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure) (hrel : φ * σ * φ⁻¹ = σ ^ q)
    (hP : ∀ f : (cx (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)))).X 1,
      (cx _ _ _).d 1 2 rfl f = 0 → ∀ g ∈ P, ev1 f g = 0)
    (c : StageRing (s' + 1))
    (hc : ∀ m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)), σ • m = c • m)
    (w : StageRing (s' + 1)) (hw : IsUnit w) (hcq : c ^ q - 1 = (c - 1) * w)
    (u : (StageRing (s' + 1))ˣ)
    (hc1 : c - 1 - stX (s' + 1) * ↑u ∈ Ideal.span {(2 : StageRing (s' + 1))}) :
    OldPlace N s' v where
  e := 2
  δ := (c - 1) ^ 2
  u := u ^ 2
  hδ := by
    have : (c - 1) ^ 2 - stX (s' + 1) ^ 2 * ↑(u ^ 2) =
        (c - 1 - stX (s' + 1) * ↑u) * (c - 1 + stX (s' + 1) * ↑u) := by
      rw [Units.val_pow_eq_pow_val]
      ring
    rw [this]
    exact Ideal.mul_mem_right _ _ hc1
  LC := inertiaContraction φ σ I P q hgen hPI hI hrel hP c hc w hw hcq

end Producers

variable (N)

/-- **The local data at an active old place** (the arguments of `oldPlace_active`): an Iwasawa
triple with `σ` acting by `−1` (M1: `χ_h(σ) = −1`, `ψ` unramified, inertia trivial on `E[2^s]`),
wild cocycles vanishing on `P`, and the Frobenius adjugate `B'` with `β ≡ X² · unit (mod 2)`
(M3: `ρ_E(φ) ≡ 1 (mod 2)`, `ψ(φ) = ±1`). -/
structure ActiveData (s' : ℕ) (v : Places C.K (N.S₀ (s' + 1))) where
  φ : Gloc C.K v.1
  σ : Gloc C.K v.1
  I : Subgroup (Gloc C.K v.1)
  P : Subgroup (Gloc C.K v.1)
  q : ℕ
  hq : Odd q
  hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤
  hPI : P ≤ I
  hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure
  hrel : φ * σ * φ⁻¹ = σ ^ q
  hσ : ∀ m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)), σ • m = -m
  hP : ∀ f : (cx (StageRing (s' + 1)) (Gloc C.K v.1)
      (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)))).X 1,
    (cx _ _ _).d 1 2 rfl f = 0 → ∀ g ∈ P, ev1 f g = 0
  B' : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)) →ₗ[StageRing (s' + 1)]
    ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))
  β : StageRing (s' + 1)
  hB1 : ∀ m, B' (φ • m - m) = β • m
  hB2 : ∀ m, φ • B' m - B' m = β • m
  u : (StageRing (s' + 1))ˣ
  hβ : β - stX (s' + 1) ^ 2 * ↑u ∈ Ideal.span {(2 : StageRing (s' + 1))}

/-- **The local data at a moving old place** (the arguments of `oldPlace_moving`): an Iwasawa
triple with `σ` acting by a scalar `c` (inertia trivial on `E[2^s]`), `c − 1 ≡ X · unit (mod 2)`
(M2: `ψ_s(σ)` odd), and `c^q − 1 = (c − 1) w` with `w` a unit. -/
structure MovingData (s' : ℕ) (v : Places C.K (N.S₀ (s' + 1))) where
  φ : Gloc C.K v.1
  σ : Gloc C.K v.1
  I : Subgroup (Gloc C.K v.1)
  P : Subgroup (Gloc C.K v.1)
  q : ℕ
  hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤
  hPI : P ≤ I
  hI : I ≤ (P ⊔ Subgroup.zpowers σ).topologicalClosure
  hrel : φ * σ * φ⁻¹ = σ ^ q
  hP : ∀ f : (cx (StageRing (s' + 1)) (Gloc C.K v.1)
      (ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)))).X 1,
    (cx _ _ _).d 1 2 rfl f = 0 → ∀ g ∈ P, ev1 f g = 0
  c : StageRing (s' + 1)
  hc : ∀ m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)), σ • m = c • m
  w : StageRing (s' + 1)
  hw : IsUnit w
  hcq : c ^ q - 1 = (c - 1) * w
  u : (StageRing (s' + 1))ˣ
  hc1 : c - 1 - stX (s' + 1) * ↑u ∈ Ideal.span {(2 : StageRing (s' + 1))}

variable {N}

/-- The old-place datum from active or moving local data. Kind: definition. -/
def OldPlace.ofData {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))} :
    ActiveData N s' v ⊕ MovingData N s' v → OldPlace N s' v
  | Sum.inl A => oldPlace_active A.φ A.σ A.I A.P A.q A.hq A.hgen A.hPI A.hI A.hrel A.hσ A.hP A.B'
      A.β A.hB1 A.hB2 A.u A.hβ
  | Sum.inr B => oldPlace_moving B.φ B.σ B.I B.P B.q B.hgen B.hPI B.hI B.hrel B.hP B.c B.hc B.w
      B.hw B.hcq B.u B.hc1

omit [(Ecurve ℓ).IsElliptic] in
theorem OldPlace.ofData_e_le {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))}
    (d : ActiveData N s' v ⊕ MovingData N s' v) : (OldPlace.ofData d).e ≤ 4 := by
  rcases d with A | B
  · exact le_refl 4
  · change 2 ≤ 4
    omega

omit [(Ecurve ℓ).IsElliptic] in
/-- **The `OP` assembly**: old-place data at every old place (M4: every old place is active or
moving) give the old-place inputs, with `Σ e ≤ 4 · #S₀(s)`. PROVED. -/
theorem sum_eAt_le {s' : ℕ} [Fintype (Places C.K (N.S₀ (s' + 1)))]
    (dat : ∀ v : Places C.K (N.S₀ (s' + 1)), v.1 ∉ placesTwoN C.K ℓ →
      ActiveData N s' v ⊕ MovingData N s' v) :
    ∑ v, eAt (fun v hv => OldPlace.ofData (dat v hv)) v ≤
      4 * Fintype.card (Places C.K (N.S₀ (s' + 1))) := by
  rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
  unfold eAt
  by_cases h : v.1 ∉ placesTwoN C.K ℓ
  · simp only [h, not_false_eq_true, dite_true]
    exact OldPlace.ofData_e_le _
  · simp only [h, dite_false]
    omega

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
