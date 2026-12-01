import ZInQKernel.Contrib.OneProof.RC.KsplitHpacket.Packet
import ZInQKernel.Contrib.OneProof.RC.KsplitHpacket.Old

/-!
# The old field and the determinant field of a seed packet

Two fields of `KsplitHpacket.Packet` are reduced to data on the actual constituent model:

* `old : OldBlockCubic (stageBlocks stage)`. `GoodOldPair` bundles one lower-level factor at
  level exponent one: its two degeneracy vectors `g`, `V_p g` on a support `S` inside the active
  set, their Fourier expansions and the two Fourier shifts of the operator, the good recurrence
  with eigenvalue `a_p` and character value `χ_p`, and, at an arithmetic Frobenius lift `σ` at
  `p`, trivial inertia on `S` with trace `a_p` and determinant `p χ_p`.
  `GoodOldPair.toOldPair` (PROVED) is an `OldPair`; `oldBlockCubic_of_goodPairs` (PROVED) gives
  `OldBlockCubic` once the old coordinates are spanned by such pairs and the active Fourier
  expansion is faithful. `oldBlockCubic_stage` (PROVED) is the form on the stage blocks, where
  stability of the active set is proved.
* `det : DeterminantAt ...` at the lift `P.φ`. `determinantAt_of_frobenius` (PROVED) obtains
  it from the determinant formula at arithmetic Frobenius elements outside a finite set and
  continuity in a Hausdorff topology of the coefficient field (`det_eq_of_frobenius`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KSplitSeedDischarge

open Matrix AddressGenuine PrintsArith Symbols O12Local O12Eisenstein KSplit KsplitHpacket
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
variable {T : TypeData L ε} {R : Finset ℕ → ZMod 2} {ap : ℕ → ℤ} {B : ℕ}
variable {chiType : GalQ →* Multiplicative L}
variable {X : GaloisConstituentModel T R ap B chiType}
variable {U : Finset ℕ} {p : ℕ} {P : O12.LocalPair p}

/-! ## Old pairs from the good recurrence -/

section Old

variable (D : O12.LocalBlocks X U P)

/-- **One lower-level factor at level exponent one, on the actual model.** The two degeneracy
vectors `g` and `V_p g` are supported on `S ⊆ D.active`, have Fourier coefficients `a n` and
`a (n / p)`, and the operator shifts their coefficients by `p`. The coefficients satisfy the good
recurrence with eigenvalue `a_p` and character value `χ_p`. At an arithmetic Frobenius lift at
`p` the constituents on `S` are unramified at the place of `P`, with trace `a_p` and
determinant `p χ_p`. -/
structure GoodOldPair (A : O12.FourierData X) (hp : p ≠ 0) where
  S : Set X.I
  S_active : S ⊆ D.active
  g : X.I → X.K
  vg : X.I → X.K
  g_supp : SupportedOn S g
  vg_supp : SupportedOn S vg
  a : ℕ → X.K
  aₚ : X.K
  χₚ : X.K
  goodRec : ThetaCoeff.GoodRec a aₚ χₚ p
  g_exp : ∀ n : O12.PosIndex, X.coefK g (A.index n) = a n
  vg_exp : ∀ n : O12.PosIndex, X.coefK vg (A.index n) = Odd.divCoeff a p n
  g_shift : ∀ n, X.coefK (D.Up g) (A.index n) = X.coefK g (A.index (mulIndex p hp n))
  vg_shift : ∀ n, X.coefK (D.Up vg) (A.index n) = X.coefK vg (A.index (mulIndex p hp n))
  σ : GalQ
  frob : IsFrobAt σ p
  unram : ∀ i ∈ S, CarayolUnramified P (X.ρ i)
  trace : ∀ i ∈ S, (↑(X.ρ i σ) : Matrix (Fin 2) (Fin 2) X.K).trace = aₚ
  det : ∀ i ∈ S, (↑(X.ρ i σ) : Matrix (Fin 2) (Fin 2) X.K).det = (p : X.K) * χₚ

variable {D}

theorem supportedOn_mono {S S' : Set X.I} (h : S ⊆ S') {v : X.I → X.K}
    (hv : SupportedOn S v) : SupportedOn S' v :=
  fun i hi => hv i (fun hs => hi (h hs))

/-- **A good old pair is an old pair of the actual operator** (PROVED from
`old_pair_up_of_goodRec` and `old_scalars_of_frob`). -/
def GoodOldPair.toOldPair {A : O12.FourierData X} (hp : p.Prime)
    (Q : GoodOldPair D A hp.ne_zero)
    (ha : ∀ v, SupportedOn D.active v → SupportedOn D.active (D.Up v))
    (hinj : ∀ v w : X.I → X.K, SupportedOn D.active v → SupportedOn D.active w →
      (∀ n : O12.PosIndex, X.coefK v (A.index n) = X.coefK w (A.index n)) → v = w) :
    OldPair D where
  g := Q.g
  vg := Q.vg
  a := Q.aₚ
  δ := (p : X.K) * Q.χₚ
  t_g := (old_scalars_of_frob hp Q.frob Q.g_supp Q.aₚ _ Q.unram Q.trace Q.det).1
  t_vg := (old_scalars_of_frob hp Q.frob Q.vg_supp Q.aₚ _ Q.unram Q.trace Q.det).1
  d_g := (old_scalars_of_frob hp Q.frob Q.g_supp Q.aₚ _ Q.unram Q.trace Q.det).2
  d_vg := (old_scalars_of_frob hp Q.frob Q.vg_supp Q.aₚ _ Q.unram Q.trace Q.det).2
  up_g := (old_pair_up_of_goodRec D A hp.ne_zero ha hinj (supportedOn_mono Q.S_active Q.g_supp)
    (supportedOn_mono Q.S_active Q.vg_supp) Q.goodRec Q.g_exp Q.vg_exp Q.g_shift Q.vg_shift).1
  up_vg := (old_pair_up_of_goodRec D A hp.ne_zero ha hinj (supportedOn_mono Q.S_active Q.g_supp)
    (supportedOn_mono Q.S_active Q.vg_supp) Q.goodRec Q.g_exp Q.vg_exp Q.g_shift Q.vg_shift).2

/-- **`OldBlockCubic` from a spanning family of good old pairs** (PROVED). -/
theorem oldBlockCubic_of_goodPairs {A : O12.FourierData X} (hp : p.Prime)
    (ha : ∀ v, SupportedOn D.active v → SupportedOn D.active (D.Up v))
    (hinj : ∀ v w : X.I → X.K, SupportedOn D.active v → SupportedOn D.active w →
      (∀ n : O12.PosIndex, X.coefK v (A.index n) = X.coefK w (A.index n)) → v = w)
    (hspan : ∀ v : X.I → X.K, SupportedOn (OldCoordinates D) v →
      v ∈ Submodule.span X.K {w | ∃ Q : GoodOldPair D A hp.ne_zero, w = Q.g ∨ w = Q.vg}) :
    OldBlockCubic D := by
  refine oldBlockCubic_of_pairs D ha fun v hv => Submodule.span_mono ?_ (hspan v hv)
  rintro w ⟨Q, h⟩
  exact ⟨Q.toOldPair hp ha hinj, h⟩

end Old

/-- **`OldBlockCubic` on the blocks of a stage** (PROVED): the active set of the combined
operator is stable (`combine_active_stable`). -/
theorem oldBlockCubic_stage [Fact p.Prime] {A : O12.FourierData X}
    (s : Stage A ({p} : Finset ℕ) P (Fact.out : p.Prime).ne_zero)
    (hinj : ∀ v w : X.I → X.K, SupportedOn (stageBlocks s).active v →
      SupportedOn (stageBlocks s).active w →
      (∀ n : O12.PosIndex, X.coefK v (A.index n) = X.coefK w (A.index n)) → v = w)
    (hspan : ∀ v : X.I → X.K, SupportedOn (OldCoordinates (stageBlocks s)) v →
      v ∈ Submodule.span X.K
        {w | ∃ Q : GoodOldPair (stageBlocks s) A (Fact.out : p.Prime).ne_zero,
          w = Q.g ∨ w = Q.vg}) :
    OldBlockCubic (stageBlocks s) :=
  oldBlockCubic_of_goodPairs (Fact.out : p.Prime)
    (fun v _ => combine_active_stable s.cusp.sector s.eisenstein s.disjoint s.support v)
    hinj hspan

/-! ## The determinant at the lift from good Frobenius elements -/

/-- **`DeterminantAt` from the determinant at good arithmetic Frobenius elements** (PROVED from
`det_eq_of_frobenius`): continuity of the determinants and of the three character formulas in
a Hausdorff topology of the coefficient field, and the formulas at arithmetic Frobenius
elements outside a finite set, give the formulas at the lift `P.φ`. -/
theorem determinantAt_of_frobenius [TopologicalSpace X.K] [T2Space X.K]
    {j : ℤ_[2] →+* X.K} {χ : GalQ →* X.Kˣ} {vB vOne vP : Block X} (avoid : Finset ℕ)
    (hdet : ∀ i, Continuous fun g => (↑(X.ρ i g) : Matrix (Fin 2) (Fin 2) X.K).det)
    (hc₁ : Continuous fun g => (weightTwist j g : X.K) * (χ g : X.K))
    (hcₚ : Continuous fun g =>
      (weightTwist j g : X.K) * (χ g : X.K) * positivePrimeSign X.K p g)
    (hB : ∀ i ∈ vB.support, ∀ g q, q.Prime → q ∉ avoid → IsFrobAt g q →
      (↑(X.ρ i g) : Matrix (Fin 2) (Fin 2) X.K).det =
        (weightTwist j g : X.K) * (χ g : X.K) * positivePrimeSign X.K p g)
    (hOne : ∀ i ∈ vOne.support, ∀ g q, q.Prime → q ∉ avoid → IsFrobAt g q →
      (↑(X.ρ i g) : Matrix (Fin 2) (Fin 2) X.K).det = (weightTwist j g : X.K) * (χ g : X.K))
    (hP : ∀ i ∈ vP.support, ∀ g q, q.Prime → q ∉ avoid → IsFrobAt g q →
      (↑(X.ρ i g) : Matrix (Fin 2) (Fin 2) X.K).det =
        (weightTwist j g : X.K) * (χ g : X.K) * positivePrimeSign X.K p g) :
    DeterminantAt P j χ vB vOne vP where
  blockB i hi := det_eq_of_frobenius i _ avoid (hdet i) hcₚ (hB i hi) P.φ
  blockOne i hi := det_eq_of_frobenius i _ avoid (hdet i) hc₁ (hOne i hi) P.φ
  blockP i hi := det_eq_of_frobenius i _ avoid (hdet i) hcₚ (hP i hi) P.φ

end ZInQ.Manuscript.RC.KSplitSeedDischarge
