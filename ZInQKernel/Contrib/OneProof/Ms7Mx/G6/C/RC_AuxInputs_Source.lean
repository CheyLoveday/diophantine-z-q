import ZInQKernel.Contrib.OneProof.RC.AuxInputs.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AppE_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.AuxInputs.Source` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.AuxInputs

open ZInQ.Manuscript AddressGenuine PrintsAnalytic Symbols Wiring ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
/-- The App E form, its rational phase-removed coefficients on the exact
type filter and its attained valuation depth. This record makes no
assertion about arithmetic graph rules or lattice realizations. -/
structure EvenSourceNC {ℓ : ℕ} (W : WData ℓ) (L : CentralNormalizationNC (Ecurve ℓ))
    (τ : SqClass (conductor W.S)) where
  D₀ : ℕ
  reference : evenFilter W.S τ D₀
  nonzero : W.Lstar (-(D₀ : ℤ)) ≠ 0
  phaseData : EvenPhaseDataNC (Ecurve ℓ) L (-1) W.S D₀
  r : ℕ → ℚ
  coeff : ∀ D, evenFilter W.S τ D →
    hiwCoeff phaseData.g D / hiwCoeff phaseData.g D₀ = phaseData.z D * (r D : ℂ) ∧
      r D ^ 2 = L.Lstar (-(D : ℤ)) / L.Lstar (-(D₀ : ℤ))
  δ : ℤ
  attained : ∃ D, evenFilter W.S τ D ∧ r D ≠ 0 ∧ padicValRat 2 (r D) - omegaN D = δ
  lower : ∀ D, evenFilter W.S τ D → r D ≠ 0 → δ ≤ padicValRat 2 (r D) - omegaN D

/-- The binary reading of one actual source, after phase removal. -/
def EvenSourceNC.reading {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
    {τ : SqClass (conductor W.S)} (P : EvenSourceNC W L τ) : Finset ℕ → ZMod 2 :=
  coeffReading (fun D => (P.r D : ℚ_[2])) P.δ (evenFilter W.S τ)

def EvenSourceNC.symbol {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
    {τ : SqClass (conductor W.S)} (P : EvenSourceNC W L τ) (hS : SupportSpec W) :
    Config (SqClass (conductor W.S)) → ZMod 2 :=
  symb (evenTypes W.S hS.1) P.reading

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
    {τ : SqClass (conductor W.S)} (P : EvenSourceNC W L τ) (hS : SupportSpec W)
theorem EvenSourceNC.symbol_off : VanishesOffFilter (P.symbol hS) τ := by
  classical
  intro Γ h
  unfold EvenSourceNC.symbol symb at h
  split at h
  next hr =>
    let f := hr.choose
    have hf : IsReal (evenTypes W.S hS.1) Γ f := hr.choose_spec
    have hh := total_of_good_primes hS.1 (Γ.V.image f)
      (fun p hp => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        exact (hf.2.1 v hv).1)
    change (∑ p ∈ Γ.V.image f, (evenTypes W.S hS.1).typ p) = _ at hh
    rw [Finset.sum_image (fun v hv w hw he => hf.1 hv hw he)] at hh
    have he : (∑ v ∈ Γ.V, (evenTypes W.S hS.1).typ (f v)) = Γ.total :=
      Finset.sum_congr rfl (fun v hv => (hf.2.1 v hv).2)
    rw [he] at hh
    unfold EvenSourceNC.reading coeffReading coeffSymbol at h
    split at h
    next hv => exact hh.trans hv.1.2.2.2
    next => exact (zero_ne_one h).elim
  next => exact (zero_ne_one h).elim

theorem EvenSourceNC.symbol_primeFactors
    (hswap : ∀ B, FixedUFactorization (evenTypes W.S hS.1) P.reading B)
    {D : ℕ} (hsf : Squarefree D) (hc : D.Coprime (conductor W.S)) :
    P.symbol hS (primeConfig D.primeFactors (evenTypes W.S hS.1).typ) =
      coeffSymbol (fun n => (P.r n : ℚ_[2])) P.δ (evenFilter W.S τ) D := by
  let T := evenTypes W.S hS.1
  calc
    _ = readPrimes (fun n => (P.r n : ℚ_[2])) P.δ (evenFilter W.S τ)
        (primeConfig D.primeFactors T.typ) :=
      symb_primeConfig T _ _ _ (hswap D.primeFactors.card) _
        (good_primeFactors hS.1 hc) le_rfl
    _ = _ := by
      change coeffSymbol _ _ _ (∏ p ∈ D.primeFactors, p) = _
      rw [Nat.prod_primeFactors_of_squarefree hsf]

/-- The attained minimum gives a unit seed by reading its actual prime
factors. Only fixed-set factorization is needed for this dictionary step. -/
theorem EvenSourceNC.unitSeed
    (hswap : ∀ B, FixedUFactorization (evenTypes W.S hS.1) P.reading B) :
    ∃ Γ, IsUnitSeed (evenSign W.S) (P.symbol hS) Γ := by
  obtain ⟨D, hD, hr, hval⟩ := P.attained
  let T := evenTypes W.S hS.1
  let V := D.primeFactors
  have hV : ∀ p ∈ V, T.Good p := good_primeFactors hS.1 hD.2.2.1
  have hf : IsReal T (primeConfig V T.typ) id :=
    ⟨Set.injOn_id _, fun v hv => ⟨hV v hv, rfl⟩, fun _ _ _ _ _ => rfl⟩
  have hg := compatible_of_real T hf
  refine ⟨primeConfig V T.typ, hg, ?_⟩
  classical
  rw [P.symbol_primeFactors hS hswap hD.2.1 hD.2.2.1]
  have hnz : (P.r D : ℚ_[2]) ≠ 0 := by exact_mod_cast hr
  have hv : Padic.valuation (P.r D : ℚ_[2]) = P.δ + (D.primeFactors.card : ℤ) := by
    rw [Padic.valuation_ratCast]
    unfold omegaN at hval
    omega
  simp [coeffSymbol, hD, hnz, hv]

end ZInQ.Manuscript.RC.AuxInputs
