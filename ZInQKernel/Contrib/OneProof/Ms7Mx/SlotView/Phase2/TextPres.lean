import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.TextInputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Core

/-!
# The chain presentation at a chain address on the text support (`textPres`)

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic` (tex 2720–2741, 2778–2788), Lemma
`ex:arith-common-coordinate` (tex 4142–4166).

When the binder's staged presentation has the text's support `S₀′(s) = {v ∣ 2N} ∪ {v ∣ h_x} ∪
Sr(s)` (`hS₀`) and no pad (`noPads`), it is itself the chain presentation of the text: `textPres`
is `I.P`, so the frame's `C_∅` is the binder's (one model, by `rfl`).

* **`textPres`** (definition, `I.P`) with `textPres_S₀` (the text support, `hS₀`), `textPres_ι`,
  `textPres_pl`, `textPres_ps`, `textPres_pidx`, `textPres_Cc_κ`, `textPres_ψf` (`rfl`),
  `textPres_Pk`;
* `ιT_equiv` (definition): the relaxed indices are all the indices (`noPads`);
* **`stagedFrameT`**, **`ChainStartFT`** (abbrevs): the frame and the pin on it;
* the kinds on `S₀′` (`textPres_old_kind`), **`textPres_S₀_finite`** (given `N ≠ 0`) and
  **`textPres_S₀_finite'`** (`N ≠ 0` from the moving primes, `nc_level_ne_zero`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms4Address

variable {ℓ : ℕ}

namespace ChainTextInputs

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (I : ChainTextInputs C D F x G)

/-- **The chain presentation on the text support**: the binder's presentation itself (its support
is the text's, `hS₀`; it has no pad, `noPads`). Definition. -/
abbrev textPres : StagedPresentation C D F x G.toFamily := I.P

/-- **The relaxed indices are all the indices** (`noPads`). Definition. -/
def ιT_equiv : I.ιT ≃ I.P.ι where
  toFun p := p.1
  invFun p := ⟨p, I.noPads p⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Its support is the text support. PROVED. -/
theorem textPres_S₀ (s : ℕ) : I.textPres.S₀ s = I.S₀T s := I.hS₀ s

/-- Its chain indices are the binder's. PROVED (`rfl`). -/
theorem textPres_ι : I.textPres.ι = I.P.ι := rfl

/-- Its chain places are the binder's. PROVED (`rfl`). -/
theorem textPres_pl (j : I.P.ι × Bool) : I.textPres.pl j = I.P.pl j := rfl

/-- Its order of the unused primes is the binder's. PROVED (`rfl`). -/
theorem textPres_ps : I.textPres.ps = I.P.ps := rfl

/-- Its relaxed index at every step is the binder's. PROVED (`rfl`). -/
theorem textPres_pidx (i : ℕ) : I.textPres.pidx i = I.P.pidx i := rfl

/-- Its conjugation is the binder's. PROVED (`rfl`). -/
theorem textPres_Cc_κ (s : ℕ) : (I.textPres.Cc s).κ = (I.P.Cc s).κ := rfl

/-- Its moving part is the binder's. PROVED (`rfl`). -/
theorem textPres_ψf (s s' : ℕ) : I.textPres.ψf s s' = I.P.ψf s s' := rfl

/-- Its Kummer places are the places above `2N`. PROVED. -/
theorem textPres_Pk : I.textPres.Pk = placesTwoN C.K ℓ := I.P.hPk

/-- **The kinds of the old places on the text support**: above `2N` (Kummer / Kummer-dual, the
identity, `condPairS_of_mem`), or above `h_x` or the moving prime (zero → full,
`condPairS_of_not_mem`). PROVED. -/
theorem textPres_old_kind (s : ℕ) (v : Places C.K (I.textPres.S₀ s)) :
    v.1 ∈ placesTwoN C.K ℓ ∨ v.1 ∈ placesOf C.K (F.h x) ∨ v.1 ∈ G.toFamily.Sr s := by
  have hv : v.1 ∈ I.S₀T s := (I.textPres_S₀ s).subset v.2
  rcases hv with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **The text support is finite** (given `N ≠ 0`). PROVED. -/
theorem textPres_S₀_finite (hN0 : newformLevel (Ecurve ℓ) ≠ 0) (s : ℕ) :
    (I.textPres.S₀ s).Finite := by
  rw [I.textPres_S₀]
  have hh : ((F.h x : ℤ) : 𝓞 C.K) ≠ 0 := Int.cast_ne_zero.mpr (Family.h_ne_zero I.hF x)
  have hfin : (placesOf C.K (F.h x)).Finite :=
    (Ideal.finite_factors (I := Ideal.span {((F.h x : ℤ) : 𝓞 C.K)})
      (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hh)).subset
      fun v hv => Ideal.dvd_span_singleton.mpr hv
  exact ((ZInQ.Contrib.OneProof.Ms3Eq35.placesTwoN_finite C.K hN0).union hfin).union
    (G.toFamily.Sr_finite s)

/-- **The text support is finite** (`N ≠ 0` from the moving primes, `nc_level_ne_zero`).
PROVED. -/
theorem textPres_S₀_finite' (s : ℕ) : (I.textPres.S₀ s).Finite :=
  I.textPres_S₀_finite (ZInQ.Contrib.OneProof.Ms7Mx.E9.nc_level_ne_zero G.toFamily) s

end ChainTextInputs

/-- **The frame** at a chain address: the chain frame on the text support. -/
abbrev stagedFrameT [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : ChainTextInputs C D F x G) : PinFrame :=
  stagedFrame I.textPres

/-- **The start pin** at a chain address. -/
abbrev ChainStartFT [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (I : ChainTextInputs C D F x G) : Type 1 :=
  ChainStartF I.textPres

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
