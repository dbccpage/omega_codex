import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement

noncomputable section

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {Ω F : Type} [Field Ω] [CharZero Ω] [Field F] [NumberField F] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime]

structure MatchesOutside (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (Z : System F) : Prop where
  arithmetic : IsArithmetic bad (inclusion Ω F).range w τ
  eq : ∀ v : Place F, v.residueChar ∉ bad → ∀ ψ, IsFrobeniusOver v ψ → ∀ i : ℕ,
    σ (τ (ψ ^ i)) / (√v.residueChar : ℝ) ^ (i * w) = powerSum (residueDegree v) (Z v) i

theorem MatchesOutside.matches {σ : PadicAlgCl ℓ →+* ℂ} {bad w} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {Z : System F} (h : MatchesOutside σ bad w τ Z) :
    Matches σ w τ Z :=
  ⟨⟨bad, h.1⟩, (tendsto_residueChar.eventually bad.eventually_cofinite_notMem).mono h.2⟩

variable (E : Type) [Field E] [NumberField E] [Algebra F E]

def baseChangeTo (Z : System F) : System E := fun u => (Z (u.under (𝓞 F))).map (· ^ u.asIdeal.inertiaDeg (𝓞 F))

theorem baseChangeTo_ofFn {n : ℕ} (a : Place F → Fin n → ℂ) :
    baseChangeTo E (ofFn a) = ofFn fun (u : Place E) i => a (u.under (𝓞 F)) i ^ u.asIdeal.inertiaDeg (𝓞 F) :=
  funext fun _ => Multiset.map_map ..

variable (F) in
structure Splits (N : ℕ) : Prop where
  galois : IsGalois F E
  tower : SolubleTowers.IsTower F E
  degree : ∀ u : Place E, u.residueChar ∣ N → u.asIdeal.inertiaDeg (𝓞 F) = 1
  unramified : ∀ q : ℕ, q.Prime → q ∣ N → (q : ℤ) ∣ discr E → (q : ℤ) ∣ discr F

end FontaineMazurTheory.Automorphy.Completion
