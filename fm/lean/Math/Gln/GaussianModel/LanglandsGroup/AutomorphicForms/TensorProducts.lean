import Mathlib

namespace LanglandsGroupTheory.Statement
open NumberField IsDedekindDomain Filter

def tensor (a b : Multiset ℂ) : Multiset ℂ := (a ×ˢ b).map fun z => z.1 * z.2

def exterior (m : ℕ) (a : Multiset ℂ) : Multiset ℂ := (a.powersetCard m).map Multiset.prod

open Classical in
noncomputable def symmetric (m : ℕ) (a : Multiset ℂ) : Multiset ℂ :=
  (Finset.univ : Finset (Sym a m)).val.map fun s => (s.1.map fun z : a => (z : ℂ)).prod

variable {E : Type} [Field E] [NumberField E]

def Riemann (α : HeightOneSpectrum (𝓞 E) → Multiset ℂ) : Prop := ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 E)) in atTop,
  ∃ (L : ℂ → ℂ) (poles : Multiset ℝ), DifferentiableOn ℂ L {s | 0 < s.re} ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ((α v).map fun z => (1 - z * (v.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹).prod)
      (L s / (poles.map fun τ : ℝ => s - (1 + τ * Complex.I)).prod)) ∧
    ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

end LanglandsGroupTheory.Statement
