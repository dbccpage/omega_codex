import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.FinitePlaces

open NumberField Filter

noncomputable section
namespace LocalLanglandsTheory.Germ
open AutomorphicRepresentationsGL

abbrev far : Filter ℂ := comap Complex.re atTop

theorem far_iff {p : ℂ → Prop} : (∀ᶠ s in far, p s) ↔ ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → p s := by
  rw [eventually_comap, eventually_atTop]
  exact ⟨fun ⟨a, h⟩ => ⟨a, fun s k => h _ k.le s rfl⟩, fun ⟨a, h⟩ => ⟨a + 1, fun b k s e => h s (by rw [e]; linarith)⟩⟩

variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {P Pd : Polynomial ℂ} {Ψ Ψ' Z Z' e ε : ℂ → ℂ} {a : ℂ} {I I' : Set (ℂ → ℂ)}

theorem quot_congr (h : AutomorphicRepresentationsGL.Quot v P Ψ e) (k : ∀ᶠ s in far, Ψ' s = Ψ s) : AutomorphicRepresentationsGL.Quot v P Ψ' e :=
  ⟨h.1, far_iff.1 ((k.and (far_iff.2 h.2)).mono fun s b => by rw [b.1, b.2])⟩

theorem quot_scale (h : AutomorphicRepresentationsGL.Quot v P Ψ e) (k : ∀ᶠ s in far, Ψ' s = a * Ψ s) : AutomorphicRepresentationsGL.Quot v P Ψ' fun s => a * e s := by
  obtain ⟨⟨Q, N, l⟩, h⟩ := h
  refine ⟨⟨Polynomial.C a * Q, N, fun s => ?_⟩, far_iff.1 ((k.and (far_iff.2 h)).mono fun s b => ?_)⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_C, ← l, mul_assoc]
  · rw [b.1, mul_assoc, ← b.2]

def Covers (I I' : Set (ℂ → ℂ)) : Prop := ∀ Ψ ∈ I, ∃ a : ℂ, ∃ Ψ' ∈ I', ∀ᶠ s in far, Ψ s = a * Ψ' s

theorem Covers.span (h : Covers I I') (k : Ψ ∈ Submodule.span ℂ I) : ∃ Ψ' ∈ Submodule.span ℂ I', ∀ᶠ s in far, Ψ' s = Ψ s := by
  induction k using Submodule.span_induction with
  | mem Ψ m =>
    obtain ⟨a, Ψ', m', g⟩ := h Ψ m
    exact ⟨a • Ψ', Submodule.smul_mem _ _ (Submodule.subset_span m'), g.mono fun s b => b.symm⟩
  | zero => exact ⟨0, Submodule.zero_mem _, .of_forall fun _ => rfl⟩
  | add f g _ _ p q =>
    obtain ⟨f', m, p⟩ := p
    obtain ⟨g', m', q⟩ := q
    exact ⟨f' + g', Submodule.add_mem _ m m', (p.and q).mono fun s b => by rw [Pi.add_apply, Pi.add_apply, b.1, b.2]⟩
  | smul c f _ p =>
    obtain ⟨f', m, p⟩ := p
    exact ⟨c • f', Submodule.smul_mem _ _ m, p.mono fun s b => by rw [Pi.smul_apply, Pi.smul_apply, b]⟩

theorem genL_of_covers (h : Covers I I') (h' : Covers I' I) (g : GeneratesLFactorIdeal v I P) : GeneratesLFactorIdeal v I' P := by
  obtain ⟨one, all, Ψ, m, q⟩ := g
  obtain ⟨Ψ', m', k⟩ := h.span m
  refine ⟨one, fun Z z => ?_, Ψ', m', quot_congr q k⟩
  obtain ⟨a, Z', z', k⟩ := h' Z z
  obtain ⟨e, l⟩ := all Z' z'
  exact ⟨_, quot_scale l k⟩

theorem genL_iff_of_covers (h : Covers I I') (h' : Covers I' I) : GeneratesLFactorIdeal v I P ↔ GeneratesLFactorIdeal v I' P := ⟨genL_of_covers h h', genL_of_covers h' h⟩

variable (v P Pd ε) in
def Equation (Z Z' : ℂ → ℂ) : Prop := ∀ e e', AutomorphicRepresentationsGL.Quot v P Z e → AutomorphicRepresentationsGL.Quot v Pd Z' e' → ∀ s, e' (1 - s) = ε s * e s

theorem Equation.congr (h : Equation v P Pd ε Z Z') (k : ∀ᶠ s in far, Ψ s = Z s) (k' : ∀ᶠ s in far, Ψ' s = Z' s) : Equation v P Pd ε Ψ Ψ' :=
  fun e e' q q' => h e e' (quot_congr q (k.mono fun _ => Eq.symm)) (quot_congr q' (k'.mono fun _ => Eq.symm))

theorem Equation.scale (h : Equation v P Pd ε Z Z') (zero : Equation v P Pd ε 0 0) (k : ∀ᶠ s in far, Ψ s = a * Z s)
    (k' : ∀ᶠ s in far, Ψ' s = a * Z' s) : Equation v P Pd ε Ψ Ψ' := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact zero.congr (k.mono fun s b => by rw [b, zero_mul, Pi.zero_apply]) (k'.mono fun s b => by rw [b, zero_mul, Pi.zero_apply])
  · intro e e' q q' s
    have := h _ _ (quot_scale (a := a⁻¹) q (k.mono fun s b => by rw [b, inv_mul_cancel_left₀ ne]))
      (quot_scale (a := a⁻¹) q' (k'.mono fun s b => by rw [b, inv_mul_cancel_left₀ ne])) s
    exact mul_left_cancel₀ (inv_ne_zero ne) (this.trans (mul_left_comm _ _ _))

end LocalLanglandsTheory.Germ
