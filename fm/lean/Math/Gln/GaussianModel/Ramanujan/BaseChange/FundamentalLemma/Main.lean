import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.HeckeMatching

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {c : Loc v} {t : Fin n → Loc v}

theorem orbital_basic (s : SelfDual ψ) (l : ‖c‖ ≤ 1) (u : ‖1 + 4 * c‖ = 1) (ne : ∀ i, t i ≠ 0) :
    orbital ψ c (basic c) t = sign c (minors t) * orbital ψ 0 (basic 0) t := by
  lift t to Fin n → (Loc v)ˣ using fun i => (ne i).isUnit
  rw [Lemma.orbital_eq, Lemma.orbital_eq, ← Lemma.coe_minors]
  exact Lemma.match_basic ⟨s, l, u⟩ t

theorem orbital_hecke (s : SelfDual ψ) (l : ‖c‖ ≤ 1) (u : ‖1 + 4 * c‖ = 1) (ne : ∀ i, t i ≠ 0)
    {L : Type} [Field L] [NumberField L] {w : Place L} (e : Inert c w) (h : Hecke n) (m : ℤ) :
    orbital ψ c (fun X => atOne (w.adicCompletionIntegers L) h m fun g : GL (Fin n) (Loc w) => basic c (move (g.1.map e.equiv) X)) t =
      sign c (minors t) * orbital ψ 0 (fun X => atOne (v.adicCompletionIntegers E) (square h) (2 * m) fun g : GL (Fin n) (Loc v) => basic 0 (X * g.1)) t := by
  lift t to Fin n → (Loc v)ˣ using fun i => (ne i).isUnit
  rw [Lemma.orbital_eq, Lemma.orbital_eq, ← Lemma.coe_minors]
  simp only [← Lemma.move_onRight, ← Lemma.inert_hom ⟨s, l, u⟩, ← Lemma.split_hom]
  exact Lemma.match_hecke ⟨s, l, u⟩ e h m t

end RamanujanBound.Change
