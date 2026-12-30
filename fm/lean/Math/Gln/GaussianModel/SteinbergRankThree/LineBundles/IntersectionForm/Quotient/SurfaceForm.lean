import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Weights

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Lam Curves Filter Function Set MeasureTheory

variable [Datum] {P Δ H P' Δ' H' I : Type}
  [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] [IsLamination P Δ H] [Finite I]
  [Leaf P'] [Group Δ'] [MulAction Δ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Δ' H'] [LeafAction P' Δ']
  {F : Fibred P Δ H P' Δ' H' I} {n : ℕ} {δ : F.weights.Vert}

namespace Fibred

variable {R : Type*} [Ring R] [Length R] {Q : NefGradedModule F.weights R}

theorem top_eq_zero {Φ} (t : Q.IsTop (n := n) Φ) (p : 0 ≤ δ) {μ : Fin n → F.weights.Λ} (J : Set (Fin n)) (s : Fin n → Sect P Δ H)
    (h : ∀ i ∈ J, (μ i).2 = 0 ∧ (s i).line = (μ i).1) (k : ∀ z : H × P, 0 < δ.1 z.1 z.2 → ∃ i ∈ J, z ∈ (s i).supp) : Φ δ μ = 0 := by
  choose! x u using fun i m => (s i).exists_isUnitOn I (p := F.p) ((h i m).2 ▸ (μ i).1.2)
  refine t.eq_zero J x p ?_
  convert F.generates (ι := Option J) (x := fun o => o.elim 1 (x ·)) (μ := fun o => o.elim (F.weights.wt δ).1 fun i => (μ i).1)
    (A := fun o => o.elim {z | δ.1 z.1 z.2 = 0} fun i => (s i).supp) (Option.rec (.one δ.2 p) fun i => by simpa [h i i.2] using u i i.2) fun z =>
      (p z.1 z.2).eq_or_lt.elim (⟨none, ·.symm⟩) fun l => let ⟨i, a, b⟩ := k z l; ⟨some ⟨i, a⟩, b⟩
  rw [Option.range_eq, image_eq_range]
  exact congrArg _ (congrArg _ (funext fun i => Prod.ext rfl (Prod.ext rfl (h i i.2).1)))

variable (F) (Φ : F.weights.Vert →+ MultilinearMap ℤ (fun _ : Fin (n + 2) => F.weights.Λ) ℝ) (ω : Fin n → F.weights.Λ)

open Classical in
def surfaceForm (δ : H → P → ℝ) (μ ν : Line P Δ H) : ℝ := if h : IsVertical Δ δ ∧ μ.Tame F.p ∧ ν.Tame F.p then
  Φ ⟨δ, h.1⟩ (Fin.cons (⟨μ, h.2.1⟩, 0) (Fin.cons (⟨ν, h.2.2⟩, 0) ω)) else 0

variable {F Φ ω}

theorem surfaceForm_eq {δ : H → P → ℝ} {μ ν : Line P Δ H} (h : IsVertical Δ δ) (a : μ.Tame F.p) (b : ν.Tame F.p) :
    F.surfaceForm Φ ω δ μ ν = Φ ⟨δ, h⟩ (Fin.cons (⟨μ, a⟩, 0) (Fin.cons (⟨ν, b⟩, 0) ω)) := dite_eq_left ⟨h, a, b⟩

theorem isTopForm (t : Q.IsTop Φ) (o : ∀ i, ω i ∈ F.weights.nef) {A : Set (H × P)}
    (h : ∀ δ : F.weights.Vert, 0 ≤ δ → (∀ x ∈ A, δ.1 x.1 x.2 = 0) → Φ δ = 0) : IsTopForm F.p A (F.surfaceForm Φ ω) :=
  have comm {δ μ ν} (d : IsVertical Δ δ) (a : Line.Tame μ F.p) (b : Line.Tame ν F.p) : F.surfaceForm Φ ω δ μ ν = F.surfaceForm Φ ω δ ν μ := by
    rw [surfaceForm_eq d a b, surfaceForm_eq d b a, ← t.perm _ _ (.swap 0 1)]
    exact congrArg _ (Matrix.cons_cons_comp_swap_zero_one ..)
  have add {δ μ μ' ν} (d : IsVertical Δ δ) (a : Line.Tame μ F.p) (c : Line.Tame μ' F.p) (b : Line.Tame ν F.p) :
      F.surfaceForm Φ ω δ (μ + μ') ν = F.surfaceForm Φ ω δ μ ν + F.surfaceForm Φ ω δ μ' ν := by
    rw [surfaceForm_eq d a b, surfaceForm_eq d c b, surfaceForm_eq d (a.add c) b, ← MultilinearMap.cons_add]; rfl
  { comm, add_line := add
    swap {δ ε ν} d e b := by
      rw [surfaceForm_eq d (tame_vert ..) b, surfaceForm_eq e (tame_vert ..) b]
      simpa using t.exchange ⟨δ, d⟩ ⟨ε, e⟩ (Fin.cons 0 (Fin.cons (⟨ν, b⟩, 0) ω)) 0
    add {δ ε _ _} d e a b := by
      rw [surfaceForm_eq d a b, surfaceForm_eq e a b, surfaceForm_eq (δ := δ + ε) (d.add e) a b]
      exact congr($(Φ.map_add ⟨δ, d⟩ ⟨ε, e⟩) _)
    nonneg d p a b := (t.nonneg (δ := ⟨_, d⟩) p (Fin.cases ⟨a.1, le_rfl⟩ (Fin.cases ⟨b.1, le_rfl⟩ o))).trans_eq (surfaceForm_eq d a.2 b.2).symm
    support d p e a b := by rw [surfaceForm_eq d a b, h ⟨_, d⟩ p e]; rfl
    trivial {δ μ ν} d p a b := by
      have z (s : Sect P Δ H) (x : s.line.Tame F.p) (l : {x : H × P | 0 < δ x.1 x.2} ⊆ s.supp) : F.surfaceForm Φ ω δ s.line ν = 0 :=
        (surfaceForm_eq d x b).trans (top_eq_zero t (δ := ⟨δ, d⟩) p {0} (fun _ => s) (by simp) fun z m => ⟨0, rfl, l m⟩)
      have ⟨s, r, x, y, e, k, l⟩ := a
      simpa [← e, z s x k, z r y l] using (add d y a.tame b).symm
    trivial₂ {δ ε ν} d v p q a := by
      have b := tame_vert (Γ := Δ) F.p ε
      have z (s : Sect P Δ H) (x : s.line.Tame F.p) (l : {x : H × P | 0 < δ x.1 x.2 ∧ 0 < ε x.1 x.2} ⊆ s.supp) : F.surfaceForm Φ ω δ s.line (vert Δ ε) = 0 :=
        (surfaceForm_eq d x b).trans (top_eq_zero t (δ := ⟨δ, d⟩) p {0, 1} (Fin.cons s fun _ => .one v q) (by simp) fun z m =>
          (q z.1 z.2).eq_or_lt.elim (fun e => ⟨1, by simp, by simpa using e.symm⟩) fun e => ⟨0, by simp, l ⟨m, e⟩⟩)
      have ⟨s, r, x, y, e, k, l⟩ := a
      simpa [← e, z s x k, z r y l, comm d b a.tame] using (add d y a.tame b).symm }

end SteinbergRankThree.Bundles.Fibred
