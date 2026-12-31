import Gln.GaussianModel.LanglandsGroup.Merit.RatioOfSections
import Gln.GaussianModel.LanglandsGroup.Merit.Degree
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.DiagonalDisplacement

namespace LanglandsGroupTheory.SubspaceFromEquations
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored.Displacement Finset

variable {L : Lin} [World L] {k : SubField L} {C ε δ η : ℝ} {n e : ℕ} {α : Type} [Fintype α] {S P : Set Site} {J₀ : L.Div}

theorem exists_of_table (H : Hard.HardSubspace k C n ε) (const : k ≤ Integers.constants L) {G : Fin H.R → α → (Fin n → Bool) → Graph L}
    {Δ : Fin H.R → α → Fin n → Bool → L.Div} (card : Fintype.card α = 2 ^ e) (t : IsTable G S P η)
    (sep : ∀ c : Fin H.R → α, Probe.Separate fun p : Fin H.R × Fin n × Bool => Δ p.1 (c p.1) p.2.1 p.2.2) (d₀ : ddeg J₀ = 1)
    (d : ∀ i a (y : Fin n → Bool), ddeg (∑ l, Δ i a l (y l)) = 1) (δ0 : 0 ≤ δ) (eq : ∀ i a y, IsEquation (G i a y) J₀ (∑ l, Δ i a l (y l)) (1 + δ)) :
    ∃ (c : Fin H.R → α) (X : L.Sub Unit), Bdl X ∧ dist X H.U ≤ 2 * ε * e + C * √η ∧
      ht X + ∑ i, ∑ l, ∑ b, excessLength (Δ i (c i) l b) X (H.Q.map (fun π => H.word (π i) l) (!b)) ≤ H.R * rk X + C * δ * √H.R := by
  obtain ⟨T, oT, uniform, near⟩ := t.near
  obtain ⟨g, copies, off⟩ := exists_copies (Fin H.R) Set.countable_empty t.countable.1 H.countable (Set.empty_disjoint _)
  obtain ⟨c, still⟩ := H.exists_list (G := fun i a j => G i a (H.word j)) card t.countable.1 t.countable.2 t.disjoint (fun _ _ _ => t.chart ..)
    (fun _ _ _ => t.on ..) oT uniform (fun _ _ _ => near ..) off copies.pairwise
  have h := degree (y := H.word) (Δ := fun i => Δ i (c i)) (θ := fun i j => perm (g j) (G i (c i) (H.word j))) (fun π => const (H.Q_mem π)) H.Q_on
    (const H.U_mem) H.U_on (fun i => (H.spread i).imp fun _ => .imp fun _ h => ⟨fun j => (h.2.1 j).2.2, h.2.2⟩) off copies.pairwise
    (fun _ _ => On.image (t.on ..) _) (sep c) d₀ (fun _ _ => d ..) δ0 (fun _ _ => (eq ..).perm _) rfl
  refine ⟨c, _, h.1, still, h.2.trans_eq ?_⟩
  nth_rw 2 [← Real.div_sqrt (x := H.R)]
  ring

end LanglandsGroupTheory.SubspaceFromEquations
