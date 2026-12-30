import Mathlib

namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Metric Filter Topology Set TopologicalSpace
variable {Ω Z : Type*} [MeasurableSpace Ω] [MetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Γ : Ω → Set Z}

theorem exists_selection_of_nonempty [Nonempty Z] (c : ∀ ω, IsClosed (Γ ω)) (m : ∀ S, IsCompact S → Measurable fun ω => ∃ u ∈ S, u ∈ Γ ω)
    (ne : ∀ ω, (Γ ω).Nonempty) : ∃ f : Ω → Z, Measurable f ∧ ∀ ω, f ω ∈ Γ ω := by
  classical
  obtain ⟨e, d⟩ := exists_dense_seq Z
  let P (n : ℕ) := {f : Ω → Z // Measurable f ∧ ∀ ω, ∃ u ∈ closedBall (f ω) ((1 / 2) ^ n), u ∈ Γ ω}
  have find n (Q : ℕ → Ω → Prop) (q : ∀ k, Measurable (Q k)) (h : ∀ ω, ∃ u ∈ Γ ω, ∀ k, dist u (e k) ≤ (1 / 2) ^ n → Q k ω) :
      ∃ f : P n, ∀ ω, ∃ k, f.1 ω = e k ∧ Q k ω := by
    have h ω : ∃ k, (∃ u ∈ closedBall (e k) ((1 / 2) ^ n), u ∈ Γ ω) ∧ Q k ω :=
      let ⟨u, m, h⟩ := h ω
      (d.exists_dist_lt u (ε := (1 / 2) ^ n) (by positivity)).imp fun k l => ⟨⟨u, l.le, m⟩, h k l.le⟩
    exact ⟨⟨fun ω => e (Nat.find (h ω)), measurable_from_nat.comp (measurable_find h fun k => ((m _ (isCompact_closedBall ..)).and (q k)).setOf),
      fun ω => (Nat.find_spec (h ω)).1⟩, fun ω => ⟨_, rfl, (Nat.find_spec (h ω)).2⟩⟩
  obtain ⟨f₀, -⟩ := find 0 (fun _ _ => True) (fun _ => measurable_const) fun ω => (ne ω).imp (by simp)
  have step n (f : P n) : ∃ g : P (n + 1), ∀ ω, dist (f.1 ω) (g.1 ω) ≤ 3 / 2 * (1 / 2) ^ n :=
    (find _ (fun k ω => dist (f.1 ω) (e k) ≤ 3 / 2 * (1 / 2) ^ n) (fun _ => (f.2.1.dist measurable_const).le' measurable_const) fun ω =>
      (f.2.2 ω).imp fun u h => ⟨h.2, fun k l => by rw [pow_succ] at l; linarith [mem_closedBall.1 h.1, dist_triangle_left (f.1 ω) (e k) u]⟩).imp
        fun g h ω => let ⟨_, a, b⟩ := h ω; a ▸ b
  choose next near using step
  let f n : P n := n.rec f₀ next
  choose g t using fun ω => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => (f n).1 ω) _ _ one_half_lt_one fun n => near n _ ω)
  refine ⟨g, measurable_of_tendsto_metrizable (fun n => (f n).2.1) (tendsto_pi_nhds.2 t), fun ω => ?_⟩
  choose u l h using fun n => (f n).2.2 ω
  exact (c ω).mem_of_tendsto ((t ω).congr_dist (squeeze_zero (by simp) (fun n => mem_closedBall'.1 (l n))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) one_half_lt_one))) (.of_forall h)

theorem exists_selection (z : Z) (c : ∀ ω, IsClosed (Γ ω)) (m : ∀ S, IsCompact S → Measurable fun ω => ∃ u ∈ S, u ∈ Γ ω) :
    ∃ f : Ω → Z, Measurable f ∧ ∀ ω, f ω ∈ Γ ω ∨ ¬(Γ ω).Nonempty ∧ f ω = z := by
  have : Nonempty Z := ⟨z⟩
  have ne : Measurable fun ω => (Γ ω).Nonempty := by
    convert Measurable.exists fun n : ℕ => m _ (isCompact_closedBall z n) using 2
    exact ⟨fun ⟨u, h⟩ => (exists_nat_ge (dist u z)).imp fun _ l => ⟨u, l, h⟩, fun ⟨_, u, h⟩ => ⟨u, h.2⟩⟩
  refine exists_selection_of_nonempty (Γ := fun ω => {u | u ∈ Γ ω ∨ ¬(Γ ω).Nonempty ∧ u = z})
    (fun ω => (c ω).union (isClosed_const.inter isClosed_singleton)) (fun S s => ?_) fun ω => (em (Γ ω).Nonempty).elim (.mono fun _ => .inl) (⟨z, .inr ⟨·, rfl⟩⟩)
  convert (m S s).or (ne.not.and (measurable_const (a := z ∈ S))) using 2
  grind

end GaussianFoundations.Motives.GaloisCurveConstruction
