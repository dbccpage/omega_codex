import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {B : Fibre V.const} {A : F.Sub Unit}

def letter (A : F.Sub Unit) : Letters F := .single (sys ⊤ A) (exc ⊤ A).toNNReal

theorem order_top (fin : V.Finite (sys ⊤ A)) : B.Order (letter A) ⊤ := by
  have e : (·.ord (exc ⊤ A) A ⊥) = (⊤ : B.Arc → ℝ≥0∞) := funext fun w =>
    Arc.ord_eq_top ((excess_eq_zero₂.2 (by simp)).trans_lt (by simpa using fin.over.pos))
  exact e ▸ .test le_rfl

theorem Arc.ord_le_down {z : B.Pt} (w : z.fibre.Arc) {η r Y} (h : η + z.type (A, Y) ≤ r) : w.ord η A (z.x A) ≤ w.down.ord r A Y := by
  rw [ord_down]; exact ord_mono h

theorem order_test (fin : V.Finite (sys ⊤ A)) (r Y) : B.Order (letter A) (·.ord r A Y) := by
  obtain l | l := le_or_gt r (exc ⊤ A)
  · exact .test l
  convert order_top (B := B) fin using 1
  exact funext fun w => Arc.ord_eq_top (((excess_mono₃ (by simp) le_rfl).trans (w.x.excess_spec_le ⊤ A)).trans_lt l)

variable (d : Dense {A : F.Sub Unit | V.Finite (sys ⊤ A)}) {C C' : Set (B.Test → ℝ)}
include d

theorem exists_test {z z' : B.Pt} (n : ¬z.type ≤ z'.type) : ∃ A Y, V.Finite (sys ⊤ A) ∧ z'.type (A, Y) < z.type (A, Y) := by
  obtain ⟨⟨A, Y⟩, l⟩ := not_forall.1 n
  obtain ⟨A', fin, e⟩ := d.exists_dist_lt A (half_pos (sub_pos.2 (not_le.1 l)))
  exact ⟨A', Y, fin, by linarith [(abs_le.1 (z.abs_type_sub A A' Y)).2, (abs_le.1 (z'.abs_type_sub A A' Y)).1]⟩

theorem exists_order_at (c : IsCompact C) (s : C ⊆ .range Pt.type) (z : B.Pt) (n : ∀ σ ∈ C, ¬σ ≤ z.type) : ∃ b u, b.Finite V ∧ B.Order b u ∧
    (∀ᶠ σ in 𝓝ˢ C, ∀ w : B.Arc, w.centre.type = σ → u w = 0) ∧ (∀ᶠ τ in 𝓝 z.type, ∀ w : B.Arc, w.type = τ → u w = ⊤) ∧
      ∃ s : Finset (F.Sub Unit), ∃ η > 0, ∀ (w : z.fibre.Arc) (c), (∀ A ∈ s, c ≤ w.ord η A (z.x A)) → c ≤ u w.down := by
  classical
  refine c.induction_on ?_ ?_ ?_ ?_
  · obtain ⟨A, fin⟩ := d.nonempty
    exact ⟨_, _, .single fin _, order_top fin, by simp, by simp, ∅, 1, by simp⟩
  · rintro S T l ⟨b, u, fin, o, x, y⟩; exact ⟨b, u, fin, o, x.filter_mono (nhdsSet_mono l), y⟩
  · rintro S T ⟨b, u, fin, o, x, y, s, η, p, h⟩ ⟨b', u', fin', o', x', y', s', η', p', h'⟩
    refine ⟨_, _, fin.add fin', o.inf_add o', ?_, ?_, s ∪ s', min η η', lt_min p p', fun w c l => le_inf
      (h w c fun A m => (l A (by simp [m])).trans (Arc.ord_mono (by simp))) (h' w c fun A m => (l A (by simp [m])).trans (Arc.ord_mono (by simp)))⟩
    · exact .union (x.mono fun _ h w e => by simp [h w e]) (x'.mono fun _ h w e => by simp [h w e])
    · filter_upwards [y, y'] with _ h h' w e using by simp [h w e, h' w e]
  · intro σ m
    obtain ⟨z', rfl⟩ := s m
    obtain ⟨A, Y, fin, l⟩ := exists_test d (n _ m)
    obtain ⟨r, x, y⟩ := exists_between l
    have o : IsOpen {σ : B.Test → ℝ | r < σ (A, Y)} := isOpen_lt continuous_const (continuous_apply _)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (o.mem_nhds y), _, _, .single fin _, order_test fin r Y, ?_, ?_, {A}, _, sub_pos.2 x,
      fun w c l => (l A (by simp)).trans (w.ord_le_down (sub_add_cancel ..).le)⟩
    · filter_upwards [o.mem_nhdsSet_self]; rintro _ l w rfl; exact Arc.ord_eq_zero.2 (le_of_lt l)
    · filter_upwards [((continuous_apply (A, Y)).tendsto z.type).eventually_lt_const x]; rintro _ l w rfl; exact Arc.ord_eq_top l

theorem exists_order (c : IsCompact C) (s : C ⊆ .range Pt.type) (c' : IsCompact C') (s' : C' ⊆ .range Pt.type) (n : ∀ σ ∈ C, ∀ τ ∈ C', ¬σ ≤ τ) :
    ∃ b u, b.Finite V ∧ B.Order b u ∧ (∀ᶠ σ in 𝓝ˢ C, ∀ w : B.Arc, w.centre.type = σ → u w = 0) ∧ ∀ᶠ τ in 𝓝ˢ C', ∀ w : B.Arc, w.type = τ → u w = ⊤ := by
  refine c'.induction_on ⟨_, _, .zero, .zero, by simp, by simp⟩ ?_ ?_ ?_
  · rintro S T l ⟨b, u, fin, o, x, y⟩; exact ⟨b, u, fin, o, x, y.filter_mono (nhdsSet_mono l)⟩
  · rintro S T ⟨b, u, fin, o, x, y⟩ ⟨b', u', fin', o', x', y'⟩
    refine ⟨_, _, fin.add fin', o.add o', ?_, .union (y.mono fun _ h w e => by simp [h w e]) (y'.mono fun _ h w e => by simp [h w e])⟩
    filter_upwards [x, x'] with _ h h' w e using by simp [h w e, h' w e]
  · intro τ m
    obtain ⟨z, rfl⟩ := s' m
    obtain ⟨b, u, fin, o, x, y, -⟩ := exists_order_at d c s z fun σ h => n σ h _ m
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 y), b, u, fin, o, x, mem_nhdsSet_interior⟩

end SteinbergRankThree.Gauss.Fibre
