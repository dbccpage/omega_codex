import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.NestedRows

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

variable {P : Type} [Divisors P] {d K : ℕ} {X : Summit.Model P d} {η θ x y a c δ ξ : ℝ} {E : P → ℝ}

irreducible_def lipschitzCostConstant (d K : ℕ) : ℝ := 9 * growth d K + 3 * cost d (K + 4) + 11

theorem growth_pos : 0 < growth d K := by have := cost_twist_constant_pos d (K + 4); have := Frame.slope_pos d; unfold growth; positivity

theorem lipschitzCostConstant_pos (d K) : 0 < lipschitzCostConstant d K := by have := cost_twist_constant_pos d (K + 4); have := @growth_pos d K; rw [lipschitzCostConstant_def]; positivity

namespace Cover
variable {C : Cover X} {B D D' g : Deg C.H} {A : Sub (C.Y.all.deg C.H) C.φ} {U W : Submodule C.Fᵐᵒᵖ C.V}

theorem IsFlat.mono {x' y' δ'} (h : C.IsFlat K x y δ) (a : x ≤ x' := by linarith) (b : y' ≤ y := by linarith) (l : δ ≤ δ' := by linarith) : C.IsFlat K x' y' δ' :=
  fun _ m u i v j => by grw [h m u (Icc_subset_Icc a b i) v (Icc_subset_Icc a b j), l]

variable (C) in
structure Cell (c : ℝ) (B : Deg C.H) (x a y : ℝ) (U W : Submodule C.Fᵐᵒᵖ C.V) : Prop where
  top : Lies c (C.Γ.row (B - x • C.e)) U ∧ Lies c U (C.Γ.row B)
  bot : Lies c (C.Rel.row (B + a • C.e)) W ∧ Lies c W (C.Rel.row (B + (a + y) • C.e))

theorem InNefDegreeRange.back {w k} (h : C.InNefDegreeRange w k D) (p : 0 ≤ x) : C.InNefDegreeRange (w - x) k (D - x • C.e) := (h.add (C.mem_interval_neg_e.smul p)).mono.congr

namespace IsSteadyLevel
variable (h : C.IsSteadyLevel K η θ E)
include h

theorem lies (s : C.IsSteady K η θ E A) (m : C.InNefDegreeRange 0 (K + 2) D) (p : 0 ≤ x) (l : x ≤ y) (one : y ≤ 1) : Lies η (A.row (D + x • C.e)) (A.row (D + y • C.e)) :=
  s.upper (m.shift (p.trans l)).mono (m.shift p).nef fun z => by have := h.edge z; have := s.nonneg z; dsimp at *; nlinarith

theorem exists_shift (l : A ≤ C.Γ) (i : x ∈ Icc 0 1) : ∃ A' ≤ C.Γ, ∀ ⦃D⦄, C.InNefDegreeRange 0 (K + 2) D →
    |(Rk (A'.row (D + x • C.e)) (C.Rel.row (D + x • C.e))).toReal - dim (A.row D) (C.Rel.row (D + x • C.e))| ≤ η := by
  refine ⟨A.twist (x • C.e) ⊓ C.Γ, inf_le_right, fun D m => ?_⟩
  have k := h.lies h.top m le_rfl i.1 i.2
  rw [zero_smul, add_zero] at k
  have f := C.finite.mono l D
  have a := ((Lies.of_le (le_inf le_rfl (l D))).trans (Lies.refl.inf k)).between (fin_of_le f inf_le_left) (.refl (U := C.Rel.row (D + x • C.e)))
  have b := (Lies.of_le (inf_le_left (b := C.Γ.row (D + x • C.e)))).between f (.refl (U := C.Rel.row (D + x • C.e)))
  rw [Sub.row_inf, Sub.twist_row, add_sub_cancel_right, ← dim]
  exact abs_le.2 ⟨by linarith, by linarith [h.pos]⟩

theorem next (l : A ≤ C.Γ) (i : x ∈ Icc 0 1) (m : C.InNefDegreeRange 0 (K + 2) D) (n : C.InNefDegreeRange 0 (K + 2) D') (am : IsAmple C.A (D' - D)) (p : 0 < ξ) (one : ξ ≤ 1)
    (e : Dom C.A (ξ • C.p) (D' - D)) : dim (A.row D) (C.Rel.row (D + x • C.e)) ≤ dim (A.row D') (C.Rel.row (D' + x • C.e)) + growth d K * ξ + 3 * η := by
  obtain ⟨A', l, k⟩ := h.exists_shift l i
  have := i.2
  linarith [abs_le.1 (k m), abs_le.1 (k n), (h.later l (m.shift i.1).mono (n.shift i.1).mono (by simpa)).2 p one e.congr]

omit h in
theorem mem_interval_smul_p (C : Cover X) (K : ℕ) : C.InNefDegreeRange 0 (K + 2) ((K + 1 : ℝ) • C.p) := (C.mem_interval_p.smul (by positivity)).mono (by positivity)

theorem last (l : A ≤ C.Γ) (i : x ∈ Icc 0 1) (m : C.InNefDegreeRange 0 K D) :
    dim (A.row D) (C.Rel.row (D + x • C.e)) ≤ (d + 1) * (dim (A.row ((K + 1 : ℝ) • C.p)) (C.Rel.row ((K + 1 : ℝ) • C.p + x • C.e)) + η) + 2 * η := by
  obtain ⟨A', l, k⟩ := h.exists_shift l i
  have := i.2
  nlinarith [abs_le.1 (k m.mono), abs_le.1 (k (mem_interval_smul_p C K)), d.cast_nonneg (α := ℝ),
    (h.later l (m.shift i.1).mono ((mem_interval_smul_p C K).shift i.1).mono (by convert C.ample.add m.2 using 1; module)).1]

theorem kernel (m : C.InNefDegreeRange 0 (K + 2) D) (p : 0 ≤ x) (l : x ≤ y) (one : y ≤ 1) :
    dim ((C.Γ ⊓ C.Rel.twist (-(y • C.e))).row D) (C.Rel.row (D + x • C.e)) - (C.image D x - C.image D y) ∈ Icc 0 η := by
  have e := dim_inf (C.finite D) (C.Rel.row (D + y • C.e)) (C.Rel.row (D + x • C.e))
  have a := Lies.refl.between (C.finite D) ((h.lies h.bot m p l one).inf (.refl (U := C.Rel.row (D + x • C.e))))
  have b := Lies.refl.between (C.finite D) (.of_le (inf_le_right (a := C.Rel.row (D + y • C.e)) (b := C.Rel.row (D + x • C.e))))
  rw [inf_idem] at a
  rw [Sub.row_inf, Sub.twist_row, sub_neg_eq_add, image, image, ← dim, ← dim]
  constructor <;> linarith

theorem anti (m : C.InNefDegreeRange 0 (K + 2) D) (p : 0 ≤ x) (l : x ≤ y) (one : y ≤ 1) : C.image D y ≤ C.image D x + η :=
  (Lies.refl.between (C.finite D) (h.lies h.bot m p l one)).trans_eq (by rw [zero_add]; rfl)

theorem image_le (m : C.InNefDegreeRange 0 (K + 2) D) (i : x ∈ Icc 0 1) : C.image D x ≤ cost d (K + 4) + 2 * η := by
  linarith [h.anti m le_rfl i.1 i.2, h.le m.mono]

theorem lip (i : x ∈ Icc 0 1) (m : C.InNefDegreeRange 0 K D) (n : C.InNefDegreeRange 0 K D') (p : 0 ≤ ξ) (e : Dom C.A (ξ • C.p) (D' - D)) : C.image D x ≤ C.image D' x + lipschitzCostConstant d K * (ξ + η) := by
  have η0 := h.pos; have m0 := cost_twist_constant_pos d (K + 4)
  have g0 := mul_pos (@growth_pos d K) (add_pos_of_nonneg_of_pos p η0)
  rw [lipschitzCostConstant_def]
  obtain large | small := le_total 1 (3 * (ξ + η))
  · nlinarith [h.image_le m.mono i, show 0 ≤ C.image D' x from dim_nonneg]
  have w := C.mem_interval_p.smul (x := 2 * (ξ + η)) (by positivity)
  have t : C.InNefDegreeRange 0 (K + 2) _ := (m.add w).mono
  have step {D'} (e : Dom C.A (ξ • C.p) (D' - D)) : IsAmple C.A (D + (2 * (ξ + η)) • C.p - D') ∧ Dom C.A ((3 * (ξ + η)) • C.p) (D + (2 * (ξ + η)) • C.p - D') :=
    ⟨by convert (C.ample.smul (x := ξ + 2 * η) (by positivity)).add e.2 using 1; module, (w.dom.sub (e.of_le (y := ξ + η) C.ample.nef (by linarith))).congr⟩
  obtain ⟨a, b⟩ := step (D' := D) (by simpa using Dom.zero e.nef)
  obtain ⟨a', b'⟩ := step e
  have : C.image D x ≤ C.image (D + (2 * (ξ + η)) • C.p) x + growth d K * (3 * (ξ + η)) + 3 * η := h.next le_rfl i m.mono t a (by positivity) small b
  linarith [h.next (inf_le_left (b := C.Rel.twist (-(x • C.e)))) ⟨le_rfl, zero_le_one⟩ n.mono t a' (by positivity) small b',
    (h.kernel n.mono le_rfl i.1 i.2).1, (h.kernel t le_rfl i.1 i.2).2, abs_le.1 (h.step n.mono t.mono (by positivity) small b'), mul_nonneg m0.le (add_nonneg p η0.le)]

theorem flat (p : 0 ≤ x) (one : y ≤ 1) : C.IsFlat K x y ((d + 1) * (C.image ((K + 1 : ℝ) • C.p) x - C.image ((K + 1 : ℝ) • C.p) y + 7 * η)) := by
  intro D m u ⟨a, b⟩ v ⟨c, e⟩
  have t := mem_interval_smul_p C K; have := h.pos; have := d.cast_nonneg (α := ℝ)
  obtain l | l := le_total u v
  · nlinarith [h.last (inf_le_left (b := C.Rel.twist (-(v • C.e)))) ⟨p.trans a, b.trans one⟩ m, (h.kernel m.mono (p.trans a) l (e.trans one)).1,
      (h.kernel t (p.trans a) l (e.trans one)).2, h.anti t p a (b.trans one), h.anti t (p.trans c) e one]
  nlinarith [h.anti m.mono (p.trans c) l (b.trans one), h.anti t p (a.trans b) one]

theorem cell (k : C.Cell c B x a y U W) (m : C.InNefDegreeRange x K B) (x0 : 0 ≤ x) (i : x + a + y ∈ Icc 0 1) (flat : C.image B a ≤ C.image B (x + a + y) + δ) :
    dim U W ≤ C.image B a + 2 * c ∧ C.image B a ≤ dim U W + (δ + lipschitzCostConstant d K * (x + η) + 2 * c) := by
  have f : Rk U ⊥ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (k.top.2.trans (lies_dim (C.finite B) ⊥)).2
  have l := h.lip i m.mono (m.back x0).mono x0 (((C.mem_interval_e.smul x0).dom (by simp)).neg.congr)
  rw [image.eq_1 C (B - _), show B - x • C.e + (x + a + y) • C.e = B + (a + y) • C.e by module, ← dim] at l
  exact ⟨(k.top.2.between (C.finite B) k.bot.1).trans_eq (by rw [image, ← dim]; ring), by linarith [k.top.1.between f k.bot.2]⟩

end IsSteadyLevel
end Cover
end FormsAsCovers.Summit.Robustness.Inner
