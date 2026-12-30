import Gln.GaussianModel.TensorProducts.Cycles.Tube.ExactCut

noncomputable section
open GaussianTensorProducts.Cycle.Tube
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real
open Grand.Chain (join)
open FormsAsCovers.Tube (diag)
open scoped Matrix

theorem Cycle.Tube.Lasts.exists_frame {n q a b g} {c : Chain n} (h : Lasts c g a b) (pos : 0 < c.zp q) : ∃ k, At c (join g k) ∧
    ∀ {t x j}, t < b → x ∈ c.group 1 t → finite x ∈ lattice (Fin n) 1 → real x = column g.1 j → Agree c x ((join g k).1 *ᵥ diag (Pi.single j 1)) := by
  obtain ⟨_, H, -⟩ := exists_holds pos (h.mem le_rfl h.lt)
  obtain ⟨k, -, -, K⟩ := H.rebase pos (h.eq le_rfl h.lt)
  exact ⟨k, K.isAt pos, fun l m i r => (holds_of_at (K.isAt pos) pos (by rw [position_join]; exact h.mem le_sup_right (max_lt l h.lt))).address pos
    (c.group_mono 1 le_sup_left m) i (r.trans (column_eq _))⟩

namespace Theory
variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R B α : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n} {x E : ι → P → ℝ}
  {F : ι → GL (Fin n) 𝔸 → ℂ}

theorem StaysAtBoundedLattice.label (S : 𝒯.StaysAtBoundedLattice c B α x E) (h : Weights R (𝒯.levels c) α F) : 𝒯.Label E fun i p => weight (F i) (c i p) := by
  obtain ⟨K, bK, lasts⟩ := S.lasts
  obtain ⟨Q, bQ, out⟩ := h.out
  choose M mem small W using out
  obtain ⟨C, one, perturb⟩ := exists_perturb n
  choose! q pos using S.isCut.sharp.pos
  have off {i p} (m : p ∈ 𝒯.good i) : M i ∈ away (c i p) := (mem i).imp_right (· p m)
  have val {i p g k} (m : p ∈ 𝒯.good i) (A : At (c i p) (join g k)) (near : |site g.1 - α i| ≤ 2 / 5) : weight (F i) (c i p) = F i (join g k) :=
    (weight_eq_valueAt (pos i p m) (fun z => by rw [position_join]; have := h.short z; unfold site at near; grind) (A.dwell_pos (pos i p m)).ne').trans
      (A.valueAt_eq (pos i p m) (W i).right (W i).level (off m))
  refine S.isCut.label (k := n) (N := M) (K := fun i => max (Q i) (max (C * big (K i)) (Q i * (n * big (K i)))))
    ⟨bQ.of_nonneg (by simp) small, mem⟩ (by bounded) S.slim fun i p m z => ?_
  have Q1 : 1 ≤ Q i := le_trans (mod_cast Nat.pos_of_ne_zero (mem i).1) (small i)
  generalize o : max (Q i) _ = T
  obtain ⟨T₁, T₂, T₃⟩ : Q i ≤ T ∧ C * big (K i) ≤ T ∧ Q i * (n * big (K i)) ≤ T := by simp [← o]
  obtain ⟨g, tall, near, L⟩ := lasts i p m z
  obtain ⟨k, A, agree⟩ := L.exists_frame (pos i p m)
  choose v old re int using span_le.1 (L.eq le_rfl L.lt).ge
  rw [val m A (by linarith)]
  refine ⟨((W i).bound _).trans T₁, x i p - E i p, by nlinarith, v, fun j => ⟨old j, int j, re j ▸ column_ne j, ?_⟩, fun p' m' z' t lt ε e le ex => ?_⟩
  · grw [re, norm_le_of_abs (u := column g.1 j) (tall.1 · j), ← lt_width]; have := big_pos (B i); gcongr; nlinarith [n.cast_nonneg (α := ℝ)]
  have tiny : T * ε ≤ 1 := (mul_le_mul_of_nonneg_left le (by linarith)).trans (mul_exp_neg_le T)
  choose u young close using ex
  have int' (j) : finite (u j) ∈ lattice (Fin n) 1 := by simpa using add_mem (lattice_le_one (close j).2) (int j)
  have w : Within ε (.of (fun k j => real (u j) k) - g.1) := fun k j => (abs_le_norm (real (u j) - column g.1 j) k).trans (re j ▸ (close j).1)
  obtain ⟨g', o, -, same⟩ := perturb tall w (one_le_big _) e.le (by grw [T₂, tiny])
  have re' (j) : real (u j) = column g'.1 j := by rw [o]; rfl
  rw [← o] at w same
  obtain ⟨g₀, -, near', L'⟩ := lasts i p' m' z'
  obtain ⟨k', A', agree'⟩ := (L'.rebase (g' := g') (span_le.2 fun j => L'.le lt ⟨_, young j, re' j, int' j⟩)
    (by linarith [abs_le.1 same, abs_le.1 near, abs_le.1 near'])).exists_frame (pos i p' m')
  rw [val m' A' ((abs_sub_le _ (site g.1) _).trans (by linarith)), level_eq (W i).level fun j =>
    (((agree' lt (young j) (int' j) (re' j) _ (off m')).symm.trans (close j)).trans (agree L.lt (old j) (int j) (re j) _ (off m))).2]
  have b0 := big_pos (K i)
  have := (W i).lipschitz (g' * g⁻¹) (join g k) (n * (ε * big (K i))) (by positivity) (by rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith)
    (by rw [← g.mul_inv, Units.val_mul, ← sub_mul]; exact w.mul tall.2)
  rw [← mul_assoc, join_mul, one_mul, inv_mul_cancel_right] at this
  nlinarith [add_one_le_exp T]

theorem Weighs.mem_tube (h : 𝒯.Weighs c B α x E F) {i p} (m : p ∈ 𝒯.good i) (z : weight (F i) (c i p) ≠ 0) : p ∈ tube (c i) (B i) (α i) :=
  let ⟨_, A, f⟩ := exists_of_weight_ne_zero z
  ⟨_, (h.weights.short f).trans (by norm_num), (h.height i).reaches (h.isCut.sharp.pos i p m).choose_spec A f⟩

theorem Weighs.label (h : 𝒯.Weighs c B α x E F) : 𝒯.Label E fun i p => weight (F i) (c i p) := by
  obtain ⟨u, U, -, S, le⟩ := h.ends.exists_staysAtBoundedLattice_of_ends
  refine ((S.label h.weights).union₂ ((Label.const (h.slim.sub S.slim le) (.const 0)).congr fun i p m z => by_contra fun ne => ?_)).mono h.slim (.const 1) (by simp)
  obtain ⟨σ, a, b⟩ := h.mem_tube m (Ne.symm ne)
  linarith [(h.eq i p m σ a b).2, (S.eq i p m σ a b).2]

end Theory
end GaussianTensorProducts
