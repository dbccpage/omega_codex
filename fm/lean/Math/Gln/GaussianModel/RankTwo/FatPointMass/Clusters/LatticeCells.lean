import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure

noncomputable section
namespace RankTwoForms.Mass.Discs
open Lattices MeasureTheory

section
variable {P ι : Type} (w : Weight P)

def given (s : Set P) : Weight P := if 0 < w.prob s then w.cond s else w

instance [w.IsMean] (s) : (given w s).IsMean := by unfold given; split_ifs with h; exacts [Weight.isMean_cond _ h, inferInstance]

theorem mean_given [Fintype ι] (c : P → ι) (f : ι → P → ℝ) (b : ∀ k, Bdd (f k)) : (w fun y => given w {z | c z = c y} (f (c y))) = w fun z => f (c z) z := by
  rw [w.apply_comp c fun k => given w {z | c z = k} (f k), w.apply_cells]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold given; split_ifs with h
  · rw [Weight.cond_apply]; field_simp
  · obtain ⟨C, b⟩ := b k
    symm; simpa [(not_lt.1 h).antisymm (w.prob_nonneg _)] using (w.restrict {z | c z = k}).abs_le_mass_mul b

end

abbrev haar : Weight Lattices.Lat := .ofMeasure volume

structure Cells (δ : ℝ) where
  ι : Type
  [fintype : Fintype ι]
  cell : Lattices.Lat → ι
  base : ι → G
  near : (haar fun Λ => min 1 (move (base (cell Λ) * (basis Λ)⁻¹))) ≤ δ

attribute [instance] Cells.fintype

@[fun_prop] theorem bdd_min_move {P : Type} (g : P → G) : Bdd fun z => min 1 (move (g z)) := .of_mem fun _ => ⟨le_min zero_le_one (move_nonneg _), min_le_left ..⟩

theorem exists_digits : ∃ C : ℝ, ∀ R ≥ (1 : ℕ), ∃ (ι : Type) (_ : Finite ι) (c : Adele → ι), Nat.card ι ≤ C * R ^ (3 * fldDeg) ∧
    ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → c x = c y → ‖x - y‖ ≤ 2 * Adele.cellSize / R ^ 2 := by
  obtain ⟨C, pos, card⟩ := Adele.card_ball_le
  have o := Adele.cellSize_pos
  refine ⟨C * (1 + Adele.cellSize) ^ fldDeg * Nat.card ModN, fun R r => ?_⟩
  have r : (1 : ℝ) ≤ R := mod_cast r
  let s := toAdele ⁻¹' Metric.closedBall 0 ((1 + Adele.cellSize) * R ^ 3)
  have : Finite s := Adele.finite_ball ..
  have : Nonempty s := ⟨0, by simp [s]; positivity⟩
  choose! c e using fun (x : Adele) (h : ‖x‖ ≤ R) => show ∃ a : s, a = Adele.floor ((R ^ 2 : ℕ) * x) from ⟨⟨Adele.floor ((R ^ 2 : ℕ) * x), mem_closedBall_zero_iff.2 <| by
    grw [norm_le_insert ((R ^ 2 : ℕ) * x), Adele.norm_sub_floor, norm_mul_le, Adele.norm_natCast, h]; push_cast; nlinarith [one_le_pow₀ (n := 3) r]⟩, rfl⟩
  refine ⟨_, inferInstance, fun x => (c x, x.2), ?_, fun x y a b q => ?_⟩
  · grw [Nat.card_prod, Nat.cast_mul, Nat.card_coe_set_eq, card _ _ (by nlinarith [one_le_pow₀ (n := 3) r]), mul_pow]; exact le_of_eq (by ring)
  rw [Prod.mk.injEq] at q
  refine norm_prod_le_iff.2 ⟨?_, by simp [q.2]; positivity⟩
  have := (norm_fst_le _).trans (norm_sub_le_of_le (Adele.norm_sub_floor ((R ^ 2 : ℕ) * x)) (Adele.norm_sub_floor ((R ^ 2 : ℕ) * y)))
  rw [← e x a, ← e y b, q.1, sub_sub_sub_cancel_right, ← mul_sub, ← nsmul_eq_mul, Prod.smul_fst, RCLike.norm_nsmul ℝ] at this
  rw [le_div_iff₀' (by positivity)]; simpa [two_mul] using this

theorem exists_cells : ∃ (N : ℕ) (C : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ c : Cells δ, Fintype.card c.ι * δ ^ N ≤ C := by
  obtain ⟨⟨C, pos, vol⟩, D, digits⟩ := And.intro volume_altitude exists_digits
  have o := Adele.one_le_cellSize
  generalize Adele.cellSize = E at *
  refine ⟨12 * fldDeg, D ^ 4 * (8 * E + C + 1) ^ (12 * fldDeg), fun δ ⟨d, o⟩ => ?_⟩
  obtain ⟨R, lo, hi⟩ : ∃ R : ℕ, 8 * E + C ≤ R * δ ∧ R * δ ≤ 8 * E + C + 1 := ⟨⌈(8 * E + C) / δ⌉₊, (div_le_iff₀ d).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith⟩
  have r : (1 : ℝ) ≤ R := by nlinarith
  obtain ⟨ι, _, c, card, near⟩ := digits R (mod_cast r)
  have := Fintype.ofFinite ι
  let cell Λ (i j : Fin 2) := c (basis Λ i j)
  let rep := Function.invFunOn cell {Λ | altitude Λ < R}
  refine ⟨⟨_, cell, fun k => basis (rep k), (haar.le_add_prob {Λ | R ≤ altitude Λ} (g := fun _ => 8 * E / R) (c := 1) (fun Λ h => ?_)
    (fun _ _ => (min_le_left ..).trans (le_add_of_nonneg_left (by positivity))) (bdd_min_move _)).trans ?_⟩, ?_⟩
  · have h : altitude Λ < R := not_le.1 h
    obtain ⟨k, e⟩ := Function.invFunOn_pos (f := cell) (s := {Λ | altitude Λ < R}) ⟨Λ, h, rfl⟩
    have b i j : ‖((basis (rep (cell Λ))).1 - (basis Λ).1) i j‖ ≤ 2 * E / R ^ 2 :=
      near _ _ ((abs_le_size ..).trans k.le) ((abs_le_size ..).trans h.le) congr($e i j)
    calc _ ≤ nrm (((basis (rep (cell Λ))).1 - (basis Λ).1) * (basis Λ)⁻¹.1) := (min_le_right ..).trans_eq (by
          rw [sub_mul, ← Matrix.SpecialLinearGroup.coe_mul (basis Λ), mul_inv_cancel]; rfl)
      _ ≤ (∑ _i : Fin 2, ∑ _j : Fin 2, 2 * E / R ^ 2) * R := (nrm_mul_le ..).trans
          (mul_le_mul (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => b i j) ((size_inv _).trans_le h.le) (nrm_nonneg _) (by positivity))
      _ = _ := by simp; field_simp; norm_num
  · grw [Weight.prob_ofMeasure_le, vol _ (by positivity), Weight.const, Weight.IsMean.mass_eq]; field_simp; nlinarith
  · simp only [Fintype.card_pi, Finset.prod_const, Finset.card_fin]; push_cast
    grw [← Nat.card_eq_fintype_card, card, ← hi]; exact le_of_eq (by ring)

end RankTwoForms.Mass.Discs
