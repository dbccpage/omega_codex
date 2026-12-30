import Gln.GaussianModel.RationalPoints.Construction.Instability.PieceInstability

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Remark
open MeasureTheory Set SlopeInstability
open GaussianFoundations.Flag (Integrates)
open scoped ENNReal
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {C : α → Prop} {d d' : α → ℝ} {A B X Y : α} {a b g l μ : ℝ}

structure Between (C : α → Prop) (A B X : α) : Prop where
  mem : C X
  left : A ≤ X
  right : X ≤ B

theorem Between.le_pieceMeanSquareSlope (x : Between C A B X) (p : 0 ≤ b) : .ofReal (2 * b * (d X - d A) - b ^ 2 * (rk X - rk A)) ≤ pieceMeanSquareSlope C d A B := by
  refine SlopeInstability.le_pieceMeanSquareSlope ((integrates_affine b (d X - d A) (rk X - rk A)).congr (fun _ => rfl) (by ring)) fun u => ?_
  by_cases h : u ≤ 0
  · simp [h, h.trans p]
  by_cases k : u ≤ b
  · exact le_gain x.1 x.2 x.3 (by simp only [h, k, if_true, if_false, tilt]; linarith)
  · simp [h, k]

theorem pieceInstability_congr (le : A ≤ B) (h : ∀ X, A ≤ X → X ≤ B → d' X - d' A = d X - d A + l * (rk X - rk A)) :
    pieceInstability C d' A B = pieceInstability C d A B := by
  rw [← pieceInstability_tilt (d := d') (v := l)]
  have e u X (p : A ≤ X) (q : X ≤ B) : tilt (tilt d' l) u X = tilt d u X + (d' A - d A - l * rk A) := by simp only [tilt]; linarith [h X p q]
  refine congrArg _ (lintegral_congr fun u => iSup_congr fun X => iSup_congr fun m => ?_)
  rw [e u X m.2.1 m.2.2, e u A le_rfl le, e u B le le_rfl, max_add_add_right, add_sub_add_right_eq_sub]

theorem le_pieceMeanSquareSlope_weight (x : Between C A B X) (y : A ≤ Y) (p : 0 ≤ b) :
    .ofReal (b ^ 2 * (rk Y - rk A) - 2 * b * (d A - d X) - b ^ 2 * dist X Y) ≤ pieceMeanSquareSlope C (fun Z => d Z + b * rk (Y ⊓ Z)) A B := by
  refine le_of_eq_of_le (congrArg _ ?_) (x.le_pieceMeanSquareSlope p)
  rw [inf_eq_right.2 y, dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm]; ring

theorem pieceMeanSquareSlope_weight_le (m : C A) (y : Between C A B Y) (p : 0 < a) (f : pieceMeanSquareSlope C d A B ≠ ∞)
    (h : ∀ Z, Between C A B Z → μ ≤ d A - d Z + a * dist Z Y) :
    let H := pieceMeanSquareSlope C (fun Z => d Z + 3 * a * rk (Y ⊓ Z)) A B
    H ≠ ∞ ∧ H.toReal ≤ 2 * (1 + a) * (pieceMeanSquareSlope C d A B).toReal + (3 * a) ^ 2 * (rk Y - rk A) + 2 * a * (rk B - rk A - μ) := by
  obtain ⟨δ, e⟩ : ∃ δ, δ = ((pieceMeanSquareSlope C d A B).toReal + (rk B - rk A)) / 2 := ⟨_, rfl⟩
  have small Z (z : Between C A B Z) : d Z - d A ≤ δ := by
    linarith [(ENNReal.ofReal_le_iff_le_toReal f).1 (z.le_pieceMeanSquareSlope zero_le_one), rk_mono z.3]
  let M (u : ℝ) := if u ≤ 0 ∨ 3 * a < u then 0 else (3 * a - u) * (rk Y - rk A) + if u ≤ a ∨ 2 * a < u then δ else -μ
  have i : Integrates M ((3 * a) ^ 2 * (rk Y - rk A) / 2 + 2 * a * δ - a * μ) :=
    (((integrates_affine (3 * a) (3 * a * (rk Y - rk A) + δ) (rk Y - rk A)).sub (integrates_affine (2 * a) (μ + δ) 0)).add
      (integrates_affine a (μ + δ) 0)).congr (fun u => by simp only [M]; split_ifs <;> grind) (by ring)
  have mid u (k : ¬(u ≤ 0 ∨ 3 * a < u)) Z (z : Between C A B Z) : d Z - d A + 3 * a * (rk (Y ⊓ Z) - rk A) - u * (rk Z - rk A) ≤ M u := by
    have r := h Z z
    rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm] at r
    have s := rk_mono (inf_le_left : Y ⊓ Z ≤ Y); have t := rk_mono (inf_le_right : Y ⊓ Z ≤ Z)
    simp only [M, k, if_false]
    push Not at k
    split_ifs with q
    · nlinarith [small Z z, k.1, k.2]
    · push Not at q; nlinarith [q.1, q.2]
  have pos u : 0 ≤ M u := by
    by_cases k : u ≤ 0 ∨ 3 * a < u
    · simp only [M, k, if_true, le_rfl]
    · simpa [y.2] using mid u k A ⟨m, le_rfl, y.2.trans y.3⟩
  have T u : tail C (fun Z => d Z + 3 * a * rk (Y ⊓ Z)) A B u ≤ tail C d A B u + (tail C d A B (u - 3 * a) + .ofReal (M u)) := gain_le fun Z c q r => by
    by_cases k : u ≤ 0
    · refine le_add_right (le_gain c q r ?_)
      simp only [k, if_true, tilt, inf_eq_left.2 y.3]; nlinarith [rk_mono (inf_le_left : Y ⊓ Z ≤ Y)]
    refine le_add_left ?_
    simp only [k, if_false, tilt, inf_eq_right.2 y.2]
    by_cases n : u - 3 * a ≤ 0
    · exact le_add_left (ENNReal.ofReal_le_ofReal (by linarith [mid u (by grind) Z ⟨c, q, r⟩]))
    · refine le_add_right (le_gain c q r ?_)
      simp only [n, if_false, tilt]; nlinarith [rk_mono (inf_le_right : Y ⊓ Z ≤ Z)]
  have L := lintegral_mono (μ := volume) T
  rw [lintegral_add_left measurable_tail, lintegral_add_left (by fun_prop), lintegral_sub_right_eq_self, i.lintegral pos, ← add_assoc, ← two_mul,
    ← pieceMeanSquareSlope_eq] at L
  intro H
  have K : H ≤ _ := pieceMeanSquareSlope_eq.trans_le (mul_le_mul_right L 2)
  refine ⟨ne_top_of_le_ne_top (by finiteness) K, (ENNReal.toReal_mono (by finiteness) K).trans ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_add f (by simp), ENNReal.toReal_ofReal (Integrates.zero.le i pos), e]
  simp only [ENNReal.toReal_ofNat]; linarith

theorem pieceMeanSquareSlope_centre (m : C A) (n : C B) (y : Between C A B Y) (e : (rk B - rk A) * g = d B - d A) {w : α → ℝ}
    (h : ∀ X, A ≤ X → X ≤ B → w X - w A = l * (rk X - rk A) + b * (rk (Y ⊓ X) - rk A)) :
    let H := pieceMeanSquareSlope C (fun Z => tilt d g Z + b * rk (Y ⊓ Z)) A B
    let H' := pieceMeanSquareSlope C (fun Z => d Z + w Z) A B
    (H' ≠ ∞ ↔ H ≠ ∞) ∧ (H ≠ ∞ → H'.toReal = H.toReal + (rk B - rk A) * (g + l) ^ 2 + 2 * (g + l) * b * (rk Y - rk A)) := by
  have le := y.2.trans y.3
  obtain ⟨s, k⟩ : ∃ s, (rk B - rk A) * s = rk (Y ⊓ B) - rk (Y ⊓ A) := ⟨_, rank_mul_slope (fun Z => rk (Y ⊓ Z)) le⟩
  have r := sub_nonneg.2 (rk_mono le)
  have t := h B le le_rfl
  have p := inf_eq_right.2 y.2; have q := inf_eq_left.2 y.3
  simp only [p, q] at k t ⊢
  rw [pieceMeanSquareSlope_eq_add m n le (g := g + l + b * s) (by linear_combination e - t + b * k),
    pieceMeanSquareSlope_eq_add m n le (g := b * s) (by simp only [tilt, p, q]; linear_combination e + b * k),
    pieceInstability_congr (d := fun Z => tilt d g Z + b * rk (Y ⊓ Z)) (l := g + l) le fun X i j => by simp only [tilt, p]; linarith [h X i j]]
  refine ⟨by simp, fun f => ?_⟩
  simp only [ENNReal.toReal_add (ENNReal.add_ne_top.1 f).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg r (sq_nonneg _)), ← k]; ring

end GaussianFoundations.Points.Construction.Flat.Remark
