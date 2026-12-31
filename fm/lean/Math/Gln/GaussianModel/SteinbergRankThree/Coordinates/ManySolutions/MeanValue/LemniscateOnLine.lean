import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.Lemniscate
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.LemniscateBound
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Nodes

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Filter Half
open Real (exp)

variable [Datum] {z z₀ : Fin 3 → Cl} {B δ : ℝ}

theorem exists_net (p : 0 < δ) : ∃ S : Finset Row, (∀ y : S, ‖y.1‖ = 1) ∧ ∀ x ≠ 0, ∃ (y : S) (c : ℚ_[ℓ]), ‖c‖ = ‖x‖ ∧ ‖x - c • y.1‖ < ‖x‖ * δ := by
  obtain ⟨S, a, b⟩ := (isCompact_sphere (0 : Row) 1).elim_nhds_subcover _ fun x _ => Metric.ball_mem_nhds x p
  refine ⟨S, by simpa using a, fun x n => ?_⟩
  obtain ⟨j, h⟩ := Finite.exists_max (‖x ·‖)
  have e : ‖x j‖ = ‖x‖ := (norm_le_pi_norm x j).antisymm ((pi_norm_le_iff_of_nonempty _).2 h)
  have q := norm_pos_iff.2 n
  obtain ⟨y, m, l⟩ := Set.mem_iUnion₂.1 (b (a := (x j)⁻¹ • x) (by simp [norm_smul, e, n]))
  refine ⟨⟨y, m⟩, _, e, lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 l) q)⟩
  rw [← e, ← norm_smul, smul_sub, smul_inv_smul₀ (norm_pos_iff.1 (e ▸ q))]

theorem norm_dot_eq {x y : Row} {c : ℚ_[ℓ]} (p : 0 < B) (h : ∀ x, ‖dot z x‖ ≤ B * ‖x‖) (k : 1 ≤ B * ‖dot z y‖) (e : ‖c‖ = ‖x‖)
    (l : ‖x - c • y‖ < ‖x‖ * (1 / B ^ 2)) : ‖dot z x‖ = ‖x‖ * ‖dot z y‖ := by
  rw [← e, ← norm_smul]; apply norm_eq_of_lt
  grw [norm_smul, ← map_smul, ← map_sub, h, e]
  refine (mul_lt_mul_of_pos_left l p).trans_le ?_
  grw [k]; apply le_of_eq; field_simp

theorem dot_line (t : Cl) (x) : dot (z + t • (z₀ - z)) x = dot z x + t * (dot z₀ x - dot z x) := by
  simp [dot_apply, Fin.sum_univ_three, Algebra.smul_def]; ring

theorem norm_apply_le (h : HasBoundedDistortion z B) (j) : ‖z j‖ ≤ B := by simpa [dot, Pi.norm_single] using (h (Pi.single j 1)).1

theorem norm_dir_le (h : HasBoundedDistortion z B) (k : HasBoundedDistortion z₀ B) : ‖z₀ - z‖ ≤ B :=
  (pi_norm_le_iff_of_nonempty _).2 fun j => sub_le (norm_apply_le k j) (norm_apply_le h j)

structure Fits (B : ℝ) (z v : Fin 3 → Cl) (Q : Cl[X]) (W : Row → Cl[X]) (t : Cl) : Prop where
  distorts : HasBoundedDistortion (z + t • v) B
  norm_eq {x} : x ≠ 0 → ‖(W x).eval t‖ = ‖(dot (z + t • v) x)⁻¹‖ * ‖Q.eval t‖

theorem exists_fits {S : Finset Row} {L : S → Cl[X]} {Q : Cl[X]} {v} (p : 0 < B)
    (net : ∀ x ≠ 0, ∃ (y : S) (c : ℚ_[ℓ]), ‖c‖ = ‖x‖ ∧ ‖x - c • y.1‖ < ‖x‖ * (1 / B ^ 2)) (d : ∀ y, L y ∣ Q)
    (e : ∀ y t, (L y).eval t = dot (z + t • v) y) : ∃ W : Row → Cl[X], (∀ x ≠ 0, W x ∣ Q) ∧ (∀ᶠ 𝕜 in atTop, ∀ x, W x ∈ polys 𝕜) ∧
      ∀ t, (∀ x, ‖dot (z + t • v) x‖ ≤ B * ‖x‖) → (∀ y : S, 1 ≤ B * ‖(L y).eval t‖) → Fits B z v Q W t := by
  classical
  choose y c a b using net
  choose V hV using d
  refine ⟨fun x => if n : x ≠ 0 then C (algebraMap _ Cl (c x n))⁻¹ * V (y x n) else 0, fun x n => ?_, ?_, fun t h k => ?_⟩
  · simp only [dite_eq_left n]
    exact (C_mul_dvd (by rw [ne_eq, inv_eq_zero, map_eq_zero, ← norm_eq_zero, a]; simpa)).2 (Dvd.intro_left _ (hV _).symm)
  · filter_upwards [eventually_all.2 fun y => eventually_polys (V y)] with 𝕜 h x
    split_ifs; exacts [mul_mem (C_mem (inv_mem (𝕜.algebraMap_mem _))) (h _), zero_mem _]
  simp only [e] at k
  have E (x n) := norm_dot_eq p h (k (y x n)) (a x n) (b x n)
  refine ⟨fun x => ⟨h x, ?_⟩, fun {x} n => ?_⟩
  · obtain rfl | n := eq_or_ne x 0
    · simp
    · grw [E x n, mul_left_comm, ← k, mul_one]
  · have := pos_of_mul_pos_right (one_pos.trans_le (k (y x n))) p.le
    rw [dite_eq_left n, hV (y x n), norm_inv, E x n]; simp only [e, eval_mul, eval_C, norm_mul, norm_inv, norm_algebraMap', a]; field_simp

theorem exists_line {B₀ : ℝ} (o : 1 ≤ B₀) : ∃ B, ∃ C > (0 : ℝ), ∀ {z z₀ : Fin 3 → Cl} {s : ℝ}, HasBoundedDistortion z B₀ → HasBoundedDistortion z₀ B₀ → 1 ≤ s →
    ∃ D Q, IsLemniscate D Q ∧ D ≤ C * s ∧ (∀ u : Cl, ‖u‖ = 1 → ∃ t, t ^ D = u * Q.eval t ∧ ‖z + t • (z₀ - z) - z₀‖ ≤ exp (-s)) ∧
      ∃ W : Row → Cl[X], (∀ x ≠ 0, W x ∣ Q) ∧ (∀ᶠ 𝕜 in atTop, ∀ x, W x ∈ polys 𝕜) ∧
        ∀ t, t = 0 ∨ ‖t‖ ^ D = ‖Q.eval t‖ → Fits B z (z₀ - z) Q W t := by
  obtain ⟨S, one, net⟩ := exists_net (δ := 1 / (2 * B₀ ^ 3) ^ 2) (by positivity)
  obtain ⟨C₀, p, H⟩ := exists_lemniscatePointCount (Option S) (one_le_mul_of_one_le_of_one_le o o)
  refine ⟨2 * B₀ ^ 3, C₀ * (1 + B₀), by positivity, fun {z z₀ s} h h₀ s₁ => ?_⟩
  have a (y : S) := h y
  have b (y : S) := h₀ y
  simp only [one, mul_one] at a b
  have pos (y) := pos_of_mul_pos_right (one_pos.trans_le (b y).2) h.pos.le
  let l (y : Option S) := y.elim 1 fun y => dot z y / dot z₀ y
  have hl : ∀ y, ‖l y‖ ≤ B₀ * B₀ ∧ 1 ≤ B₀ * B₀ * ‖l y‖ := by
    rintro (_ | y)
    · simpa [l] using one_le_mul_of_one_le_of_one_le o o
    simp only [l, Option.elim, norm_div]
    rw [← mul_div_assoc, div_le_iff₀ (pos y), one_le_div (pos y), mul_assoc, mul_assoc]
    exact ⟨by grw [← (b y).2, (a y).1, mul_one], by grw [← (a y).2, (b y).1, mul_one]⟩
  obtain ⟨D, Q, L, le, dvd, big, root⟩ := H l hl ⟨none, rfl⟩ (s + B₀) (by linarith only [s₁, o])
  obtain ⟨W, W₁, W₂, W₃⟩ := exists_fits (z := z) (v := z₀ - z) (L := fun y => C (dot z₀ y) * wall (l (some y))) (by positivity) net
    (fun y => (C_mul_dvd (norm_pos_iff.1 (pos y))).2 (dvd _)) fun y t => by
      have := norm_pos_iff.1 (pos y)
      rw [dot_line]; simp [wall, l]; field_simp; ring
  refine ⟨D, Q, L, ?_, fun u k => (root u k).imp fun t k => ⟨k.1, ?_⟩, W, W₁, W₂, fun t k => W₃ t (fun x => ?_) fun y => ?_⟩
  · grw [le, mul_assoc]; gcongr; nlinarith only [s₁, o]
  · grw [norm_sub_rev, show z₀ - (z + t • (z₀ - z)) = (1 - t) • (z₀ - z) by module, norm_smul, k.2,
      (norm_dir_le h h₀).trans (show B₀ ≤ exp B₀ by linarith only [Real.add_one_le_exp B₀]), ← Real.exp_add]; simp
  · have : ‖t‖ ≤ 2 := k.elim (by simp +contextual) L.le
    grw [dot_line, ← le_self_pow₀ o three_ne_zero, mul_assoc]
    exact add_le ((h x).1.trans (le_mul_of_one_le_left (by positivity) one_le_two)) (norm_mul_le_of_le this (sub_le (h₀ x).1 (h x).1))
  · have : 1 ≤ B₀ * B₀ * (2 * ‖(wall (l (some y))).eval t‖) := by
      obtain rfl | k := k
      exacts [(hl (some y)).2.trans (by gcongr; simp [wall, two_mul]), big t k _]
    exact (one_le_mul_of_one_le_of_one_le (b y).2 this).trans_eq (by rw [eval_C_mul, norm_mul]; ring)

end SteinbergRankThree.Coordinates.Many.Mean
