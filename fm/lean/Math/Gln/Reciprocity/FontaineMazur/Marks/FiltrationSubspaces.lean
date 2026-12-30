import Gln.Reciprocity.FontaineMazur.Marks.BundleWindows
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.AbstractPairings
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ConstantSubspaces
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

open Real Filter Finset MetricLattice RealFiltration CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Windows

variable {Λ : DepthSpace} {G : Ground Λ}

theorem dist_sq_le_mul_mean_sub {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {R : ℝ}
    (hx : x.IsBounded R) (hy : y.IsBounded R) : dist x y ^ 2 ≤ 2 * R * ((x ⊔ y).mean - (x ⊓ y).mean) := by
  have mono := monotone_inner_sub (inf_le_sup (a := x) (b := y))
  have := sub_le_sub (mono (b := const R) (sup_le hx.2 hy.2)) (mono (a := const (-R)) (le_inf hx.1 hy.1))
  simp only [inner_comm (const _), inner_const_right, inner_self, inner_comm (x ⊔ y) (x ⊓ y)] at this
  rw [← IsSortingLattice.dist_inf_sup, dist_sq_eq]
  linarith

theorem sum_le_of_telescopes {f : ℕ → ℝ} {e c : ℝ} {n : ℕ} (Z : ℕ → G.Sub) (hc : 0 ≤ c)
    (h : ∀ j, f j ≤ e + c * (val (Z j) - val (Z (j + 1)))) : ∑ j ∈ range n, f j ≤ n * e + c := by
  grw [sum_le_sum fun j _ => h j, sum_add_distrib, ← mul_sum, sum_range_sub', ← CompleteMetricLattice.val_nonneg (Z n),
    val_mono (le_top (a := Z 0))]
  simp

variable (G) in
theorem exists_average {n : ℕ} (hn : n ≠ 0) : ∃ D : (ℕ → G.Sub) → G.Sub,
    (∀ S T, n * relVal (D S) (D T) = ∑ j ∈ range n, relVal (S j) (T j)) ∧
    (∀ δ ≥ (0 : Λ), ∀ S T, n * lengthMod δ (D S) (D T) = ∑ j ∈ range n, lengthMod δ (S j) (T j)) ∧
    ∀ S a, (∀ j, (S j).DegGE a) → (D S).DegGE a := by
  obtain ⟨p⟩ := G.nonempty_cells (w := fun _ : Fin n => (n : ℝ)⁻¹) (fun _ => by positivity) (by simp [hn])
  refine ⟨fun S => p.directSum G.tensor fun j => S j, fun S T => ?_, fun δ hδ S T => ?_, fun S a h => ?_⟩
  · simp [Cells.relVal_directSum, ← mul_sum, hn, sum_range]
  · simp [Cells.lengthMod_directSum _ _ _ _ hδ, ← mul_sum, hn, sum_range]
  · simpa [hn] using p.degGE_directSum G.tensor (fun j => S j) fun j => h j

structure IsStack (R : ℝ≥0) (m η : ℝ) (A : RealFiltration G.Sub → G.Sub) : Prop where
  relVal_le : ∀ x y, relVal (A x) (A y) ≤ (dist x y / m) ^ 2 + η
  lengthMod_le : ∀ δ ≥ (0 : Λ), ∀ x y e, (∀ a, lengthMod δ (x.step a) (y.step (a - m)) ≤ e) →
    lengthMod δ (A x) (A y) ≤ e + η * size δ
  contact_eq : ∀ δ ≥ (0 : Λ), ∀ x y, (∀ a, contact δ (x.step a) (y.step a) = 0) → contact δ (A x) (A y) = 0
  height : ∀ x h, HtLE x h → ∃ S, dist S (A x) ≤ η ∧ S.DegGE (-(h / m))
  dist_sq_le : ∀ x y, dist (x.truncate R) (y.truncate R) ^ 2 ≤ 4 * R ^ 2 * (dist (A x) (A y) + η)

variable (G) in
theorem exists_stack {R : ℝ≥0} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∃ m > 0, ∃ A : RealFiltration G.Sub → G.Sub, IsStack R m η A := by
  obtain ⟨n, large⟩ := exists_nat_gt (1 / η)
  have pos : (0 : ℝ) < n := lt_trans (by positivity) large
  rw [div_lt_iff₀ hη] at large
  obtain ⟨m, hm, total⟩ : ∃ m > (0 : ℝ), n * m = 2 * R := ⟨2 * R / n, by positivity, by field⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ j, t j = -R + j * m := ⟨_, fun _ => rfl⟩
  have next (j) : t (j + 1) = t j + m := by simp only [ht]; push_cast; ring
  have lt (j) : t j < t (j + 1) := by linarith [next j]
  have anti (x : RealFiltration G.Sub) (j) := x.antitone_step (lt j).le
  obtain ⟨D, rel, length, deg⟩ := exists_average G (Nat.cast_pos.1 pos).ne'
  have dists (S T) : n * dist (D S) (D T) = ∑ j ∈ range n, dist (S j) (T j) := by
    simp only [dist_eq_relVal_add_relVal, mul_add, rel, sum_add_distrib]
  refine ⟨m, hm, fun x => D fun j => x.step (t (j + 1)), fun x y => ?_, fun δ hδ x y e h => ?_, fun δ hδ x y h => ?_,
    fun x h hx => ?_, fun x y => ?_⟩
  · refine le_of_mul_le_mul_left ((rel ..).trans_le ((sum_le_of_telescopes (e := (dist x y / m) ^ 2)
      (fun j => y.step (t j)) zero_le_one fun j => ?_).trans (by linarith))) pos
    rw [one_mul, ← relVal_of_ge (anti y j)]
    refine (relVal_triangle _ (y.step (t j)) _).trans (add_le_add_left ?_ _)
    rw [next, div_pow, le_div_iff₀ (by positivity)]
    exact relVal_mul_sq_le x y _ hm.le
  · refine le_of_mul_le_mul_left ((length δ hδ ..).trans_le ((sum_le_of_telescopes (e := e)
      (fun j => y.step (t j)) (size_nonneg hδ) fun j => ?_).trans (by nlinarith [size_nonneg hδ]))) pos
    rw [← lengthMod_of_ge hδ (anti y j)]
    exact (lengthMod_triangle δ _ (y.step (t j)) _).trans (add_le_add_left (by simpa [next] using h (t j + m)) _)
  · refine mul_left_cancel₀ pos.ne' ?_
    rw [contact, mul_sub, mul_left_comm, rel, length δ hδ, mul_sum, ← sum_sub_distrib, mul_zero]
    exact sum_eq_zero fun j _ => h _
  · choose c mem low using fun j => hx.exists_step (lt j)
    refine ⟨D fun j => x.step (c j), ?_, deg _ _ fun j => by simpa [next] using low j⟩
    refine le_of_mul_le_mul_left ((dists ..).trans_le ((sum_le_of_telescopes (e := 0)
      (fun j => x.step (t j)) zero_le_one fun j => ?_).trans (by linarith))) pos
    rw [dist_comm, dist_of_le (x.antitone_step (mem j).2.le)]
    linarith [val_mono (x.antitone_step (mem j).1.le)]
  · have riemann {z : RealFiltration G.Sub} (hz : z.IsBounded R) :
        z.mean + R - m * ∑ j ∈ range n, val (z.step (t (j + 1))) ∈ Set.Icc 0 m := by
      have anti : Antitone fun a => val (z.step a) := val_mono.comp_antitone z.antitone_step
      have cell (j) := Pairing.integral_mem_Icc anti (lt j).le
      simp only [show ∀ j, t (j + 1) - t j = m by simp [next]] at cell
      have eq : z.mean + R = ∑ j ∈ range n, ∫ a in t j..t (j + 1), val (z.step a) := by
        rw [intervalIntegral.sum_integral_adjacent_intervals fun _ _ => anti.intervalIntegrable, mean,
          Pairing.lovasz_eq_intervalIntegral lipschitzWith_val (neg_le_self R.coe_nonneg) hz.1 hz.2]
        simp [ht, total, two_mul]
      rw [eq, mul_sum, ← sum_sub_distrib]
      exact ⟨sum_nonneg fun j _ => sub_nonneg.2 (cell j).1, (sum_le_of_telescopes (e := 0) (fun j => z.step (t j)) hm.le
        fun j => by linarith [(cell j).2]).trans (by simp)⟩
    have hx := x.isBounded_truncate R
    have hy := y.isBounded_truncate R
    have eq : n * dist (D fun j => x.step (t (j + 1))) (D fun j => y.step (t (j + 1))) =
        ∑ j ∈ range n, (val ((x.truncate R ⊔ y.truncate R).step (t (j + 1))) -
          val ((x.truncate R ⊓ y.truncate R).step (t (j + 1)))) := (dists ..).trans <| sum_congr rfl fun j mem => by
      have lo : ¬t (j + 1) ≤ -R := by rw [ht, not_le, lt_add_iff_pos_right]; positivity
      have hi : t (j + 1) ≤ R := by grw [ht, Nat.add_one_le_of_lt (mem_range.1 mem)]; linarith
      simp only [step_sup, step_inf, step_truncate, lo, hi, if_true, if_false, MetricLattice.dist_eq]
    rw [sum_sub_distrib] at eq
    refine (dist_sq_le_mul_mean_sub hx hy).trans ?_
    rw [show 4 * (R : ℝ) ^ 2 = 2 * R * (n * m) by rw [total]; ring, mul_assoc (2 * (R : ℝ))]
    gcongr
    nlinarith [(riemann ((Pairing.isBounded_sup hx hy).mono (max_self _).le)).2,
      (riemann ((Pairing.isBounded_inf hx hy).mono (max_self _).le)).1]

variable {K : Type} [Group K] {P : ℕ → Λ} {V : ℕ → K → Λ} {s : Finset ℕ}

structure IsCoarse (P : ℕ → Λ) (V : ℕ → K → Λ) (s : Finset ℕ) (c η h : ℝ) (A : ℝ → K → G.Sub) : Prop where
  one_le : 1 ≤ h
  distinct : ∀ u σ τ, σ ≠ τ → c ≤ dist (A u σ) (A u τ)
  degGE : ∀ u τ, (A u τ).DegGE (-(h * exp u))
  dist_le : ∀ u v τ, |u - v| ≤ h⁻¹ → dist (A u τ) (A v τ) ≤ η
  apart : ∀ p ∈ s, ∀ u σ τ, σ ≠ τ → ∀ t ≥ (0 : ℝ), contact (t • P p) (A u σ) (A u τ) ≤ η * size (t • P p)
  fermat : ∀ p, p ∈ s ∨ h ≤ p → ∀ g u τ,
    dist ((A u τ).red (exp u • V p g)) ((A (u + log p) (g * τ)).red (exp u • V p g)) ≤ η * size (exp u • V p g)

theorem IsFamily.exists_coarse {x : ℝ → K → RealFiltration G.Sub} (hx : IsFamily P V s x) (hP : ∀ p, 0 ≤ P p)
    (hV : ∀ p g, 0 ≤ V p g) : ∃ c > 0, ∀ η > 0, ∃ (h : ℝ) (A : ℝ → K → G.Sub), IsCoarse P V s c η h A := by
  obtain ⟨R, hR, distinct⟩ := hx.distinct
  obtain ⟨c, hc, unit⟩ : ∃ c > (0 : ℝ), 4 * R ^ 2 * (2 * c) = 1 := ⟨1 / (8 * R ^ 2), by positivity, by field⟩
  refine ⟨c, hc, fun η hη => ?_⟩
  obtain ⟨e, he, small⟩ := exists_pos_mul_lt (lt_min hc hη) 24
  rw [lt_min_iff] at small
  obtain ⟨m, hm, A, hA⟩ := exists_stack G hR he
  have near {x y} (h : dist x y ≤ m * √e) : dist (A x) (A y) ≤ 4 * e := by
    grw [dist_eq_relVal_add_relVal, hA.relVal_le, hA.relVal_le, dist_comm y, h, mul_div_cancel_left₀ _ hm.ne', sq_sqrt he.le]
    linarith
  obtain ⟨θ, hθ, continuous⟩ := hx.continuous (m * √e) (by positivity)
  obtain ⟨C, height⟩ := hx.height (m * √e) (by positivity)
  obtain ⟨N, fermat⟩ := hx.fermat ((e * m) ^ 2 / 2) (by positivity)
  obtain ⟨h, one, hC, hN, hh⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| (eventually_ge_atTop (C / m ^ 2)).and <|
    (eventually_ge_atTop (N : ℝ)).and (tendsto_inv_atTop_zero.eventually_le_const hθ)).exists
  have approx (u τ) : ∃ S, dist S (A (x (u - log m) τ)) ≤ 5 * e ∧ S.DegGE (-(h * exp u)) := by
    obtain ⟨y, close, low⟩ := height (u - log m) τ
    obtain ⟨S, close', fin, low⟩ := hA.height y _ low
    refine ⟨S, by linarith [near close, dist_triangle S (A y) (A (x (u - log m) τ))], fin, le_trans ?_ low⟩
    grw [← hC, exp_sub, exp_log hm]
    exact le_of_eq (by field)
  choose S close low using approx
  have both (u v σ τ) := add_le_add (close u σ) (close v τ)
  have dists (u v σ τ) := abs_le.1 ((dist_dist_dist_le ..).trans (both u v σ τ))
  refine ⟨h, S, one, fun u σ τ ne => ?_, low, fun u v τ le => ?_, fun p mem u σ τ ne t ht => ?_, fun p hp g u τ => ?_⟩
  · have := le_of_mul_le_mul_left (unit.trans_le ((one_le_pow₀ (distinct (u - log m) σ τ ne)).trans (hA.dist_sq_le ..)))
      (by positivity)
    linarith [dists u u σ τ]
  · linarith [dists u v τ τ, near (continuous (u - log m) (v - log m) τ (by simpa using le.trans hh))]
  · have hδ := smul_nonneg ht (hP p)
    have := le_of_abs_le ((abs_contact_sub_le hδ ..).trans (mul_le_mul_of_nonneg_left (both u u σ τ) (size_nonneg hδ)))
    rw [hA.contact_eq _ hδ _ _ fun a => hx.apart p mem _ σ τ ne a a t ht] at this
    nlinarith [size_nonneg hδ]
  · have main := fermat p (hp.imp_right fun le => mod_cast hN.trans le) g (u - log m) τ
    have hδ := smul_nonneg (exp_nonneg (u - log m)) (hV p g)
    rw [show exp u • V p g = m • exp (u - log m) • V p g by rw [smul_smul, exp_sub, exp_log hm, mul_div_cancel₀ _ hm.ne']]
    generalize exp (u - log m) • V p g = δ at main hδ
    have hδ' := smul_nonneg hm.le hδ
    have nonneg := size_nonneg hδ'
    have root : √(G.dim * size δ * (2 * defect δ (x (u + log p - log m) (g * τ)) (x (u - log m) τ))) ≤ e * size (m • δ) := by
      rw [sqrt_le_left (by positivity), G.dim_eq, size_smul, add_sub_right_comm]
      nlinarith [size_nonneg hδ]
    have move (u v σ τ) := le_of_abs_le ((abs_lengthMod_sub_le hδ' ..).trans (mul_le_mul_of_nonneg_left (both u v σ τ) nonneg))
    rw [dist_red]
    linarith [hA.lengthMod_le _ hδ' _ _ _ fun a => (lengthMod_step_le_defect hδ _ _ a hm.le).trans root,
      hA.lengthMod_le _ hδ' _ _ _ fun a => (lengthMod_step_le_defect' hδ _ _ a hm.le).trans root,
      move u (u + log p) τ (g * τ), move (u + log p) u (g * τ) τ, mul_le_mul_of_nonneg_right small.2.le nonneg]

end FontaineMazurTheory.Windows
