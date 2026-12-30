import Gln.GaussianModel.SteinbergForms.Lifting.Sections.TorsionInnerRank
import Gln.GaussianModel.SteinbergForms.Lifting.Sections.ClassVanishing
import Gln.GaussianModel.SteinbergForms.Lifting.Sections.TwistCombinations

namespace SteinbergForms.Lifting.Scheme
open RamanujanBound Finset Spread Degrees Filter
open scoped ModuleCat.Algebra

private theorem exists_tight_of {r : ℕ} (l : 2 ≤ r) : ∃ (w : ℕ) (K M : ℝ) (c : ℕ → ℂ), 2 * r + 3 < w ∧ 0 ≤ K ∧ (∑ j ∈ range w, c j).re = 1 ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
      ∃ (s : ℕ) (S : Sector ((Axes.lines s).Mod R) r) (L : S.Line (BigLength.finite R).FullSubcategory M), L.Tight w K c := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨w, K, M, c, l, pos, one, h⟩ := exists_tight (r + 1)
  exact ⟨w, K, M, c, by omega, pos, one, fun R _ _ _ => ⟨_, h R⟩⟩

theorem exists_sections (n q : ℕ) [NeZero n] [NeZero q] : ∃ W K c, 0 < K ∧
    ∀ {Y : Scheme n} (γ : Y.Cut q) (C : LenCat ℚ), ∃ ρ, IsSections (C := C) γ.parts (sides n q W c) W K ρ := by
  obtain ⟨U, wide, null⟩ := exists_null.{1, 1} n q
  obtain ⟨H, large⟩ := exists_gt (U + n)
  obtain ⟨w, K, M, c, long, pos, one, tight⟩ := exists_tight_of (Grid.two_le_count (Fin 2) n H)
  obtain ⟨v, K₁, undo⟩ := exists_undo (n := n) q (c := (c · |>.re)) (w := w) (by simpa using one) fun j _ => H * j
  obtain ⟨x, hx⟩ := exists_window_sum (W := U) univ (fun p : _ × _ => v p.1 * Toric.dual p.2 (Toric.β n q))
    (a := fun p => ![p.1.1.1, p.1.2.1] + ![p.2.1.1, p.2.2.1]) fun p _ k => by fin_cases k <;> simp <;> omega
  replace hx (f : (Fin 2 → ℕ) → ℝ) : ∑ a : Nets.window (Fin 2) U, x a * f a = ∑ a, v a * beta n q fun b => f (![a.1.1, a.2.1] + b) := by
    rw [sum_coe_sort _ fun a => x a * f a, hx, Fintype.sum_prod_type]; simp only [Toric.beta_eq, mul_sum, mul_assoc]
  obtain ⟨B, big, bound⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun a : Nets.window (Fin 2) U => eventually_ge_atTop (2 * |x a|))).exists
  obtain ⟨V, rays⟩ := Grid.defect_ray.{1, 0} (Fin 2) n H w
  obtain ⟨W, le, undo⟩ := ((eventually_ge_atTop (U + V + H * w)).and undo).exists
  have inside (a : Nets.window (Fin 2) U) {j} (l : j < w) k : (a.1 + fun _ => H * j : _ → ℕ) k ≤ W := by
    dsimp; nlinarith only [Nets.mem_window.1 a.2 k, le, l]
  obtain ⟨y, hy⟩ := exists_window_sum (W := W) (univ ×ˢ range w) (fun p : Nets.window (Fin 2) U × ℕ => B * along (7 / 10) (c p.2))
    fun p m => inside p.1 (j := p.2) (by simpa using m)
  obtain ⟨T, _, ht⟩ : ∃ T ≥ (0 : ℝ), 2 * 10 ^ 14 * K + 3 * 10 ^ 13 * M ^ 4 * (Grid.count (Fin 2) n H + 1) ^ w = T := ⟨_, by positivity, rfl⟩
  generalize hk : (Fintype.card (Nets.window (Fin 2) U) : ℝ) = k
  obtain ⟨Q, p₀, p₁, p₂, p₃⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop (k * (4 * B * M))).and
    ((eventually_ge_atTop (18 * B * k * T * V)).and (eventually_ge_atTop (k * (2 * B * K) * V + K₁))))).exists
  refine ⟨W, Q, y, p₀, fun {Y} γ C => ?_⟩
  obtain ⟨E⟩ := nonempty_enlargement C
  obtain ⟨_, S, L, h⟩ := tight E.R
  obtain ⟨ρ, size, side, chain⟩ := exists_rank (large := large) (S := S) (x := (x ·)) E γ h long pos big (fun a => by linarith only [bound a])
    ⟨fun s => (sum_congr rfl fun a _ => (congrArg _ (S.σ.proj_additive 0 (s (colour a)).isExt)).trans (mul_add ..)).trans sum_add_distrib,
      fun {X} p₁ p₂ => by
      obtain ⟨f, e⟩ : ∃ f : (Fin 2 → ℕ) → ℝ, ∀ a, S.σ.proj 0 (X.obj (colour a)) = f a.1 :=
        ⟨_, fun a => (Subtype.val_injective.extend_apply (fun a => S.σ.proj 0 (X.obj (colour a))) (fun _ => 0) a).symm⟩
      simp only [e, hx, null γ X (f := f) (Bool.forall_bool.2 ⟨p₂, p₁⟩) e, mul_zero, sum_const_zero]⟩
  have length (N : Y.nets.Mod C) a j : len ((ray H E N a).obj j) = len (N.obj (a + fun _ => H * j)) := (Scales.len_obj (F := toFinite E) (c := 1) _).trans (one_mul _)
  have small (N : Y.nets.Mod C) (a : Nets.window (Fin 2) U) : poly.defect w (ray H E N a) ≤ V * Y.nets.defect W N := by
    grw [rays, Y.nets.grid_defect_le _ _ a.2, Y.nets.defect_map _ N (toFinite E) (c := 1), one_mul]; gcongr 1; exact Y.nets.defect_mono N (by omega)
  have := L.pos
  clear h tight null rays
  refine ⟨ρ, fun {N} t => ?_, fun {j N P _ _} t s => ?_, fun {N p} t z => ?_⟩
  · have := Y.nets.size_nonneg W N
    grw [size N t, sum_le_sum (g := fun _ => 4 * B * M * Y.nets.size W N) fun a _ => by
      grw [length, Y.nets.len_le_size N (Nets.mem_window.2 (inside a (by omega)))], sum_const, card_univ, nsmul_eq_mul, hk, ← mul_assoc, p₁]
  · have := add_nonneg (Y.nets.defect_nonneg W (N j)) (sum_nonneg (s := range j) fun j _ => Y.nets.defect_nonneg W (P j))
    grw [chain t s, ht, sum_le_sum (s := univ) (g := fun _ => T * (V * (Y.nets.defect W (N j) + ∑ i ∈ range j, Y.nets.defect W (P i)))) fun a _ => by
      rw [mul_add (V : ℝ), mul_sum]; gcongr <;> apply small, sum_const, card_univ, nsmul_eq_mul, hk, ← p₂]
    exact le_of_eq (by ring)
  have d := Y.nets.defect_nonneg W N
  have a := undo (fun a => len (N.obj a)) _ fun a m k => (N.abs_alt_le (Y.nets.isChain a k)).trans (Y.nets.homology_le_defect N m k)
  have b := side N p t z
  have e θ a : along θ (poly.charge w c (ray H E N a)) = ∑ j ∈ range w, along θ (c j) * len (N.obj (a + fun _ => H * j)) := by
    exact (map_sum ..).trans (sum_congr rfl fun j _ => by rw [length, mul_comm (c j), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm])
  grw [sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (small N a) (by positivity : 0 ≤ 2 * B * K), sum_const, card_univ, nsmul_eq_mul, hk] at b
  rw [hx fun a => along 0 (poly.charge w c (ray H E N a))] at b
  rw [← Toric.beta_eq q fun a => len (N.obj a)] at a
  simp only [e, show ∀ z, along 0 z = z.re by simp [along], mul_sum _ _ B] at b
  simp only [sides, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, hy, sum_product, mul_assoc]
  grw [← p₃]; rw [abs_le] at a b ⊢
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.zero_apply] at b ⊢ <;> constructor <;> linarith only [a.1, a.2, b.1, b.2]

end SteinbergForms.Lifting.Scheme
