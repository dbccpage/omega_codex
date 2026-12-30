import Gln.GaussianModel.SteinbergForms.Lifting.Sections.Main

noncomputable section
namespace SteinbergForms.Lifting.Spread
open CategoryTheory Limits RamanujanBound Degrees Finset Scheme Real
universe u v

def _root_.SteinbergForms.Lifting.Scheme.Cut.Thin {n : ℕ} [NeZero n] {Y : Scheme n} (γ : Y.Cut 0) (q W : ℕ) : Prop := ∀ {C : LenCat ℚ} (N : Y.forms.Mod C),
  (∀ a : Weight, (∀ k, a k ≤ W) → ∀ k, N.homology (fun j => a + weight (Pi.single k j)) (Y.nets.x k) = 0) → (∀ p, N.Kills (γ.ideal p 1)) →
    beta n q (fun a => len (N.obj (weight a))) = 0

theorem exists_weak_null (n q W₀ : ℕ) [NeZero n] [NeZero q] : ∃ W ≥ 2 * n, ∀ {H} {large : W + n < H} {Y : Scheme n} (γ : Y.Cut 0) (_ : γ.Thin q W₀) {D : Type u} [Category.{v} D]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [Linear ℚ D]
    {S : Sector D _} (E : S.Obj (levels Y large)) {f : _ → ℝ}, (∀ p, (cut large γ).On p E) → (∀ a, S.σ.proj 0 (E.obj (colour a)) = f a.1) →
      ∀ a : Fin n × Fin n, beta n q (fun b => f (![a.1.1, a.2.1] + b)) = 0 := by
  rename' W₀ => W
  refine ⟨W + 2 * n, by simp, fun {H large Y} γ zero D _ _ _ _ _ _ _ _ S E f on eq a => ?_⟩
  have lt (a : Fin n × Fin n) k : ![a.1.1, a.2.1] k < n := by fin_cases k <;> simp
  have la := lt a; generalize ![a.1.1, a.2.1] = a at *
  let c (b : Fin n × Fin n) := colour (W := W + 2 * n) ⟨a + ![b.1.1, b.2.1], Nets.mem_window.2 fun k => by dsimp; linarith [la k, lt b k]⟩
  have key θ (w : E.Within (θ + 1 / 100) (θ + 31 / 10 - 1 / 100)) : ∑ b, Toric.dual b (Toric.β n q) * S.σ.proj (θ + π / 2) (E.obj (c b)) = 0 := by
    obtain ⟨C, N, same⟩ := exists_small (E.inHeart w)
    rw [← one_smul ℝ (E.inHeart w).ranks] at same
    let M := (extend N).comap Y.forms.degrees (.id _) (weight a + ·) fun m => by
      obtain rfl | ⟨_, rfl, h⟩ := Forms.hom_cases m; exacts [zero_mem _, Forms.mem_hom h]
    refine .trans ?_ ((Toric.beta_eq ..).symm.trans (zero M (fun v l k => ?_) fun p v d s m => ?_))
    · refine sum_congr rfl fun b _ => congrArg _ ((one_mul _).symm.trans ((Mod.len_of_ranks same (c b)).symm.trans ?_))
      exact (len_congr ((Mod.eval _ _ (c b)).mapIso (extendIso N))).trans (congrArg (len <| (extend N).obj ·) (map_add ..))
    · let g j : Colour (W + 2 * n) := ⟨weight a + (v + weight (Pi.single k (min j n))), fun i => by
        have : (Pi.single k (min j n) : Fin 2 → ℕ) i ≤ n := by by_cases i = k <;> simp [*]
        simp only [Pi.add_apply, weight_apply]; grw [l i]; norm_cast; linarith [la i]⟩
      have net := (grid_generates Y large).isNet (γ := g) (isNet_coord k fun j l => by simp [g, l.le, l, Pi.single_add, add_assoc]) (by omega)
      have := Mod.abs_homology_sub_le ⟨net.mem, net.comm⟩ (extendIso N).hom
      simp only [isoError_of_isIso, sum_const_zero, abs_nonpos_iff, sub_eq_zero] at this
      rw [Mod.homology_of_ranks same ⟨net.mem, net.comm⟩, E.regular w net, mul_zero] at this
      exact (homology_of_eq (extend N) (a := fun j => weight a + (v + weight (Pi.single k j))) (b := (g ·)) _ fun j l => by simp [g, l]).trans this.symm
    · refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
      have e := add_assoc (weight a) v d
      refine ((_ ≫= biproduct.matrix_π ..).trans (biproduct.ι_desc ..)).trans (.trans ?_ ((_ ≫= zero_comp).trans comp_zero).symm)
      exact Mod.act_of_ranks same (mem_base i.1 j.1 (Forms.mem_hom ((γ.isIdeal p 1).le _ m) e)) (ObjectProperty.hom_ext _ (on p ⟨d, e, m⟩))
  obtain ⟨θ, h⟩ := E.narrow
  have rot X : sin (1 / 50) * S.σ.proj 0 X = sin (θ - 61 / 20 + 1 / 50 + π / 2) * S.σ.proj (θ - 61 / 20 + π / 2) X -
      sin (θ - 61 / 20 + π / 2) * S.σ.proj (θ - 61 / 20 + 1 / 50 + π / 2) X := by
    nth_rw 1 [show 1 / 50 = θ - 61 / 20 + 1 / 50 + π / 2 - (θ - 61 / 20 + π / 2) by ring]
    simp only [Stability.proj, sin_sub, cos_zero, sin_zero]; ring
  refine (mul_eq_zero_iff_left (sin_pos_of_pos_of_le_one (x := 1 / 50) (by norm_num) (by norm_num)).ne').1 ?_
  simp only [Toric.beta_eq, show ∀ b : Fin n × Fin n, f (a + ![b.1.1, b.2.1]) = S.σ.proj 0 (E.obj (c b)) from fun _ => (eq ⟨_, _⟩).symm, mul_sum,
    mul_left_comm (sin _), rot]
  simp only [mul_sub, sum_sub_distrib, mul_left_comm _ (sin _), ← mul_sum]
  rw [key (θ - 61 / 20) ⟨fun γ => (h γ).2.mono, fun γ => (h γ).1.mono⟩, key (θ - 61 / 20 + 1 / 50) ⟨fun γ => (h γ).2.mono, fun γ => (h γ).1.mono⟩]; simp

end SteinbergForms.Lifting.Spread

namespace SteinbergForms.Lifting.Scheme
open RamanujanBound Finset Spread Degrees Filter
open scoped ModuleCat.Algebra

private theorem exists_tight_of {r : ℕ} (l : 2 ≤ r) : ∃ (w : ℕ) (K M : ℝ) (c : ℕ → ℂ), 2 * r + 3 < w ∧ 0 ≤ K ∧ (∑ j ∈ range w, c j).re = 1 ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
      ∃ (s : ℕ) (S : Sector ((Axes.lines s).Mod R) r) (L : S.Line (BigLength.finite R).FullSubcategory M), L.Tight w K c := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨w, K, M, c, l, pos, one, h⟩ := exists_tight (r + 1)
  exact ⟨w, K, M, c, by omega, pos, one, fun R _ _ _ => ⟨_, h R⟩⟩

theorem exists_weak_sections (n q W₀ : ℕ) [NeZero n] [NeZero q] : ∃ W K c, 0 < K ∧
    ∀ {Y : Scheme n} (γ : Y.Cut 0) (_ : γ.Thin q W₀) (C : LenCat ℚ), ∃ ρ, IsSections (C := C) γ.parts (sides n q W c) W K ρ := by
  obtain ⟨U, wide, null⟩ := exists_weak_null.{1, 1} n q W₀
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
  refine ⟨W, Q, y, p₀, fun {Y} γ thin C => ?_⟩
  obtain ⟨E⟩ := nonempty_enlargement C
  obtain ⟨_, S, L, h⟩ := tight E.R
  obtain ⟨ρ, size, side, chain⟩ := exists_rank (large := large) (S := S) (x := (x ·)) E γ h long pos big (fun a => by linarith only [bound a])
    ⟨fun s => (sum_congr rfl fun a _ => (congrArg _ (S.σ.proj_additive 0 (s (colour a)).isExt)).trans (mul_add ..)).trans sum_add_distrib,
      fun {X} p₁ p₂ => by
      obtain ⟨f, e⟩ : ∃ f : (Fin 2 → ℕ) → ℝ, ∀ a, S.σ.proj 0 (X.obj (colour a)) = f a.1 :=
        ⟨_, fun a => (Subtype.val_injective.extend_apply (fun a => S.σ.proj 0 (X.obj (colour a))) (fun _ => 0) a).symm⟩
      simp only [e, hx, null γ thin X (f := f) (Bool.forall_bool.2 ⟨p₂, p₁⟩) e, mul_zero, sum_const_zero]⟩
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
