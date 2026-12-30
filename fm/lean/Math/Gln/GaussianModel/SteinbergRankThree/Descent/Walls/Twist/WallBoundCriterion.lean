import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Twist.Sections
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.TruncatedHeightBoundCost

namespace SteinbergRankThree.Descent.Walls.Twist
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Pieces Filter Topology

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {Y : (Fun F.k).Sub Unit} {a θ : ℝ}

theorem wide_eq {V Λ} (y : F.S.V.Subsheaf Y) (v : F.S.V.family.Box V fun _ => a) (p : 0 < a) (l : 0 ≤ Λ) :
    wide F.S (sys ⊤ Y) a Λ = (1 - rk Y) * F.S.V.family.hull (V * Varieties.quot fun _ => Y) Λ := by
  rw [wide, Sys.rank_sys, ← Varieties.Sheaf.excess_top_eq_one_sub_rank]
  obtain r | r := (exc_nonneg ⊤ Y).eq_or_lt
  · simp only [← r, zero_mul]
  · rw [← F.S.V.hullAt_family, (Variety.modest (Sys.over_sys.2 ⟨Class.top _, y.1, r⟩)).hullAt_eq v (fun _ => p) l]

theorem wide_le (y : F.S.V.Subsheaf Y) (p : 0 < a) (t : 0 ≤ θ) :
    wide F.S (sys ⊤ Y) a ((1 + θ) ^ 2 * a ^ 2) ≤ (1 - rk Y) * a ^ 2 + (1 + θ / 2) * a * height F.S Y := by
  obtain ⟨V, v⟩ := F.S.V.family.exists_box fun _ => p.le
  rw [wide_eq y v p (by positivity), height, Surf.chern, dot_smul_right, ← Varieties.Sheaf.excess_top_eq_one_sub_rank]
  obtain r | r := (exc_nonneg ⊤ Y).eq_or_lt
  · simp only [← r, zero_mul, mul_zero, add_zero, le_rfl]
  have x : F.S.Fixed _ := fixed_sys.2 ⟨Class.top _, y.1, r, by simpa⟩
  simp only [dot_rulings_left, x.cls_fst, Pi.one_apply]
  linear_combination exc ⊤ Y * v.cost_hull_mul_sub_le_deg x t

theorem le_wide (y : F.S.V.Subsheaf Y) (t : 0 < θ) (t1 : θ ≤ 1) :
    ∀ᶠ a in atTop, (1 - rk Y) * a ^ 2 + (1 - θ / 2) * a * (height F.S Y - θ) ≤ wide F.S (sys ⊤ Y) a ((1 + θ) ^ 2 * a ^ 2) := by
  obtain ⟨τ, z, h⟩ := Varieties.Move.slack_arbitrarily_small (Varieties.subsheaf_family_iff.2 y) t
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (τ / (2 * θ))] with a p big
  obtain ⟨V, v⟩ := F.S.V.family.exists_box fun _ => p.le
  replace h := (Varieties.Move.slack_anti z ((div_le_iff₀' (by positivity)).1 big)).trans h
  have k := v.cost_trunc_rulings_le_corank_mul_hull (Y := fun _ => Y) p (.of_forall fun _ => y.1) t.le t1
  have eq : height F.S Y = F.S.V.family.dot F.S.V.family.rulings (F.S.V.family.chern fun _ => Y) := by
    rw [height, ← proj_chern, dot_rulings_left, proj_fst, proj_fst]; simp [Varieties.dot_rulings, add_comm]
  rw [Varieties.slack, ← eq] at h
  rw [Varieties.corank_family] at k
  rw [wide_eq y v p (by positivity)]
  linear_combination k + a * mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - θ / 2 by linarith)

theorem safe_of_bounds {β} (nef : Nef β) (opp : Nef ((2 : ℝ) • (1, 0) - β)) (deg : dot β (1, 0) = 2) (bounds : Bounds e β) :
    Safe e ((3⁻¹ : ℝ) • (β + (2 : ℝ) • (1, 0))) := by
  have one := F.S.nef_rulings zero_le_one
  refine safe_of_gentle ((nef.add (one.smul zero_le_two)).smul (by norm_num))
    (by convert (opp.add (one.smul zero_le_two)).smul (t := 3⁻¹) (by norm_num) using 1; module) fun {A B Y ν L} u v y le h lo hi l0 big => ?_
  obtain rfl | r := lo.eq_or_lt
  · simp
  have u' := e.change.subsheaf u
  replace r := sub_pos.2 (rk_strictMono r)
  set ρ := rk Y - rk (Fun.map e.emb A) with eρ
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨θ, t, t1, small⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ * (height F.S (Fun.map e.emb A) + height F.S Y + 2) ≤ ε / 2 := by
    have c : Continuous fun θ => θ * (height F.S (Fun.map e.emb A) + height F.S Y + 2) := by fun_prop
    exact ((eventually_le_nhds one_pos).and ((c.tendsto' 0 0 (zero_mul _)).eventually_le_const (half_pos p))).exists_gt
  obtain ⟨δ, d, near⟩ := (Varieties.subsheaf_family_iff.2 y.1).exists_chern_le (ε := ε / 4) (by positivity)
  obtain ⟨c, ec⟩ : ∃ c, c = 2 * (height F.S (Fun.map e.emb A) - height F.S Y) - ν * ρ - ε := ⟨_, rfl⟩
  have large {s : ℝ} (p : 0 < s) (c) : ∀ᶠ a in atTop, c < s * a := (tendsto_id.const_mul_atTop p).eventually_gt_atTop c
  suffices ∀ᶠ _ : ℝ in atTop, _ from eventually_const.1 this
  filter_upwards [le_wide u' t t1, eventually_gt_atTop 0, large two_pos (-ν), large t (L / 2), large r (-c / 2), large p (ν * c),
    large d (ν * ρ - c + ε - δ * ν / 2)] with a roch a0 a₁ a₂ a₃ a₄ a₅
  have count : wide F.S (sys ⊤ Y) a ((1 + θ) ^ 2 * a ^ 2) < wide F.S (wild e ⊤ A) a ((1 + θ) ^ 2 * a ^ 2) - (2 * a + ν) * (2 * a * ρ + c) / 4 := by
    linear_combination wide_le y.1 a0 t.le + roch + a / 2 * small + a₄ / 4 + a / 2 * ec + a ^ 2 * eρ + a / 2 * sq_nonneg θ
  obtain ⟨w, w₁, w₂⟩ := exists_between count
  have tiny (s) {c : ℝ} (p : 0 < c) : ∀ᶠ b in 𝓝[>] 0, s * b < c :=
    (((continuous_const_mul s).tendsto' 0 0 (mul_zero s)).eventually_lt_const p).filter_mono nhdsWithin_le_nhds
  suffices ∀ᶠ _ : ℝ in 𝓝[>] 0, _ from eventually_const.1 this
  filter_upwards [(sloped_sys.2 ⟨Class.top _, y⟩).eventually_wide_lt a0 (by positivity) w₁, self_mem_nhdsWithin, tiny 1 (sub_pos.2 a₂),
    tiny ((2 * a * ρ + c) / 2) (sub_pos.2 w₂), tiny (4 * (ρ + 1)) p] with b few (b0 : 0 < b) b₁ b₂ b₃
  have z : 0 < 2 * (b + a) + ν := by linarith
  obtain ⟨σ, s, γ, bound, high, span⟩ := exists_sections e (x := 2 * a * ρ + c) (Λ := (1 + θ) ^ 2 * a ^ 2) u v le h hi big y lo l0 a0 b0 z
    (by rw [← mul_pow]; gcongr 1; linarith) (by linarith) (by linarith)
  have σ₁ : σ ≤ ρ := le_of_forall_pos_le_add fun η p => have ⟨X, _, g, _⟩ := span η p; by linarith [(Varieties.gap_nonneg ..).trans g]
  have σ₂ : ρ - σ ≤ δ / 2 := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left (bound _ one bounds_one) s.le, mul_pos b0 d]) z
  obtain ⟨X, x, g, l⟩ := span _ (half_pos d)
  have h₁ := (proj_le (near X x (by linarith))).dot opp
  have h₂ := l.dot opp
  have sq : dot ((1, 0) : F.S.SystemClass₂) (1, 0) = 2 := by norm_num
  simp only [map_add, map_smul, proj_chern, proj_rulings, dot_add_left, dot_sub_left, dot_smul_left, dot_add_right, dot_smul_right, deg, sq] at h₁ h₂ ⊢
  linear_combination (h₁ + h₂ + 2 * high + σ * bound β nef bounds + mul_le_mul_of_nonneg_left σ₁ z.le + 2 * a * σ₁ - 2 * ec + b₃ / 2) / 3

end SteinbergRankThree.Descent.Walls.Twist
