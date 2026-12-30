import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.FlagProduct
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.SkewSubsheaves

noncomputable section
namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Real

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X : Sys (Fun k)} {Y G : (Fun k).Sub Unit} {η : ℝ}

theorem exists_levels₃ (K : Ground) : ∃ (Y : Fin 2 → _) (m : ℕ) (ρ : Fin 2 → ℝ), (∀ j, K.S.V.Subsheaf (Y j)) ∧ 0 < m ∧ (∀ j, 1 ≤ ρ j) ∧ ∀ R ≥ 3, ∀ n > 0, ∃ l : List _, l.length = 2 * m * R ∧
    (∀ G ∈ l, (K.S.V.Subsheaf G ∧ rk G ≤ 2 / 3) ∧ ∃ j, ∃ d ≥ n ^ 2, IsGauss K.S.V.const (.ind (Y j)) d (ρ j) G) ∧
      letI P := (l.map (sys ⊤)).prod
      K.S.Fixed P ∧ (∀ i, (K.S.cls P).1 i ≤ m * (2 ^ 30) ^ R * (n : ℕ)) ∧ (2 ^ 34) ^ R / (8 * m) ≤ P.hull K.S.V.const ((2 ^ 34) ^ R) := by
  obtain ⟨η, eη⟩ : ∃ η : ℝ, η = 1 / 2 ^ 66 := ⟨_, rfl⟩
  have e0 : 0 < η := by rw [eη]; positivity
  choose Y c y c0 main cross using exists_skew K.S (η := η ^ 2 / 3) (by positivity)
  obtain ⟨ρ, H, r1, large⟩ := ((eventually_all.2 fun i => eventually_even₃ (y i) (c0 i) e0 (by rw [eη]; norm_num) (main i) (cross i)).and
    ((eventually_ge_atTop 1).and (eventually_all.2 fun i => (tendsto_id.const_mul_atTop (c0 i)).eventually_ge_atTop 1))).exists
  obtain ⟨m, H, m0⟩ := ((eventually_all.2 H).and (eventually_gt_atTop 0)).exists
  refine ⟨Y, m, fun i => c i * ρ, y, m0, large, fun R r3 n n0 => ?_⟩
  have key (R : ℕ) : ∃ l : List _, l.length = 2 * m * R ∧
      (∀ G ∈ l, (K.S.V.Subsheaf G ∧ rk G ≤ 2 / 3) ∧ ∃ j, ∃ d ≥ n ^ 2, IsGauss K.S.V.const (.ind (Y j)) d (c j * ρ) G) ∧
      letI P := (l.map (sys ⊤)).prod
      K.S.Fixed P ∧ (∀ i, (K.S.cls P).1 i ≤ m * ((2 ^ 30) ^ R * n / ρ) / 2 ^ 28) ∧ R * (34 * log 2 + 1) ≤ Bases.ent K.S.V.const P := by
    induction R with
    | zero => exact ⟨[], rfl, by simp, .one, fun i => by simp; positivity, by simpa using Bases.ent_nonneg (F := K.S.V.field) .one⟩
    | succ R ih =>
      obtain ⟨l, len, mem, f, deg, ent⟩ := ih
      choose G g using fun i => exists_isGauss K.S.V.packings (.ind (Y i)) (((2 ^ 30) ^ R * n) ^ 2) (mul_nonneg (c0 i).le (zero_le_one.trans r1))
      have H (i) := H i _ (by positivity) _ (g i)
      rw [show √((((2 ^ 30) ^ R * n) ^ 2 : ℕ) : ℝ) = (2 ^ 30) ^ R * n by rw [Nat.cast_pow, sqrt_sq (by positivity)]; norm_num] at H
      rw [show m * ((2 ^ 30) ^ (R + 1) * n / ρ) = 2 ^ 30 * (m * ((2 ^ 30) ^ R * n / ρ)) by ring]
      have x0 : 0 < m * ((2 ^ 30) ^ R * n / ρ) := by positivity
      generalize m * ((2 ^ 30) ^ R * n / ρ) = x at H deg x0 ⊢
      choose sub v lo hi same other using H
      refine ⟨l ++ (.replicate m (G 0) ++ .replicate m (G 1)), by simp [len]; ring, fun A a => ?_, ?_⟩
      · have le : n ^ 2 ≤ ((2 ^ 30) ^ R * n) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) _
        simp only [List.mem_append, List.mem_replicate] at a
        obtain a | ⟨-, rfl⟩ | ⟨-, rfl⟩ := a
        exacts [mem A a, ⟨sub 0, 0, _, le, g 0⟩, ⟨sub 1, 1, _, le, g 1⟩]
      simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
      refine ⟨f.mul ((v 0).mul (v 1)), fun i => ?_, ?_⟩
      · simp only [cls_mul f ((v 0).mul (v 1)), cls_mul (v 0) (v 1), Prod.fst_add, Pi.add_apply]; linarith [deg i, hi 0 i, hi 1 i]
      subst eη
      have fine : Bases.Fine K.S.V.height (sys ⊤ (G 0) ^ m * sys ⊤ (G 1) ^ m) (fun i => (K.S.cls (sys ⊤ (G i) ^ m)).1 i) (x / 2 ^ 28) (2 ^ 28) (1 / 2) :=
        ⟨⟨fun i => sys ⊤ (G i) ^ m, ⟨fun i => (v i).isOver, fun i => (same i).mono (by linarith) (by norm_num), fun n => (other _ _ n).mono (by linarith) (by norm_num)⟩, rfl⟩,
          by positivity, by norm_num, le_rfl, fun i => by linarith [hi i i]⟩
      have := fine.ent_add_le (u := fun _ => x / 2 ^ 28) K.S.rich (rat_of_fixed f).1 (fun _ => le_rfl) (fun i => by linarith [lo i]) ((rat_of_fixed f).2 ▸ deg)
      have gain (i) : log (x / 2 ^ 28) + 26 * log 2 ≤ log ((K.S.cls (sys ⊤ (G i) ^ m)).1 i) := by
        grw [← lo i, show x / 4 = x / 2 ^ 28 * 2 ^ 26 by ring, log_mul (by positivity) (by positivity), log_pow]; rfl
      simp only [Fin.sum_univ_two] at this
      push_cast; linarith [gain 0, gain 1, log_two_gt_d9]
  obtain ⟨l, len, mem, f, deg, ent⟩ := key R
  refine ⟨l, len, mem, f, fun i => (deg i).trans ((div_le_self (by positivity) (by norm_num)).trans (by grw [← r1]; simp [mul_assoc])), le_of_not_gt fun h => ?_⟩
  have rank : (3 ^ l.length)⁻¹ ≤ (l.map (sys ⊤)).prod.rank := by
    clear len f deg ent h
    induction l with
    | nil => simp
    | cons G l ih =>
      grw [List.map_cons, List.prod_cons, Sys.rank_mul, ← ih fun A a => mem A (.tail _ a), List.length_cons, pow_succ', mul_inv]
      · gcongr; simp [exc]; linarith [(mem G (.head _)).1.2]
      exact Sys.rank_nonneg _
  generalize (l.map (sys ⊤)).prod = P at *
  have m1 : (1 : ℝ) ≤ 8 * m := by norm_cast; omega
  have u1 : (1 : ℝ) ≤ (2 ^ 34) ^ R := one_le_pow₀ (by norm_num)
  have := Bases.ent_le (c := (8 * m)⁻¹) (τ := 8 * m * 3 ^ l.length) f.isOver.1 u1 (one_le_mul_of_one_le_of_one_le m1 (one_le_pow₀ (by norm_num))) (by positivity)
    (by grw [← rank, P.size_le_one]; field_simp; rfl; exact P.rank_nonneg.trans P.rank_le_size) fun Λ z => by
      generalize ((2 : ℝ) ^ 34) ^ R = u at h u1 ⊢
      obtain a | a := le_total Λ u
      · exact (Sys.hull_mono z a).trans (h.le.trans ((div_le_self (by positivity) m1).trans (le_add_of_nonneg_left (by positivity))))
      have := (Bases.mul_min_le (X := P) (k := K.S.V.const) (ν := Λ) (Λ := u) (by linarith) (by positivity)).trans h.le
      rw [min_eq_right a, div_eq_inv_mul u, mul_le_mul_iff_left₀ (by positivity), div_le_iff₀ (by linarith)] at this
      linarith
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, len] at this
  grw [log_le_sub_one_of_pos (x := 8 * m) (by positivity), log_le_sub_one_of_pos three_pos] at this
  rw [show (8 * (m : ℝ))⁻¹ * (1 + (8 * m - 1 + (2 * m * R : ℕ) * (3 - 1))) = 1 + R / 2 by push_cast; field_simp; ring] at this
  push_cast at this
  linarith [show (3 : ℝ) ≤ R from mod_cast r3]

end RankTwoForms.Balls
