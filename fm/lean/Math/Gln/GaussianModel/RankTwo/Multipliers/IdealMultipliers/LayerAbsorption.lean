import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X W : Sys Ω} {η Λ : ℝ}

structure Absorbs (k F : SubField Ω) (η μ : ℝ) (X W : Sys Ω) : Prop where
  isOver : X.Over k F
  full : μ ≤ X.hull k μ
  le : (X * W).hull k (2 * μ) ≤ (1 + η) * μ

theorem layers_gain (r : k.Rich) (le : k ≤ F) (x : X.Over k F) (w : W.Over k F) (e : 0 ≤ η) {p : ℕ → ℝ} (mono : Monotone p) (p0 : p 0 = 1)
    (step : ∀ j, p (j + 1) ≤ (1 + η / 2) * p j) (no : ∀ j Y, ¬Absorbs k F η (p j) Y W) (J) :
    η / 2 * (1 - X.hull k (p J) / p J) ≤ ∑ j ∈ range J, ((X * W).hull k (2 * p j) - X.hull k (2 * p j)) / p j := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 x
  have pp (j) : 0 < p j := by linarith [mono j.zero_le]
  let K (j) := minimiser k (p j) N A
  have m (j) : IsMinimiser k (p j) N A (K j) := isMinimiser n (pp j).le A
  have key (j) : η / 2 * (exc (K j) A - exc (K (j + 1)) A) ≤
      exc N A * (((sys N A * W).hull k (2 * p j) - (sys N A).hull k (2 * p j)) / p j) := by
    have l : 0 ≤ 2 * p j := by linarith [pp j]
    have sub : K (j + 1) ≤ K j := minimiser_mono n n (pp j).le (mono j.le_succ) le_rfl le_rfl
    have raw {C} (c : k C) (B) : exc C B * (sys C B).hull k (2 * p j) = rawHull k (2 * p j) C B := by
      simpa using Sys.rank_mul_hull (X := sys C B) (by simpa) l
    have up {C} (c : k C) (B) : rawHull k (2 * p j) C B ≤ exc C B * (sys C B * W).hull k (2 * p j) :=
      raw c B ▸ mul_le_mul_of_nonneg_left (Sys.hull_le_mul r (by simpa) w l) (exc_nonneg ..)
    have d := exc_nonneg (K j) (A ⊔ K (j + 1))
    have gain : exc (K j) (A ⊔ K (j + 1)) * ((1 + η) * p j) ≤
        exc (K j) (A ⊔ K (j + 1)) * (sys (K j) (A ⊔ K (j + 1)) * W).hull k (2 * p j) := by
      obtain z | z := d.eq_or_lt
      · simp [← z]
      refine mul_le_mul_of_nonneg_left (le_of_not_ge fun h => no j _ ⟨Sys.over_sys.2 ⟨(m j).mem, F.sup a (le (m _).mem), z⟩, ?_, h⟩) d
      simpa [Sys.hull_sys, le_div_iff₀ z] using ((m j).layer (m (j + 1)) (pp j).le).1
    have := ((m j).layer (m (j + 1)) l).2.trans (mul_le_mul_of_nonneg_right ((min_le_left ..).trans (step j)) d)
    rw [← mul_div_assoc, le_div_iff₀ (pp j), ← exc_sup_eq_sub_of_le sub]
    linarith [Sys.hull_mul_add_quot (m j).mem n w l (m j).le A, Sys.hull_mul_add_quot (m _).mem (m j).mem w l sub A, raw n A, (m j).split l,
      ((m (j + 1)).restrict (m j).mem sub (m j).le).split l, up n (A ⊔ K j), up (m (j + 1)).mem A]
  have := sum_le_sum fun j (_ : j ∈ range J) => key j
  rw [← mul_sum, ← mul_sum, sum_range_sub' fun j => exc (K j) A, show K 0 = N from minimiser_of_le_one n (pp 0).le p0.le] at this
  refine le_of_mul_le_mul_left (le_trans ?_ this) pos
  rw [mul_left_comm]
  gcongr
  have := (m J).mul_share_le
  have := pp J
  rw [Sys.hull_sys]
  field_simp
  linarith

theorem exists_absorbs (r : k.Rich) (le : k ≤ F) (w : W.Over k F) (e : 0 ≤ η) {J L : ℕ} (l : 1 ≤ Λ) (j : Λ ≤ (1 + η / 2) ^ J) (long : 8 * J < η * L)
    (h : (W ^ L).hull k Λ ≤ Λ / 2) : ∃ X μ, 1 ≤ μ ∧ μ ≤ Λ ∧ Absorbs k F η μ X W := by
  by_contra! no
  have o : 1 ≤ 1 + η / 2 := by linarith
  let p (j : ℕ) := min ((1 + η / 2) ^ j) Λ
  have p1 (j) : 1 ≤ p j := le_min (one_le_pow₀ o) l
  have pp (j) : 0 < p j := one_pos.trans_le (p1 j)
  let f (i : ℕ) := ∑ j ∈ range J, (W ^ i).hull k (2 * p j) / p j
  have key (i) (m : i ∈ range L) : η / 4 ≤ f (i + 1) - f i := by
    have g := layers_gain r le (w.pow i) w e (p := p) (fun _ _ h => min_le_min_right _ (pow_le_pow_right₀ o h)) (by simpa [p])
      (fun j => by simp only [p]; rw [mul_min_of_nonneg _ _ (by linarith), pow_succ']; gcongr; nlinarith) (fun j Y => no Y _ (p1 j) (min_le_right ..)) J
    have := Sys.hull_le_mul r (w.pow i).source (w.pow (L - i)) (Λ := Λ) (by linarith)
    rw [pow_mul_pow_sub _ (mem_range.1 m).le] at this
    have : (W ^ i).hull k Λ / Λ ≤ 1 / 2 := by rw [div_le_iff₀] <;> linarith
    simp only [show p J = Λ from min_eq_right j, sub_div, sum_sub_distrib, ← pow_succ] at g
    nlinarith
  have := sum_le_sum key
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul] at this
  have : 0 ≤ f 0 := sum_nonneg fun j _ => div_nonneg (Sys.hull_nonneg (by linarith [pp j])) (pp j).le
  have : f L ≤ ∑ _ ∈ range J, 2 := sum_le_sum fun j _ => (div_le_iff₀ (pp j)).2 ((w.pow L).hull_le (by linarith [pp j]))
  simp only [sum_const, card_range, nsmul_eq_mul] at this
  linarith

end RankTwoForms.Label
