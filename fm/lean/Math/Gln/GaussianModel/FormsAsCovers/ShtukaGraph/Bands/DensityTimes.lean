import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Periods

namespace FormsAsCovers.Graph.GraphBandOrders
open Grand Grand.𝔸 Grand.Chain Real Set MeasureTheory FormsAsCovers.Tube
open Matrix hiding vec diag
noncomputable section
variable {d : ℕ} {c c' : Chain d} {t t' σ σ' : ℝ} {g h : Matrix (Fin d) (Fin d) ℝ} {u : Euc (Fin d)}

theorem cast_mulVec (A : Matrix (Fin d) (Fin d) ℤ) (v) : A.map Int.cast *ᵥ (ι v).ofLp = ι (A *ᵥ v) := by ext; simp [mulVec, dotProduct]

theorem spanOf_one : spanOf (1 : Matrix (Fin d) (Fin d) ℝ) = grid d := by simp [spanOf, grid]

theorem spanOf_mul (A : Matrix (Fin d) (Fin d) ℤ) : spanOf (g * A.map Int.cast) ⊆ spanOf g := by
  rintro _ ⟨v, rfl⟩; exact ⟨A *ᵥ v, by simp only [← mulVec_mulVec, cast_mulVec]⟩

theorem exists_int (l : spanOf g ⊆ spanOf h) : ∃ A : Matrix _ _ ℤ, h * A.map Int.cast = g := by
  choose A e using fun j => l ⟨Pi.single j 1, rfl⟩
  exact ⟨(of A)ᵀ, by ext i j; simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using congrArg (· i) (e j)⟩

theorem spanOf_unit {A : Matrix (Fin d) (Fin d) ℤ} (u : IsUnit A.det) : spanOf (g * A.map Int.cast) = spanOf g := by
  have : A.map (Int.cast (R := ℝ)) * A⁻¹.map (Int.cast (R := ℝ)) = 1 := map_mul_eq_one (Int.castRingHom ℝ).mapMatrix (mul_nonsing_inv A u)
  exact (spanOf_mul A).antisymm (.trans (by rw [Matrix.mul_assoc, this, Matrix.mul_one]) (spanOf_mul A⁻¹))

theorem det_le (l : spanOf g ⊆ spanOf h) (z : 0 < |g.det|) : |h.det| ≤ |g.det| ∧ (|g.det| = |h.det| → spanOf h ⊆ spanOf g) := by
  obtain ⟨A, rfl⟩ := exists_int l
  rw [det_mul, abs_mul, ← Int.cast_det] at z ⊢
  have one : (1 : ℝ) ≤ |(A.det : ℝ)| := mod_cast Int.one_le_abs fun o => by simp [o] at z
  refine ⟨le_mul_of_one_le_right (abs_nonneg _) one, fun k => ?_⟩
  have u : IsUnit A.det := Int.isUnit_iff_abs_eq.2 (mod_cast (mul_eq_left₀ (left_ne_zero_of_mul z.ne')).1 k)
  exact (spanOf_unit u).ge

theorem timesAt_le : t ∈ timesAt c σ → t' ∈ timesAt c σ' → t ≤ t' → σ ≤ σ' ∧ (σ = σ' → points c t = points c t')
  | ⟨_, _, g, a, e⟩, ⟨_, _, h, b, k⟩, l => by
    have s : spanOf g ⊆ spanOf h := e ▸ k ▸ points_mono c l
    obtain ⟨p, q⟩ := det_le s (a ▸ exp_pos _)
    exact ⟨by simpa [a, b] using p, fun o => SetLike.coe_injective (e ▸ k ▸ s.antisymm (q (by rw [a, b, o])))⟩

theorem points_eq (a : t ∈ timesAt c σ) (b : t' ∈ timesAt c σ) : points c t = points c t' :=
  (le_total t t').elim (fun l => (timesAt_le a b l).2 rfl) fun l => ((timesAt_le b a l).2 rfl).symm

theorem position_eq (a : t ∈ timesAt c σ) (b : t ∈ timesAt c σ') : σ = σ' := (timesAt_le a b le_rfl).1.antisymm (timesAt_le b a le_rfl).1

theorem points_le (a : t ∈ timesAt c σ) (b : t' ∈ timesAt c σ') (l : σ ≤ σ') : points c t ≤ points c t' :=
  (le_total t t').elim (points_mono c ·) fun k => ((timesAt_le b a k).2 ((timesAt_le b a k).1.antisymm l)).ge

theorem timesAt_zero (s : Stays c) : timesAt c 0 = Ico (start c) (stop c) := by
  have k {t} (m : t ∈ stay c (grid d)) : t ∈ timesAt c 0 := ⟨s.sharp, m.1, 1, by simp, by rw [spanOf_one, m.2]⟩
  exact s.stay_eq ▸ Set.ext fun t => ⟨fun m => ⟨m.2.1, (points_eq m (k s.start_mem)).trans s.start_mem.2⟩, k⟩

theorem join_inv (g : GL (Fin d) ℝ) (k) : (Chain.join g k)⁻¹ = Chain.join g⁻¹ k⁻¹ := rfl

theorem points_join (a : GL (Fin d) ℝ) (k) (e : (points c (t + c.G ((Chain.join a k)⁻¹ • origin d)) : Set (Euc (Fin d))) = spanOf g) :
    (points (Chain.join a k • c) t : Set (Euc (Fin d))) = spanOf (a.1 * g) := by
  ext u
  obtain ⟨u, rfl⟩ : ∃ w : Euc (Fin d), WithLp.toLp 2 (a.1 *ᵥ w) = u := ⟨WithLp.toLp 2 (a⁻¹.1 *ᵥ u), by simp⟩
  rw [SetLike.mem_coe, points_smul, ← SetLike.mem_coe, e]
  refine exists_congr fun v => ?_
  simp only [← mulVec_mulVec, WithLp.toLp.injEq, (mulVec_injective_of_isUnit a.isUnit).eq_iff]
  exact ⟨congrArg WithLp.ofLp, congrArg (WithLp.toLp 2)⟩

theorem mem_join (a : GL (Fin d) ℝ) (k) : t + c.G ((Chain.join a k)⁻¹ • origin d) ∈ timesAt c σ → t ∈ timesAt (Chain.join a k • c) (σ - log |a.1.det|)
  | ⟨z, m, g, p, e⟩ => ⟨by simpa, (mem_times_smul ..).2 m, a.1 * g, by
    rw [det_mul, abs_mul, p, neg_sub, sub_eq_add_neg, exp_add, exp_log (abs_pos.2 a.det_ne_zero)], points_join a k e⟩

theorem exists_stays : t ∈ timesAt c σ → ∃ a : GL (Fin d) ℝ, log |a.1.det| = -σ ∧ (points c t : Set (Euc (Fin d))) = spanOf a.1
  | ⟨_, _, g, p, e⟩ => ⟨.mkOfDetNeZero g (abs_pos.1 (p ▸ exp_pos _)), (congrArg log p).trans (log_exp _), e⟩

theorem stays_join {a : GL (Fin d) ℝ} (z : c.z = 0) (m : t ∈ c.times 1) (e : (points c t : Set (Euc (Fin d))) = spanOf a.1) : Stays ((Chain.join a 1)⁻¹ • c) := by
  rw [join_inv]
  refine ⟨by simpa, t - c.G ((Chain.join a⁻¹ 1⁻¹)⁻¹ • origin d), (mem_times_smul ..).2 (by rwa [sub_add_cancel]), SetLike.coe_injective ?_⟩
  rw [points_join _ _ (by rwa [sub_add_cancel]), a.inv_mul, spanOf_one]

def densityTime (c : Chain d) (σ : ℝ) : ℝ := volume.real (timesAt c σ)

theorem densityTime_nonneg (c : Chain d) (σ) : 0 ≤ densityTime c σ := measureReal_nonneg

theorem timesAt_join (a : GL (Fin d) ℝ) (k) : timesAt (Chain.join a k • c) (σ - log |a.1.det|) = (· + c.G ((Chain.join a k)⁻¹ • origin d)) ⁻¹' timesAt c σ := by
  refine Set.ext fun t => ⟨fun m => ?_, mem_join a k⟩
  have := mem_join (c := Chain.join a k • c) (σ := σ - log |a.1.det|) (t := t + c.G ((Chain.join a k)⁻¹ • origin d)) a⁻¹ k⁻¹
  rw [← join_inv, inv_smul_smul, inv_inv, smul_G, inv_smul_smul, integral_act, act_zero] at this
  simpa [integral_origin c.dim_ne_zero] using this (by simpa [integral_origin c.dim_ne_zero] using m)

theorem densityTime_join (a : GL (Fin d) ℝ) (k) : densityTime (Chain.join a k • c) (σ - log |a.1.det|) = densityTime c σ := by
  rw [densityTime, timesAt_join, measureReal_def, measure_preimage_add_right]; rfl

theorem densityTime_same (e : Same c c') : densityTime c = densityTime c' := by ext; simp only [densityTime, timesAt, e.z, e.times 1, (same_data e).2.1]

theorem densityTime_zero (s : Stays c) : densityTime c 0 = duration c := by rw [densityTime, timesAt_zero s, volume_real_Ico_of_le s.start_lt.le]; rfl

variable (c σ) in
theorem exists_Ico : ∃ a b, timesAt c σ = Ico a b := by
  obtain e | ⟨t, m⟩ := (timesAt c σ).eq_empty_or_nonempty
  · exact ⟨0, 0, by simpa⟩
  obtain ⟨a, p, e⟩ := exists_stays m
  have := timesAt_join (c := (Chain.join a 1)⁻¹ • c) (σ := 0) a 1
  rw [smul_inv_smul, p, timesAt_zero (stays_join m.1 m.2.1 e), preimage_add_const_Ico, zero_sub, neg_neg] at this
  exact ⟨_, _, this⟩

theorem densityTime_ne_zero : densityTime c σ ≠ 0 ↔ (timesAt c σ).Nonempty := by
  obtain ⟨a, b, e⟩ := exists_Ico c σ
  simp [densityTime, e]

end
end FormsAsCovers.Graph.GraphBandOrders
