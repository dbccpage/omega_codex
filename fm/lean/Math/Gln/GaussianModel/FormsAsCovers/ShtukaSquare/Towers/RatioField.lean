import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionRatio
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ApproximateInclusions
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.StabilisingOperators

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Powers (drift)
variable {K F G σ : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [Consts K G] [Serves K F] [Fintype σ] {d : ℕ} [NeZero d] {X : Tower K F late σ d} {ε : ℝ}
namespace Tower

theorem smul_mem_𝒜 {s a} (g : 𝔖) (m : s ∈ X.𝒜 a) : g • s ∈ X.𝒜 a := by
  obtain ⟨_, ⟨c, rfl⟩, -, e⟩ := Serves.out (K := UltraPower K late) g ∅ (fun _ => s) countable_empty nofun
  have := X.mul_mem (X.mul_mem (X.const_mem c) m) (X.const_mem c⁻¹.1)
  rwa [show emb _ (UltraPower F late) c.1 * s = g • s * emb _ _ c.1 from e 0, mul_assoc, map_mul_eq_one _ c.mul_inv, mul_one, zero_add, add_zero] at this

theorem IsRatio.eventually_drift {t a} (h : X.IsRatio t ε a) (p : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ i in late, drift K (X.κ i * (X.v * monomial d (const σ (T : ℚ)))) (X.pad (const σ T) i) a ≤ 5 * ε := by
  obtain ⟨s, m, q, j, u, l⟩ := h
  obtain ⟨g, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd s
  obtain ⟨τ, k⟩ := u.map od
  replace m : τ.1 ∈ X.𝒜 t := mem_of_eq_of_mem (k.trans e) (smul_mem_𝒜 g m)
  obtain ⟨r, eq⟩ := UltraPower.mk_surjective late (q * τ⁻¹.1)
  have near : ∀ᶠ n in late, ‖ev a - r n‖ ≤ 2 * ε := (UltraPower.tendsto_rank late ((fun _ => ev a) - r)).eventually_le_const <| by
    rw [← rank_mul_unit τ.isUnit, map_sub, eq, sub_mul, Units.inv_mul_cancel_right, k, ← ev_mk]; exact l.trans_lt (by linarith)
  have c : Continuous fun u : ℝ => X.len (1 - u • t) := by fun_prop
  filter_upwards [eventually_gt_atTop 0, ((c.tendsto' 0 X.v (by simp [len])).comp tendsto_inv_atTop_nhds_zero_nat).eventually_const_le (sub_lt_self _ (mul_pos X.v_pos p))] with T z big
  have pos : Pos (const σ (T : ℚ)) := fun _ => Nat.cast_pos.2 z
  have scale : X.len (real (const σ T) - t) = monomial d (const σ (T : ℚ)) * X.len (1 - (T : ℝ)⁻¹ • t) := by
    rw [len, len, monomial, mul_left_comm, ← Finset.prod_mul_distrib]; congr 2 with j
    rw [← mul_pow, mul_max_of_nonneg _ _ (by simp)]; simp [real, mul_sub, z.ne']
  have len := X.len_real pos
  have w := mul_pos (mul_pos X.v_pos (pos.monomial d)) p
  replace big := mul_le_mul_of_nonneg_left big (pos.monomial d).le
  rw [comp_apply, ← scale] at big
  generalize const σ (T : ℚ) = D at big len w
  have : Rk (X.image (fun _ : Unit => .mk late r) fun _ => real D) (X.image (fun _ : Unit => .mk late 1) fun _ => real D) ≤ .ofReal (X.v * monomial d D * ε) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show X.len (real D) - X.len (real D - t) ≤ _ by linarith))
    rw [image_unit, image_unit, map_one, im_one, eq, im, Rk.map_left, ENNReal.ofReal_sub _ (X.len_nonneg _), ← Rk_Γ, ← Rk_Γ]
    refine (Rk.anti_right (Y' := X.im τ (real D - t)) ?_).trans (ENNReal.le_sub_of_add_le_right (Rk_ne_top (X.fg_Γ _) _) ?_)
    · rw [← Submodule.map_le_iff_le_comap, ← im_mul]; simpa using X.mem_𝒜.1 j (real D - t)
    · rw [← X.Rk_map τ.isUnit (X.Γ (real D - t))]; exact (Rk.add_of_le (Y := X.im τ (real D - t)) (by simpa using X.mem_𝒜.1 m (real D - t)) bot_le).le
  obtain ⟨n, near, h⟩ := (near.and ((X.Rk_le_iff w.le).1 this _ (lt_min p w))).exists
  refine h.mono fun i h => ?_
  simp only [row, iUnion_const, approx_rat, Pi.one_apply, singleton_one, one_tens] at h
  replace h : drift K (X.κ i * (X.v * monomial d D)) _ _ ≤ 2 * ε + ε := (h.weaken (min_le_left ..) (by grw [min_le_right]; linarith)).excess (by positivity)
  rw [← Powers.drift_move GaussianFoundations.TestsBoundedBy.even]
  exact (Powers.drift_le_add_norm (r n)).trans ((add_le_add near h).trans (by linarith))

theorem isRatio_of_generates {S : Set G} (gen : Powers.Generates K S) (f : G →ₒ F) (c : ∀ a, f (emb K G a) = emb K F a) (h : ∀ s ∈ S, ∀ ε > 0, ∃ t, X.IsRatio t ε (f s)) (s) (p : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, X.IsRatio (real (const σ T)) ε (f s) := by
  obtain ⟨θ, z, k⟩ := exists_precision (X := X) p
  have pos : ∀ᶠ T : ℕ in atTop, Pos (const σ (T : ℚ)) := (eventually_gt_atTop 0).mono fun _ z _ => Nat.cast_pos.2 z
  have v {t : σ → ℚ} (p : Pos t) := mul_pos X.v_pos (p.monomial d)
  refine (pos.and <| eventually_curry_iff.1 <| (gen s).eventually_drift_le (l := atTop.curry late) (P := fun q : ℕ × ℕ => X.pad (const σ q.1) q.2)
    (Λ := fun q => X.κ q.2 * (X.v * monomial d (const σ (q.1 : ℚ)))) (eventually_curry_iff.2 (pos.mono fun _ p => .of_forall fun i => ⟨X.finite .., mul_pos (Nat.cast_pos.2 (X.κ_pos i)) (v p)⟩))
    (fun ε e => ?_) f c (fun s m ε e => ?_) _ (half_pos z)).mono fun T h => k h.1 (v h.1) le_rfl (h.2.mono fun _ l => l.trans_lt (half_lt_self z))
  · obtain ⟨m, l⟩ := exists_nat_one_div_lt e
    exact ⟨m + 1, by simp, eventually_curry_iff.2 <| pos.mono fun T p => ((X.stable p _ (mul_pos (v p) m.cast_add_one_pos)).eventually_le_const
      ((min_le_right ..).trans_lt (by rwa [div_mul_cancel_left₀ (v p).ne', ← one_div]))).mono fun i (h : _ ≤ ε) => by rwa [mul_assoc]⟩
  · obtain ⟨t, h⟩ := h s m (ε / 5) (by positivity)
    exact eventually_curry_iff.2 ((h.eventually_drift (by positivity)).mono fun _ h => h.mono fun _ h => h.trans (by linarith))

end Tower
end FormsAsCovers.Blur.True
