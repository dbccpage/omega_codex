import Gln.GaussianModel.MaassForms.Reduction.Valuation.LangtonLatticeIndex
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.Complement

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Sheaf Filter Topology MeasureTheory
open Set (Ioi)
noncomputable section

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} (N : Above Θ Z) {P : ℝ}

include N in
theorem exists_excess_theta_shift_eq_const (p : 0 < P) : ∃ c > 0, ∀ t, exc (Θ.A (t + P)) (Θ.A t) = c := by
  have shift (s t) : Θ.A (t + s) = N.act (Z.real t) (Θ.A s) := by simp [N.act_theta, add_comm]
  have e (t) : exc (Θ.A (t + P)) (Θ.A t) = exc (Θ.A P) (Θ.A 0) := by
    rw [← (N.act (Z.real t)).exc_apply_apply (N.le (Θ.mem P)) (N.le (Θ.mem 0)), ← shift, ← shift, add_zero]
  refine ⟨_, (exc_nonneg ..).lt_of_ne' fun z => ?_, e⟩
  have per : Function.Periodic Θ.A P := fun t => eq_of_le_of_rk_le (excess_eq_zero₂.1 ((e t).trans z))
    (by rw [add_comm, shift, (N.act _).rk_eq (N.le (Θ.mem t))])
  obtain ⟨s, t, ne⟩ := Θ.exists_ne; obtain ⟨C, h⟩ := Θ.ht_le
  have : Tendsto (fun n : ℕ => C * Real.exp (s - n * P)) atTop (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp
    (tendsto_atBot_add_const_left _ s (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const p)))).const_mul C
  have : ht (Θ.A s) ≤ C * 0 := ge_of_tendsto' this fun n => per.sub_nat_mul_eq (x := s) n ▸ (h _).2
  have n : Neutral (Θ.A s) := ⟨(h s).1, by linarith [ht_nonneg (h s).1]⟩
  exact ne (by rw [← N.act.const (Z.real (t - s)) n, ← shift, sub_add_cancel])

variable [Sheaves L] [Places L]

theorem ae_tendsto_tail {I : ℕ → L.Sheaf Unit} {h : ℕ → ℝ} (full : ∀ n, sat (I n) = ⊤) (l : ∀ n, height (I n) ≤ h n) (s : Summable h) :
    ∀ᵐ v : L.Place, ∀ a > 0, Tendsto (fun n => tail (I n) v a) atTop (𝓝 0) := by
  have : ∀ᵐ v : L.Place, ∑' n, ENNReal.ofReal (locLen (I n) v) < ⊤ := ae_lt_top (by fun_prop) (by
    rw [lintegral_tsum (by fun_prop)]
    refine ne_top_of_le_ne_top s.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_locLen _) (.of_forall (locLen_nonneg _)), integral_locLen]
    exact ENNReal.ofReal_le_ofReal (by linarith [l n, hiddenDegree_nonneg (I n)]))
  filter_upwards [this, ae_all_iff.2 fun n => ae_mul_tail_le (I n)] with v h m a p
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne)).div_const a
  refine squeeze_zero (g := fun n => locLen (I n) v / a) (by simp) (fun n => (le_div_iff₀' p).2 ?_) (by simpa using this)
  simpa [cork_eq_zero_of_sat_eq_top (full n)] using m n a p.le

theorem exists_concentrated {F : SubField L} {I : L.Sheaf Unit} (im : images F.toClass I) (full : sat I = ⊤) :
    ∃ J : ℕ → L.Sheaf Unit, (∀ m, images F.toClass (J m) ∧ sat (J m) = ⊤) ∧
      ∀ᵐ v : L.Place, ∀ a ≥ 0, ∀ η > 0, tail I v a < share I v → ∃ m, ∫ b in Ioi a, tail (J m) v b < η * locLen (J m) v := by
  have (m : ℕ) : ∃ J : L.Sheaf Unit, (images F.toClass J ∧ sat J = ⊤) ∧ ∀ v a, tail J v a = tail I v a ^ m * tail I v a := by
    induction m with
    | zero => exact ⟨I, ⟨im, full⟩, by simp⟩
    | succ m ih =>
      obtain ⟨J, h, e⟩ := ih; obtain ⟨g, a⟩ := exists_apart J I
      exact ⟨J ⊔ move g I, ⟨Class.sup _ h.1 (images_move (fun _ => F.perm_mem g) im), by simp [h.2]⟩, by simp [tail_sup a, e, pow_succ]⟩
  choose J h e using this
  refine ⟨J, h, ?_⟩
  filter_upwards [ae_tail_zero I, ae_integrableOn_tail I, ae_all_iff.2 fun m => ae_mul_tail_le (J m)] with v z i k a pa η pη l
  simp only [cork_eq_zero_of_sat_eq_top full, cork_eq_zero_of_sat_eq_top (h _).2, sub_zero, e] at i k ⊢
  obtain ⟨b, pb, l⟩ := exists_lt_tail (z ▸ l)
  have q := (tail_nonneg I v a).trans_lt l
  obtain ⟨m, s⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (tail_nonneg I v a) q.le) ((div_lt_one q).2 l)).mul_const
    (∫ b in Ioi a, tail I v b)).eventually_lt_const (u := η * (b * tail I v b)) (by rw [zero_mul]; positivity)).exists
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos q m)] at s
  have : ∫ b in Ioi a, tail I v b ^ m * tail I v b ≤ ∫ b in Ioi a, tail I v a ^ m * tail I v b :=
    integral_mono_of_nonneg (.of_forall fun b => by have := tail_nonneg I v b; positivity) ((i.mono_set (Set.Ioi_subset_Ioi pa)).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun b l => by
        have := tail_nonneg I v b; have := antitone_tail I v (le_of_lt l); dsimp only; gcongr)
  rw [integral_const_mul] at this
  exact ⟨m, by linarith [mul_le_mul_of_nonneg_left (k m b pb.le) pη.le]⟩

variable [HasCopies L]

theorem exists_scale (p : 0 < P) : ∃ (t : ℕ → Presented N.field), ∃ c > 0, (∀ n u, Bdl (N.act u (t n).B)) ∧
    (∀ n v, ∀ z ∈ N.act.periods v, Z.pos z = P → c ≤ share ((sheaf (t n).B).map (t n).f) v) ∧
      ∀ᵐ v : L.Place, ∀ a > 0, Tendsto (fun n => tail ((sheaf (t n).B).map (t n).f) v a) atTop (𝓝 0) := by
  obtain ⟨c, pc, e⟩ := exists_excess_theta_shift_eq_const N p; obtain ⟨H, h⟩ := Θ.ht_le
  have mem (t) := N.le (Θ.mem t)
  have (s : ℝ) : ∃ t : Presented N.field, (∀ u, Bdl (N.act u t.B)) ∧ (∀ v, ∀ z ∈ N.act.periods v, Z.pos z = P → c ≤ share ((sheaf t.B).map t.f) v) ∧
      ht t.B ≤ (H * Real.exp P + H) * Real.exp s := by
    obtain ⟨C, n, i⟩ := (Integers.rich le_rfl).exists_isCompl (exchangeable_of_constants_le le_rfl (Θ.A (s + P) ⊔ Θ.A s))
    let f : Mat ((Unit ⊕ Unit) ⊕ Unit) Unit := (Mat.fst + .snd).comp ((Mat.fst + .snd).prod 1)
    have sum {K : Lin} (X Y C : K.Sub Unit) : ((X.prod Y).prod C).map f = X ⊔ Y ⊔ C := by
      rw [← Lin.Sub.map_map, ← Lin.Sub.prod_map, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map]; simp
    have b := Bdl.prod (h (s + P)).1 (h s).1
    have m := N.field.prod (mem (s + P)) (mem s)
    refine ⟨{ ι := _, B := _, f, mem := N.field.prod m (N.act.constants_le n), bdl := Bdl.prod b n.1, full := by rw [sum, i.sup_eq_top] },
      fun u => ?_, fun v z per k => ?_, ?_⟩ <;> dsimp only
    · rw [(N.act u).map_prod m (N.act.constants_le n), (N.act u).map_prod (mem _) (mem _), N.act_theta, N.act_theta, N.act.const u n]
      exact Bdl.prod (Bdl.prod (h _).1 (h _).1) n.1
    · have := per _ _ (mem s); rw [N.act_theta, k] at this
      rw [share_map _ _ (Bdl.prod b n.1), Lax.map_prod, Lax.map_prod, sum, this, sup_idem, ← e s, exc]
      linarith [rk_sup_le (val v (Θ.A s)) (val v C), (val v).rk_eq C, (val v).rk_eq (Θ.A s), rk_add_of_isCompl i]
    · rw [ht_prod b n.1, ht_prod (h _).1 (h _).1]; have := (h (s + P)).2; rw [Real.exp_add] at this; linarith [n.2, (h s).2]
  choose t b s l using this
  refine ⟨fun n => t (-n), c, pc, fun _ => b _, fun _ => s _, ae_tendsto_tail (fun n => by simp [(t _).bdl, (t _).full]) (fun n => ?_)
    (Real.summable_exp_neg_nat.mul_left (H * Real.exp P + H))⟩
  rw [height_map_sheaf _ (t _).bdl]
  exact (sub_le_self _ (ht_nonneg (Bdl.inf (t _).bdl (Bdl.comap (Class.bot _))))).trans (l _)

end
end Maass.Reduction.Valuation
