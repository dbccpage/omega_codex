import Gln.GaussianModel.Foundations.Moduli.Subcurve.Curve

noncomputable section
namespace GaussianFoundations.Moduli.Subcurve.Seed
open Lin.Sub Filter Topology Set Places MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L line} (b : Seed c) {v : L.Place} {ℓ : ℝ}

theorem stab_le (v) : c.stab v ≤ b.curve.stab v := fun u h => b.curve.mem_stab.2 fun _ _ X x => b.tr_eq u x ▸ c.mem_stab.1 h X (b.alg_le x)

theorem stab_ne_bot (len : line.HasLength (b.curve.stab v) ℓ) : c.stab v ≠ ⊥ := fun free => by
  obtain ⟨u, m, e⟩ := len.mem
  have pos := len.pos
  obtain ⟨φ, p, -, small, mass, -⟩ := c.exists_bump (Metric.ball_mem_nhds (1 : line) (half_pos pos))
  have q := p.smul b.ratio_pos.le
  obtain ⟨N, l⟩ := exists_lt_nsmul (mul_pos b.ratio_pos mass) (∫ σ, φ σ)
  have t := c.tendsto_corank_val (β := Fin N) v (fun i => p.compact.isCompact.image (continuous_mul_const (u ^ i.1)))
    (D := fun i => (c.graph (b.ratio • φ)).tr (u ^ i.1))
    (fun i => by simpa only [Curve.Div.tr_zero] using (c.pureOn_graph q ((Function.support_const_smul_subset ..).trans (subset_tsupport φ))).tr (u ^ i.1)) (by
      rintro i j ne _ ⟨s, x, rfl⟩ _ ⟨s', x', rfl⟩ h
      rw [free, Subgroup.mem_bot, inv_mul_eq_one] at h
      replace h := congrArg line.pos h
      replace x := small x
      replace x' := small x'
      simp only [Metric.mem_ball, line.dist_eq, pos_one, pos_mul, pos_pow, e, abs_lt] at x x' h
      have h₁ : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith) pos.le
      have h₂ : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right (by linarith) pos.le
      norm_cast at h₁ h₂; omega)
  simp only [Curve.Div.mass_tr, c.mass_graph q, Finset.sum_const, Finset.card_fin, Pi.smul_apply, smul_eq_mul, integral_const_mul] at t
  refine l.not_ge (le_of_tendsto' t fun k => ?_)
  have a := b.curve.alg_K k φ
  have le : val v (b.curve.K k φ) ≤ inter fun i : Fin N => val v (((c.graph (b.ratio • φ)).tr (u ^ i.1)).K k) := fun x h => Lin.Sub.mem_inter.2 fun i => by
    rw [← b.curve.mem_stab.1 (pow_mem m i.1) _ a, b.tr_eq _ a] at h
    rw [Curve.Div.K_tr]; exact (val v).mono ((c.tr _).mono (b.alg_le a) (c.alg_K k _) (b.K_le p k)) h
  replace le := rk_mono le
  rw [Spec.rk_eq, b.curve.rk_K p, max_le_iff] at le
  rw [Fibres.corank, Nat.card_fin]; linarith

theorem hasLength (len : line.HasLength (b.curve.stab v) ℓ) : ∃ m : ℕ, line.HasLength (c.stab v) (m * ℓ) := by
  let H : AddSubgroup ℤ :=
    { carrier := {n | line.real (n * ℓ) ∈ c.stab v}
      zero_mem' := by simp
      add_mem' h h' := by simpa [add_mul, line.real_add] using (c.stab v).mul_mem h h'
      neg_mem' := by simp [line.real_neg] }
  obtain ⟨a, e⟩ := Int.subgroup_cyclic H
  have mem (n : ℤ) : line.real (n * ℓ) ∈ c.stab v ↔ (a.natAbs : ℤ) ∣ n := by
    rw [Int.natAbs_dvd, ← Int.mem_zmultiples_iff, AddSubgroup.zmultiples_eq_closure, ← e]; rfl
  have dvd u (m : u ∈ c.stab v) : ∃ n : ℤ, line.pos u = n * (a.natAbs * ℓ) := by
    obtain ⟨n, h⟩ := len.dvd u (b.stab_le v m)
    obtain ⟨k, rfl⟩ := (mem n).1 (by rwa [← h])
    exact ⟨k, by rw [h, Int.cast_mul, Int.cast_natCast]; ring⟩
  refine ⟨a.natAbs, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun z => ?_)) len.pos, ⟨_, (mem _).2 dvd_rfl, by rw [line.pos_real, Int.cast_natCast]⟩, dvd⟩
  exact b.stab_ne_bot len ((Subgroup.eq_bot_iff_forall _).2 fun u m => line.ext (by simpa [z] using dvd u m))

end GaussianFoundations.Moduli.Subcurve.Seed
