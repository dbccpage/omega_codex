import Gln.GaussianModel.RankTwo.Square.Crossings.OrbitDivisor
import Gln.GaussianModel.RankTwo.Square.Kernels.Factor

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Places GaussianFoundations.Graphs Filter Topology MeasureTheory Set
open Real (exp log)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) {p : RayPrime} {v : L.Place} {u : ℝ}

structure OnOrbit (p : RayPrime) (v : L.Place) (u : ℝ) : Prop extends Q.curve.IsLocal v (Q.curve.κ v) where
  stab_eq : Q.curve.stab v = .zpowers (posFlow.of p.frob)
  unit_pos : 0 < u
  level_eq {j : ℕ} : j ≠ 0 → (Q.curve.κ v).real (level posFlow (j * log p)) = u
  tendsto_ord : Tendsto (log p * Q.orbitOrd p ·) (𝓝 v ⊓ ae volume) (𝓝 u)
  hasOrbit : Q.HasOrbit p
  stab_big : ∃ θ ∈ Q.frobClass p, Q.normal.big.stab v = .zpowers θ

theorem ae_onOrbit (p) : ∀ᵐ v, 0 < Q.orbitOrd p v → Q.OnOrbit p v (log p * Q.orbitOrd p v) := by
  obtain ⟨g, c, e⟩ := Orders.exists_continuous (Q.measurable_orbitOrd p).ennreal_ofReal
  have k {v} (e : .ofReal (Q.orbitOrd p v) = g v) : (g v).toReal = Q.orbitOrd p v := e ▸ ENNReal.toReal_ofReal (Q.orbitOrd_nonneg ..)
  filter_upwards [Q.curve.isLocal, Q.normal.big.isLocal, Q.ae_orbitOrd p, ae_all_iff.2 fun j => ae_all_iff.2 (level_eq (j := j) Q.normal.big p.rat), e]
    with v a b o l h pos
  obtain ⟨o, ord, θ, m, s⟩ := o pos
  have z := (log_prime_pos p).trans_eq (pos_of_frobClass m).symm
  refine ⟨a, o.proj_eq m ▸ stab_eq_proj a b s (mem_of_frobClass m) z, mul_pos (log_prime_pos p) pos, fun n => ?_,
    .const_mul _ (k h ▸ .congr' ((e.mono fun _ => k).filter_mono inf_le_right)
    (((ENNReal.tendsto_toReal (h ▸ ENNReal.ofReal_ne_top)).comp (c.tendsto v)).mono_left inf_le_left)), o, θ, m, s⟩
  rw [level_eq_big a b s (mem_of_frobClass m) z, ord, mul_left_comm]
  exact congrArg _ (l _ n)

theorem exists_unit (p : RayPrime) :
    ∃ u : L.Place → ℝ, 0 ≤ u ∧ Measurable u ∧ (log p * Q.orbitOrd p ·) =ᵐ[volume] u ∧ ∀ v, 0 < u v → Q.OnOrbit p v (u v) := by
  obtain ⟨S, a, m, h⟩ := (Q.ae_onOrbit p).exists_measurable_mem
  refine ⟨S.indicator (log p * Q.orbitOrd p ·), indicator_nonneg fun _ _ => mul_nonneg (log_prime_pos p).le (Q.orbitOrd_nonneg ..),
    ((Q.measurable_orbitOrd p).const_mul _).indicator m, mem_of_superset a fun _ m => by simp [m], fun v pos => ?_⟩
  have m := mem_of_indicator_ne_zero pos.ne'
  rw [indicator_of_mem m] at pos ⊢
  exact h v m (pos_of_mul_pos_right pos (log_prime_pos p).le)

namespace OnOrbit
variable {Q} (o : Q.OnOrbit p v u) {δ η h x y t : ℝ}
include o

theorem length : posFlow.HasLength (Q.curve.stab v) (log p) := o.stab_eq ▸ posFlow.hasLength_zpowers (log_prime_pos p)

theorem prime_eq {q w} (k : Q.OnOrbit q v w) : p = q := by
  obtain ⟨θ, m, e⟩ := o.stab_big; obtain ⟨θ', m', e'⟩ := k.stab_big
  refine o.hasOrbit.prime_eq m (Flow.eq_of_mem_zpowers (e.le (e'.ge (Subgroup.mem_zpowers _))) ?_ (pos_of_frobClass m ▸ (log_prime_pos p).ne') ▸ m')
  rw [pos_of_frobClass m, pos_of_frobClass m', hasLength_unique o.length k.length]

theorem ae_zsmul : ∀ᵐ z ∂Q.curve.κ v, ∃ n : ℤ, n ≠ 0 ∧ z = posFlow.of (n • p.frob) := o.ae_zpow o.stab_eq

theorem level_one : (Q.curve.κ v).real (level posFlow (log p)) = u := by simpa using o.level_eq one_ne_zero

theorem level_int {n : ℤ} (z : n ≠ 0) : (Q.curve.κ v).real (level posFlow (n * log p)) = exp (min 0 (n * log p)) * u := by
  have l (j : ℕ) := mul_nonneg j.cast_nonneg (log_prime_pos p).le
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg <;> rw [← o.level_eq (j := j) (by simpa using z)]
  · simp [l]
  · rw [← o.real_inv (subset_refl (level posFlow (j * log p))), level_inv]; simp [l, Real.exp_neg]; field_simp

theorem atom_int {n : ℤ} (z : n ≠ 0) : (Q.curve.κ v).real {posFlow.of (n • p.frob)} = exp (min 0 (n * log p)) * u := by
  refine (measureReal_congr (eventuallyEqSet_iff.2 (o.ae_zsmul.mono ?_))).trans (o.level_int z)
  rintro _ ⟨k, -, rfl⟩
  refine ⟨fun e => by simp [show _ = _ from e], fun e => ?_⟩
  simp [show k = n by simpa [(log_prime_pos p).ne', -Real.log_eq_zero] using e]

theorem vanishes_disc (n : 0 ≤ η) (q : 0 ≤ y) : Q.curve.Vanishes (disc posFlow (η + y * exp δ) δ (t + log p)) (disc posFlow η δ t) v (u * (y * exp t)) := by
  refine o.level_one ▸ Q.curve_binomial.vanishes o.toIsLimit (isOpenProfile_band n) (isOpenProfile_band (by positivity)) (isCompact_level _) (one_notMem_level (log_prime_pos p).ne')
    (by positivity) fun z m u (e : _ = _) => ?_
  have := pos_mem_Ioo_of_band_ne_zero m.ne'
  grw [disc, intervalSlab_le n, disc, intervalSlab_apply, ite_eq_left (by rw [Flow.pos_mul]; grind), mul_div_assoc, Flow.exp, ← Real.exp_sub]; gcongr; linarith

theorem crossTail_disc (n : 0 ≤ η) (q : 0 ≤ h) (s : δ < 1 / 4) (l : exp δ * (η + h) < x) :
    Q.curve.crossTail (disc posFlow η δ t) (disc posFlow h δ (t + log p)) v (u * (x * exp t)) = 0 := by
  have r : 1 / 2 < log p := by linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (show (2 : ℝ) ≤ p from two_le p.rat)]
  have : 0 < x := l.trans_le' (by positivity)
  obtain ⟨B, C, b, k, l₁, l₂, -, -, z⟩ := Inside.bound (c := Q.curve) (P := disc posFlow (x * exp t) (1 / 2) (log p)) (B := fun _ => exp (t + δ) * η) (C := fun _ => h)
    ⟨isOpenProfile_band (by positivity), ⟨(posFlow.isCompact_setOf_pos_mem_Icc (t - δ) (t + δ)).inv, continuous_const, fun _ => by dsimp; positivity⟩,
      ⟨posFlow.isCompact_setOf_pos_mem_Icc (t + log p - δ) (t + log p + δ), continuous_const, fun _ => q⟩, fun a i b j => Q.curve_binomial.below (by positivity)
        (div_nonneg q (posFlow.exp_pos a).le) (by
          have le := i.2; simp only [Set.mem_inv, mem_ofPred_eq, Flow.pos_inv] at i j
          grw [disc, intervalSlab_apply, ite_eq_left (by rw [Flow.pos_mul]; grind), div_eq_mul_inv, ← Flow.exp_inv, Flow.exp, le, Real.exp_add]
          linarith [mul_lt_mul_of_pos_right l (Real.exp_pos t)])⟩ fun m => (tsupport_band_subset m).1.not_gt (by rwa [Flow.pos_one, sub_pos])
  have e : (Q.curve.κ v).real (posFlow.pos ⁻¹' Ioo (log p - 1 / 2) (log p + 1 / 2)) = u :=
    (Over.real_Ioo (p := p.rat) ⟨o.1, o.length⟩ ⟨one_half_pos, r.le⟩).trans ((log_mul_ord ..).trans o.level_one)
  rw [← e, ← integral_band_eq]
  refine ((crossTail_mono (isProfile_band n) (isProfile_band q) b.self.profile k.self.profile (fun z => ?_) fun z => ?_).trans (z v _ o.toIsLimit).le).antisymm
    (crossTail_nonneg (isProfile_band n) (isProfile_band q)) <;> rw [intervalSlab_apply] <;> split_ifs with m
  · have := l₁ z⁻¹ (inv_mem_inv.2 ⟨m.1.le, m.2.le⟩)
    grw [← m.2.le, Flow.adj, Flow.exp_inv, inv_inv, inv_inv] at this; exact le_of_mul_le_mul_left this.le (posFlow.exp_pos z)
  exacts [b.nonneg z, (l₂ z ⟨m.1.le, m.2.le⟩).le, k.nonneg z]

end OnOrbit

theorem excTo_sub_mem {ι : Type} [Finite ι] (X Y : L.Sub ι) (v) {a b : ℝ} (n : 0 ≤ a) (l : a ≤ b) :
    excessUpToDepth X Y v b - excessUpToDepth X Y v a ∈ Icc ((b - a) * excessAtDepth X Y v a) ((b - a) * excessAtDepth X Y v b) := by
  have m := monotone_excAt X Y v
  simp only [excTo_sub X Y v n l, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact ⟨intervalIntegral.integral_mono_on l (by simp) m.intervalIntegrable fun _ h => m h.1,
    intervalIntegral.integral_mono_on l m.intervalIntegrable (by simp) fun _ h => m h.2⟩

end RankTwoForms.Square
