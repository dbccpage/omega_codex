import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.PositiveThetaProfile
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.GraphOrders

namespace FormsAsCovers.Graph
open Grand Grand.𝔸 Grand.Chain Real Set FormsAsCovers.Tube NumberField GraphBandOrders MeasureTheory
open scoped SchwartzMap
noncomputable section
variable {n : ℕ} {c : Chain n} {σ : ℝ} {F G : 𝓢(Euc (Fin n), ℝ)} {ψ : ℝ → ℝ}
local notation "V" => Euc (Fin n)

namespace GraphBandOrders

def moved (F : 𝓢(V, ℝ)) (t : ℝ) (O : V ≃ₗᵢ[ℝ] V) : 𝓢(V, ℝ) := Entry.subst O.symm.toContinuousLinearEquiv (Entry.stretch (exp (t / n))⁻¹ F)

@[simp] theorem moved_apply (t O x) : moved F t O x = F (exp (t / n) • O.symm x) := by simp [moved, Entry.stretch_apply]

theorem theta_moved (t O O') : theta (moved F t O) σ O' = theta F (σ - t) (O'.trans O.symm) := by
  simp [theta, node, smul_smul, ← exp_add, add_div, sub_eq_add_neg]

variable [NeZero n]

theorem IsPair.moved (p : IsPair F G) (t O) : IsPair (moved F t O) ⇑(exp (-t) • moved G (-t) O) :=
  ((p.dilate (exp_pos (t / n))).turn O.symm).congr (by simp) (by simp [exp_div_pow, neg_div, exp_neg])

theorem gauge_moved (t O k) : (Test.cell (moved F t O) 0 1).gauge k ≤ exp (2 * k * |t|) * Schwartz.size k F := by
  have l := abs_le.1 ((abs_div t n).trans_le (div_le_self (abs_nonneg t) (mod_cast NeZero.one_le)))
  have one := one_le_exp (abs_nonneg t)
  have := (Schwartz.decays F k).linear (exp (t / n) • (O : V ≃ₗᵢ[ℝ] V).symm.toLinearIsometry.toContinuousLinearMap) one one
    (fun u => by grw [← l.2]; simp [norm_smul]) fun u => by
      grw [← neg_le.1 l.1]; simp [norm_smul, exp_neg]
  rw [← exp_add, ← exp_nat_mul, ← two_mul, mul_left_comm, ← mul_assoc] at this
  rw [Test.gauge, Test.level_cell_one, Nat.cast_one, one_pow, one_mul]
  exact (Test.seminorm_cell_le ..).trans (Schwartz.decays_iff.1 (funext (moved_apply t O) ▸ this))

theorem decay_moved (t O) : Test.decay (Test.cell (moved F t O) 0 1) ≤ Test.decay (Test.cell F 0 1) * exp (3 / 2 * max (-t) 0) := Test.decay_le fun x => by
  have w := Scalar.weight_pos x
  rw [Test.cell_apply _ _ one_ne_zero]; split_ifs; swap
  · rw [norm_zero]; positivity
  have := (Test.cell F 0 1).norm_le_decay (vec (exp (t / n) • O.symm (real x)) 0)
  rw [Test.cell_of_mem _ one_ne_zero (by simp), real_vec] at this
  grw [moved_apply, this, mul_assoc]; gcongr
  have one : (1 : ℝ) ≤ n := mod_cast NeZero.one_le
  obtain ⟨a, b⟩ := max_le_iff.1 (le_refl (max (-t) 0))
  generalize max (-t) 0 = m at a b
  have l : exp (-m / n) * (1 + ‖real x‖) ≤ 1 + exp (t / n) * ‖real x‖ := by
    rw [mul_one_add]; gcongr; exacts [exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simpa) (by simp)), neg_le.1 a]
  rw [Scalar.weight, real_vec, norm_smul, norm_eq_abs, abs_exp, O.symm.norm_map]
  refine (rpow_le_rpow_of_nonpos (by positivity) l (by linarith)).trans ?_
  rw [mul_rpow (by positivity) (by positivity), ← exp_mul, Scalar.weight]; gcongr exp ?_ * _
  field_simp; nlinarith

theorem IsPair.chebNorm (p : IsPair F G) : ∃ C ≥ 0, ∀ t O, (Test.cell (GraphBandOrders.moved F t O) 0 1).chebNorm ≤ C * (exp (|t| / 2) * (1 + exp (-t))) := by
  refine ⟨Test.decay (Test.cell F 0 1) + Test.decay (Test.cell G 0 1), by positivity, fun t O => ?_⟩
  have k (φ : Test (Fin n) ℝ) : Test.decay (Test.toComplex φ) ≤ Test.decay φ := Test.decay_le fun x => by simpa using φ.norm_le_decay x
  have l : exp (3 / 2 * max (-t) 0) ≤ exp (|t| / 2) * (1 + exp (-t)) ∧ exp (-t) * exp (3 / 2 * max t 0) ≤ exp (|t| / 2) * (1 + exp (-t)) := by
    simp only [mul_one_add, ← exp_add]
    obtain m | m := le_total t 0
    · constructor <;> exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.2 (by grind))
    · constructor <;> exact le_add_of_le_of_nonneg (exp_le_exp.2 (by grind)) (exp_pos _).le
  rw [Test.chebNorm, Test.level_cell_one, Nat.cast_one, one_pow, one_mul, Test.cheb_eq, Test.hat_eq,
    Test.transform_of_even ((p.moved t O).symm.mirror ▸ Test.mirror_neg _), (p.moved t O).mirror]
  grw [k, Test.cell_smul, map_smul_eq_mul, norm_eq_abs, abs_exp, decay_moved, decay_moved, neg_neg, mul_left_comm (exp (-t)), l.1, l.2, add_mul]

omit [NeZero n] in
theorem real_two (ξ : Fin n → 𝔸) : real ((2 : ℚ) • ξ) = (2 : ℝ) • real ξ := by rw [two_smul, two_smul, map_add]

omit [NeZero n] in
theorem Turns.double (h : Turns c) (l : ¬HasRealLine c.core) {ξ} (m : ξ ∈ perp c.core) :
    finite ((2 : ℚ) • ξ) ∈ 𝔸.lattice (Fin n) 1 ↔ finite ξ ∈ 𝔸.lattice (Fin n) 1 := by
  simp only [mem_lattice_one, mem_Zhat_iff]
  refine forall₃_congr fun i p k => ?_
  obtain rfl | o := eq_or_ne p 2
  · simp [h.perp_two l m]
  · simp [show ‖(2 : ℚ_[p])‖ = 1 from mod_cast Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes k.out Nat.prime_two).2 o)]

theorem Turns.seed_nonpos (h : Turns c) (z : c.z = 0) (z' : c.mirror.z ≠ 0) (e : ⇑F = seed) : c.G (Test.cell F 0 1) ≤ 0 := by
  have none (σ) : densityTime c σ = 0 := by_contra fun k => z' ((c.mirror_z_eq_zero (inTube_of_mem (densityTime_ne_zero.1 k).some_mem)).2 z)
  have zero {φ : Test (Fin n) ℝ} (a : ∀ x, real x = 0 → φ x = 0) (b : ∀ ξ ∈ perp c.core, Test.mirror φ ξ = 0) : c.G φ = 0 := by
    have m (t) : c.mass 1 t φ = 0 := (em (t ∈ c.times 1)).elim (fun T => integral_eq_zero_of_ae ((c.ae_mem_group 1 z t).mono fun x m =>
      a x (h.real_eq_zero z none (c.atomic_radius T) (c.group_of_mem T ▸ m)))) (c.mass_of_notMem 1 · φ)
    simp [c.G_eq (φ := φ) 1 0 (by simpa using b 0 (zero_mem _)), before, m, a, second_half_eq_zero b]
  have p : IsPair F seed := e ▸ isPair_seed
  by_cases l : HasRealLine c.core
  · exact (zero (fun x o => by simp [Test.cell_apply, o, e]) fun ξ m => by simp [p.mirror_apply, h.perp_real l m]).le
  have q := (isPair_gauss (d := n)).sub (isPair_gauss.dilate two_pos)
  obtain ⟨G, k⟩ := q.schwartz
  rw [← k] at q
  have two : (2⁻¹ : ℚ) ≠ 0 := by simp
  have := zero (φ := Test.cell F 0 1 - (2 ^ n : ℝ) • (shrink 2⁻¹ (Test.cell G 0 1) - Test.cell G 0 1))
    (fun x o => by simp [shrink_apply two, Test.cell_apply, o, e, k]) fun ξ m => by
      simp only [map_sub, Test.mirror.map_smul, mirror_shrink two, inv_inv, Test.sub_apply, Test.smul_apply, shrink_apply two_ne_zero, p.mirror_apply,
        q.mirror_apply, real_two]
      by_cases o : finite ξ ∈ 𝔸.lattice (Fin n) 1 <;> simp only [h.double l m, o] <;> simp [seed]
      field_simp; ring
  have a : c.mirror.anomaly 2 ≤ 0 := le_of_not_ge fun l => z' (by simp [Chain.z, l])
  simp only [map_sub, map_smul, c.G_shrink two, q.integral_cell, cell_zero, k, smul_zero, gauss_zero, anomaly_inv, sub_eq_zero] at this
  exact this.trans_le (smul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [inv_le_one_of_one_le₀ (one_le_pow₀ (n := n) (one_le_two (α := ℝ)))]))

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]

def IsPair.exponent (p : IsPair F G) (a : F 0 = 0) (b : G 0 = 0) (t : ℝ) (O : V ≃ₗᵢ[ℝ] V) : Exponent n :=
  squareFrame n • ⟨Test.cell (GraphBandOrders.moved F t O) 0 1, by simpa, by simpa [(p.moved t O).integral_cell]⟩

theorem IsPair.hasSum_val (p : IsPair F G) (a b t O) (f : c.IsFixed) (z : IsFinite c) :
    HasSum (fun σ => graph c σ * theta F (σ - t) ((angle (square c) σ).trans O.symm)) (c.val (p.exponent a b t O)) := by
  simpa only [theta_moved] using! hasSum_graph f z (p.moved t O) (by simpa) (by simpa)

theorem IsPair.gauge_le (p : IsPair F G) (a b) (k : ℕ) : ∃ C ≥ 0, ∀ t O, (p.exponent a b t O).gauge k ≤ C * exp (2 * k * |t|) := by
  obtain ⟨C, pos, l⟩ := Test.gauge_act_le (E := ℝ) (squareFrame n) k
  exact ⟨_, mul_nonneg pos.le (Schwartz.size_nonneg k F), fun t O => (l _).trans (by grw [gauge_moved]; linarith)⟩

end GraphBandOrders

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]
attribute [local instance] HasField.neZero

variable (n) in
def seedMap : 𝓢(V, ℝ) := isPair_seed.schwartz.choose

omit [HasField n] in
@[simp] theorem coe_seedMap : ⇑(seedMap n) = seed := isPair_seed.schwartz.choose_spec

variable (n) in
def thetaUnit (t : ℝ) : Exponent n := IsPair.exponent (F := seedMap n) (G := seedMap n) (by simpa using isPair_seed) (by simp) (by simp) t (.refl ..)

theorem hasSum_thetaUnit (f : c.IsFixed) (z : IsFinite c) (t) : HasSum (fun σ => graph c σ * profile n (σ - t)) (c.val (thetaUnit n t)) :=
  (IsPair.hasSum_val _ _ _ t _ f z).congr_fun (by simp [theta_seed])

theorem thetaUnit_nonpos (f : c.IsFixed) (z : c.z = 0 ∨ c.mirror.z = 0) (no : ¬IsFinite c) : c.val (thetaUnit n 0) ≤ 0 := by
  have p : IsPair (seedMap n) (seedMap n) := by simpa using isPair_seed
  have e : moved (seedMap n) 0 (.refl ..) = seedMap n := by ext; simp; rfl
  rw [show c.val (thetaUnit n 0) = (square c).G (Test.cell (seedMap n) 0 1) by simp [thetaUnit, IsPair.exponent, e, square, smul_G, p.integral_cell]]
  obtain z | z := z
  · exact (turns f).seed_nonpos (by simpa) (by simpa [IsFinite, z] using no) coe_seedMap
  · rw [← p.mirror, ← mirror_G]; exact (turns_mirror f).seed_nonpos (by simpa) (by simpa [IsFinite, z] using no) coe_seedMap

theorem IsChains.exists_cover {P : Type} [Limit.Divisors P] {c : P → Chain n} (k : IsChains c) (d : Continuous ψ) (s : HasCompactSupport ψ) :
    ∃ N ∈ Limit.units P, (∀ p, IsFinite (c p) → band (c p) ψ ≤ N p) ∧ ∀ p, (c p).z = 0 ∨ (c p).mirror.z = 0 → 0 < N p → IsFinite (c p) := by
  obtain ⟨C, pos, l⟩ := exists_le_profile (le_two n) d s
  refine ⟨_, Submodule.smul_mem _ C (k.unit (thetaUnit n 0)), fun p z => (le_abs_self _).trans <|
    tsum_of_norm_bounded (E := ℝ) ((hasSum_thetaUnit (k.fixed p) z 0).mul_left C) fun σ => ?_,
    fun p z l => by_contra fun no => l.not_ge (mul_nonpos_of_nonneg_of_nonpos pos (thetaUnit_nonpos (k.fixed p) z no))⟩
  rw [norm_mul, norm_of_nonneg (graph_nonneg ..), sub_zero, mul_left_comm]; exact mul_le_mul_of_nonneg_left (l σ) (graph_nonneg ..)

variable (n) in
theorem exists_theta : ∃ (Φ : ℝ → ℝ) (φ : ℝ → Exponent n) (C : ℝ), Continuous Φ ∧ (∀ σ, 0 < Φ σ ∧ Φ σ ≤ C * exp (-3 * |σ|)) ∧
    (∀ t, (φ t).val.chebNorm ≤ C * exp (|t| / 2) * (1 + exp (-t))) ∧
    ∀ t (c : Chain n), c.IsFixed → IsFinite c → HasSum (fun σ => graph c σ * Φ (σ - t)) (c.val (φ t)) := by
  obtain ⟨M, d⟩ := decays_profile n 3
  obtain ⟨A, a, p⟩ := (Operator.act (squareFrame n)).bound
  obtain ⟨B, b, q⟩ := IsPair.chebNorm (F := seedMap n) (G := seedMap n) (by simpa using isPair_seed)
  have := mul_nonneg a b
  refine ⟨_, thetaUnit n, M + A * B, d.continuous, fun σ => ⟨profile_pos (le_two n) σ, ?_⟩, fun t => (p _).trans ?_, fun t _ f z => hasSum_thetaUnit f z t⟩
  · grw [← this, add_zero]; exact (le_abs_self _).trans (d.abs_le σ)
  · grw [q, ← d.nonneg, zero_add, mul_assoc, mul_assoc]

end
end FormsAsCovers.Graph
