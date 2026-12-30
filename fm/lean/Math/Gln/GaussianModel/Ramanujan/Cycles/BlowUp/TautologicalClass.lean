import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.FibreDegree

noncomputable section
namespace RamanujanBound.Variety.Blow
open Function Test Covering Filter
variable {k : Type} [Field k] [IsGround k] {p : ℕ} [CharP k p] [Fact p.Prime] {Y F : Variety k} [Y.Projective] [F.Projective] [Y.Integral]
  [F.Integral] {Γ : Type} [Group Γ] {Z : Y.Covering Γ} {E : F.Covering Γ} [Z.Smooth] [E.Smooth]

local notation "𝟏" => Representation.trivial ℂ Γ ℂ

theorem eventually_pos (d : ℕ) (c : ℕ → ℚ) (h : 0 < c d) : ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ε ≤ ∑ i ∈ .range (d + 1), c i * n ^ i := by
  induction d generalizing c with
  | zero => exact ⟨_, h, by simp⟩
  | succ d ih =>
    obtain ⟨ε, p, e⟩ := ih (fun i => c (i + 1)) h
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [e, (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop (1 - c 0)] with n a b
    rw [Finset.sum_range_succ']
    simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right a n.cast_nonneg]

variable (q : E.Hom Z) (fl : q.FlatOn .univ) (co : q.Conical) {f : F.G} (deg : ∀ g, ∃ a, ∃ n : ℤ, q.deg a + n • f = g) {e : ℕ}
  (d : F.dim = Y.dim + e) (z : Y.generic ∈ Z.Z) (h : Y.G)
include p fl co deg d z

theorem exists_polynomial {α : E.Test 𝟏} (b : α ∈ E.below 𝟏 (e + 2)) (dY : Y.dim = e + 1) : ∃ P : Polynomial ℂ, P.natDegree ≤ e + 1 ∧
    (chern (q.deg h) ^ (e + 1) : Module.End ℂ _) α = P.coeff (e + 1) • (chern f ^ e : Module.End ℂ _) (q.pull (Z.point 𝟏 Y.generic 1)) ∧
    ∀ n : ℕ, ∃ δ r, α = chern (q.deg (n • h) - f) r + q.pull δ ∧ chern (n • h) δ = P.eval (n : ℂ) • Z.point 𝟏 Y.generic 1 := by
  have m := q.below_le_of_conical fl co deg d (n := 2)
    (H := .span ℂ {t | ∃ i, ∃ a ∈ Z.below 𝟏 (i + 2), (chern f ^ i : Module.End ℂ _) (q.pull a) = t})
    (fun i a m => Submodule.subset_span ⟨i, a, m, rfl⟩) b
  clear b
  induction m using Submodule.span_induction with
  | zero => exact ⟨0, by simp, by simp, fun n => ⟨0, 0, by simp⟩⟩
  | add s t _ _ a b =>
    obtain ⟨P, l, a, b'⟩ := a
    obtain ⟨Q, l', a', b⟩ := b
    refine ⟨P + Q, Polynomial.natDegree_add_le_of_degree_le l l', by rw [map_add, a, a', Polynomial.coeff_add, add_smul], fun n => ?_⟩
    obtain ⟨δ, r, rfl, c⟩ := b' n
    obtain ⟨δ', r', rfl, c'⟩ := b n
    exact ⟨δ + δ', r + r', by rw [map_add, map_add]; abel, by rw [map_add, c, c', Polynomial.eval_add, add_smul]⟩
  | smul c t _ a =>
    obtain ⟨P, l, a, b⟩ := a
    refine ⟨c • P, (P.natDegree_smul_le c).trans l, by rw [map_smul, a, Polynomial.coeff_smul, smul_assoc], fun n => ?_⟩
    obtain ⟨δ, r, rfl, u⟩ := b n
    exact ⟨c • δ, c • r, by rw [LinearMap.map_smul, LinearMap.map_smul, smul_add], by rw [map_smul, u, Polynomial.eval_smul, smul_assoc]⟩
  | mem t m =>
    obtain ⟨i, a, m, rfl⟩ := m
    have sub (g : Y.G) : ∃ r, (chern f ^ i : Module.End ℂ _) (q.pull a) = chern (q.deg g - f) r + q.pull ((chern g ^ i : Module.End ℂ _) a) := by
      obtain ⟨u, e⟩ := (commute (C := E) (ρ := 𝟏) (q.deg g) f).sub_dvd_pow_sub_pow i
      exact ⟨-u (q.pull a), by rw [map_neg, chern_sub, ← Module.End.mul_apply, ← e, map_pow _ (q.pull_chern · g)]; simp⟩
    suffices ∃ c : ℂ, (e < i → c = 0) ∧ (chern h ^ (i + 1) : Module.End ℂ _) a = c • Z.point 𝟏 Y.generic 1 by
      obtain ⟨c, zero, hc⟩ := this
      refine ⟨.monomial (i + 1) c, ?_, ?_, fun n => ⟨_, _, (sub _).choose_spec, ?_⟩⟩
      · obtain l | l := lt_or_ge e i
        exacts [by simp [zero l], (Polynomial.natDegree_monomial_le _).trans (by omega)]
      · rw [← Module.End.mul_apply, ((commute ..).pow_pow ..).eq, Module.End.mul_apply, ← map_pow _ (q.pull_chern · h), Polynomial.coeff_monomial]
        obtain l | rfl | l := lt_trichotomy i e
        · rw [ite_eq_right (by omega), pow_eq_zero h m (by omega)]; simp
        · rw [ite_eq_left rfl, hc, map_smul, map_smul]
        · rw [ite_eq_right (by omega), zero_smul]
          exact pow_eq_zero f (q.pull_mem_below (j := i) (pow_mem_below (j := 1) h ((below_eq_top Y.dim.lt_succ_self).ge trivial) (by omega))
            (by omega)) le_rfl
      · rw [← Module.End.mul_apply, ← pow_succ', chern_nsmul, smul_pow, LinearMap.smul_apply, hc, smul_smul, Polynomial.eval_monomial, mul_comm]
    obtain l | l := lt_or_ge e i
    · exact ⟨0, fun _ => rfl, by rw [chern_pow_eq_zero h (by omega)]; simp⟩
    · exact (exists_smul z (pow_mem_below h m (by omega))).imp fun c e => ⟨by omega, e⟩

theorem eventually_expands [q.Linear] (s : Surjective q.pt) (dY : Y.dim = e + 1) {g : Y.G} (a : F.Ample (q.deg g - f)) {α : E.Test 𝟏}
    (b : α ∈ E.below 𝟏 (e + 2)) (pos : ∃ n : ℕ, 0 < n ∧ total ((chern (q.deg h) ^ (e + 1) : Module.End ℂ _) α) = n) {t : Z.Test 𝟏}
    (ht : t ∈ Z.below 𝟏 1) {φ : ℂ →ₗ[ℚ] ℚ} (one : φ 1 = 1) : ∀ᶠ n : ℕ in atTop, ∃ ν δ r, 0 < (-1) ^ e * φ ν ∧
      α = chern (q.deg (n • h) - f) r + q.pull δ ∧ chern (n • h) δ = t + Z.point 𝟏 Y.generic ν := by
  obtain ⟨P, l, lead, all⟩ := exists_polynomial q fl co deg d z h b dY
  obtain ⟨c, rfl⟩ := exists_smul z ht
  obtain ⟨N, pN, hN⟩ := pos
  obtain ⟨y, le, max⟩ := Y.generic.exists_isMax
  obtain ⟨K, pK, hK⟩ := total_pull q d a (mem_Z_of_le z le) max (s y) (fl.mono (Set.subset_univ _))
  have (i : ℕ) : (chern (q.deg g - f) ^ i : Module.End ℂ _) (q.pull (Z.point 𝟏 y 1)) =
      (-1 : ℂ) ^ i • (chern f ^ i : Module.End ℂ _) (q.pull (Z.point 𝟏 Y.generic 1)) := by
    induction i with
    | zero => simp [← point_of_le (ρ := 𝟏) z le]
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, ← Module.End.mul_apply, ((commute ..).pow_right _).eq]
      simp [chern_sub, ← q.pull_chern, pow_succ]
  rw [this, map_smul, smul_eq_mul] at hK
  rw [lead, map_smul, smul_eq_mul] at hN
  have : (P - .C c).coeff (e + 1) = ((-1) ^ e * N / K : ℚ) • (1 : ℂ) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero, Rat.smul_one_eq_cast]
    push_cast
    rw [eq_div_iff (mod_cast pK.ne'), ← hN, ← hK]; ring
  obtain ⟨ε, pε, ev⟩ := eventually_pos (e + 1) (fun i => (-1) ^ e * φ ((P - .C c).coeff i)) (by
    rw [this, map_smul, one, smul_eq_mul, mul_one, mul_div_assoc, ← mul_assoc, ← mul_pow]; norm_num; positivity)
  filter_upwards [ev] with n hn
  obtain ⟨δ, r, u, v⟩ := all n
  refine ⟨(P - .C c).eval (n : ℂ), δ, r, pε.trans_le (hn.trans_eq ?_), u, by simp [v, ← map_smul]⟩
  rw [Polynomial.eval_eq_sum_range' (n := e + 2) (by rw [Polynomial.natDegree_sub_C]; omega), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul', ← nsmul_eq_mul', map_nsmul]

end RamanujanBound.Variety.Blow
