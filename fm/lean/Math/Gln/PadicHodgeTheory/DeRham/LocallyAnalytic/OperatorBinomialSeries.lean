import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Actions
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.BinomialLogarithm

noncomputable section

namespace DeRhamLocal.TaylorAux

open Filter Topology AnalyticAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [NormOneClass A] [IsUltrametricDist A]

theorem norm_pow_p_sub_one {a : A} {c : ℝ} (h : ‖a - 1‖ ≤ c) (one : c ≤ 1) :
    ‖a ^ p - 1‖ ≤ max (c ^ p) (𝐪 * c) := by
  have e := add_pow_prime_eq (Fact.out : p.Prime) (a - 1) 1
  rw [sub_add_cancel, one_pow, add_right_comm, mul_one, mul_assoc] at e
  rw [e, add_sub_cancel_right]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ((norm_pow_le _ _).trans (by gcongr)) ?_)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul, Padic.norm_p]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans h))
    q_pos.le
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
  rw [one_pow, mul_one]
  exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (h.trans one)))
    (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one A _))

theorem norm_pow_pow_sub_one (m : ℕ) : ∀ {a : A}, ‖a - 1‖ ≤ 𝐪 ^ (𝐪 ^ m) → ‖a ^ p ^ (m + 1) - 1‖ ≤ 𝐪 ^ 2 := by
  have hq := q_pos (p := p)
  have hq1 := (q_lt (p := p)).le
  induction m with
  | zero =>
    intro a h
    rw [pow_zero, Real.rpow_one] at h
    rw [zero_add, pow_one]
    exact (norm_pow_p_sub_one h hq1).trans
      (max_le (pow_le_pow_of_le_one hq.le hq1 (Fact.out : p.Prime).two_le) (sq _).ge)
  | succ m ih =>
    intro a h
    have h1 : 𝐪 ^ (𝐪 ^ (m + 1)) ≤ 1 := Real.rpow_le_one hq.le hq1 (by positivity)
    have hp : (p : ℝ) ≠ 0 := (inv_pos.1 hq).ne'
    rw [pow_succ', pow_mul]
    refine ih ((norm_pow_p_sub_one h h1).trans (max_le (le_of_eq ?_) ?_))
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, pow_succ, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    · refine (mul_le_of_le_one_right hq.le h1).trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge hq hq1 (pow_le_one₀ (n := m) hq.le hq1)
      rwa [Real.rpow_one] at this

variable [CompleteSpace A]

theorem F_log_eq {a : A} (ha : ‖a - 1‖ ≤ 𝐪 ^ 2) {u : ℚ_[p]} (hu : ‖u - 1‖ ≤ 𝐪 ^ 2) (ne : u ≠ 1) {M : ℝ}
    (one : 1 ≤ M) (h : ‖(padicBanachLog p u)⁻¹ • padicBanachLog p a‖ ≤ M) (n : ℕ) (hn : p * M * ‖u ^ n - 1‖ ≤ 𝐪 ^ 2) :
    F ((padicBanachLog p u)⁻¹ • padicBanachLog p a) (u ^ n - 1) = a ^ n := by
  have hl : padicBanachLog p u ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_padicBanachLog hu, norm_ne_zero_iff]
    exact sub_ne_zero.2 ne
  have hn' := hn.trans_lt q_sq_lt
  have := norm_padicBanachLog_sub (p := p) ((norm_F_sub_one one h hn').trans hn)
    ((norm_pow_sub_one_le (ha.trans q_sq_lt.le) n).trans ha)
  rw [padicLog_binomialSeries one h hn', padicBanachLog_pow (hu.trans_lt q_sq_lt), padicBanachLog_pow (ha.trans_lt q_sq_lt), smul_smul, mul_assoc,
    mul_inv_cancel₀ hl, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)
end

theorem map_bn' {A B : Type} [CommRing A] [Algebra ℚ_[p] A] [Ring B] [Algebra ℚ_[p] B] (φ : A →+* B)
    (lin : ∀ (c : ℚ_[p]) x, φ (c • x) = c • φ x) (x : A) (i : ℕ) : φ (bn p x i) = bin p (φ x) i := by
  induction i with
  | zero => simp [binomial_zero_right, bin]
  | succ i ih => simp [binomial_succ_eq_smul_sub_mul, bin, lin, ih]

theorem cyclotomicCharSubOne_pow₂ (γ : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) : cyclotomicCharSubOne (γ ^ n) = (cyclotomicCharSubOne γ + 1) ^ n - 1 := by
  simp [cyclotomicCharSubOne]

theorem norm_cyclotomicCharSubOne_pow {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (two : 2 ≤ k) (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (j : ℕ) :
    ‖cyclotomicCharSubOne (γ ^ p ^ j)‖ = 𝐪 ^ (k + j) := by
  have hu : ‖cyclotomicCharSubOne γ + 1 - 1‖ ≤ 𝐪 ^ 2 := by
    rw [add_sub_cancel_right, hγ]; exact pow_le_pow_of_le_one q_pos.le q_lt.le two
  rw [cyclotomicCharSubOne_pow₂, ← norm_padicBanachLog (p := p) ((norm_pow_sub_one_le (hu.trans q_sq_lt.le) _).trans hu),
    padicBanachLog_pow (hu.trans_lt q_sq_lt), norm_mul, norm_padicBanachLog hu, add_sub_cancel_right, hγ, Nat.cast_pow, norm_pow,
    Padic.norm_p, pow_add, mul_comm]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]

theorem ultra_end' [IsUltrametricDist W] : IsUltrametricDist (W →L[ℚ_[p]] W) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (IsUltrametricDist.norm_add_le_max (f v) (g v)).trans (max_le ?_ ?_)
  · exact (f.le_opNorm v).trans (by gcongr; exact le_max_left _ _)
  · exact (g.le_opNorm v).trans (by gcongr; exact le_max_right _ _)

theorem nabla_bound_of_algebra {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [NormOneClass A]
    [IsUltrametricDist A] [CompleteSpace A] (φ : A →+* Module.End ℚ_[p] W)
    (lin : ∀ (c : ℚ_[p]) x, φ (c • x) = c • φ x) (bd : ∀ x v, ‖φ x v‖ ≤ ‖x‖ * ‖v‖)
    (act : PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] W) (ker : ∀ h ∈ (chi p).ker, act h = 1) (cont : ∀ v, Continuous fun g => act g v)
    {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (two : 2 ≤ k + 1) (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ (k + 1)) {a : A} (ha : ‖a - 1‖ ≤ 𝐪 ^ 2)
    (eq : φ a = act γ) :
    ∃ N : Module.End ℚ_[p] W, (∀ i v, ‖bin p N i v‖ ≤ (p : ℝ) ^ ((k + 2) * i) * ‖v‖) ∧
      ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (k + 3) → ∀ v, HasSum (fun i => cyclotomicCharSubOne g ^ i • bin p N i v) (act g v) := by
  have hq := q_pos (p := p)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have k2 : 𝐪 ^ (k + 1) ≤ 𝐪 ^ 2 := pow_le_pow_of_le_one hq.le q_lt.le two
  have hu : ‖cyclotomicCharSubOne γ + 1 - 1‖ ≤ 𝐪 ^ 2 := by simpa only [add_sub_cancel_right, hγ] using k2
  have one : 1 ≤ (p : ℝ) ^ k := one_le_pow₀ hp
  have hM : ‖(padicBanachLog p (cyclotomicCharSubOne γ + 1))⁻¹ • padicBanachLog p a‖ ≤ (p : ℝ) ^ k := by
    rw [norm_smul, norm_inv, norm_padicBanachLog hu, norm_padicBanachLog ha, add_sub_cancel_right, hγ]
    calc _ ≤ (𝐪 ^ (k + 1))⁻¹ * 𝐪 ^ 1 :=
          mul_le_mul_of_nonneg_left (ha.trans (pow_le_pow_of_le_one hq.le q_lt.le one_le_two)) (by positivity)
      _ = _ := by rw [inv_pow, inv_inv]; field_simp; ring
  have hN := F_log_eq (p := p) ha hu (fun e => by
      rw [add_eq_right.1 e, norm_zero] at hγ
      exact (pow_pos hq _).ne hγ) one hM
  generalize (padicBanachLog p (cyclotomicCharSubOne γ + 1))⁻¹ • padicBanachLog p a = N at hM hN
  have pos : 0 < 𝐪 ^ (k + 3) := pow_pos hq _
  have hδ : p * (p : ℝ) ^ k * 𝐪 ^ (k + 3) = 𝐪 ^ 2 := by rw [inv_pow, inv_pow]; field_simp; ring
  have δk : 𝐪 ^ (k + 3) ≤ 𝐪 ^ (k + 1) := pow_le_pow_of_le_one hq.le q_lt.le (by omega)
  refine ⟨φ N, fun i v => ?_, fun g hg v => ?_⟩
  · rw [← map_bn' φ lin]
    refine (bd _ _).trans (mul_le_mul_of_nonneg_right ((norm_binomial_le₂ one hM i).trans ?_) (norm_nonneg _))
    rw [← pow_succ', ← pow_mul]
    exact pow_le_pow_right₀ hp (Nat.mul_le_mul_right _ (by omega))
  generalize 𝐪 ^ (k + 3) = δ at *
  generalize (p : ℝ) ^ k = M at *
  have lt : p * M * δ < 1 := hδ ▸ q_sq_lt
  let ev : A →+ W := ⟨⟨fun x => φ x v, by simp⟩, by simp⟩
  have cev : Continuous ev := AddMonoidHomClass.continuous_of_bound ev ‖v‖ fun x => (bd x v).trans_eq (mul_comm _ _)
  have s := (summable_F one hM (x := cyclotomicCharSubOne g) (lt_of_le_of_lt (by gcongr) lt)).hasSum.map ev cev
  have key : ev (F N (cyclotomicCharSubOne g)) = act g v := by
    refine eq_of_forall_dist_le fun η hη => ?_
    obtain ⟨δ₁, p₁, h₁⟩ := exists_near_of_chi (cont v) (fun g g' e => by
      have : act (g'⁻¹ * g) = 1 := ker _ (by simp [MonoidHom.mem_ker, e])
      rw [← mul_inv_cancel_left g' g, map_mul, this, mul_one]) (half_pos hη)
    obtain ⟨δ₂, p₂, h₂⟩ := Metric.continuousOn_iff.1
      (cev.comp_continuousOn (continuousOn_F one hM pos.le lt)) (cyclotomicCharSubOne g) hg _ (half_pos hη)
    obtain ⟨n, hn⟩ := exists_pow_near two hγ (hg.trans δk) (lt_min pos (lt_min p₁ (half_pos p₂)))
    simp only [le_min_iff] at hn
    have hn' : ‖cyclotomicCharSubOne (γ ^ n)‖ ≤ δ := by
      have := IsUltrametricDist.norm_add_le_max (cyclotomicCharSubOne (γ ^ n) - cyclotomicCharSubOne g) (cyclotomicCharSubOne g)
      rw [sub_add_cancel] at this
      exact this.trans (max_le hn.1 hg)
    have e : ev (F N (cyclotomicCharSubOne (γ ^ n))) = act (γ ^ n) v := by
      have := hN n (by
        rw [← cyclotomicCharSubOne_pow₂]
        exact le_trans (by gcongr) hδ.le)
      rw [cyclotomicCharSubOne_pow₂, this, map_pow act, ← eq, ← map_pow φ]
      rfl
    have d₁ := h₁ _ _ hn.2.1
    have d₂ := h₂ _ hn' (by rw [dist_eq_norm]; linarith [hn.2.2])
    simp only [Function.comp, e] at d₂
    linarith [dist_triangle_left (ev (F N (cyclotomicCharSubOne g))) (act g v) (act (γ ^ n) v)]
  rw [← F, key] at s
  convert s using 2 with i
  change _ = φ _ v
  rw [lin, map_bn' φ lin, LinearMap.smul_apply]

theorem nabla_bound [CompleteSpace W] [IsUltrametricDist W] (act : PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] W)
    (ker : ∀ h ∈ (chi p).ker, act h = 1) (cont : ∀ v, Continuous fun g => act g v) {γ : PadicAbsoluteGaloisGroup₃ p} {k m : ℕ}
    (two : 2 ≤ k) (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (small : ∀ v, ‖act γ v - v‖ ≤ 𝐪 ^ (𝐪 ^ m) * ‖v‖) :
    ∃ N : Module.End ℚ_[p] W, (∀ i v, ‖bin p N i v‖ ≤ (p : ℝ) ^ ((k + m + 2) * i) * ‖v‖) ∧
      ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (k + m + 3) → ∀ v, HasSum (fun i => cyclotomicCharSubOne g ^ i • bin p N i v) (act g v) := by
  rcases subsingleton_or_nontrivial W with triv | nontriv
  · refine ⟨0, fun i v => ?_, fun g _ v => ?_⟩
    · exact (norm_of_subsingleton _).trans_le (by positivity)
    · convert hasSum_zero using 1
  let b : W →L[ℚ_[p]] W := (act γ - 1).mkContinuous (𝐪 ^ (𝐪 ^ m)) small
  have hb : ‖b‖ ≤ 𝐪 ^ (𝐪 ^ m) := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have := ultra_end' (p := p) (W := W)
  let E := Algebra.elemental ℚ_[p] b
  let : NormedCommRing E := { (inferInstance : NormedRing E) with
    mul_comm := (inferInstance : IsMulCommutative (Algebra.elemental ℚ_[p] b)).is_comm.comm }
  have : NontrivialTopology W := inferInstance
  have : NormOneClass E := ⟨ContinuousLinearMap.norm_id⟩
  have : CompleteSpace E := (Algebra.elemental.isClosed ℚ_[p] b).completeSpace_coe
  refine nabla_bound_of_algebra (A := E) (ContinuousLinearMap.toLinearMapRingHom.comp E.val.toRingHom)
    (fun _ _ => rfl) (fun x v => x.1.le_opNorm v) act ker cont (by omega) (norm_cyclotomicCharSubOne_pow two hγ (m + 1))
    (a := (⟨b, Algebra.elemental.self_mem _ _⟩ + 1) ^ p ^ (m + 1))
    (norm_pow_pow_sub_one m (by rw [add_sub_cancel_right]; exact hb)) ?_
  rw [map_pow, map_pow]
  congr 1
  exact sub_add_cancel (act γ) 1

end DeRhamLocal.TaylorAux
