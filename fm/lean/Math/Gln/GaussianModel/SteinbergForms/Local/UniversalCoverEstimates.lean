import Gln.GaussianModel.SteinbergForms.Local.Nullstellensatz
import Gln.GaussianModel.SteinbergForms.Local.TorusColumns

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology IsUltrametricDist
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {K ι : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] [Fintype ι] {x : Roots K} {a b c : ℚ_[ℓ]} {R ε : ℝ} {n : ℕ}

theorem p_ne : (ℓ : ℚ_[ℓ]) ≠ 0 := NeZero.ne _

omit [InC K] in
variable (K) in
theorem norm_p : ‖(ℓ : K)‖ = (ℓ : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[ℓ] K), norm_algebraMap', Padic.norm_p]

variable (K) in
theorem exists_norm_btwn {a b : ℝ} (p : 0 < a) (l : a < b) : ∃ c : K, a < ‖c‖ ∧ ‖c‖ < b := by
  obtain ⟨q, h, k⟩ := exists_rat_btwn (Real.logb_lt_logb one_lt_p p l)
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq ((ℓ : K)⁻¹ ^ q.num) q.pos
  have : ‖c‖ = (ℓ : ℝ) ^ (q : ℝ) := (pow_left_inj₀ (norm_nonneg _) (by positivity) q.den_nz).1 <| by
    rw [← norm_pow, e, norm_zpow, norm_inv, norm_p, inv_inv, ← Real.rpow_mul_natCast p_pos.le, ← Real.rpow_intCast]
    congr 1; exact_mod_cast q.mul_den_eq_num.symm
  exact ⟨c, this ▸ ⟨(Real.logb_lt_iff_lt_rpow one_lt_p p).1 h, (Real.lt_logb_iff_rpow_lt one_lt_p (p.trans l)).1 k⟩⟩

theorem tendsto_rpow_neg : Tendsto (fun s : ℝ => (ℓ : ℝ) ^ (-s)) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one _ one_lt_p).comp tendsto_neg_atTop_atBot

@[simp] theorem p_rpow_le {s t : ℝ} : (ℓ : ℝ) ^ s ≤ (ℓ : ℝ) ^ t ↔ s ≤ t := Real.rpow_le_rpow_left_iff one_lt_p
theorem p_rpow_pos (s : ℝ) : 0 < (ℓ : ℝ) ^ s := Real.rpow_pos_of_pos p_pos s

theorem exists_le_rpow (M : ℝ) : ∀ᶠ C : ℝ in atTop, ∀ s, M * (ℓ : ℝ) ^ (-(s + C)) ≤ (ℓ : ℝ) ^ (-s) := by
  filter_upwards [(tendsto_rpow_neg.const_mul M).eventually_le_const (u := 1) (by simp)] with C h s
  grw [neg_add_rev, Real.rpow_add p_pos, ← mul_assoc, h, one_mul]

theorem smul_le (h : ‖c‖ ≤ 1) (x : Roots K) : ‖c • x‖ ≤ ‖x‖ := by
  obtain rfl | z := eq_or_ne c 0
  · simp
  · rw [Roots.norm_smul z]; exact Real.rpow_le_self_of_le_one (norm_nonneg _) x.norm_lt_one.le ((one_le_inv₀ (norm_pos_iff.2 z)).2 h)

theorem norm_pow_smul (k : ℕ) (x : Roots K) : ‖(ℓ : ℚ_[ℓ]) ^ k • x‖ = ‖x‖ ^ ℓ ^ k := by
  rw [Roots.norm_smul (pow_ne_zero _ p_ne), ← Real.rpow_natCast]; simp

theorem norm_root_pow (k : ℕ) (x : Roots K) : ‖(ℓ : ℚ_[ℓ])⁻¹ ^ k • x‖ ^ ℓ ^ k = ‖x‖ := by
  rw [← norm_pow_smul, inv_pow, smul_inv_smul₀ (pow_ne_zero _ p_ne)]

theorem tendsto_smul (c : ℚ_[ℓ]) : Tendsto (fun x : Roots K => c • x) (𝓝 0) (𝓝 0) := by
  obtain rfl | z := eq_or_ne c 0
  · simp
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [Roots.norm_smul z]
  exact tendsto_norm_zero.rpow_const_nhds_zero (by positivity)

instance : ContinuousConstSMul ℚ_[ℓ] (Roots K) :=
  ⟨fun c => continuous_of_tendsto_nhds_zero (DistribSMul.toAddMonoidHom (Roots K) c) (tendsto_smul c)⟩

theorem sum_le {E α : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {s : Finset α} {f : α → E} (p : 0 ≤ R) (h : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ‖∑ i ∈ s, f i‖ ≤ R := norm_sum_le_of_forall_le_of_nonneg p h

theorem pow_sub_one_le {w : K} (h : ‖w‖ ≤ 1) (k : ℕ) : ‖w ^ k - 1‖ ≤ ‖w - 1‖ := by
  grw [← geom_sum_mul, norm_mul, sum_le zero_le_one fun i _ => by grw [norm_pow, h, one_pow], one_mul]

theorem apply_le (x : Roots K) (h : ‖a‖ ≤ ‖b‖) : ‖x a - 1‖ ≤ ‖x b - 1‖ := by
  obtain rfl | z := eq_or_ne b 0
  · simp_all
  have (c : ℤ_[ℓ]) : ‖x (c * b) - 1‖ ≤ ‖x b - 1‖ := PadicInt.denseRange_natCast.induction_on c
    (isClosed_le ((x.continuous.comp (continuous_subtype_val.mul continuous_const)).sub continuous_const).norm continuous_const)
    fun k => by simpa [apply_nat_mul] using pow_sub_one_le (x.norm_apply b).le k
  simpa [z] using this ⟨a / b, by simpa using div_le_one_of_le₀ h (norm_nonneg _)⟩

theorem apply_le_iff (h : (ℓ : ℝ)⁻¹ ≤ R) : ‖x a - 1‖ ≤ R ↔ ‖a • x‖ ≤ R := by simpa [h] using congr($((a • x).max_norm) ≤ R)

theorem norm_sub_apply (x y : Roots K) (a) : ‖(x - y) a - 1‖ = ‖x a - y a‖ := by simp [div_sub_one]

theorem apply_p_le (h : ‖x a - 1‖ ≤ (ℓ : ℝ)⁻¹) (k : ℕ) : ‖x (ℓ ^ k * a) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ k * ‖x a - 1‖ := by
  induction k with
  | zero => simp
  | succ k i =>
    grw [pow_succ', pow_succ', mul_assoc, mul_assoc, apply_nat_mul, ← geom_sum_mul, norm_mul, ← i]
    gcongr
    rw [← sub_add_cancel (∑ _ ∈ _, _) (∑ _ ∈ Finset.range ℓ, (1 : K)), ← Finset.sum_sub_distrib]
    exact add_le (sum_le inv_p_pos.le fun _ _ => by grw [pow_sub_one_le (by simp), i, h]; nth_grw 1 [inv_p_lt.le]; simp) (by simp [norm_p])

theorem norm_log_eq (h : ‖x a - 1‖ < (ℓ : ℝ)⁻¹) : ‖a‖ * ‖log x‖ = ‖x a - 1‖ := by
  have := norm_log_sub_le (x := a • x) (by simpa)
  rw [Roots.smul_apply, mul_one, map_smul] at this
  rw [← _root_.norm_smul]
  obtain z | z := eq_or_ne (x a - 1) 0
  · simp_all
  refine norm_eq_of_near (this.trans_lt ?_)
  rw [sq, ← mul_assoc]; exact mul_lt_of_lt_one_left (norm_pos_iff.2 z) (by rwa [← lt_inv_mul_iff₀ p_pos, mul_one])

theorem tendsto_pow_pow (p : 0 ≤ R) (l : R < 1) : Tendsto (fun k : ℕ => R ^ ℓ ^ k) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one p l).comp (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : Nat.Prime ℓ).one_lt)

variable (K)

theorem eventually_smul_le (l : R < 1) (p : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ x : Roots K, ‖x‖ ≤ R → ‖(ℓ : ℚ_[ℓ]) ^ k • x‖ ≤ ε := by
  filter_upwards [(tendsto_pow_pow (le_max_right R 0) (by simpa)).eventually_le_const p] with k h x o
  grw [norm_pow_smul, ← h, ← le_max_left, ← o]; exact (norm_nonneg _).trans o

theorem eventually_small (p : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ x : Roots K, ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ≤ (ℓ : ℝ)⁻¹ → ‖x‖ ≤ ε := by
  filter_upwards [eventually_smul_le K inv_p_lt p] with k h x l
  simpa only [norm_pow_smul, norm_root_pow] using h _ ((apply_le_iff le_rfl).1 l)

theorem tendsto_value (a : ℚ_[ℓ]) : Tendsto (fun x : Roots K => ‖x a - 1‖) (𝓝 0) (𝓝 0) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one p inv_p_lt
  filter_upwards [(tendsto_norm_zero.comp (tendsto_smul (K := K) (((ℓ : ℚ_[ℓ]) ^ k)⁻¹ * a))).eventually_le_const inv_p_pos] with x h
  have := (apply_p_le ((apply_le_iff (x := x) (a := ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ * a) le_rfl).2 h) k).trans
    (mul_le_of_le_one_right (pow_pos inv_p_pos k).le (x.norm_apply_sub_one_lt _).le)
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ p_ne)] at this
  simpa using this.trans_lt l

theorem tendsto_log_zero : Tendsto (fun x : Roots K => ‖log x‖) (𝓝 0) (𝓝 0) := (tendsto_value K 1).congr' <|
  ((tendsto_value K 1).eventually_lt_const inv_p_pos).mono fun _ h => by simp [← norm_log_eq h]

theorem exists_near_log (l : R < 1) (p : 0 < ε) : ∃ a : ℕ, ∀ x : Roots K, ‖x‖ ≤ R → ‖(a : ℚ_[ℓ])⁻¹ • (x a - 1) - log x‖ ≤ ε := by
  obtain ⟨j, h⟩ := (eventually_smul_le K l inv_p_pos).exists
  have q := p_pos
  obtain ⟨k, o⟩ := exists_pow_lt_of_lt_one (show 0 < ε * (ℓ : ℝ)⁻¹ ^ j by positivity) inv_p_lt
  set a : ℚ_[ℓ] := ℓ ^ (k + 1) * ℓ ^ j
  have z : a ≠ 0 := by simp [a, NeZero.ne]
  refine ⟨ℓ ^ (k + 1) * ℓ ^ j, fun x m => ?_⟩
  rw [show ((ℓ ^ (k + 1) * ℓ ^ j : ℕ) : ℚ_[ℓ]) = a by simp [a]]
  have i : ‖x a - 1‖ < (ℓ : ℝ)⁻¹ ^ (k + 1) :=
    (apply_p_le ((apply_le_iff le_rfl).2 (h x m)) _).trans_lt (mul_lt_of_lt_one_right (by positivity) (x.norm_apply_sub_one_lt _))
  have := norm_log_sub_le (x := a • x) (by simpa using i.trans_le (pow_le_of_le_one inv_p_pos.le inv_p_lt.le (by simp)))
  rw [Roots.smul_apply, mul_one, map_smul, norm_sub_rev] at this
  grw [← inv_smul_smul₀ z (log x), ← smul_sub, _root_.norm_smul, this, i, ← ((div_lt_iff₀ (by positivity)).2 o).le]
  apply le_of_eq; simp only [a, norm_inv, norm_mul, norm_pow, Padic.norm_p, inv_pow]; field_simp; ring

theorem exists_log_le (l : R < 1) : ∃ B > 0, ∀ x : Roots K, ‖x‖ ≤ R → ‖log x‖ ≤ B := by
  obtain ⟨a, h⟩ := exists_near_log K l one_pos
  generalize (a : ℚ_[ℓ]) = a at h
  refine ⟨‖a⁻¹‖ + 1, by positivity, fun x m => ?_⟩
  grw [norm_le_insert (a⁻¹ • (x a - 1)), h x m, _root_.norm_smul, (x.norm_apply_sub_one_lt a).le, mul_one]

theorem eventually_smul_bdd (l : R < 1) (c : ℚ_[ℓ]) : ∀ᶠ Q in 𝓝[<] 1, ∀ x : Roots K, ‖x‖ ≤ R → ‖c • x‖ ≤ Q := by
  obtain rfl | z := eq_or_ne c 0
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with Q m; simp [m.1.le]
  filter_upwards [Ioo_mem_nhdsLT (Real.rpow_lt_one (le_max_right R 0) (by simpa) (show 0 < ‖c‖⁻¹ by positivity))] with Q m x h
  grw [Roots.norm_smul z, ← m.1.le]; gcongr; exact le_max_of_le_left h

variable {K}

theorem exists_torsion (k : ℕ) (l : ‖x 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ k * ((ℓ : ℝ)⁻¹ / 2)) :
    ∃ c : ℚ_[ℓ], ‖c‖ ≤ 1 ∧ ‖(x - c • unity : Roots K) ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ≤ (ℓ : ℝ)⁻¹ := by
  have q := p_pos
  have i : ‖x 1 - 1‖ < (ℓ : ℝ)⁻¹ := by grw [l]; nth_grw 1 [inv_p_lt.le]; simpa using inv_p_pos
  have o : ‖(ℓ : ℚ_[ℓ])⁻¹ ^ k • log x‖ < (ℓ : ℝ)⁻¹ := by
    rw [← norm_log_eq i, norm_one, one_mul] at l
    grw [_root_.norm_smul, l]; simpa [q.ne'] using inv_p_pos
  obtain ⟨y, e, f⟩ := exists_log o
  obtain ⟨c, E⟩ := (log_eq_zero (x := x - (ℓ : ℚ_[ℓ]) ^ k • y)).1 (by simp [e, NeZero.ne])
  refine ⟨c, (unity_eq_one (K := K)).1 ?_, by rw [← E, sub_sub_cancel]; simpa [NeZero.ne, f] using o.le⟩
  have : ‖(c • unity : Roots K) 1 - 1‖ < (ℓ : ℝ)⁻¹ := by
    rw [← E, norm_sub_apply, ← sub_sub_sub_cancel_right _ _ 1]
    refine (sub_le (le_max_left ..) (le_max_right ..)).trans_lt (max_lt i ((apply_le y (b := 1) ?_).trans_lt (f ▸ o)))
    simpa using pow_le_one₀ (n := k) inv_p_pos.le inv_p_lt.le
  simpa [sub_eq_zero] using (norm_log_eq this).symm

theorem eventually_torsion (p : 0 < ε) : ∃ δ > 0, ∀ x : Roots K, ‖x 1 - 1‖ ≤ δ → ∃ c : ℚ_[ℓ], ‖c‖ ≤ 1 ∧ ‖x - c • unity‖ ≤ ε :=
  let ⟨k, h⟩ := (eventually_small K p).exists
  ⟨_, mul_pos (pow_pos inv_p_pos k) (half_pos inv_p_pos), fun _ l => (exists_torsion k l).imp fun _ => .imp_right (h _)⟩

theorem pt_lt_one (x : Pt ι) : ‖x‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (x i).norm_lt_one

theorem pt_smul_le (h : ‖c‖ ≤ 1) (x : Pt ι) : ‖c • x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (smul_le h _).trans (norm_le_pi_norm x i)

@[fun_prop] theorem continuous_act (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Continuous (act b) := continuous_pi fun i => by simp only [act_apply]; fun_prop

theorem exists_act_le (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (p : 0 < ε) : ∃ δ > 0, ∀ x, ‖x‖ ≤ δ → ‖act b x‖ ≤ ε := by
  simpa using (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 ((continuous_act b).tendsto 0) ε p

theorem exists_act_bdd (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (l : R < 1) : ∃ Q < 1, ∀ x, ‖x‖ ≤ R → ‖act b x‖ ≤ Q := by
  obtain ⟨Q, h, m⟩ := ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_smul_bdd ℂ_[ℓ] l (b i j)).and (Ioo_mem_nhdsLT one_pos)).exists
  exact ⟨Q, m.2, fun x o => (pi_norm_le_iff_of_nonneg m.1.le).2 fun i => act_apply b x i ▸ sum_le m.1.le fun j _ => h i j _ ((norm_le_pi_norm x j).trans o)⟩

end SteinbergForms.Local
