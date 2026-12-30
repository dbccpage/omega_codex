import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.MovingPeriods

noncomputable section

open PeriodRingTheory WittVector Filter Topology

namespace FontaineMazurTheory.DeRham.Kummer.Family

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (GalK ℚ_[p])} (F : Family H)

local notation "𝒪" => PadicAlgClosureIntegers₄ p
local notation "𝐂" => CompletedAlgebraicClosure (PadicInt p) (Padic p)
local notation "𝐁" => BB p (PadicAlgClosureIntegers₄ p) (CompletedAlgebraicClosure (PadicInt p) (Padic p))

theorem dvd_sub_appr (κ : ℤ_[p]) (n : ℕ) : (p : ℤ_[p]) ^ n ∣ κ - κ.appr n :=
  Ideal.mem_span_singleton.1 (PadicInt.appr_spec n κ)

theorem isKummer_const (c : ℤ_[p]) : F.IsKummer fun _ => c := fun n ζ h =>
  ⟨algebraMap 𝒪 F.S (ζ ^ c.appr n), by rw [← map_pow, pow_right_comm, h]; simp, fun z => z.point.commutes _⟩

def kummer : AddSubmonoid (F.Sheet → ℤ_[p]) where
  carrier := {κ | F.IsKummer κ}
  zero_mem' := F.isKummer_const 0
  add_mem' {κ κ'} h h' n ζ hζ := by
    obtain ⟨u, dvd, hu⟩ := h n ζ hζ
    obtain ⟨u', dvd', hu'⟩ := h' n ζ hζ
    refine ⟨u * u', by simpa [mul_pow] using dvd_mul_sub_mul dvd dvd', fun z => ?_⟩
    rw [map_mul, hu, hu', ← pow_add]
    exact (pow_appr_eq hζ (by simpa [add_sub_add_comm] using (dvd_sub_appr (κ z) n).add (dvd_sub_appr (κ' z) n))).symm

theorem isKummer_of_dvd {κ : F.Sheet → ℤ_[p]}
    (h : ∀ n : ℕ, ∃ κ' ∈ F.kummer, ∀ z, (p : ℤ_[p]) ^ n ∣ κ z - κ' z) : F.IsKummer κ := fun n ζ hζ => by
  obtain ⟨κ', h', near⟩ := h n
  obtain ⟨u, dvd, hu⟩ := h' n ζ hζ
  exact ⟨u, dvd, fun z => (hu z).trans (pow_appr_eq hζ (by simpa using (near z).add (dvd_sub_appr (κ' z) n))).symm⟩

structure IsLogarithm (L : F.Point → 𝐁) (κ : F.Sheet → ℤ_[p]) : Prop where
  mem : L ∈ periods p 𝒪 F.hol
  eigen : ∀ s, fr (L s) = p * L s
  isKummer : F.IsKummer κ
  central : ∀ z : F.Sheet, L z.point = padicToTiltCompletion p 𝒪 𝐂 (κ z) * tB p 𝒪 𝐂

theorem norm_value_x_mul (f : F.S) (s : F.Point) : ‖F.value (F.x * f) s‖ ≤ ‖(p : 𝐂)‖ :=
  (F.norm_value_le_of_dvd (n := 1) (by simpa using F.prime_dvd.mul_right f) s).trans_eq (pow_one _)

theorem exists_roots (f : F.S) : ∃ η ∈ tilt p 𝒪 F.hol, (∀ s, sharp p 𝒪 𝐂 (η s) = F.value f s) ∧
    ∀ n, ∃ u : F.S, u ^ p ^ n = f ∧ ∀ s, sharp p 𝒪 𝐂 (rt n (η s)) = F.value u s := by
  obtain ⟨u, zero, succ⟩ : ∃ u : ℕ → F.S, u 0 = f ∧ ∀ n, u (n + 1) ^ p = u n := by
    choose r hr using F.exists_root
    exact ⟨fun n => r^[n] f, rfl, fun n => by simp only [Function.iterate_succ_apply', hr]⟩
  have pow (n) : u n ^ p ^ n = f := by
    induction n with
    | zero => simpa using zero
    | succ n ih => rw [pow_succ', pow_mul, succ, ih]
  have root (s) : ∃ η, ∀ n, sharp p 𝒪 𝐂 (rt n η) = F.value (u n) s := by
    obtain ⟨y, hy⟩ := exists_sharp_roots (p := p) (R := 𝒪) (fun n => F.value (u n) s)
      (fun n => by rw [← succ n, map_pow, Pi.pow_apply]) (F.norm_value_le _ _)
    refine ⟨y 0, fun n => Eq.trans (congrArg _ ?_) (hy n).2⟩
    induction n with
    | zero => exact tiltRoot_zero₃ _
    | succ n ih => exact injective_pow_p _ p ((tiltRoot_succ_pow₂ _ _).trans (ih.trans (hy n).1.symm))
  choose η hη using root
  exact ⟨η, mem_tilt fun n => by simpa only [hη] using F.value_mem (u n),
    fun s => by rw [← tiltRoot_zero₃ (η s), hη, zero], fun n => ⟨u n, pow n, fun s => hη s n⟩⟩

theorem exists_logarithm (f : F.S) : ∃ η ∈ tilt p 𝒪 F.hol, (∀ s, sharp p 𝒪 𝐂 (η s) - 1 = F.value (F.x * f) s) ∧
    ∃ κ, F.IsLogarithm (fun s => lg p 𝒪 𝐂 (η s)) κ := by
  obtain ⟨η, mem, zero, roots⟩ := F.exists_roots (1 + F.x * f)
  choose u pow hη using roots
  have e (s) : sharp p 𝒪 𝐂 (η s) - 1 = F.value (F.x * f) s := by
    rw [zero, map_add, map_one]; exact add_sub_cancel_left _ _
  have small (s) : ‖sharp p 𝒪 𝐂 (η s) - 1‖ ≤ ‖(p : 𝐂)‖ := e s ▸ F.norm_value_x_mul f s
  obtain ⟨ζ, prim, exp⟩ := exists_exponents p 𝒪 𝐂
  choose κ hκ roots using fun z : F.Sheet => exp (η z.point) (sub_eq_zero.1 (by
    rw [e, value_apply, map_mul, z.central, zero_mul, map_zero]))
  refine ⟨η, mem, e, κ, F.isUniform.teichmullerLog_mem_periods mem small, fun s => eig_one.1 (eigenvector_teichmullerLog (norm_sharp_sub_one_lt' (small s))),
    fun n ξ hξ => ?_, hκ⟩
  obtain ⟨m, -, hm⟩ := (prim n).eq_pow_of_pow_eq_one (ξ := algebraMap 𝒪 𝐂 ξ) (by rw [← map_pow, hξ, map_one])
  refine ⟨u n ^ m, ?_, fun z => algebraMap_integers_injective ?_⟩
  · rw [pow_right_comm, pow]
    exact dvd_trans (by simp) (sub_one_dvd_pow_sub_one _ m)
  · rw [map_pow, map_pow, map_pow, ← value_apply, ← hη, roots, ← hm, pow_right_comm]

theorem ev_teichmuller_sub_one (η : PreTilt 𝒪 p) :
    ev p 𝒪 𝐂 0 (ιb p 𝒪 𝐂 (teichmuller p η) - 1) = sharp p 𝒪 𝐂 η - 1 := by
  rw [map_sub, map_one, ev_ιb, sharp_def]

theorem exists_logarithm_near : ∃ (M : ℝ) (b : ℕ), ∀ h : {h // h ∈ F.hol ∧ ∀ s, ‖h s‖ ≤ 1},
    ∃ (h' : {h // h ∈ F.hol ∧ ∀ s, ‖h s‖ ≤ 1}) (L : _) (κ : _), F.IsLogarithm L κ ∧ (∀ s, ‖L s‖ ≤ M) ∧
      ∀ s, ev p 𝒪 𝐂 0 (L s) = p ^ b * F.value F.x s * (h.1 s - p * h'.1 s) := by
  obtain ⟨M, hM⟩ := exists_norm_teichmullerLog_le p 𝒪 𝐂
  obtain ⟨M', hM'⟩ := exists_norm_logTail_le p 𝒪 𝐂 1
  obtain ⟨b, hb⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐁)) norm_p_tiltCompletion_lt_one).mul_const
    M').eventually_le_const (u := ‖(p : 𝐁)‖) (by rw [zero_mul]; exact norm_p_tiltCompletion_pos)).exists
  refine ⟨M, b, fun ⟨h, mem, le⟩ => ?_⟩
  obtain ⟨f, near⟩ := F.exists_value_near mem le 1
  obtain ⟨η, hη, e, κ, log⟩ := F.exists_logarithm (p ^ b * f)
  have small (s) : ‖sharp p 𝒪 𝐂 (η s) - 1‖ ≤ ‖(p : 𝐂)‖ := e s ▸ F.norm_value_x_mul _ s
  have ne := norm_pos_iff.1 (norm_p_pos p 𝐂)
  refine ⟨⟨_, F.isUniform.const_mul (p : 𝐂)⁻¹ (add_mem (sub_mem mem (F.value_mem f))
    (mul_mem (F.value_mem (F.x * -f ^ 2)) (F.isUniform.ev_mem (F.isUniform.periods.const_mul ((p : 𝐁) ^ b)
    (F.isUniform.logTail_mem hη small 1))))), fun s => ?_⟩, _, κ, log, fun s => hM _ (small s), fun s => ?_⟩
  · rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_p_pos p 𝐂)]
    refine norm_add_le_of ((near s).trans_eq (pow_one _))
      ((norm_mul_le_of_le (F.norm_value_x_mul _ s) (norm_ev_le 0 (k := 0) ?_)).trans_eq (by ring))
    rw [zero_add, pow_one]
    exact (norm_mul_le_of_le (norm_pow_le _ _) (hM' _ (norm_teichmuller_sub_one_le (small s)))).trans hb
  · have one (z : 𝐁) : logSum (padicToTiltCompletion p 𝒪 𝐂) 1 z = z := by simp [logSum]
    simp only [mul_inv_cancel_left₀ ne, teichmullerLog_eq_add_tail (small s) 1, one, map_add, map_mul, map_pow, map_neg, map_natCast,
      ev_teichmuller_sub_one, e, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
      Pi.natCast_apply]
    ring

theorem exists_logarithm_sum {L : ℕ → F.Point → 𝐁} {κ : ℕ → F.Sheet → ℤ_[p]} (h : ∀ n, F.IsLogarithm (L n) (κ n))
    {M : ℝ} (le : ∀ n s, ‖L n s‖ ≤ M) :
    ∃ L' κ', F.IsLogarithm L' κ' ∧ ∀ s, HasSum (fun n => (p : 𝐁) ^ n * L n s) (L' s) := by
  have geom := (summable_geometric_of_lt_one (norm_nonneg (p : 𝐁)) norm_p_tiltCompletion_lt_one).mul_right M
  have le' (n s) := norm_mul_le_of_le (norm_pow_le (p : 𝐁) n) (le n s)
  have sum (s) := (geom.of_norm_bounded (le' · s)).hasSum
  have sum' (c : ℕ → ℤ_[p]) : Summable fun n => (p : ℤ_[p]) ^ n * c n :=
    ((summable_geometric_of_lt_one (norm_nonneg (p : ℤ_[p])) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)).mul_right
      1).of_norm_bounded fun n => norm_mul_le_of_le (norm_pow_le _ _) (PadicInt.norm_le_one _)
  refine ⟨_, fun z => ∑' n, p ^ n * κ n z,
    ⟨F.isUniform.periods.tsum (fun n => F.isUniform.periods.const_mul _ (h n).mem) geom le', fun s => ?_,
      F.isKummer_of_dvd fun n => ?_, fun z => ?_⟩, sum⟩
  · refine ((sum s).map fr continuous_fr).unique (((sum s).mul_left (p : 𝐁)).congr_fun fun n => ?_)
    simp only [Function.comp_apply, map_mul, map_pow, map_natCast, (h n).eigen]
    ring
  · refine ⟨∑ i ∈ Finset.range n, p ^ i • κ i, sum_mem fun i _ => F.kummer.nsmul_mem (h i).isKummer _,
      fun z => ⟨∑' i, p ^ i * κ (i + n) z, ?_⟩⟩
    rw [← (sum' _).sum_add_tsum_nat_add n, ← (sum' _).tsum_mul_left]
    simp [pow_add, mul_assoc, mul_left_comm]
  · refine (sum _).unique ((((sum' (κ · z)).hasSum.map ((padicToTiltCompletion p 𝒪 𝐂).comp PadicInt.Coe.ringHom)
      ((exists_padicToTiltCompletion p 𝒪 𝐂).choose_spec.1.comp continuous_subtype_val)).mul_right (tB p 𝒪 𝐂)).congr_fun fun n => ?_)
    rw [Function.comp_apply, map_mul, map_pow, map_natCast, (h n).central, mul_assoc]
    rfl

theorem exists_pow_mul_norm_le {h : F.Point → 𝐂} (mem : h ∈ F.hol) : ∃ a : ℕ, ∀ s, ‖(p : 𝐂) ^ a * h s‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := F.isUniform.bounded mem
  obtain ⟨a, ha⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐂)) (IsC.norm_p 𝒪)).mul_const
    M).eventually_le_const (u := 1) (by simp)).exists
  exact ⟨a, fun s => (norm_mul_le_of_le (norm_pow_le _ _) (hM s)).trans ha⟩

theorem eq_of_hasSum {L : ℕ → 𝐁} {L' : 𝐁} (sum : HasSum (fun n => (p : 𝐁) ^ n * L n) L') {c : 𝐂} {g : ℕ → 𝐂}
    (le : ∀ n, ‖g n‖ ≤ 1) (e : ∀ n, ev p 𝒪 𝐂 0 (L n) = c * (g n - p * g (n + 1))) : ev p 𝒪 𝐂 0 L' = c * g 0 := by
  have lim : Tendsto (fun n => (p : 𝐂) ^ n * g n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (norm_mul_le_of_le (norm_pow_le _ _) (le n)).trans_eq (mul_one _))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐂)) (IsC.norm_p 𝒪))
  refine (tendsto_nhds_unique (sum.map (ev p 𝒪 𝐂 0) (continuous_ev 0)).tendsto_sum_nat
    (((lim.const_sub ((p : 𝐂) ^ 0 * g 0)).const_mul c).congr fun n => ?_)).trans (by ring)
  rw [← Finset.sum_range_sub' fun n => (p : 𝐂) ^ n * g n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, map_mul, map_pow, map_natCast, e]
  ring

theorem exists_periods_eq {h : F.Point → 𝐂} (mem : h ∈ F.hol) :
    ∃ a : ℕ, ∃ G ∈ periods p 𝒪 F.hol, ∀ s, ev p 𝒪 𝐂 0 (G s) = p ^ a * h s := by
  obtain ⟨a, ha⟩ := F.exists_pow_mul_norm_le mem
  have step (h : {h // h ∈ F.hol ∧ ∀ s, ‖h s‖ ≤ 1}) : ∃ h' : {h // h ∈ F.hol ∧ ∀ s, ‖h s‖ ≤ 1},
      ∃ η ∈ tilt p 𝒪 F.hol, ∀ s, sharp p 𝒪 𝐂 (η s) = h.1 s - p * h'.1 s := by
    obtain ⟨f, near⟩ := F.exists_value_near h.2.1 h.2.2 1
    obtain ⟨η, hη, e, -⟩ := F.exists_roots f
    refine ⟨⟨_, F.isUniform.const_mul (p : 𝐂)⁻¹ (sub_mem h.2.1 (F.value_mem f)), fun s => ?_⟩, η, hη, fun s => ?_⟩
    · rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_p_pos p 𝐂)]
      exact (near s).trans_eq (pow_one _)
    · simp only [mul_inv_cancel_left₀ (norm_pos_iff.1 (norm_p_pos p 𝐂)), e, Pi.sub_apply, sub_sub_cancel]
  choose next η hη e using step
  let g (n : ℕ) := next^[n] ⟨_, F.isUniform.const_mul ((p : 𝐂) ^ a) mem, ha⟩
  have geom := (summable_geometric_of_lt_one (norm_nonneg (p : 𝐁)) norm_p_tiltCompletion_lt_one).mul_right 1
  have le (n s) := norm_mul_le_of_le (norm_pow_le (p : 𝐁) n) (norm_ιb_le (teichmuller p (η (g n) s)))
  refine ⟨a, _, F.isUniform.periods.tsum
    (fun n => F.isUniform.periods.const_mul _ (ιb_mem_periods (teichmuller_mem_witt (hη (g n))))) geom le,
    fun s => (eq_of_hasSum (geom.of_norm_bounded (le · s)).hasSum (fun n => (g n).2.2 s) fun n => ?_).trans (one_mul _)⟩
  rw [ev_ιb, ← sharp_def, e, one_mul, show g (n + 1) = next (g n) from Function.iterate_succ_apply' ..]

theorem exists_logarithm_eq {h : F.Point → 𝐂} (mem : h ∈ F.hol) :
    ∃ (a : ℕ) (L : _) (κ : _), F.IsLogarithm L κ ∧ ∀ s, ev p 𝒪 𝐂 0 (L s) = p ^ a * (F.value F.x s * h s) := by
  obtain ⟨a, ha⟩ := F.exists_pow_mul_norm_le mem
  obtain ⟨M, b, step⟩ := F.exists_logarithm_near
  choose next L κ log le e using step
  let g (n : ℕ) := next^[n] ⟨_, F.isUniform.const_mul ((p : 𝐂) ^ a) mem, ha⟩
  obtain ⟨L', κ', log', sum⟩ := F.exists_logarithm_sum (fun n => log (g n)) fun n => le (g n)
  refine ⟨b + a, L', κ', log', fun s => ?_⟩
  rw [eq_of_hasSum (c := p ^ b * F.value F.x s) (sum s) (fun n => (g n).2.2 s) fun n => by
    rw [e, show g (n + 1) = next (g n) from Function.iterate_succ_apply' ..]]
  simp only [g, Function.iterate_zero_apply]
  ring

end FontaineMazurTheory.DeRham.Kummer.Family
