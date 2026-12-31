import Gln.GaussianModel.MaassForms.Line.Sites.Discs
import Gln.GaussianModel.MaassForms.Adelic.Arithmetic
import Gln.GaussianModel.MaassForms.Curve.Divisor

noncomputable section
namespace Maass.Line
open Adelic Filter Topology MeasureTheory
attribute [-simp] Padic.eq_padicNorm
set_option linter.unusedSectionVars false
variable {ℓ : ℕ} [Fact ℓ.Prime] {r R : ℤ} {a b c : Fin 2 → ℚ} {u : Plane ℓ}

theorem mem_square : u ∈ square ℓ ↔ ∀ i, (u i).1 ∈ Set.Ico 0 1 ∧ (u i).2 ∈ Zhat ℓ := Set.mem_univ_pi
theorem measurableSet_square : MeasurableSet (square ℓ) := .univ_pi fun _ => measurableSet_Ico.prod isOpen_Zhat.measurableSet

theorem isCompact_closure_square : IsCompact (closure (square ℓ)) :=
  (isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Zhat).closure_of_subset (Set.pi_mono fun _ _ => Set.prod_mono_left Set.Ico_subset_Icc_self)

@[simp] theorem volume_Zhat : volume (Zhat ℓ : Set (Af ℓ)) = 1 := Measure.addHaarMeasure_self
@[simp] theorem volume_square : volume (square ℓ) = 1 := by rw [square, volume_pi_pi, Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem eq_of_mem_square (x : u + addr ℓ a ∈ square ℓ) (y : u + addr ℓ b ∈ square ℓ) (d : a - b ∈ disc ℓ 0) : a = b := funext fun i => by
  obtain ⟨⟨x₀ : 0 ≤ (u i).1 + a i, x₁ : (u i).1 + a i < 1⟩, x⟩ := mem_square.1 x i
  obtain ⟨⟨y₀ : 0 ≤ (u i).1 + b i, y₁ : (u i).1 + b i < 1⟩, y⟩ := mem_square.1 y i
  obtain ⟨n, e⟩ := exists_int (q := a i - b i) (d i) (by simpa using sub_mem x y)
  have : |((a i - b i : ℚ) : ℝ)| < 1 := by push_cast; grind
  rw [e] at this
  rw [← sub_eq_zero, e, Int.abs_lt_one_iff.1 (mod_cast this : |n| < 1), Int.cast_zero]

theorem existsUnique_square (u : Plane ℓ) : ∃! a, a ∈ disc ℓ 0 ∧ u + addr ℓ a ∈ square ℓ := by
  refine existsUnique_of_exists_of_unique ?_ fun a b x y => eq_of_mem_square x.2 y.2 (sub_mem x.1 y.1)
  have (x : 𝔸 ℓ) : ∃ q : ℚ, ‖(q : ℚ_[ℓ])‖ ≤ 1 ∧ x.1 + q ∈ Set.Ico 0 1 ∧ x.2 + algebraMap ℚ _ q ∈ Zhat ℓ := by
    obtain ⟨q, a, b⟩ := (denseRange_rat_finite (ℓ := ℓ)).exists_mem_open
      ((isOpen_Zhat.preimage (continuous_const_add x.2)).prod (Metric.isOpen_ball (x := 0) (ε := 1))) ⟨(-x.2, 0), by simp⟩
    refine ⟨q - ⌊x.1 + q⌋, ?_, ?_, ?_⟩
    · push_cast; exact (PadicInt.subring ℓ).sub_mem (mem_ball_zero_iff.1 b).le (intCast_mem ..)
    · push_cast; rw [add_sub]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · rw [map_sub, map_intCast, add_sub]; exact sub_mem a (intCast_mem ..)
  choose q a b using this
  exact ⟨q ∘ u, fun _ => a _, mem_square.2 fun _ => b _⟩

theorem norm_prime_away (p : Away ℓ) : ‖(ℓ : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes p.2.1 Fact.out).2 p.2.2)

theorem mem_centres_zero (h : 0 ≤ R) : a ∈ centres ℓ 0 R ↔ a ∈ disc ℓ R ∧ addr ℓ a ∈ square ℓ := by
  lift R to ℕ using h
  have k {c} (m : c ∈ centres ℓ 0 R) : addr ℓ c ∈ square ℓ := mem_square.2 fun i => by
    obtain ⟨n, l, e⟩ := mem_centres.1 m i
    have := prime_pos (ℓ := ℓ)
    change (c i : ℝ) ∈ _ ∧ algebraMap ℚ _ (c i) ∈ _
    rw [sub_zero, Int.toNat_natCast] at l
    rw [← e]; push_cast
    exact ⟨⟨by positivity, (div_lt_one (by positivity)).2 (mod_cast l)⟩,
      mem_box_one.2 fun p => by simpa [norm_prime_away] using IsUltrametricDist.norm_natCast_le_one ℚ_[p] n⟩
  refine ⟨fun m => ⟨mem_disc_of_centre m, k m⟩, fun ⟨d, s⟩ => ?_⟩
  obtain ⟨c, m, e⟩ := exists_centre 0 d
  rwa [eq_of_mem_square (u := 0) (by rwa [zero_add]) (by rw [zero_add]; exact k m) e]

theorem ncard_sites_square (h : 0 ≤ R) (u : Plane ℓ) : {a | a ∈ disc ℓ R ∧ u + addr ℓ a ∈ square ℓ}.ncard = (ℓ : ℝ) ^ (2 * R) := by
  choose f d s using fun c => (existsUnique_square (u + addr ℓ c)).exists
  simp only [add_assoc, ← map_add] at s
  rw [← Set.ncard_congr (s := centres ℓ 0 R) (fun c _ => c + f c), Set.ncard_coe_finset, cast_card_centres h]; · simp
  · exact fun c m => ⟨add_mem (mem_disc_of_centre m) (disc_mono h (d c)), s c⟩
  · exact fun b c x y e => centre_unique x y (by rw [show b - c = f c - f b by grind]; exact sub_mem (d c) (d b))
  · intro a m
    obtain ⟨c, k, e⟩ := exists_centre 0 m.1
    exact ⟨c, k, (eq_of_mem_square m.2 (s c) (sub_sub a c _ ▸ sub_mem e (d c))).symm⟩

theorem denseRange_addr : DenseRange (addr ℓ) := .piMap fun _ => denseRange_rat

theorem eventually_exists_site {V : Set (Plane ℓ)} (h : V ∈ 𝓝 u) : ∀ᶠ r in atTop, ∀ v, ∃ a ∈ disc ℓ r, v + addr ℓ a ∈ V := by
  obtain ⟨R, k⟩ := isCompact_closure_square.elim_directed_cover (fun r => ⋃ a ∈ disc ℓ r, (· + addr ℓ a) ⁻¹' interior V)
    (fun r => isOpen_biUnion fun a _ => isOpen_interior.preimage (continuous_add_const _))
    (fun v _ => by
      obtain ⟨a, m⟩ := denseRange_addr.exists_mem_open ((isOpen_interior (s := V)).preimage (continuous_const_add v))
        ⟨u - v, by simpa [mem_interior_iff_mem_nhds]⟩
      exact Set.mem_iUnion.2 ((eventually_mem_disc a).exists.imp fun _ d => Set.mem_biUnion d m))
    (Monotone.directed_le fun _ _ l => Set.biUnion_subset_biUnion_left (disc_mono l))
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 0] with r l p v
  obtain ⟨a, d, s⟩ := (existsUnique_square v).exists
  obtain ⟨b, e, m⟩ := Set.mem_iUnion₂.1 (k (subset_closure s))
  exact ⟨a + b, add_mem (disc_mono p d) (disc_mono l e), by rw [map_add, ← add_assoc]; exact interior_subset m⟩

variable {f : Plane ℓ → ℝ}

theorem sum_sites_add (h : b ∈ disc ℓ r) (u) : ∑ᶠ a ∈ disc ℓ r, f (u + addr ℓ b + addr ℓ a) = ∑ᶠ a ∈ disc ℓ r, f (u + addr ℓ a) := by
  symm; rw [← finsum_comp_equiv (.addLeft b)]; simp only [Equiv.coe_addLeft, add_mem_cancel_left h, map_add, add_assoc]

theorem sum_sites_eq {K} (c : IsCompact K) {v} (h : ∀ a, f (v + addr ℓ a) ≠ 0 → u + addr ℓ a ∈ K) :
    ∑ᶠ a ∈ disc ℓ r, f (v + addr ℓ a) = ∑ a ∈ (finite_sites c r u).toFinset, f (v + addr ℓ a) :=
  finsum_cond_eq_sum_of_cond_iff _ fun n => by simp [h _ n]

private theorem eventually_oscillation (c : Continuous f) (s : HasCompactSupport f) {ε : ℝ} (h : 0 < ε) : ∀ᶠ r : ℤ in atTop, ∀ u v,
    |∑ᶠ a ∈ disc ℓ r, f (u + addr ℓ a) - ∑ᶠ a ∈ disc ℓ r, f (v + addr ℓ a)| ≤ ε * (ℓ : ℝ) ^ (2 * r) := by
  obtain ⟨W, k, n⟩ := exists_compact_mem_nhds (0 : Plane ℓ)
  have k := (IsCompact.prod s k).image continuous_sub
  obtain ⟨C, card⟩ := exists_card_sites_le k
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt h C
  have near := k.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun w x => |f x - f (x + w)| < δ) fun x _ =>
    ((c.comp continuous_snd).sub (c.comp (continuous_snd.add continuous_fst))).abs.continuousAt.eventually_lt continuousAt_const (by simpa)
  filter_upwards [eventually_exists_site (inter_mem n near), eventually_ge_atTop 0] with r dense pos u v
  obtain ⟨b, d, m, near⟩ := dense (v - u)
  rw [← sum_sites_add d v, show v + addr ℓ b = u + (v - u + addr ℓ b) by abel]
  generalize v - u + addr ℓ b = w at *
  rw [sum_sites_eq (u := u) k fun a z => ⟨(_, 0), ⟨subset_tsupport f z, mem_of_mem_nhds n⟩, sub_zero _⟩,
    sum_sites_eq (u := u) k fun a z => ⟨(_, w), ⟨subset_tsupport f z, m⟩, by dsimp only; abel⟩, ← Finset.sum_sub_distrib]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ δ fun a m => ?_, nsmul_eq_mul, card r u 0 _ (by simp), ← l]
  · lift r to ℕ using pos; norm_cast; push_cast; exact (mul_right_comm ..).le
  · rw [add_right_comm]; exact (near _ ((Set.Finite.mem_toFinset _).1 m).2).le

private theorem integral_sum_sites (c : Continuous f) (s : HasCompactSupport f) (h : 0 ≤ r) :
    IntegrableOn (fun u => ∑ᶠ a ∈ disc ℓ r, f (u + addr ℓ a)) (square ℓ) ∧
      ∫ u in square ℓ, ∑ᶠ a ∈ disc ℓ r, f (u + addr ℓ a) = (ℓ : ℝ) ^ (2 * r) * ∫ v, f v := by
  classical
  have k := (IsCompact.prod s (isCompact_closure_square (ℓ := ℓ))).image continuous_sub
  have e : (square ℓ).EqOn _ _ := fun u m =>
    sum_sites_eq (u := 0) (r := r) (v := u) k fun a z => ⟨(_, u), ⟨subset_tsupport f z, subset_closure m⟩, by simp⟩
  have i : Integrable f := c.integrable_of_hasCompactSupport s
  have j a := (i.comp_add_right (addr ℓ a)).restrict (s := square ℓ)
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun a _ => j a) e.symm measurableSet_square, ?_⟩
  have t a : ∫ u in square ℓ, f (u + addr ℓ a) = ∫ v, ((· - addr ℓ a) ⁻¹' square ℓ).indicator f v := by
    rw [← integral_indicator measurableSet_square, ← integral_sub_right_eq_self _ (addr ℓ a)]; simp [Set.indicator_apply]
  rw [setIntegral_congr_fun measurableSet_square e, integral_finsetSum _ fun a _ => j a, funext t,
    ← integral_finsetSum _ fun a _ => i.indicator (measurable_sub_const _ measurableSet_square), ← integral_const_mul]
  refine congrArg _ (funext fun v => ?_)
  simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  rw [← ncard_sites_square h v, ← Set.ncard_coe_finset, ← Set.ncard_neg]
  congr 2; ext a
  simp only [Set.mem_neg, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, neg_mem_iff, Set.mem_preimage, map_neg, sub_neg_eq_add]
  exact ⟨fun m => ⟨m.1.1, m.2⟩, fun m => ⟨⟨m.1, (v, _), ⟨subset_tsupport f z, subset_closure m.2⟩, by simp⟩, m.2⟩⟩

theorem eventually_sum_sites {f : Plane ℓ → ℝ} (c : Continuous f) (s : HasCompactSupport f) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ r : ℤ in atTop, ∀ u, |(∑ᶠ a ∈ disc ℓ r, f (u + addr ℓ a)) / (ℓ : ℝ) ^ (2 * r) - ∫ v, f v| ≤ ε := by
  filter_upwards [eventually_oscillation c s h, eventually_ge_atTop 0] with r o p u
  obtain ⟨i, e⟩ := integral_sum_sites c s p
  have p := zpow_pos (prime_pos (ℓ := ℓ)) (2 * r)
  have := norm_setIntegral_le_of_norm_le_const (E := ℝ) (μ := volume) (s := square ℓ) (by simp) fun v _ => o u v
  have _ : Fact (volume (square ℓ) < ⊤) := ⟨by simp⟩
  rw [integral_sub (integrable_const _) i, e] at this
  rw [div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p]
  simpa [Measure.real] using this

theorem tendsto_sum_sites {f : Plane ℓ → ℝ} (c : Continuous f) (s : HasCompactSupport f) {I : Type*} {l : Filter I} {r : I → ℤ} (h : Tendsto r l atTop)
    (u : I → Plane ℓ) : Tendsto (fun i => (∑ᶠ a ∈ disc ℓ (r i), f (u i + addr ℓ a)) / (ℓ : ℝ) ^ (2 * r i)) l (𝓝 (∫ v, f v)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p => (h.eventually (eventually_sum_sites c s p)).mono fun _ h => h _

theorem mass_div (D : Div ℓ) : D.mass = ∫ u, D u := Divisor.mass_eq_integral (G := Shift ℓ) D
theorem mass_profile (α : Profile (Shift ℓ)) : α.mass = ∫ u, α (shift u) := α.mass_eq_integral
theorem shift_smul_apply (v : Plane ℓ) (D : Div ℓ) (u) : (shift v • D) u = D (u - v) := by simp [neg_add_eq_sub]

end Maass.Line
