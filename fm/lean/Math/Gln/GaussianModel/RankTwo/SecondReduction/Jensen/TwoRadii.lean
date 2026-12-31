import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.RegularRows

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Lattices Congruence MeasureTheory
open Congruence.Rows (Small line marked lineMean pointMass)

variable {p : RayPrime} {δ : ℝ}

theorem integrable_lat (f : Lattices.Lat → ℝ) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) : Integrable f :=
  .of_bound m.aestronglyMeasurable _ (.of_forall b.choose_spec)

theorem eventually_integral_lineMean (pos : 0 < δ) :
    ∀ᶠ ρ in atTop, ∀ f c, Measurable f → (∀ g, f g ∈ Set.Icc 0 c) → |∫ g, f g ∂marked ρ - ∫ Λ, lineMean ρ f Λ| ≤ δ * c := by
  have m := Rows.measurable_card_line
  have one {ρ : ℝ} (pos : 0 < ρ) : Integrable (fun Λ => pointMass ρ * #(line ρ Λ) - 1) ∧ ∫ Λ, (pointMass ρ * #(line ρ Λ) - 1) = 0 := by
    have := isProbability_box (c := 0) pos one_pos
    obtain ⟨i, e⟩ := Rows.integral_marked (f := fun _ => 1) pos (integrable_const _)
    simp only [sum_const, nsmul_one] at i e
    exact ⟨(i.const_mul _).sub (integrable_const _), by rw [integral_sub (i.const_mul _) (integrable_const _), integral_const_mul, ← e]; simp⟩
  have le (ρ Λ) : |max (1 - pointMass ρ * #(line ρ Λ)) 0| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right ..)]; exact max_le (sub_le_self _ (mul_nonneg (Rows.pointMass_nonneg ρ) (by simp))) zero_le_one
  have := tendsto_integral_filter_of_norm_le_const (μ := volume) (l := atTop) (F := fun ρ Λ => max (1 - pointMass ρ * #(line ρ Λ)) 0)
    (.of_forall fun ρ => ((((m ρ).const_mul _).const_sub 1).max measurable_const).aestronglyMeasurable)
    ⟨_, .of_forall fun ρ => .of_forall (le ρ)⟩ (.of_forall fun Λ => ((Rows.tendsto_card_line Λ).const_sub 1).max tendsto_const_nhds)
  replace := (this.const_mul 2).congr' (f₂ := fun ρ => ∫ Λ, |pointMass ρ * #(line ρ Λ) - 1|) <| (eventually_gt_atTop 0).mono fun ρ pos => by
    dsimp only
    rw [← add_zero (2 * _), ← integral_const_mul]; nth_rw 2 [← (one pos).2]
    rw [← integral_add ((integrable_lat _ ((((m ρ).const_mul _).const_sub 1).max measurable_const) ⟨_, le ρ⟩).const_mul _) (one pos).1]
    congr! 2 with Λ; clear * -; grind
  filter_upwards [this.eventually_le_const (u := δ) (by simpa), eventually_ge_atTop 1] with ρ small large f c mf mem
  have b (g) : |f g| ≤ c := (abs_of_nonneg (mem g).1).trans_le (mem g).2
  have bdd : Bdd f := ⟨c, b⟩
  have c0 := (abs_nonneg _).trans (b 1)
  obtain ⟨i, e⟩ := Rows.integral_marked (one_pos.trans_le large) (Rows.integrable_marked ρ f)
  grw [e, ← integral_const_mul, ← integral_sub (i.const_mul _) (integrable_lat _), ← small, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((one (one_pos.trans_le large)).1.abs.mul_const c) (.of_forall fun Λ => ?_)
  grw [← Rows.sum_lineMean, sum_eq_card_nsmul fun g m => congrArg _ (Rows.mem_line.1 m).2, ← Rows.abs_lineMean_le (R := ρ) b Λ]
  simp [← abs_mul, sub_mul, mul_assoc]

variable (p) in
theorem eventually_spread (k : ℕ) (s : ℝ) (pos : δ ∈ Set.Ioc 0 (1 / 12)) : ∀ᶠ ρ in atTop, ∀ Λ β, altitude Λ ≤ s → (∀ g, 0 ≤ β g) →
    lineMean ρ (fun g => min (β g) 1) Λ ≤ δ → ∃ A μ, Spread p β ρ Λ A μ ∧
      (∀ i < k, ∀ c, p.abv c ≤ 1 → |∑ g ∈ A with Cong p i c (Rows.slope g), μ g - 1 / p ^ (i + 1)| ≤ 6 * δ) ∧
      ∀ (W : G → ℝ) θ, (∀ g, W g ∈ Set.Icc 0 θ) → |lineMean ρ (fun g => if Affine p g then W g else 0) Λ - p / (p + 1) * ∑ g ∈ A, μ g * W g| ≤ 3 * δ * θ := by
  have π : (2 / 3 : ℝ) ≤ p / (p + 1) := by have := p.2.two_le; rify at this; rw [le_div_iff₀ (by positivity)]; linarith
  filter_upwards [(range (k + 1)).eventually_all.2 fun i _ => Rows.eventually_card_disc p i s pos.1, Rows.eventually_card_line s 1] with ρ disc one Λ β alt β0 small
  generalize (p / (p + 1) : ℝ) = q at *
  have n0 := one_pos.trans_le (one Λ alt)
  set A := {g ∈ line ρ Λ | Affine p g ∧ β g < 1} with def_A
  have near (W : G → ℝ) (θ) (mem : ∀ g, W g ∈ Set.Icc 0 θ) : |lineMean ρ (fun g => if Affine p g then W g else 0) Λ - (∑ g ∈ A, W g) / #(line ρ Λ)| ≤ δ * θ := by
    have θ0 := (mem 1).1.trans (mem 1).2
    grw [← small, lineMean, lineMean, ← sub_div, abs_div, abs_of_pos n0, div_mul_eq_mul_div, sum_mul, def_A, sum_filter, ← sum_sub_distrib, abs_sum_le_sum_abs]
    gcongr with g; have := β0 g
    obtain lt | le := lt_or_ge (β g) 1
    · simp only [lt, and_true, sub_self, abs_zero]; positivity
    · simp only [le.not_gt, and_false, ite_false, min_eq_right le]; have := mem g; clear * - this; grind
  have card : |(#A / #(line ρ Λ) - q : ℝ)| ≤ 2 * δ := by
    have a := near (fun _ => 1) 1 (by simp)
    have b := disc 0 (by simp) Λ alt 0 (by simp)
    rw [Rows.disc, filter_congr (q := Affine p) fun g _ => and_iff_left_of_imp (by simpa using Rows.padicNorm_slope p)] at b
    rw [lineMean, sum_boole, sum_const, nsmul_one] at a
    rw [pow_zero, div_one] at b; rw [abs_le] at a b ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have half : (1 / 2 : ℝ) * #(line ρ Λ) ≤ #A := (le_div_iff₀ n0).1 (by linarith [abs_le.1 card, pos.2])
  have A0 : (0 : ℝ) < #A := by linarith
  have all (W : G → ℝ) (θ) (mem : ∀ g, W g ∈ Set.Icc 0 θ) : |lineMean ρ (fun g => if Affine p g then W g else 0) Λ - q * ∑ g ∈ A, 1 / #A * W g| ≤ 3 * δ * θ := by
    have le : |∑ g ∈ A, 1 / #A * W g| ≤ θ := by
      grw [← mul_sum, abs_of_nonneg (mul_nonneg (by simp) (sum_nonneg fun g _ => (mem g).1)), sum_le_card_nsmul _ _ _ fun g _ => (mem g).2]; simp [A0.ne']
    have := (abs_add_le ..).trans (add_le_add (near W θ mem) ((abs_mul ..).trans_le (mul_le_mul card le (abs_nonneg _) (by linarith [pos.1]))))
    rw [← mul_sum] at this ⊢; convert this using 1; congr 1; field; ring
  refine ⟨A, fun _ => 1 / #A, ⟨fun _ => mem_filter.1, by simp, fun _ _ => by rw [div_le_div_iff₀ A0 n0]; linarith, by simp [A0.ne']⟩, fun i lt c int => ?_, all⟩
  have a := all (fun g => if Cong p i c (Rows.slope g) then 1 else 0) 1 fun _ => by split <;> simp
  have b := disc (i + 1) (by simpa) Λ alt c int
  rw [Rows.disc, filter_congr (q := fun g => Affine p g ∧ Cong p i c (Rows.slope g)) fun g _ => and_congr_right' (cong_iff.symm.trans ⟨.symm, .symm⟩),
    ← mul_one_div q] at b
  simp only [lineMean, ← ite_and, sum_boole, mul_boole] at a
  rw [← sum_filter] at a
  rw [abs_le] at a b ⊢; constructor <;> nlinarith only [a.1, a.2, b.1, b.2, π, pos.1]

variable {K : Lin} [Tensor K] [ValuedField K] {𝒰 : Ultrafilter ℝ} {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop} {T : Set Site} {jets : G → K.Mod Unit → K.Mod Unit → ℝ} {r D ϵ : ℝ}

set_option maxHeartbeats 400000 in
theorem Bezout.radii (b : Bezout p 𝒰 𝓕 T jets r D) (u : (𝒰 : Filter ℝ) ≤ atTop) (cT : T.Countable) (r0 : 0 < r) (D0 : 0 ≤ D) (proper : Proper 𝓕)
    (rank : ∀ δ > 0, ∀ᶠ ρ in 𝒰, Small ρ δ fun g => |jets g (ball 0) (ball 1) - r|) (pos : 0 < ϵ) :
    ∃ S : Set Site, S.Countable ∧ Disjoint T S ∧ ∃ Y ∈ 𝒰, ∀ ρ ∈ Y, ∀ ρ' ∈ Y, ∀ θ L, Lies Sᶜ L → L ∈ Set.Icc (ball θ) (ball 0) →
      Measurable (jets · (ball 0) L) → (∀ g, jets g (ball 0) L ∈ Set.Icc 0 θ) →
      ∫ g, (if Affine p g then jets g (ball 0) L else 0) ∂marked ρ' - ∫ g, (if Affine p g then jets g (ball 0) L else 0) ∂marked ρ ≤ 14 * ϵ * (1 + θ) := by
  obtain ⟨W, W0, DW⟩ : ∃ W > 0, W⁻¹ * D ≤ ϵ := ⟨(D + 1) / ϵ, by positivity, by field_simp; simp⟩
  obtain ⟨s, alt⟩ := Rows.exists_altitude pos
  obtain ⟨Ω, Ω0, Ω1, ΩW⟩ : ∃ Ω > 0, Ω ≤ 1 ∧ Ω ≤ ϵ / r / W := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  have p1 : (1 : ℝ) < p := mod_cast p.2.one_lt
  obtain ⟨k, tail⟩ := (((tendsto_pow_atTop_atTop_of_one_lt p1).const_div_atTop 16).comp (tendsto_add_atTop_nat 1)).eventually_le_const (half_pos Ω0) |>.exists
  obtain ⟨δ, δ0, ⟨-, δϵ⟩, head⟩ := Filter.Eventually.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 12 by simp)) (.and (Ioc_mem_nhdsGT (show 0 < ϵ / 3 by positivity))
    (nhdsWithin_le_nhds (((continuous_mul_const (24 * k : ℝ)).tendsto 0).eventually_le_const (u := Ω / 2) (by simpa)))) |>.exists
  have δ1 := δ0.1
  obtain ⟨S, d, β, ρ₀, cS, disj, small, jensen⟩ := b.jensen cT r0 rank proper .one W0.le s (ϵ := min (δ * ϵ) (ϵ / r)) (by positivity)
  obtain ⟨sd, sβ⟩ := small.exists.choose_spec
  have d0 (Λ) : 0 ≤ d Λ := Λ.inductionOn sd.nonneg
  let bad (g : G) := δ⁻¹ * min (β g) 1 + (W⁻¹ * d g + if altitude g ≤ s then 0 else 1)
  have sb : ∀ᶠ ρ in 𝒰, Small ρ (3 * ϵ) bad := by
    filter_upwards [small, u (eventually_ge_atTop 1)] with ρ ⟨a, ⟨m, b, n, le⟩⟩ one
    have : Small ρ (δ * ϵ) fun g => min (β g) 1 := ⟨by fun_prop, by fun_prop, by simpa,
      (integral_mono (Rows.integrable_marked ρ fun g => min (β g) 1) (Rows.integrable_marked ρ β) fun _ => min_le_left ..).trans (le.trans (min_le_left ..))⟩
    exact ((this.const_mul (by positivity)).add ((a.const_mul (by positivity)).add (alt ρ one))).mono (by rw [inv_mul_cancel_left₀ δ1.ne']; linarith)
  obtain ⟨mb, bb, b0, -⟩ := sb.exists.choose_spec
  obtain ⟨c, c0, bc⟩ := bb.exists_pos
  refine ⟨S, cS, disj, _, sb.and (u (((eventually_ge_atTop ρ₀).and (eventually_spread p k s δ0)).and
    ((eventually_integral_lineMean pos).and (eventually_integral_lineMean (div_pos pos c0))))), ?_⟩
  rintro ρ ⟨sb, ⟨big, spread⟩, near, near₁⟩ ρ' ⟨sb', ⟨big', spread'⟩, near', near₁'⟩ θ L lies mem meas bound
  have θ0 := (bound 1).1.trans (bound 1).2
  set f := fun g => if Affine p g then jets g (ball 0) L else 0
  have mf : Measurable f := measurable_affine meas measurable_const
  have bf (g) : f g ∈ Set.Icc 0 θ := by unfold f; split; exacts [bound g, by simpa]
  have bdd := Bdd.of_mem bf
  have each (Λ) : lineMean ρ' f Λ - lineMean ρ f Λ ≤ (1 + θ) * (lineMean ρ bad Λ + lineMean ρ' bad Λ + 4 * ϵ) := by
    have nonneg (ρ) {f : G → ℝ} (h : ∀ g, 0 ≤ f g) : 0 ≤ lineMean ρ f Λ := div_nonneg (sum_nonneg fun g _ => h g) (by simp)
    have f0 := nonneg ρ fun g => (bf g).1
    obtain e | ne := (line ρ' Λ).eq_empty_or_nonempty
    · have := nonneg ρ b0; have := nonneg ρ' b0
      exact le_trans (b := 0) (by simpa [lineMean, e] using f0) (by positivity)
    obtain le | lt := le_or_gt 1 (lineMean ρ bad Λ + lineMean ρ' bad Λ)
    · have := (abs_le.1 (Rows.abs_lineMean_le (R := ρ') (fun g => (abs_of_nonneg (bf g).1).trans_le (bf g).2) Λ)).2
      nlinarith only [this, le, f0, θ0, pos]
    have low (ρ) (h : lineMean ρ bad Λ ≤ 1) : lineMean ρ (fun g => min (β g) 1) Λ ≤ δ := by
      refine (inv_mul_le_one₀ δ1).1 (le_trans ?_ h)
      rw [lineMean, lineMean, ← mul_div_assoc, mul_sum]; gcongr with g; exact le_add_of_nonneg_right (by have := d0 g; positivity)
    obtain ⟨dW, high⟩ : W⁻¹ * d Λ ≤ 1 ∧ altitude Λ ≤ s := by
      have : W⁻¹ * d Λ + (if altitude Λ ≤ s then 0 else 1) ≤ lineMean ρ' bad Λ := by
        rw [lineMean, le_div_iff₀' (mod_cast ne.card_pos), ← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun g m => (Rows.mem_line.1 m).2 ▸ le_add_of_nonneg_left (by have := sβ.nonneg g; positivity)
      have a := nonneg ρ b0; have b := mul_nonneg (inv_pos.2 W0).le (d0 Λ)
      split at this; exacts [⟨by linarith, ‹_›⟩, by linarith]
    rw [inv_mul_le_one₀ W0] at dW
    obtain ⟨A, μ, sp, cls, val⟩ := spread Λ β high sβ.nonneg (low _ (by linarith [nonneg ρ' b0]))
    obtain ⟨A', μ', sp', cls', val'⟩ := spread' Λ β high sβ.nonneg (low _ (by linarith [nonneg ρ b0]))
    have main := jensen (w := 0) (M := fun _ => ball 0) 1 big big' high ⟨d0 Λ, dW⟩ sp sp'
      ⟨k, fun _ => 24 * δ, by simp at tail ⊢; linarith, fun i lt => ⟨-12 * δ, fun c int => by
        constructor <;> linarith only [abs_le.1 (cls i lt c int), abs_le.1 (cls' i lt c int)]⟩⟩ Ω1 (by simp) ⟨le_rfl, W0.le⟩ θ0
      (.const (by simp) le_rfl) (.const lies le_rfl) fun _ _ => ⟨.refl _, by simpa using mem⟩
    simp only [Pi.bot_apply, Lax.map_bot, sup_bot_eq, rk_bot, add_zero, sub_zero, mul_one] at main
    grw [dW, ΩW, min_le_right, show r * (W * (ϵ / r / W) + ϵ / r * (1 + θ)) = ϵ * (2 + θ) by field] at main
    have main := (mul_le_mul_of_nonneg_left main (show (0 : ℝ) ≤ p / (p + 1) by positivity)).trans
      (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by simp) (by positivity)))
    linear_combination main + (abs_le.1 (val _ θ bound)).1 + (abs_le.1 (val' _ θ bound)).2 + 6 * θ * δϵ + (1 + θ) * (nonneg ρ b0 + nonneg ρ' b0) + (2 + θ) * pos.le
  have total := integral_mono (integrable_lat _) (integrable_lat _) each
  rw [integral_sub (integrable_lat _) (integrable_lat _), integral_const_mul, integral_add (integrable_lat _) (integrable_const _),
    integral_add (integrable_lat _) (integrable_lat _), integral_const, probReal_univ, one_smul] at total
  have bc (g) : bad g ∈ Set.Icc 0 c := ⟨b0 g, (le_abs_self _).trans (bc g)⟩
  have a := (abs_le.1 (near₁ _ c mb bc)).1; have a' := (abs_le.1 (near₁' _ c mb bc)).1
  rw [div_mul_cancel₀ _ c0.ne'] at a a'
  linear_combination total + (abs_le.1 (near f θ mf bf)).1 + (abs_le.1 (near' f θ mf bf)).2 + (1 + θ) * (a + a' + sb.le + sb'.le) + 2 * pos.le

end RankTwoForms.Integers.Jensen
