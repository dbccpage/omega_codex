import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.ProfileEquations

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers.Bands FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Real Filter Topology MeasureTheory NumberField
open FormsAsCovers.Period.Fast (incl)

structure IsPeak {Y : GaussianFoundations.Flow} (w s : ℝ) (θ : Y → ℝ) : Prop where
  mem : θ ∈ mild Y
  le (y : Y) : θ y ≤ max (2 - |Y.pos y - s| / w) 0
  big {y : Y} : |Y.pos y - s| ≤ w → 1 / 2 ≤ θ y

variable {n : ℕ} [HasField n] {w σ : ℝ}

theorem exists_peak {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
    {Γ : LanglandsGroupTheory.Labels N (Fld n)} (half : IsHalf Γ.group) {Ω} (tame : Ω ∈ (mild _).map (profileDivisor Γ)) (wide : IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u)
    (w0 : 0 < w) (w1 : 3 * w ≤ 1) (s) : ∃ θ, IsPeak w s θ ∧ profileDivisor Γ θ ∈ Submodule.span ℝ {f | IsTheta R.curve.square f} := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  let 𝒯 := mild (flow Γ) ⊓ (Submodule.span ℝ {f | IsTheta R.curve.square f}).comap (profileDivisor Γ)
  have e (y t) : (flow Γ).pos (y * ((flow Γ).real t)⁻¹) = (flow Γ).pos y - t := by simp [sub_eq_add_neg]
  have shift {θ} (m : θ ∈ 𝒯) (t) : (flow Γ).shift ((flow Γ).real t) θ ∈ 𝒯 := ⟨mild_move m.1 _, (congrArg (· ∈ Submodule.span ℝ {f | IsTheta R.curve.square f}) (profileDivisor_shift (θ := θ) t)).mpr <|
    Submodule.smul_mem _ _ (Submodule.span_induction (p := fun f _ => Z.shift (Z.real t) f ∈ Submodule.span ℝ {f | IsTheta R.curve.square f})
      (fun _ k => Submodule.subset_span (Eqns.isTheta_shift k _)) (zero_mem _) (fun _ _ _ _ => add_mem) (fun a _ _ => Submodule.smul_mem _ a) m.2)⟩
  obtain ⟨ω, mem, low⟩ : ∃ ω ∈ 𝒯, ∀ y, exp ((flow Γ).pos y / 2 - |(flow Γ).pos y|) ≤ ω y := by
    obtain ⟨ω, m, rfl⟩ := tame
    refine ⟨_, 𝒯.smul_mem (fdeg n : ℝ) (x := ω) ⟨m, Submodule.subset_span wide.1⟩, fun y => le_of_mul_le_mul_right ?_ (exp_pos (-(flow Γ).pos y))⟩
    have l : exp (-(flow Γ).pos y / 2 - 1 * |(flow Γ).pos y|) ≤ _ := (wide.2 (incl Γ y) y.2).trans (profileDivisor_incl y).le
    rw [← exp_add]; exact le_of_eq_of_le (congrArg exp (by ring)) (l.trans_eq (mul_right_comm ..))
  obtain ⟨M₀, M0, top⟩ := exists_mild mem.1
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt one_half_pos (3 + 6 * (M₀ * 3 * ∑' j : ℕ, exp (-1 / 2) ^ j))
  let ψ (y : flow Γ) := max (2 - |(flow Γ).pos y| / w) 0
  have sub : tsupport ψ ⊆ {y | |(flow Γ).pos y - 0| ≤ 2 * w} := closure_minimal (fun y z => show |_ - 0| ≤ 2 * w from
    not_lt.1 fun l => z (max_eq_right (sub_nonpos.2 ((le_div_iff₀ w0).2 (by simpa using l.le))))) (isCompact_abs_pos_sub_le ..).isClosed
  obtain ⟨θ, -, ⟨B, -, -, a, b, -⟩, M, k⟩ := exists_signed (ψ := ψ) (r := 1) (Powers.Bands.exists_spectrum R).choose_spec half
    ⟨fun _ => le_max_right .., by fun_prop, (isCompact_abs_pos_sub_le ..).of_isClosed_subset isClosed_closure sub⟩
    (fun y m => (sub_zero ((flow Γ).pos y) ▸ (sub m).out).trans_lt (by linarith)) le_rfl ε0
  have near {y} (l : (flow Γ).pos y ≤ 1) : |θ y - ψ y| ≤ ε * 3 := by grw [(k y).2.1, show (flow Γ).pos y / 4 ≤ 1 by linarith, exp_one_lt_three]
  have good : θ ∈ 𝒯 := by
    refine ⟨⟨|M| * exp 4, fun y => ?_⟩, (Submodule.add_mem_iff_left _ (Submodule.subset_span (by assumption))).1 (Submodule.subset_span (by assumption : IsTheta _ (profileDivisor Γ θ + B)))⟩
    obtain l | l := lt_or_ge 1 ((flow Γ).pos y); rw [(k y).1 l, abs_zero]; positivity
    grw [(k _).2.2, mul_assoc, ← exp_add]; gcongr ?_ * exp ?_; exacts [le_abs_self M, by clear * - l; grind]
  obtain ⟨r, far⟩ := (((tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul |M|).eventually_le_const (u := 6 * ε) (by simpa)).exists
  obtain ⟨S, sum, eq⟩ : ∃ S ∈ 𝒯, ∀ y, S y = ∑ j ∈ Finset.Iic r, ω (y * ((flow Γ).real (-j))⁻¹) := ⟨_, 𝒯.sum_mem (t := .Iic r) fun j _ => shift mem (-j), fun _ => Finset.sum_apply ..⟩
  have term (y) {j} (l : j ≤ r) : exp (((flow Γ).pos y + j) / 2 - |(flow Γ).pos y + j|) ≤ S y := by
    rw [eq]; exact (Finset.single_le_sum (fun _ _ => (exp_pos _).le.trans (low _)) (Finset.mem_Iic.2 l)).trans' (by grw [← low, e, sub_neg_eq_add])
  have m := shift (sub_mem good (𝒯.smul_mem (6 * ε) sum)) s
  refine ⟨_, ⟨m.1, fun y => ?_, fun {y} => ?_⟩, m.2⟩ <;> rw [← e, show (flow Γ).shift ((flow Γ).real s) (θ - (6 * ε) • S) y =
    θ (y * ((flow Γ).real s)⁻¹) - 6 * ε * S (y * ((flow Γ).real s)⁻¹) from rfl] <;> generalize y * ((flow Γ).real s)⁻¹ = y
  · obtain l | l := lt_or_ge 1 ((flow Γ).pos y)
    · exact le_max_of_le_right (sub_nonpos.2 (by grw [(k y).1 l, ← term y r.zero_le]; positivity))
    obtain i | i := le_total (-(flow Γ).pos y) r
    · have x := Nat.le_ceil (-(flow Γ).pos y)
      have z : (flow Γ).pos y + ⌈-(flow Γ).pos y⌉₊ ≤ 1 :=
        (le_total (-(flow Γ).pos y) 0).elim (fun k => by simpa [Nat.ceil_eq_zero.2 k]) fun k => by linarith only [Nat.ceil_lt_add_one k]
      have : 1 / 2 ≤ S y := by grw [← term y (Nat.ceil_le.2 i), ← add_one_le_exp, abs_of_nonneg (by linarith)]; linarith only [z]
      grw [← this]; linarith only [le_of_abs_le (near l)]
    refine le_max_of_le_right (sub_nonpos.2 ?_)
    grw [le_of_abs_le (k y).2.2, ← term y r.zero_le, ← far, Function.comp_apply, mul_assoc, ← exp_add]; gcongr ?_ * exp ?_; exact le_abs_self M
    have := r.cast_nonneg (α := ℝ); rw [Nat.cast_zero, add_zero, abs_of_nonpos] <;> linarith only [this, i]
  intro l
  have : S y ≤ M₀ * 3 * ∑' j : ℕ, exp (-1 / 2) ^ j := by
    grw [← (summable_geometric_of_lt_one (exp_pos (-1 / 2)).le (by norm_num)).sum_le_tsum (.Iic r) fun _ _ => by positivity, eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    grw [le_of_abs_le (top _), e, ← exp_one_lt_three, ← exp_nat_mul, mul_assoc, ← exp_add]; gcongr _ * exp ?_; linarith only [le_abs_self ((flow Γ).pos y - -j), (abs_le.1 l).1, w1]
  grw [this]; linarith only [small, (abs_le.1 (near (y := y) (by linarith [le_of_abs_le l]))).1, show _ ≤ ψ y from le_max_left .., (div_le_one w0).2 l]

theorem IsPeak.exists_le [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] {Y : GaussianFoundations.Flow} {P : Type} {c : P → Chain n} {τ : P → (Y → ℝ) →ₗ[ℝ] ℝ} {θ}
    (s : IsPeak w (-σ) θ) (h : Lies c τ) (w0 : 0 < w) (w1 : w ≤ 1 / 10) :
    ∃ C > 0, ∀ p, 0 < τ p θ → ∃ t, |t - σ| ≤ 2 * w ∧ graph (c p) t ≠ 0 ∧ τ p θ ≤ C * graph (c p) t := by
  have d := Link.field_degree_pos (n := n)
  let W (x : ℝ) := max (2 - |x - -σ| / w) 0
  have near {x} (z : W x ≠ 0) : |x - -σ| ≤ 2 * w := not_lt.1 fun l => z (max_eq_right (sub_nonpos.2 ((le_div_iff₀ w0).2 l.le)))
  have two (x) : W x ≤ 2 := max_le (sub_le_self _ (by positivity)) zero_le_two
  have mem : W ∘ Y.pos ∈ mild Y := ⟨2 * exp (2 * |σ| + 2), fun y => by
    by_cases z : W (Y.pos y) = 0; rw [Function.comp_apply, z, abs_zero]; positivity
    have l := near z
    rw [mul_assoc, ← exp_add]; exact (abs_of_nonneg (le_max_right ..)).trans_le ((two _).trans (le_mul_of_one_le_right zero_le_two (one_le_exp (by clear * - l w1; grind))))⟩
  refine ⟨fdeg n * exp (σ + 1) * 2, by positivity, fun p pos => ?_⟩
  have le := (h.mono (p := p) s.mem mem s.le).trans_eq (h.plain p (by fun_prop) mem)
  obtain ⟨t, ne⟩ : ∃ t, graph (c p) t * turn n W t ≠ 0 := not_forall.1 fun z => (pos.trans_le le).ne' ((tsum_congr z).trans tsum_zero)
  have l := near (right_ne_zero_of_mul (right_ne_zero_of_mul ne))
  refine ⟨t, by clear * - l; grind, left_ne_zero_of_mul ne, le.trans ((tsum_eq_single t fun u => not_imp_comm.1 fun k => GraphBandOrders.graph_apart (h.fixed p) (left_ne_zero_of_mul k)
    (left_ne_zero_of_mul ne) (by have := near (right_ne_zero_of_mul (right_ne_zero_of_mul k)); clear * - this l w1; grind)).trans_le ?_)⟩
  exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right (by grw [turn, two, show t ≤ σ + 1 by clear * - l w1; grind]) (graph_nonneg ..))

end FormsAsCovers.Summit.Cover
