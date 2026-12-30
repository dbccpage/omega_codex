import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.SiegelBound
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Main

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory
open scoped NNReal

theorem exists_monomial_of_le {C : ℝ} : ∀ (d : ℕ) (q : Polynomial ℝ), (∀ w > 0, |q.eval w| ≤ C * w ^ d) → ∃ c, ∀ w > 0, q.eval w = c * w ^ d
  | 0, q, h => by
    obtain ⟨r, l, e⟩ := PolyOn.of_le (n := q.natDegree + 1) (s := .univ) ⟨q, q.degree_le_natDegree.trans_lt (mod_cast lt_add_one _), fun _ _ => rfl⟩
      univ_mem ((eventually_gt_atTop 0).mono h).frequently
    rw [Polynomial.eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 l)] at e
    exact ⟨r.coeff 0, by simp [e]⟩
  | d + 1, q, h => by
    have : |q.eval 0| ≤ C * 0 ^ (d + 1) := le_on_closure (s := .Ioi 0) h (by fun_prop) (by fun_prop) (by simp)
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.2 (q.coeff_zero_eq_eval_zero.trans (by simpa using this))
    refine (exists_monomial_of_le (C := C) d q fun w p => le_of_mul_le_mul_left ?_ p).imp fun c e w p => by simp [e w p]; ring
    simpa [abs_of_pos p, pow_succ', mul_left_comm] using h w p

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] (L : Label K P Γ H) (p : Polarisation P Γ)

theorem Polarisation.exists_steep : ∃ (C : ℕ) (θ : P → Cl), IsFn ⊥ θ ∧ (IsFn ⊥ fun z => (θ z)⁻¹) ∧ (∀ z, θ z ≠ 0) ∧
    ∀ ε > 0, ∀ᶠ R in atTop, ∀ z ∉ region P R, ‖θ z‖₊ * height z ≤ ε * p.ω z ^ (C + 1) := by
  obtain ⟨⟨x⟩, C, h⟩ := And.intro (Leaf.nonempty (P := P)) p.ample.2
  obtain ⟨s, h, e⟩ := h (level x)
  obtain ⟨θ, m⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun n => by simpa [n, maxNorm] using (e (level_le.1 le_rfl)).symm
  specialize h θ m
  refine ⟨C, fun z => θ z ^ (C + 1), h.isFn.pow _, by simpa using h.inv.pow (C + 1), fun z => pow_ne_zero _ (h.ne_zero z), fun ε e => ?_⟩
  have := nnnorm_pos.2 (h.ne_zero x); have := p.pos x; have := ell_pos; have := height_pos x
  filter_upwards [h.eventually_mem (ε := ε / ((ℓ * height x) ^ C / (‖θ x‖₊ / p.ω x) ^ C)) (by positivity)] with R l z n
  have := p.pos z
  have a := not_lt.1 (mt (l z) n)
  have b := h.decay x z
  rw [mul_pow, mul_assoc, ← le_div_iff₀' (by positivity)] at b
  rw [← div_le_iff₀ this, le_div_iff₀ (by positivity)] at a
  grw [← a, ← b]
  exact le_of_eq (by rw [div_pow, nnnorm_pow]; field_simp; ring)

namespace Label

theorem exists_sections_ne_bot : ∃ w > 0, L.sections (p.cocycle w) ≠ ⊥ := by
  lamination_instances P Γ H
  obtain ⟨⟨x⟩, ⟨g₀, win⟩, C, θ, fn, inv, ne, steep⟩ := And.intro (Leaf.nonempty (P := P)) (And.intro L.nonempty p.exists_steep)
  obtain ⟨R, r⟩ := exists_region x
  have ℓ0 := ell_pos
  obtain ⟨c, c0, low⟩ := (domain_region ⊥ R).exists_pos fn.nefOn fun z _ => nnnorm_pos.2 (ne z)
  obtain ⟨a, up⟩ := exists_nef_le (p.ample.nef ⊥ R)
  let M := (ℓ : ℝ≥0) ^ (R + 1) * height x
  have M1 : 1 ≤ M := one_le_mul (one_le_pow₀ one_lt_ell.le) (one_le_height x)
  have far {ε} (e : 0 < ε) : ∀ᶠ R in atTop, ∀ z ∉ region P R, ‖θ z‖₊ * (M * height z) ≤ ε * p.ω z ^ (C + 1) :=
    (steep (ε / M) (by positivity)).mono fun R h z n => by grw [mul_left_comm, h z n, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨R', l, small⟩ := ((eventually_ge_atTop R).and (far (ε := (ℓ : ℝ≥0)⁻¹ * c / (a + 1) ^ (C + 1)) (by positivity))).exists
  obtain ⟨U, o, m, apart⟩ := exists_apart P Γ R' g₀
  have Z := o.inter L.isOpen_window
  have pat : (p.cocycle 1 ^ (C + 1)).Patches (fun _ : Unit => U ∩ L.window) (fun _ => region P R) (fun _ i z => ‖θ z‖₊ ^ expo 1 i)
      (fun _ (i : σ) z => (‖θ z‖₊ * (M * height z)) ^ expo 1 i) (1 / 2) := by
    refine ⟨one_half_pos, fun _ => Z.measurableSet, fun _ => ⟨R, le_rfl⟩, fun _ => ((IsCount.expo 1).size_le_pow c0).imp
      fun t h => h.mono fun i h z m => by grw [h, low z m], fun _ => ?_, fun {γ} _ _ n ⟨g, u, v⟩ => ?_⟩
    · refine ((p.keeps_weight 1).pow _).decays_of_ratio (by ordinary) ((fn.isMult.isWeight.mul (by ordinary)).power (.expo _)) fun t => ?_
      obtain ⟨η, e, h⟩ := exists_pos_pow_exponent_le_size (σ := σ) one_pos t
      exact (far e).exists.imp fun R k _ => h.mono fun i h g z m => by grw [k z m.2, mul_pow, h, pow_right_comm]; rfl
    filter_upwards [inv_pow_exponent_le_size (s := 1) (t := -(1 / 2)) (by norm_num)] with i h z m
    grw [← h, Cocycle.pow_apply, p.cocycle_toFun, pow_right_comm, nnnorm_pow, ← mul_pow, ← mul_pow]
    gcongr ?_ ^ _
    grw [small _ fun h => n (apart γ g u.1 v.1 _ h (by simpa using region_mono l m)), mul_left_comm, nnnorm_pow, ← mul_pow, p.keeps,
      (up z m).trans (le_self_add (b := 1)), div_mul_cancel₀ _ (by positivity), low z m]
  have T := isProjection_taylorPoly (tendsto_exponent_div (σ := σ) zero_le_one) one_pos x
  have onto := pat.onto (L := L) (fun _ => Set.inter_subset_right) (fun _ => T.isOper) fun _ => by
    refine (Coef.eventually_has x).mono fun 𝕜 has R' => .of_forall fun i h s => ?_
    generalize expo 1 i = n at s ⊢
    have a := (fn.pow n).mono (bot_le (a := 𝕜))
    have b : (fun z => (θ z)⁻¹ ^ n * h z) ∈ Sec 𝕜 (region P R) fun _ => 1 := ⟨((inv.pow n).mono bot_le).mul s.1, fun z m => by
      grw [nnnorm_mul, s.2 z m]; simp [ne]⟩
    refine ⟨(θ · ^ n) * taylorPoly n x _, ⟨a.mul ((isLinear_taylorPoly has n).isFn b.1), fun z _ => ?_⟩,
      (taylorPoly_mul a b.1 n x).trans (congrArg _ (by ext; simp [ne])), by simp⟩
    grw [Pi.mul_apply, nnnorm_mul, taylorPoly_le_pow b r (one_le_mul M1 (one_le_height z)), one_mul, nnnorm_pow, ← mul_pow]
    rw [mul_assoc]
    refine mul_le_mul_right (pi_nnnorm_le_iff.2 fun v => ?_) _
    grw [Pi.sub_apply, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, coord_le_height, coord_le_height]
    exact max_le (le_mul_of_one_le_left' (one_le_height x)) (le_mul_of_one_le_right' (one_le_height z))
  refine ⟨(C + 1 : ℕ) * 1, by positivity, fun e => ?_⟩
  rw [sections_congr (p.cocycle_nat_mul _ 1)] at e
  have h := L.rdim_range_of_isProjection Z.measurableSet T
  rw [LinearMap.range_eq_bot.2 (LinearMap.ext fun u => by simpa [e, eq_comm] using onto fun _ => u), realModuleDim_bot, Set.inter_assoc, Set.inter_self] at h
  have : 0 < volume.real (U ∩ L.window) := ENNReal.toReal_pos (Z.measure_ne_zero _ ⟨g₀, m, win⟩)
    (measure_ne_top_of_subset (Set.inter_subset_right.trans subset_closure) L.bounded.measure_ne_top)
  exact h.not_lt (by have := L.unit_pos; positivity)

theorem exists_realModuleDim_sections_eq : ∃ c > (0 : ℝ), ∀ w > 0, realModuleDim₂ (L.sections (p.cocycle w)) = c * w ^ Fintype.card (Var P) := by
  obtain ⟨q, -, e⟩ := polyOn_Ioi (a := 0) (f := fun w => realModuleDim₂ (L.sections (p.cocycle w))) fun b o =>
    (((p.net H).regular L (p.isWide o) (p.keeps_weight b)).polyOn (.of_forall fun _ => L.dim_T_ne_top _ _)).congr fun v m => by
      simp only [Polarisation.cocycle_net, Polarisation.weight_net]
      rw [sections_congr (p.cocycle_add o.le m), T_eq_sections (by ordinary) (by ordinary)]
  obtain ⟨C, l⟩ := L.exists_realDim_sections_cocycle_le_pow p
  obtain ⟨c, k⟩ := exists_monomial_of_le _ q fun w o => by rw [← e w o, abs_of_nonneg (realModuleDim_nonneg₂ _)]; exact l w o
  obtain ⟨w, o, n⟩ := L.exists_sections_ne_bot p
  have h (w o) := (e w o).trans (k w o)
  exact ⟨c, pos_of_mul_pos_left ((ENNReal.toReal_pos (mt Jets.dim_eq_zero.1 n) (L.dim_sections_ne_top _)).trans_eq (h w o)) (by positivity), h⟩

end Label
end SteinbergRankThree.Lam
