import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.Nome
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace SteinbergRankThree.Isogeny
open Bundles Half Torus Filter Topology
open scoped NNReal

theorem IsThetaUniformisation.of_map {G H R S : Type*} [Group G] [Group H] [Field R] [Field S] (f : R →+* S) (g : G →* H) {t : R} {P : G → Pt R} {Q : H → Pt S}
    (h : IsThetaUniformisation (f t) Q) (e : ∀ w, (P w).map f = Q (g w)) : IsThetaUniformisation t P := by
  have i {A B : Pt R} (e : A.map f = B.map f) : A = B := by simpa [Pt.ext_iff, f.injective.eq_iff] using e
  have x (w a) : f ((P w).x a) = (Q (g w)).x a := by simp [← e]
  refine ⟨fun w => f.injective ?_, i ?_, fun w => i ?_, fun v w a b => f.injective ?_, fun v w => i ?_⟩
  · simpa [← e, Pt.Lies, map_ofNat] using h.lies (g w)
  · rw [e, map_one, h.one]; simp [Pt.map]
  · simp [Pt.turn_map, e, h.inv]
  · simp [Pt.segre_map, e, x, h.segre]
  · simp [Pt.add_map, Pt.scale_map, e, h.add, show f (P (v / w)).x₀ = _ from x _ 0]

namespace Jacobi
variable [Datum] {𝕜 : Coef} {q α : Cl} {f g : Clˣ → Cl}

theorem entire_fn (h : IsFn 𝕜 f) : IsEntire 𝕜 f := fun _ _ _ => ⟨f, h, by simp⟩

theorem isFn_const (m : α ∈ 𝕜) : IsFn 𝕜 fun _ : Clˣ => α := mem_Fn.1 ((Fn 𝕜 _).algebraMap_mem ⟨α, m⟩)

theorem entire_mul (a : IsEntire 𝕜 f) (b : IsEntire 𝕜 g) : IsEntire 𝕜 fun w => f w * g w := fun R ε p => by
  obtain ⟨g₁, i, l⟩ := b R 1 one_pos
  have bounded {f : Clˣ → Cl} (h : IsFn 𝕜 f) : ∃ C, ∀ z ∈ region Clˣ R, ‖f z‖₊ ≤ C := h.exists_bound.elim fun _ l => ⟨_, l R⟩
  obtain ⟨B, i⟩ := bounded i
  obtain ⟨f', j, a⟩ := a R (ε / (B + 1)) (by positivity)
  obtain ⟨A, m⟩ := bounded j
  obtain ⟨g', k, b⟩ := b R (ε / (A + 1)) (by positivity)
  refine ⟨fun z => f' z * g' z, j.mul k, fun z r => ?_⟩
  rw [show f z * g z - f' z * g' z = (f z - f' z) * (g₁ z + (g z - g₁ z)) + (g z - g' z) * f' z by ring]
  refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ?_ ?_)
  · grw [nnnorm_mul, a z r, nnnorm_add_le, i z r, l z r]; simp
  · grw [nnnorm_mul, b z r, (m z r).trans (le_self_add (b := 1))]; simp

theorem term_mem (a : q ∈ 𝕜) (b : α ∈ 𝕜) (k) : term q α k ∈ 𝕜 := mul_mem (zpow_mem a _) (zpow_mem b _)

theorem θ_mem (h : ‖q‖ < 1) (a : q ∈ 𝕜) (b : α ∈ 𝕜) : θ q α ∈ 𝕜 ∧ HasSum (term q α) (θ q α) := by
  have : FiniteDimensional ℚ_[ℓ] 𝕜.field.toSubalgebra.toSubmodule := 𝕜.finite
  obtain ⟨s, m, (e : HasSum _ _)⟩ := cauchySeq_tendsto_of_isComplete 𝕜.field.toSubalgebra.toSubmodule.complete_of_finiteDimensional
    (fun _ => Submodule.sum_mem _ fun k _ => term_mem a b k) (cauchySeq_finset_of_summable_norm (summable_norm h α))
  rw [θ, e.tsum_eq]; exact ⟨m, e⟩

theorem hasSum_cl (h : ‖q‖ < 1) (α : Cl) : HasSum (term q α) (θ q α) :=
  let ⟨_, a, b⟩ := ((Coef.eventually_mem q).and (Coef.eventually_mem α)).exists
  (θ_mem h a b).2

theorem entire_θ (h : ‖q‖ < 1) (a : q ∈ 𝕜) (b : α ∈ 𝕜) : IsEntire 𝕜 fun w : Clˣ => θ q (α * ((w : Cl) ^ 2) ^ 2) := fun R ε p => by
  have e (w : Cl) (k) : term q (α * (w ^ 2) ^ 2) k = term q α k * w ^ (4 * k) := by simp [term, mul_zpow, zpow_mul, ← pow_mul, mul_assoc]
  let M (w : Cl) (k) := ‖term q (α * (w ^ 2) ^ 2) k‖
  have S : Summable fun k => M (ℓ ^ R)⁻¹ k + M (ℓ ^ R) k := (summable_norm h _).add (summable_norm h _)
  obtain ⟨s, l⟩ := ((tendsto_tsum_compl_atTop_zero fun k => M (ℓ ^ R)⁻¹ k + M (ℓ ^ R) k).eventually_le_const (u := (ε : ℝ)) p).exists
  refine ⟨∑ k ∈ s, fun w : Clˣ => term q α k * (w : Cl) ^ (4 * k),
    mem_Fn.1 (sum_mem fun k _ => mem_Fn.2 ((isFn_const (term_mem a b k)).mul (isFn_zpow _))), fun w m => ?_⟩
  have ⟨x, y⟩ : ‖(w : Cl)‖ ≤ ℓ ^ R ∧ ‖(w : Cl)‖⁻¹ ≤ ℓ ^ R := by simpa [region, walls, ← NNReal.coe_le_coe] using m
  simp only [Finset.sum_apply, ← e]
  refine NNReal.coe_le_coe.1 <| ((s.hasSum_iff_compl.1 (hasSum_cl h _)).norm_le_of_bounded (S.subtype _).hasSum fun ⟨k, _⟩ => ?_).trans l
  change M w k ≤ M _ k + M _ k
  simp only [M, e, norm_mul]
  obtain ⟨n, f | f⟩ := (4 * k).eq_nat_or_neg
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr _ * ?_; simpa [f] using pow_le_pow_left₀ (by positivity) x n
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    gcongr _ * ?_; simpa [f] using pow_le_pow_left₀ (by positivity) y n

theorem point_map {ρ : Cl} (h : ‖ρ‖ < 1) (w : Cl) :
    (point ρ w).map (algebraMap Cl ℂ_[ℓ]) = point (algebraMap Cl ℂ_[ℓ] ρ) (algebraMap Cl ℂ_[ℓ] w) := by
  have (α : Cl) : algebraMap Cl ℂ_[ℓ] (θ (ρ ^ 4) α) = θ (algebraMap Cl _ (ρ ^ 4)) (algebraMap Cl _ α) := by
    rw [← ((hasSum_cl (norm_pow_lt h 4) α).map (algebraMap Cl ℂ_[ℓ]) (UniformSpace.Completion.continuous_coe _)).tsum_eq]
    simp only [θ, term, Function.comp, map_mul, map_zpow₀]
  simp only [point, Pt.map, θ₁, θ₂, θ₃, θ₄, map_div₀, map_mul, this, map_pow, map_neg, map_one]

variable [TatePeriod]

theorem norm_q_lt : ‖TatePeriod.q‖ < 1 := TatePeriod.norm_q.trans_lt (inv_lt_one_of_one_lt₀ one_lt)
theorem norm_nome_lt_one : ‖(tatePeriodUnit : Cl)‖ < 1 := (norm_algebraMap' ..).trans_lt norm_q_lt

theorem θ_ne_zero (u : Clˣ) (j : ℤ) (h : |8 * j + val u| ≤ 2) : θ ((tatePeriodUnit : Cl) ^ 4) u ≠ 0 := by
  rw [← θ_shift (by simp) u.ne_zero j]
  refine mul_ne_zero (by simp [term, zpow_ne_zero]) fun z => ?_
  have s := (hasSum_cl (norm_pow_lt norm_nome_lt_one 4) (((tatePeriodUnit : Cl) ^ 4) ^ (2 * j) * u)).sub (hasSum_ite_eq 0 1)
  refine absurd ((rpow_le_iff (a := 0) (b := -1)).1 (le_of_eq_of_le (by simp [z])
    ((congrArg nnnorm s.tsum_eq).ge.trans (IsUltrametricDist.nnnorm_tsum_le_of_forall_le fun k => ?_)))) (by simp)
  obtain rfl | n := eq_or_ne k 0
  · simp [term]
  refine le_of_eq_of_le (by simp [term, n]) ((nnnorm_eq ((tatePeriodUnit ^ 4) ^ k ^ 2 * ((tatePeriodUnit ^ 4) ^ (2 * j) * u) ^ k)).trans_le (rpow_le_iff.2 ?_))
  simp only [val_mul, val_zpow, val_pow, val_nome_eq_one, abs_le] at h ⊢; push_cast
  obtain l | l : (1 : ℝ) ≤ k ∨ (k : ℝ) ≤ -1 := by norm_cast; omega
  all_goals nlinarith

theorem point_ne_zero (w : Clˣ) (d : θ₄ ((tatePeriodUnit : Cl) ^ 4) 1 ≠ 0) : ∃ a, (point (tatePeriodUnit : Cl) w).x a ≠ 0 := by
  have v (u : Clˣ) : val (-u) = val u := by simp [val]
  have r := abs_le.1 (abs_sub_round (-val w / 2))
  obtain ⟨j, e | e⟩ := (round (-val w / 2)).even_or_odd' <;> push_cast [e] at r
  · have := θ_ne_zero (-w ^ 2) j (by rw [v, val_pow, abs_le]; constructor <;> push_cast <;> linarith)
    exact ⟨0, div_ne_zero (by simpa [θ₄] using this) d⟩
  · have := θ_ne_zero (-tatePeriodUnit ^ 4 * w ^ 2) j (by simp only [v, val_mul, val_pow, val_nome_eq_one, abs_le]; constructor <;> push_cast <;> linarith)
    exact ⟨1, div_ne_zero (by simpa [θ₁] using this) d⟩

def tate (w : Clˣ) : Pt Cl := point tatePeriodUnit ((w : Cl) ^ 2)

theorem tate_uniformises {t : ℚ} (e : ofRoot (root TatePeriod.q) = t) : IsThetaUniformisation (t : Cl) tate := by
  let f := algebraMap Cl ℂ_[ℓ]
  refine .of_map f ((Units.map f.toMonoidHom).comp (powMonoidHom 2)) (Q := fun w => point (f tatePeriodUnit) w) ?_ fun w => point_map norm_nome_lt_one _
  convert uniformises (ρ := f tatePeriodUnit) ((PadicComplex.norm_extends ..).trans_lt norm_nome_lt_one) ((map_ne_zero f).2 tatePeriodUnit.ne_zero)
  let g := f.comp (algebraMap ℚ_[ℓ] Cl)
  have (e : Bool) : g (constant e (TatePeriod.q ^ 4)) = constant e (g TatePeriod.q ^ 4) := by
    rw [← ((hasSum_constant e (norm_pow_lt norm_q_lt 4)).map g ((UniformSpace.Completion.continuous_coe _).comp (continuous_algebraMap ..))).tsum_eq]
    simp only [constant, Function.comp, map_pow]
  rw [map_ratCast, ← map_ratCast g, ← e, show f tatePeriodUnit = g TatePeriod.q from rfl]
  simp only [ofRoot, root, map_div₀, map_neg, map_add, map_pow, map_inv₀, map_mul, map_ofNat, this]

theorem tate_ne_zero (e : tate 1 = ⟨1, 0, 1⟩) (w : Clˣ) : ∃ a, (tate w).x a ≠ 0 := by
  have n : (tate 1).x₀ ≠ 0 := by simp [e]
  rw [tate, point] at n
  rw [tate, ← Units.val_pow_eq_pow_val]
  exact point_ne_zero _ (div_ne_zero_iff.1 n).2

theorem tate_period (w : Clˣ) : tate w = (tate (tatePeriodUnit ^ 4 * w)).scale ((tatePeriodUnit : Cl) ^ 16 * (w : Cl) ^ 8) := by
  rw [tate, ← point_period tatePeriodUnit.ne_zero (by simp) 2, tate]
  congr 1
  · simp [term]; ring
  · congr 1; simp; ring

theorem tate_entire : (∀ a, IsEntire ⊥ fun w => (tate w).x a) ∧ IsEntire ⊥ fun w => (tate w).η := by
  have h := norm_pow_lt norm_nome_lt_one 4
  have n : (tatePeriodUnit : Cl) ∈ (⊥ : Coef) := Coef.algebraMap_mem ..
  have m := pow_mem n 4
  have e {α} := entire_θ (α := α) h m
  have s : IsEntire ⊥ fun w : Clˣ => (w : Cl) ^ 2 := entire_fn (Half.isFn_val.pow 2)
  have d {f : Clˣ → Cl} {c} (e : IsEntire ⊥ f) (m : c ∈ (⊥ : Coef)) : IsEntire ⊥ fun w => f w / c := entire_mul e (entire_fn (isFn_const (inv_mem m)))
  have c {α} (a : α ∈ (⊥ : Coef)) := (θ_mem h m (mul_mem a (pow_mem (one_mem _) 2))).1
  have o := one_mem (⊥ : Coef)
  exact ⟨Fin.forall_fin_two.2 ⟨d (e (neg_mem o)) (c (neg_mem o)),
    d (entire_mul (entire_fn (isFn_const n)) (entire_mul s (e (neg_mem m)))) (c (neg_mem o))⟩,
    d (entire_mul (entire_mul s (e m)) (e o)) (mul_mem (mul_mem o (c m)) (c o))⟩

end Jacobi
open Jacobi

theorem exists_parameter {ρ : ℝ} (p : 0 < ρ) (h : ρ < 1) : ∃ τ, parameter τ = ofRoot ((root ρ : ℝ) : ℂ) := by
  have l := Real.log_neg p h
  refine ⟨⟨(-Real.pi / 2 / ρ.log : ℝ) * Complex.I - 1, by
    simpa [-Complex.ofReal_div] using div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) l⟩, ?_⟩
  rw [parameter, ofReal_root, quarter]; congr 2
  conv_rhs => rw [← Real.exp_log p, Complex.ofReal_exp]
  congr 1; simp; field_simp

instance Tate.nonempty [Datum] : Nonempty Tate := by
  have T : Tendsto (fun m : ℕ => 2 * (ℓ / (ℓ * m + 1) : ℝ)) atTop (𝓝 (2 * 0)) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (one_pos.trans one_lt)))).const_mul 2
  obtain ⟨m, ρ, ⟨p, l⟩, e⟩ := ((mul_zero (2 : ℝ) ▸ T).eventually solve_real).exists
  have P := one_pos.trans one_lt
  obtain ⟨τ, f⟩ := exists_parameter (ρ := ρ) (p.lt_of_ne fun z => absurd e (by rw [← z, root]; simp; positivity)) (by linarith)
  have N : ‖(ℓ / (ℓ * m + 1) : ℚ_[ℓ])‖ = (ℓ : ℝ)⁻¹ := by
    have := (Padic.norm_natCast_eq_one_iff (p := ℓ) (n := ℓ * m + 1)).2 (by simp)
    push_cast at this; simp [this]
  obtain ⟨q, n, r⟩ := solve_padic N
  let _ : TatePeriod := ⟨q, n.trans N⟩
  have U := tate_uniformises (t := ofRoot (2 * (ℓ / (ℓ * m + 1)))) (by rw [show root TatePeriod.q = _ from r]; simp [ofRoot])
  refine ⟨_, τ, ?_, tate, U, ⟨fun a => ⟨⟨_, tate_entire.1 a⟩, 4, by simp, fun w => by simp [tate_period w]⟩, tate_ne_zero U.one⟩,
    ⟨_, tate_entire.2⟩, 4, by simp, fun w => by simp [tate_period w]⟩
  rw [f, ofRoot, ofRoot, inv_pow, inv_pow, ← Complex.ofReal_pow, e]; simp

end SteinbergRankThree.Isogeny
