import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.ConvolutionMeans

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Asymptotics Filter Topology Polynomial

variable {n k N j : ℕ} {ι κ : Type} {H σ δ u : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {c : ℤ}

def multiples : Filter ℂ[X][X] where
  sets := {S | ∃ Q : ℂ[X][X], Q.evalEval 0 0 = 1 ∧ ∀ F, Q * F ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨Q, e, h⟩ s => ⟨Q, e, fun F => s (h F)⟩
  inter_sets := fun ⟨Q, a, b⟩ ⟨F, c, d⟩ => ⟨Q * F, by rw [evalEval_mul, a, c, one_mul], fun G => 
    ⟨by rw [mul_assoc]; exact b _, by rw [mul_comm Q, mul_assoc]; exact d _⟩⟩

theorem tame_xi (o : 0 ≤ σ) (lt : σ < 4⁻¹) {U : ι → Forms (k + 2)} (h : U ∈ tame (harish σ ·.1) ι) : U ∈ tame (xi (4 * σ)) ι := fun B b M => by
  obtain ⟨⟨C, h⟩, D, -, le⟩ := And.intro (h B b M) (harish_le_xi k o (by linarith) M)
  refine ⟨|C| * D, fun i x m s => (h i x m s).trans ((mul_le_mul (le_abs_self _) (le x.1 ⟨m.2, ?_⟩) ((harish_moderate o).choose_spec.nonneg _) (abs_nonneg _)).trans_eq
    (mul_assoc ..).symm)⟩
  change ‖detAt x‖ ≤ M ∧ ‖detAt x‖⁻¹ ≤ M
  rw [size] at s; constructor <;> linarith [norm_nonneg (detAt x), inv_nonneg.2 (norm_nonneg (detAt x)), show 0 ≤ ‖x.2.1‖ + ‖x.2.1‖⁻¹ + ‖yAt x‖ by positivity]

variable (ι σ μ) in
def higher : Submodule ℂ (ι → Forms (k + 2)) := .span ℂ {V | ∃ B, Deg (-1) B ∧ ∃ U ∈ sources ι σ μ, V = fun i => B (U i)}

theorem higher_of (A : ι → FormOperator (k + 2)) (h : ∀ B, Deg (-1) B → ∀ U ∈ sources ι σ μ, (fun i => A i (B (U i))) ∈ higher ι σ μ) :
    ∀ V ∈ higher ι σ μ, (fun i => A i (V i)) ∈ higher ι σ μ :=
  show higher ι σ μ ≤ (higher ι σ μ).comap (.piMap A) from Submodule.span_le.2 fun _ ⟨B, b, U, u, e⟩ => e ▸ h B b U u

theorem solid_higher : Solid (higher (κ × Datum k H) σ μ) := fun V v f bd =>
  higher_of (fun a => f a.2 • 1) (fun B b U u => Submodule.subset_span ⟨B, b, _, solid_sources U u f bd, by simp⟩) V v

theorem loses_leafOp : Loses (higher ι σ μ) j fun _ => leafOp := loses_of (fun _ => rightD_comm (Capelli.ops_le_special deg_leafOp.mem)) <|
  higher_of _ fun _ b U u => Submodule.subset_span ⟨_, deg_leafOp.mul b, U, u, rfl⟩

theorem higher_le (o : 0 ≤ σ) (lt : σ < 4⁻¹) (h : 4 * σ < u) {V} (v : V ∈ higher (κ × Datum k H) σ μ) (φ) :
    (fun a => mollify φ a.2.R (V a) a.2.x ∅) =O[⊤] fun a => a.2.R ^ (-1 : ℤ) * a.2.unit u := by
  induction v using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨B, b, U, s, rfl⟩ := m
    exact ((b.fil (.base le_rfl (one_mem _))).mollify_le (by positivity) h (tame_xi o lt s.1) H φ).comp_tendsto (k := fun a => (a, a.2)) le_top
  | zero => exact (isBigO_zero ..).congr_left (by simp)
  | add _ _ _ _ a b => exact (a.add b).congr_left (by simp)
  | smul c _ _ a => exact (a.const_mul_left c).congr_left (by simp)

theorem sub_mem_higher (z : ℂ) {q : ℂ[X]} {U} (h : U ∈ smooth (sources (κ × Datum k H) σ μ) (2 * q.natDegree)) : (fun a =>
    (aeval (block (rgt a.2) (leafOp + algebraMap ℂ _ z)) q - aeval (block (rgt a.2) (latOp + algebraMap ℂ _ (z - (k + 1)))) q : FormOperator _) (U a)) ∈ higher _ σ μ := by
  obtain ⟨t, et⟩ : ∃ t : FormOperator (k + 2), leafOp + algebraMap ℂ _ z = t := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s : FormOperator (k + 2), latOp + algebraMap ℂ _ (z - (k + 1)) = s := ⟨_, rfl⟩
  have lt : Loses (higher (κ × Datum k H) σ μ) 1 fun _ => t := et ▸ loses_leafOp.add (loses_const _)
  have ls : Loses (sources (κ × Datum k H) σ μ) 1 fun _ => s := es ▸ (loses_op deg_latOp.mem).add (loses_const _)
  have diff {N U} (u : U ∈ smooth (sources (κ × Datum k H) σ μ) N) : (fun a => (t - s) (U a)) ∈ smooth (higher _ σ μ) N := by
    obtain ⟨A, B, d, e⟩ := leafOp_sub (n := k + 2)
    have this (i) : (fun a => A i (B i (U a))) ∈ smooth (higher _ σ μ) N := fun L l => Submodule.subset_span
      ⟨_, (d i).1, _, loses_op (j := 0) (d i).2 N U u L l, funext fun _ => rightDerivWord_comm (rightD_comm (Capelli.ops_le_special (d i).1.mem)) L _⟩
    rw [show t - s = ∑ i, A i * B i by rw [← et, ← es, e]; simp only [Algebra.algebraMap_eq_smul_one]; push_cast; module]
    convert sum_mem (t := .univ) fun i _ => this i; simp
  have pow (j : ℕ) : ∀ N, ∀ U ∈ smooth (sources (κ × Datum k H) σ μ) (N + 2 * j),
      (fun a => (block (rgt a.2) t ^ j - block (rgt a.2) s ^ j : FormOperator _) (U a)) ∈ smooth (higher _ σ μ) N := by
    induction j with
    | zero => intro _ _ _; simp only [pow_zero, sub_self]; exact zero_mem _
    | succ j p =>
      intro N U u
      have v := (loses_block solid_sources.rgt ls).pow j (N + 2) U (smooth_mono u)
      convert sub_mem (sub_mem (loses_block solid_higher.rgt lt N _ (p _ U (smooth_mono u))) (((solid_higher.rgt 0 0).sub lt) N _ (diff (smooth_mono v))))
        (diff ((((solid_sources.rgt 1 1).sub (loses_const 1)).sub ls) N _ (smooth_mono v))) with a
      simp only [Pi.sub_apply, ← Module.End.mul_apply, ← LinearMap.sub_apply]; congr 1
      rw [pow_succ', pow_succ', map_one]; generalize block (rgt a.2) t ^ j = x, block (rgt a.2) s ^ j = y; unfold block; noncomm_ring
  rw [et, es]
  convert sum_mem fun j (m : j ∈ Finset.range (q.natDegree + 1)) =>
    Submodule.smul_mem _ (q.coeff j) (smooth_le (pow j 0 U (smooth_mono h (by have := Finset.mem_range.1 m; omega))))
  simp [aeval_eq_sum_range, smul_sub]

theorem eventually_degree (Q : ℂ[X][X]) : ∀ᶠ d in atTop, ∀ c, (Q.eval (C c)).natDegree ≤ d :=
  ((eventually_all_finset Q.support).2 fun j _ => eventually_ge_atTop (Q.coeff j).natDegree).mono fun d h c => by
    rw [eval_eq_sum]; exact natDegree_sum_le_of_forall_le _ _ fun j m => by beta_reduce; grw [← map_pow, natDegree_mul_C_le, h j m]

def gain (δ : ℝ) (a : Datum k H) : ℝ := (a.R * a.l) ^ (1 - δ) / a.R ^ (4 * (k + 1))

theorem unit_le (p : 0 ≤ δ) (h : u + 2 * δ ≤ 1) : (fun a : κ × Datum k H => a.2.unit u / a.2.l) =O[⊤] (gain δ ·.2) := isBigO_top.2 ⟨H ^ δ, fun ⟨_, a⟩ => by
  have := a.radius; have one := a.one; have := (one_le_len a).1
  have le : a.l ≤ H * a.R := (le_self_pow₀ one two_ne_zero).trans a.near
  simp only [gain, Datum.unit]; rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  grw [show u ≤ 1 - δ - δ by linarith, Real.rpow_sub a.R_pos, Real.rpow_sub (x := a.l) (by positivity), Real.rpow_le_rpow (by positivity) le p]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_one]; apply le_of_eq; field_simp⟩

theorem Tower.gains (o : 0 ≤ σ) (lt : σ < 4⁻¹) (sep : Separates σ μ) {X : ℕ → ℝ → FormOperator (k + 2)} (h : Tower c X) (m : ℤ) : ∀ᶠ Q in multiples, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ N in atTop, ∀ {κ H U},
    U ∈ smooth (sources (κ × Datum k H) σ μ) N →
      (fun a => Q.sum fun j q => aeval (block (rgt a.2) (leafOp + algebraMap ℂ _ m)) q (X j a.2.R (U a)) a.2.x ∅) =O[⊤] fun a => a.2.R ^ c * gain δ a.2 := by
  induction h with
  | zero => exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ _ => (isBigO_zero ..).congr_left (by simp [sum_def])
  | add _ _ a b =>
    exact (a.and b).mono fun _ h => (h.1.and h.2).mono fun _ h => (h.1.and h.2).mono fun _ h _ _ _ u =>
      ((h.1 u).add (h.2 u)).congr_left (by simp [sum_def, Finset.sum_add_distrib])
  | @mono i φ A le mem =>
  obtain ⟨Q, one, δ₀, pos, N₀, gains⟩ := sep (φ.w + i + 2 * (m - (k + 1)))
  refine ⟨Q.comp (-.X), by simpa [evalEval] using one, fun F => ?_⟩
  obtain ⟨d, d₁, d₂⟩ := ((eventually_degree Q).and (eventually_degree F)).exists
  rw [Set.mem_ofPred_eq]
  filter_upwards [Ioo_mem_nhdsGT pos, Ioo_mem_nhdsGT (show 0 < (1 - 4 * σ) / 2 by linarith)] with δ small tiny
  filter_upwards [eventually_ge_atTop (N₀ + 4 * d)] with N big κ H U u
  replace u := loses_op (j := 0) mem N U u
  let Z : Submodule ℂ (κ × Datum k H → FormOperator (k + 2)) := ⟨⟨⟨{D | (fun a => D a (A (U a)) a.2.x ∅) =O[⊤] fun a => a.2.R ^ c * gain δ a.2}, fun a b => IsBigO.add a b⟩, isBigO_zero ..⟩,
    fun c _ a => IsBigO.const_mul_left a c⟩
  have ev (t : κ × Datum k H → FormOperator (k + 2)) (q : ℂ[X]) (a) : aeval (block (rightOperatorMatrix k κ H) t) q a = aeval (block (rgt a.2) (t a)) q := aeval_pi_apply₂ ..
  refine IsBigO.congr_left (tower (r := rightOperatorMatrix k κ H) (t := fun _ => leafOp + algebraMap ℂ _ m) (fun j a => φ.tower i j a.2.R) (φ.w + i)
    (fun j b c => funext fun a => (commute_rgt_of_commute_rightD a.2 (rightD_comm (Subalgebra.smul_mem _ (Thom.conv_sym _ _).1 _) false) b c).eq)
    (fun j => funext fun a => by simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_mul, mul_add, φ.leafOp_tower, Algebra.commutes]; abel)
    (Q.comp (-.X) * F) Z fun j z => ?_) fun a => by simp only [sum_def, Finset.sum_apply, LinearMap.sum_apply, Forms.sum_apply, Pi.mul_apply, ev]; rfl
  obtain ⟨y, ey⟩ : ∃ y : ℂ, m + (φ.w + i - z) / 2 = y := ⟨_, rfl⟩
  have lose : Loses (sources (κ × Datum k H) σ μ) 2 _ := loses_block solid_sources.rgt ((loses_op deg_latOp.mem).add (loses_const (y - (k + 1))))
  have v := lose.poly (d₂ z) (N₀ + 2 * d) _ (smooth_mono u)
  replace gains : Gains σ μ δ₀ N₀ _ := gains (-z)
  rw [show ((φ.w + i + 2 * (m - (k + 1)) : ℤ) + -z) / 2 = y - (k + 1) by push_cast; linear_combination ey] at gains
  have main := Gains.mollify_le @gains o (fun a t => block_pair (rgt_rightF_mem_tied a t) (add_mem (tied_lat a t) (algebraMap_mem _ _)) _) (smooth_mono v)
    (smooth_le (lose.poly (d₁ (-z)) N₀ _ v)).2.1 ((BumpWithPhaseWeight.step i)^[j] φ).1
  have rest := higher_le (u := 1 - 2 * δ) o lt (by linarith [tiny.2]) (sub_mem_higher y (q := Q.eval (C (-z)) * F.eval (C z))
    (smooth_mono u (by grw [natDegree_mul_le, d₁, d₂]; omega))) ((BumpWithPhaseWeight.step i)^[j] φ).1
  refine (IsBigO.mul (f₁ := fun a => (a.2.R : ℂ) ^ i) (.of_norm_le fun a => by simpa [abs_of_pos a.2.R_pos] using zpow_le_zpow_right₀ a.2.radius le) <|
    (main.trans (.of_norm_le fun a => ?_)).add ((rest.trans (isBigO_top.2 ⟨H, fun a => ?_⟩)).trans (unit_le (u := 1 - 2 * δ) small.1.le (by simp)))).congr_left fun a => ?_
  · have := a.2.R_pos; have := a.2.one
    rw [Real.norm_of_nonneg (by positivity), gain]; gcongr; exacts [one_le_mul_of_one_le_of_one_le a.2.radius this, small.2.le]
  · have := a.2.R_pos; have one := a.2.one; have := (le_self_pow₀ one two_ne_zero).trans a.2.near
    rw [Datum.unit, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]; field_simp; linarith
  simp only [Pi.mul_apply, ev, Pi.add_apply, Pi.algebraMap_apply, add_assoc, ← map_add (algebraMap ℂ _), ey, eval_mul, eval_comp, eval_neg, eval_X, ← map_neg C]
  simp only [LinearMap.sub_apply, map_sub (mollify ..), map_mul, Module.End.mul_apply, Forms.sub_apply, Pi.sub_apply]
  exact congrArg _ (add_sub_cancel ..)

end FormsAsCovers.Summit.Tempered.Leaf
