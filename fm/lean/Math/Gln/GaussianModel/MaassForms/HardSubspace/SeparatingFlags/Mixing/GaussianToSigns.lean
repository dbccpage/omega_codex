import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.Basic
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.Sudakov

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations Finset Function MeasureTheory ProbabilityTheory Filter Topology
open Permutations (gauss)
open scoped BigOperators
variable {L : Lin} [Ranked L] {α ι κ ν Ω : Type} [Fintype α] [Fintype ι] [Fintype κ] [Fintype ν] [MeasurableSpace Ω] {μ : Measure Ω}
  (F G : GaussianFoundations.Flag (L.Sub α)) {f g : Ω → α → ℝ} {v : ℝ}

theorem rootMeanSquare_le_norm (f : α → ℝ) : rootMeanSquare₂ f ≤ ‖f‖ := by
  cases isEmpty_or_nonempty α; · simp [rootMeanSquare₂]
  exact Real.sqrt_le_iff.2 ⟨norm_nonneg f, expect_le univ_nonempty fun a _ => sq_le_sq.2 (by simpa using norm_le_pi_norm f a)⟩

theorem mix_le_two_mul_rms_mul (f) : mix F f ≤ 2 * rootMeanSquare₂ f * d F 0 := by simpa [mix] using mix_sub_le F 0 f

theorem mix_le_add (f g) : mix F f ≤ mix F g + mix F (f - g) := by simpa using mix_add_le F g (f - g)

theorem lipschitz_mix : LipschitzWith (2 * d F 0).toNNReal (mix F) := .of_le_add_mul' _ fun f g => by
  have := d_nonneg F 0
  grw [mix_le_add F f g, mix_le_two_mul_rms_mul F (f - g), rootMeanSquare_le_norm, dist_eq_norm, mul_right_comm]

theorem integrable_mix (h : ∀ a, Integrable (f · a) μ) : Integrable (fun z => mix F (f z)) μ :=
  memLp_one_iff_integrable.1 ((lipschitz_mix F).comp_memLp (map_zero (seminorm F)) (memLp_one_iff_integrable.2 (.of_eval h)))

variable (μ) in
structure Small (f : Ω → α → ℝ) (v : ℝ) : Prop where
  nonneg : 0 ≤ v
  memLp (a) : MemLp (f · a) 2 μ
  le (a) : ∫ z, f z a ^ 2 ∂μ ≤ v ^ 2

namespace Small
variable [IsProbabilityMeasure μ]

theorem integrable (h : Small μ f v) : Integrable (fun z => mix F (f z)) μ := integrable_mix F fun a => (h.memLp a).integrable one_le_two

theorem integrable_rootMeanSquare_and_integral_le (h : Small μ f v) : Integrable (fun z => Mixing.rootMeanSquare₂ (f z)) μ ∧ ∫ z, Mixing.rootMeanSquare₂ (f z) ∂μ ≤ v := by
  have m : MemLp f 2 μ := .of_eval h.memLp
  have c : Continuous (Mixing.rootMeanSquare₂ (α := α)) := by unfold Mixing.rootMeanSquare₂; simp only [Fintype.expect_eq_sum_div_card]; fun_prop
  have m : MemLp (fun z => Mixing.rootMeanSquare₂ (f z)) 2 μ :=
    m.of_le (c.comp_aestronglyMeasurable m.aestronglyMeasurable) (ae_of_all _ fun _ => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (rootMeanSquare_le_norm _))
  refine ⟨m.integrable one_le_two, le_of_sq_le_sq ((sub_nonneg.1 ((variance_nonneg ..).trans_eq (variance_eq_sub m))).trans ?_) h.nonneg⟩
  simp only [Pi.pow_apply, rootMeanSquare_sq₂, Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ fun a _ => (h.memLp a).integrable_sq]
  exact div_le_of_le_mul₀ (by simp) (sq_nonneg v) ((sum_le_sum fun a _ => h.le a).trans (by simp [mul_comm]))

theorem move (h : Small μ f v) : ∫ z, mix F (f z) ∂μ - ∫ z, mix G (f z) ∂μ ≤ 2 * v * d F G := by
  have := d_nonneg F G
  grw [← h.integrable_rootMeanSquare_and_integral_le.2, ← integral_const_mul, ← integral_mul_const, ← integral_sub (h.integrable F) (h.integrable G)]
  exact integral_mono ((h.integrable F).sub (h.integrable G)) ((h.integrable_rootMeanSquare_and_integral_le.1.const_mul _).mul_const _) fun _ => mix_sub_le ..

variable {F} in
theorem change (h : Small μ (f - g) v) (s : F.LawSupportedIn (.Icc (-1) 1)) (m : ∀ a, MemLp (f · a) 2 μ) :
    Integrable (fun z => mix F (g z)) μ ∧ |∫ z, mix F (f z) ∂μ - ∫ z, mix F (g z) ∂μ| ≤ 2 * v := by
  have i : Integrable (fun z => mix F (g z)) μ := integrable_mix F fun a => by simpa [Pi.sub_def] using ((m a).sub (h.memLp a)).integrable one_le_two
  refine ⟨i, ?_⟩
  grw [← h.integrable_rootMeanSquare_and_integral_le.2, ← integral_const_mul, ← integral_sub (integrable_mix F fun a => (m a).integrable one_le_two) i]
  exact norm_integral_le_of_norm_le (h.integrable_rootMeanSquare_and_integral_le.1.const_mul 2) (ae_of_all _ fun z => ((seminorm F).norm_sub_map_le_sub (f z) (g z)).trans (mix_le _ s))

end Small

variable (ν) in
abbrev gauss₂ := (gauss ν).prod (gauss ν)

theorem preserves_neg : MeasurePreserving Neg.neg (gaussianReal 0 1) (gaussianReal 0 1) := ⟨by fun_prop, by simpa using gaussianReal_map_neg (μ := 0)⟩

theorem preserves_pair (p q : ν) : MeasurePreserving (fun z => (z.1 p, z.2 q)) (gauss₂ ν) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (measurePreserving_eval _ p).prod (measurePreserving_eval _ q)

theorem small_sum [DecidableEq ι] (slot : ν → ι) (I : Finset ι) {f : ι → _ → α → ℝ} (p : 0 ≤ v) (h : ∀ i, Small (gauss₂ ν) (f i) v)
    (o : ∀ i j x y a, f j (fun k => if slot k = i then -x k else x k, y) a = if j = i then -f j (x, y) a else f j (x, y) a) :
    Small (gauss₂ ν) (fun z a => (∑ i ∈ I, f i z a) / √(Fintype.card ι)) v := by
  refine ⟨p, fun a => (memLp_finsetSum I fun i _ => (h i).memLp a).mul_const _, fun a => ?_⟩
  have m (i j) : Integrable (fun z => f i z a * f j z a) (gauss₂ ν) := ((h i).memLp a).integrable_mul ((h j).memLp a)
  simp only [div_pow, integral_div, sq (∑ _ ∈ _, _), sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => m i j, Real.sq_sqrt (by simp)]
  refine div_le_of_le_mul₀ (by simp) (sq_nonneg v) ((sum_le_sum fun i k => le_trans ?_ ((h i).le a)).trans (by grw [sum_const, nsmul_eq_mul', card_le_univ]))
  rw [integral_finsetSum _ fun j _ => m i j, sum_eq_single_of_mem i k fun j _ n => ?_]; · simp only [sq, le_rfl]
  have t := (measurePreserving_pi (fun _ : ν => gaussianReal 0 1) (fun _ => gaussianReal 0 1) (f := fun k t => if slot k = i then -t else t)
    fun k => by split_ifs; exacts [preserves_neg, .id _]).prod (.id (gauss ν))
  simpa [Prod.map, o, n, integral_neg, neg_eq_self] using t.hasLaw.integral_comp (m i j).1

def clip (B t : ℝ) : ℝ := max (-B) (min B t)

@[fun_prop] theorem continuous_clip (B) : Continuous (clip B) := by unfold clip; fun_prop
theorem clip_neg_eq_neg {B : ℝ} (p : 0 ≤ B) (t) : clip B (-t) = -clip B t := by grind [clip]
theorem abs_clip {B : ℝ} (p : 0 ≤ B) (t) : |clip B t| = min B |t| := by grind [clip]
theorem clip_eq {B t : ℝ} (p : |t| ≤ B) : clip B t = t := by grind [clip]

variable (κ) in
def part (π : α → Equiv.Perm ι) (I : Finset ι) : (ι × κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ) →ₗ[ℝ] α → ℝ :=
  .mk₂ ℝ (fun x y a => (∑ i ∈ I, ∑ k, x (i, k) * y (π a i, k)) / √(Fintype.card ι * Fintype.card κ))
    (by simp [funext_iff, add_mul, sum_add_distrib, add_div]) (by simp [funext_iff, mul_assoc, ← mul_sum, mul_div_assoc])
    (by simp [funext_iff, mul_add, sum_add_distrib, add_div]) (by intro c; simp [funext_iff, mul_left_comm _ c, ← mul_sum, mul_div_assoc])

variable (π : α → Equiv.Perm ι) (I : Finset ι)

theorem part_apply (x y a) : part κ π I x y a = (∑ i ∈ I, ∑ k, x (i, k) * y (π a i, k)) / √(Fintype.card ι * Fintype.card κ) := rfl

theorem small_pairs {e : ℝ × ℝ → ℝ} (m : MemLp e 2 ((gaussianReal 0 1).prod (gaussianReal 0 1))) (o : ∀ s t, e (-s, t) = -e (s, t)) (p : 0 ≤ v)
    (l : ∫ p, e p ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤ v ^ 2) :
    Small (gauss₂ (ι × κ)) (fun z a => (∑ i ∈ I, ∑ k, e (z.1 (i, k), z.2 (π a i, k))) / √(Fintype.card ι * Fintype.card κ)) v := by
  classical
  simpa only [sum_product, Fintype.card_prod, Nat.cast_mul] using small_sum id (I ×ˢ univ) (f := fun (i : ι × κ) z a => e (z.1 i, z.2 (π a i.1, i.2))) p
    (fun i => ⟨p, fun _ => m.comp_measurePreserving (preserves_pair ..), fun a =>
      ((preserves_pair i (π a i.1, i.2)).hasLaw.integral_comp m.integrable_sq.1).trans_le l⟩) fun i j _ _ _ => by by_cases h : j = i <;> simp [h, o]

theorem memLp_mul (n : ℕ) [NeZero n] : MemLp (fun p : ℝ × ℝ => p.1 * p.2) n ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have := (IsGaussian.memLp_id (gaussianReal 0 1) n (by simp)).integrable_norm_pow'
  exact (integrable_norm_rpow_iff (by fun_prop) (by simp [NeZero.ne]) (by simp)).1 (by simpa [mul_pow] using this.mul_prod this)

theorem small_part : Small (gauss₂ (ι × κ)) (fun z => part κ π I z.1 z.2) 1 := small_pairs π I (memLp_mul 2) (by simp) zero_le_one <| by
  have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this
  simp only [mul_pow]; rw [integral_prod_mul (· ^ 2) (· ^ 2), this]; simp

theorem contract [DecidableEq ν] (b : (ν → ℝ) →ₗ[ℝ] (ν → ℝ) →ₗ[ℝ] α → ℝ) {u : ℝ → ℝ} (c : Continuous u) (l : ∀ t, |u t| ≤ 1) (o : ∫ t, u t ∂gaussianReal 0 1 = 0) :
    ∫ z, mix F (b (u ∘ z.1) (u ∘ z.2)) ∂gauss₂ ν ≤ 𝔼 y : ν → Bool, 𝔼 x : ν → Bool, mix F (b (sgn ∘ x) (sgn ∘ y)) := by
  let q (s t) := (1 + sgn s * u t) / 2
  let w (s : ν → Bool) (x : ν → ℝ) := ∏ k, q (s k) (x k)
  have p (s x) : 0 ≤ w s x := prod_nonneg fun k _ => by have := abs_le.1 (l (x k)); simp only [q, sgn]; split_ifs <;> linarith
  have e (x) : u ∘ x = ∑ s, w s x • sgn ∘ s := by
    ext k
    have := Fintype.prod_sum fun j s => q s (x j) * if j = k then sgn s else 1
    rw [Fintype.prod_eq_single k fun j n => by simp [n, q, sgn]; ring] at this
    simp only [prod_mul_distrib, Fintype.prod_ite_eq'] at this
    simp only [Finset.sum_apply]; exact .trans (by simp [q, sgn]; ring) this
  have j : Integrable u (gaussianReal 0 1) := .of_bound c.aestronglyMeasurable 1 (ae_of_all _ l)
  have i (s) : Integrable (w s) (gauss ν) := .fintype_prod (f := fun k => q (s k)) fun _ => ((integrable_const 1).add (j.const_mul _)).div_const 2
  have m (s) : ∫ x, w s x ∂gauss ν = 2⁻¹ ^ Fintype.card ν := (integral_fintype_prod_eq_prod fun k => q (s k)).trans <| by
    simp [q, integral_div, integral_add (integrable_const 1) (j.const_mul _), integral_const_mul, o]
  have k (t s) := ((i s).mul_prod (i t)).mul_const (mix F (b (sgn ∘ s) (sgn ∘ t)))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mix_nonneg ..) (integrable_finsetSum univ fun (t : _ × _) _ => k t.1 t.2) (ae_of_all _ fun z => ?_)).trans_eq ?_
  · have := le_sum_of_subadditive (seminorm F) (map_zero _).le (mix_add_le F) univ fun t : _ × _ => (w t.2 z.1 * w t.1 z.2) • b (sgn ∘ t.2) (sgn ∘ t.1)
    simp only [coe_seminorm, mix_smul, abs_mul, abs_of_nonneg (p _ _)] at this
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    simp [e, Fintype.sum_prod_type, smul_sum, smul_smul, mul_comm]
  · rw [integral_finsetSum _ fun _ _ => k ..]
    simp [integral_mul_const, integral_prod_mul, m, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, ← mul_sum, ← sum_div]; ring

theorem exists_signs {ε : ℝ} (p : 0 < ε) : ∃ T > (0 : ℝ), ∀ {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (π : α → Equiv.Perm ι) (I) {F : GaussianFoundations.Flag (L.Sub α)}, F.LawSupportedIn (.Icc (-1) 1) →
    ∫ z, mix F (part κ π I z.1 z.2) ∂gauss₂ _ ≤ T * 𝔼 y : _ → Bool, 𝔼 x : _ → Bool, mix F (part κ π I (sgn ∘ x) (sgn ∘ y)) + 2 * ε := by
  let e (B) (p : ℝ × ℝ) := p.1 * p.2 - clip B p.1 * clip B p.2
  have l {B} (q : 0 ≤ B) (p : ℝ × ℝ) : |e B p| ≤ |2 * (p.1 * p.2)| := by
    grw [abs_sub, abs_mul (clip ..), abs_clip q, abs_clip q, min_le_right, min_le_right]; simp; linarith
  have t := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun B p => e B p ^ 2) (f := 0) _ (.of_forall (by fun_prop))
    ((eventually_ge_atTop 0).mono fun B q => ae_of_all _ fun p => by simpa only [norm_pow, Real.norm_eq_abs, sq_abs] using sq_le_sq.2 (l q p))
    ((memLp_mul 2).const_mul 2).integrable_sq (ae_of_all _ fun p => tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop |p.1|, eventually_ge_atTop |p.2|] with B a b; simp [e, clip_eq a, clip_eq b])
  obtain ⟨B, q, t⟩ := ((eventually_gt_atTop 0).and (t.eventually_le_const (u := ε ^ 2) (by simp [p]))).exists
  refine ⟨B ^ 2, by positivity, fun {α ι κ} _ _ _ _ _ π I F s => ?_⟩
  have a := small_pairs (κ := κ) π I (e := e B) (((memLp_mul 2).const_mul 2).of_le (by fun_prop) (ae_of_all _ (l q.le)))
    (fun _ _ => by simp [e, clip_neg_eq_neg q.le]; ring) p.le t
  let u (t) := B⁻¹ * clip B t
  have a := (Small.change (v := ε) (g := fun z => B ^ 2 • part κ π I (u ∘ z.1) (u ∘ z.2)) (by
    convert a with z a; simp only [Pi.sub_apply, Pi.smul_apply, part_apply, smul_eq_mul, ← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
    congr! 3; simp only [e, u, comp_apply]; field_simp) s (small_part π I).memLp).2
  grw [← contract F (part κ π I) (u := u) (by fun_prop) (fun t => by simp [u, abs_clip q.le, abs_of_pos q, inv_mul_le_one₀ q])
    (by simpa [u, clip_neg_eq_neg q.le, integral_neg, neg_eq_self] using preserves_neg.integral_comp measurableEmbedding_neg u)]
  simp only [mix_smul, integral_const_mul, abs_sq] at a; linarith [le_of_abs_le a]

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
