import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.TensorElementaryDivisors
import Mathlib.Probability.Moments.Variance

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations Lin.Sub Filter Topology MeasureTheory
open ProbabilityTheory (variance)
open GaussianFoundations.Places (val)
open Set (Iic Ioi Icc univ)
noncomputable section

theorem chebyshev {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : MemLp (fun e => e) 2 μ) {c : ℝ} (p : 0 < c) :
    μ.real (Iic (∫ e, e ∂μ - c)) ≤ variance (fun e => e) μ / c ^ 2 ∧ 1 - μ.real (Iic (∫ e, e ∂μ + c)) ≤ variance (fun e => e) μ / c ^ 2 := by
  have := ENNReal.toReal_le_of_le_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg ..) (sq_nonneg _)) (ProbabilityTheory.meas_ge_le_variance_div_sq h p)
  rw [← probReal_compl_eq_one_sub measurableSet_Iic]
  constructor <;> refine (measureReal_mono fun x => ?_).trans this <;> simp <;> grind

abbrev Aut (L : Lin) := (L.Map Unit Unit)ˣ

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {s t s' t' : ℝ} {a : L.Map ι κ} {τ τ' : Aut L}

def copy (g : Equiv.Perm Site) : Aut L →* Aut L := Units.map ((perm g).onEnd Unit).toMonoidHom
@[simp] theorem val_copy (g) (τ : Aut L) : (copy g τ).1 = (perm g).onMap τ.1 := rfl

omit [World L] in
theorem graph_inv (τ : Aut L) : τ⁻¹.1.graph = τ.1.graph.relSymm := rel_ext fun x y => by
  simp only [Lin.Map.rel_graph, rel_relSymm]; constructor <;> rintro rfl <;> simp [← Lin.Map.mul_apply]

def autOver (P : Class L) : Subgroup (Aut L) where
  carrier := {τ | P.HasMap τ.1}
  one_mem' := .one
  mul_mem' := .comp
  inv_mem' {τ} h := show P _ from graph_inv τ ▸ P.relSymm h

theorem commute_of_indep (i : Indep τ.1.graph τ'.1.graph) : Commute τ τ' := Units.ext (Lin.Map.ext fun u => by simpa using apply_diag i u)

variable [Sheaves L] [Places L] {v : L.Place} (ϖ : Powers v)

namespace Powers

def LiesIn (τ : Aut L) (s t : ℝ) : Prop := ϖ.r s τ.1 ≤ 0 ∧ ϖ.r (-t) τ⁻¹.1 ≤ 0

def len (a : L.Map ι κ) : ℝ := ∫ e, e ∂ϖ.law a

theorem r_add_inverse {c : L.Map κ ι} (h : c.comp a = 1) (k : a.comp c = 1) (s) : ϖ.r s a + ϖ.r (-s) c ≤ Nat.card ι := by
  replace h : (ϖ s • c).comp ((ϖ s)⁻¹ • a) = 1 := by simpa
  replace k : ((ϖ s)⁻¹ • a).comp (ϖ s • c) = 1 := by simpa
  have := pol_add_inv (x := val v) (a := (ϖ s)⁻¹ • a) (c := ϖ s • c) (by rw [h, pol_one]) (by rw [k, pol_one])
    (fun _ => DFunLike.congr_fun k _) fun _ => DFunLike.congr_fun h _
  rw [h] at this; simpa [← ϖ.r_at_zero] using this

theorem r_add_inv_le (τ : Aut L) (s) : ϖ.r s τ.1 + ϖ.r (-s) τ⁻¹.1 ≤ 1 := by simpa using ϖ.r_add_inverse τ.inv_mul τ.mul_inv s

theorem le_r_add_inv (τ : Aut L) (l : 0 < s + t) : 1 ≤ ϖ.r s τ.1 + ϖ.r t τ⁻¹.1 := by
  simpa [← Lin.Map.mul_eq_comp, ϖ.r_one l] using ϖ.r_comp s t τ⁻¹.1 τ.1

variable {ϖ}

theorem LiesIn.one : ϖ.LiesIn 1 0 0 := by simp [LiesIn, r_at_zero]
theorem LiesIn.inv (h : ϖ.LiesIn τ s t) : ϖ.LiesIn τ⁻¹ (-t) (-s) := by simpa [LiesIn] using h.symm
theorem LiesIn.copy (h : ϖ.LiesIn τ s t) (g) : ϖ.LiesIn (copy g τ) s t := by simpa only [LiesIn, ← map_inv, val_copy, r_perm] using h

theorem LiesIn.mono (h : ϖ.LiesIn τ s t) (a : s' ≤ s) (b : t ≤ t') : ϖ.LiesIn τ s' t' :=
  ⟨(ϖ.r_mono _ a).trans h.1, (ϖ.r_mono _ (neg_le_neg b)).trans h.2⟩

theorem LiesIn.mul (h : ϖ.LiesIn τ s t) (h' : ϖ.LiesIn τ' s' t') : ϖ.LiesIn (τ * τ') (s + s') (t + t') :=
  ⟨(ϖ.r_comp ..).trans (add_nonpos h.1 h'.1), neg_add_rev t t' ▸ (ϖ.r_comp ..).trans (add_nonpos h'.2 h.2)⟩

theorem LiesIn.pow (h : ϖ.LiesIn τ s t) (n : ℕ) : ϖ.LiesIn (τ ^ n) (n * s) (n * t) := by
  induction n with
  | zero => simpa using .one
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul h

theorem LiesIn.one_le (h : ϖ.LiesIn τ s t) (l : t < t') : 1 ≤ ϖ.r t' τ.1 := by linarith [h.2, ϖ.le_r_add_inv τ (s := t') (t := -t) (by linarith)]

variable (ϖ) in
def bounded : Subgroup (Aut L) where
  carrier := {τ | ∃ s t, ϖ.LiesIn τ s t}
  one_mem' := ⟨_, _, .one⟩
  mul_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.mul h'⟩
  inv_mem' := fun ⟨_, _, h⟩ => ⟨_, _, h.inv⟩

theorem Bounded.of_mem (h : τ ∈ ϖ.bounded) : ϖ.Bounded τ.1 := let ⟨s, t, h⟩ := h; ⟨s, _, h.1, (rk_le_one _).trans (h.one_le (lt_add_one t))⟩

theorem Bounded.law_univ (h : ϖ.Bounded a) : (ϖ.law a).real univ = rk a.range :=
  let ⟨_, t, l, h⟩ := h; (ϖ.law_univ_le l).antisymm (h.trans ((ϖ.hasLaw l (lt_add_one t)).1.trans (measureReal_mono (by simp))))

theorem ae_lt (h : ϖ.r s a ≤ 0) (l : t < s) : ∀ᵐ e ∂ϖ.law a, t < e := by
  simpa [ae_iff, Set.Iic] using (measureReal_eq_zero_iff (μ := ϖ.law a) (s := Iic t)).1 (((ϖ.hasLaw h l).2.trans h).antisymm measureReal_nonneg)

theorem Bounded.memLp (h : ϖ.Bounded a) : MemLp (fun e => e) 2 (ϖ.law a) := by
  have ⟨s, t, lo, hi⟩ := h
  have : ∀ᵐ e ∂ϖ.law a, e ∈ Iic (t + 1) := (measureReal_eq_zero_iff (μ := ϖ.law a) (s := (Iic (t + 1))ᶜ)).1 <| le_antisymm ((measureReal_compl measurableSet_Iic).trans_le (by
    linarith [h.law_univ, ϖ.hasLaw lo (lt_add_one t)])) measureReal_nonneg
  exact memLp_of_bounded (((ae_lt lo (sub_one_lt s)).and this).mono fun _ h => ⟨h.1.le, h.2⟩) aestronglyMeasurable_id 2

theorem Bounded.integrable (h : ϖ.Bounded a) : Integrable (fun e => e) (ϖ.law a) := h.memLp.integrable (by simp)

theorem isProbability (h : τ ∈ ϖ.bounded) : IsProbabilityMeasure (ϖ.law τ.1) := isProbabilityMeasure_iff_real.2 <| by
  simp [(Bounded.of_mem h).law_univ, τ.1.surjective_iff.1 (Lin.Map.isUnit_iff.1 τ.isUnit).2]

theorem le_len (h : τ ∈ ϖ.bounded) (l : ϖ.r s τ.1 ≤ 0) : s ≤ ϖ.len τ.1 := le_of_forall_lt_imp_le_of_dense fun t k => by
  have := isProbability h
  simpa [len] using integral_mono_ae (integrable_const t) (Bounded.of_mem h).integrable ((ae_lt l k).mono fun _ => le_of_lt)

theorem len_inv (h : τ ∈ ϖ.bounded) : ϖ.len τ⁻¹.1 = -ϖ.len τ.1 := by
  have := isProbability h; obtain ⟨_, _, lo, hi⟩ := h
  rw [len, HasLaw.eq (μ := (ϖ.law τ.1).map (-·)) (fun s t l => ?_) hi, integral_map (by fun_prop) (by fun_prop), integral_neg, len]
  have e (s : ℝ) : ((ϖ.law τ.1).map (-·)).real (Iic s) = 1 - (ϖ.law τ.1).real (.Iio (-s)) := by
    rw [map_measureReal_apply measurable_neg measurableSet_Iic, ← probReal_compl_eq_one_sub measurableSet_Iio]; simp
  obtain ⟨u, l, l'⟩ := exists_between l; obtain ⟨w, k, k'⟩ := exists_between l
  rw [e, e]; constructor
  · have := ϖ.r_add_inv_le τ (-s); rw [neg_neg] at this
    linarith [(ϖ.hasLaw lo (neg_lt_neg (l.trans l'))).2, measureReal_mono (μ := ϖ.law τ.1) (Set.Iio_subset_Iic_self (a := -t))]
  · linarith [ϖ.le_r_add_inv τ (s := -u) (t := t) (by linarith), (ϖ.hasLaw lo (neg_lt_neg k')).1,
      measureReal_mono (μ := ϖ.law τ.1) (Set.Iic_subset_Iio.2 (neg_lt_neg k))]

variable (ϖ) in
def moments (τ : Aut L) : ℝ × ℝ := (ϖ.len τ.1, variance (fun e => e) (ϖ.law τ.1))

theorem tendsto_of_moments {A : ℕ → Aut L} {m V ε : ℝ} (b : ∀ n, A n ∈ ϖ.bounded) (h : ∀ n, ϖ.moments (A n) = n • (m, V)) (p : 0 < ε) :
    Tendsto (fun n : ℕ => max (ϖ.r (n * (m - 2 * ε)) (A n).1) (1 - ϖ.r (n * (m + 2 * ε)) (A n).1)) atTop (𝓝 0) := by
  refine squeeze_zero' (by simp) ((eventually_gt_atTop 0).mono fun n l => ?_) (tendsto_const_div_atTop_nhds_zero_nat (V / ε ^ 2))
  have q : 0 < n * ε := by positivity
  have := isProbability (b n); obtain ⟨_, _, lo, -⟩ := b n
  replace h := h n; rw [moments, Prod.smul_mk, Prod.mk.injEq] at h
  have k := chebyshev (Bounded.of_mem (b n)).memLp q
  rw [← len, h.1, h.2, nsmul_eq_mul, nsmul_eq_mul, show n * V / (n * ε) ^ 2 = V / ε ^ 2 / n by field_simp] at k
  have a := (ϖ.hasLaw lo (show n * (m - 2 * ε) < n * m - n * ε by linarith only [q])).1
  have b := (ϖ.hasLaw lo (show n * m + n * ε < n * (m + 2 * ε) by linarith only [q])).2
  exact max_le (a.trans k.1) (by linarith only [b, k.2])

variable [HasCopies L]

theorem moments_mul (h : τ ∈ ϖ.bounded) (h' : τ' ∈ ϖ.bounded) (i : Indep τ'.1.graph τ.1.graph) : ϖ.moments (τ * τ') = ϖ.moments τ' + ϖ.moments τ := by
  have := isProbability h; have := isProbability h'; have a := Bounded.of_mem h; have b := Bounded.of_mem h'; obtain ⟨_, _, lo, _⟩ := h
  have e : ϖ.law (τ * τ').1 = _ := .trans (by simp; rfl) (ϖ.law_tens i b lo)
  simp only [moments, len, e, Measure.conv, Prod.mk_add_mk]
  rw [integral_map (by fun_prop) (by fun_prop), integral_add (b.integrable.comp_fst _) (a.integrable.comp_snd _), integral_fun_fst (fun e : ℝ => e),
    integral_fun_snd (fun e : ℝ => e), ProbabilityTheory.variance_map (by fun_prop) (by fun_prop), ← ProbabilityTheory.variance_add_prod b.memLp a.memLp]
  simp; rfl

theorem len_mul (h : τ ∈ ϖ.bounded) (h' : τ' ∈ ϖ.bounded) : ϖ.len (τ * τ').1 = ϖ.len τ.1 + ϖ.len τ'.1 := by
  suffices le : ∀ {a b}, a ∈ ϖ.bounded → b ∈ ϖ.bounded → ϖ.len a.1 + ϖ.len b.1 ≤ ϖ.len (a * b).1 by
    have := le (inv_mem h') (inv_mem h)
    rw [← mul_inv_rev, len_inv h, len_inv h', len_inv (mul_mem h h')] at this; linarith [le h h']
  intro a b x y
  have (n : ℕ) : ∃ A ∈ ϖ.bounded, ∃ B ∈ ϖ.bounded, ϖ.moments A = n • ϖ.moments a ∧ ϖ.moments B = n • ϖ.moments b ∧ ϖ.moments (A * B) = n • ϖ.moments (a * b) := by
    induction n with
    | zero => exact ⟨1, one_mem _, 1, one_mem _, by simpa using moments_mul (one_mem ϖ.bounded) (one_mem _) (Class.HasMap.one (P := Apart _))⟩
    | succ n ih =>
      obtain ⟨A, X, B, Y, p, q, r⟩ := ih
      obtain ⟨S, c, o⟩ := exists_on (A.1.graph.prod B.1.graph); obtain ⟨g, o'⟩ := exists_on_compl c (a.1.graph.prod b.1.graph)
      simp only [Lax.map_prod, mem_prod_iff, Hom.map_graph] at o o'
      have k {a} : a ∈ ϖ.bounded → copy g a ∈ ϖ.bounded := fun ⟨_, _, h⟩ => ⟨_, _, h.copy g⟩
      have e (a) : ϖ.moments (copy g a) = ϖ.moments a := by simp [moments, len, law]
      refine ⟨_, mul_mem (k x) X, _, mul_mem (k y) Y, ?_, ?_, ?_⟩
      · rw [moments_mul (k x) X ⟨S, o.1, o'.1⟩, p, e, succ_nsmul]
      · rw [moments_mul (k y) Y ⟨S, o.2, o'.2⟩, q, e, succ_nsmul]
      · rw [(commute_of_indep (τ' := copy g b) ⟨S, o.1, o'.2⟩).mul_mul_mul_comm,
          moments_mul (mul_mem (k x) (k y)) (mul_mem X Y) ⟨S, Class.HasMap.comp o.1 o.2, Class.HasMap.comp o'.1 o'.2⟩, ← map_mul, r, e, succ_nsmul]
  choose A X B Y p q r using this
  refine le_of_forall_pos_le_add fun ε e => le_of_not_gt fun l => ?_
  replace e : 0 < ε / 6 := by positivity
  obtain ⟨n, k⟩ := ((((tendsto_of_moments X p e).add (tendsto_of_moments Y q e)).add
    (tendsto_of_moments (fun n => mul_mem (X n) (Y n)) r e)).eventually_lt_const (u := 1) (by simp)).exists
  refine k.not_ge (le_trans ?_ (add_le_add (add_le_add (le_max_left ..) (le_max_left ..)) (le_max_right ..)))
  grw [← r_comp, ← sub_le_iff_le_add, sub_sub_cancel]
  exact ϖ.r_mono _ (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by simp))

end Powers
end
end Maass.Reduction.ValuationRanks.Valuations
