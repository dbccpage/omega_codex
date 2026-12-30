import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag MeasureTheory Set Real

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {a b a' b' c c' : ℝ} {ρ σ E E' : Flag α}

namespace Shadow

theorem pinsker_pointwise {x : ℝ} (h : 0 ≤ x) : 3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * log x - x + 1) := by
  obtain rfl | h := h.eq_or_lt; · norm_num
  let g x := log x - (x - 1) * (5 * x + 1) / (2 * x * (x + 2))
  have d {x} (h : 0 < x) : HasDerivAt g ((x - 1) * ((x - 1) / (x * (x + 2))) ^ 2) x :=
    have i := hasDerivAt_id' x
    ((hasDerivAt_log h.ne').fun_sub (((i.sub_const 1).fun_mul ((i.const_mul 5).add_const 1)).fun_div ((i.const_mul 2).fun_mul (i.add_const 2))
      (by positivity))).congr_deriv (by field_simp; ring)
  have m {a b} (h : 0 < a) (l : a < b) := exists_hasDerivAt_eq_slope g _ l (fun x m => (d (h.trans_le m.1)).continuousAt.continuousWithinAt)
    fun x m => d (h.trans m.1)
  have : g 1 ≤ g x := by
    obtain l | rfl | l := lt_trichotomy x 1
    · obtain ⟨c, k, e⟩ := m h l
      linear_combination (div_le_iff₀ (c := 1 - x) (a := 0) (sub_pos.2 l)).1 (e ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 k.2.le) (sq_nonneg _))
    · rfl
    · obtain ⟨c, k, e⟩ := m one_pos l
      linear_combination (le_div_iff₀ (a := 0) (sub_pos.2 l)).1 (e ▸ mul_nonneg (sub_nonneg.2 k.1.le) (sq_nonneg _))
  simp only [g, log_one, sub_self, zero_mul, zero_div, sub_nonneg] at this
  linear_combination (div_le_iff₀ (by positivity)).1 this

theorem pinsker_negMulLog_add_abs_sub_exp_le {x : ℝ} (h : 0 ≤ x) (e c : ℝ) : negMulLog x + x * e + c * |x - exp e| ≤ (c ^ 2 / 6 - 1) * x + (c ^ 2 / 3 + 1) * exp e := by
  obtain ⟨x, rfl⟩ : ∃ u, x = u * exp e := ⟨x / exp e, by simp⟩
  replace h := nonneg_of_mul_nonneg_left h (exp_pos e)
  have : c * |x - 1| ≤ x * log x - x + 1 + c ^ 2 * (x + 2) / 6 := le_of_mul_le_mul_left (a := 2 * x + 4)
    (by linear_combination pinsker_pointwise h + sq_nonneg (3 * |x - 1| - c * (x + 2)) / 3 + 3 * sq_abs (x - 1)) (by positivity)
  rw [negMulLog_mul, ← sub_one_mul, abs_mul, abs_exp]; simp only [negMulLog, log_exp]
  linear_combination exp e * this

theorem integrable_bounded (h : ρ.LawSupportedIn (Icc a b)) (k : E.LawSupportedIn (Icc a' b')) {f : ℝ × ℝ → ℝ} (c : Continuous f) : Integrable f (joint ρ E) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Icc a b ×ˢ Icc a' b') ((ae_fst ρ E h).and (ae_snd ρ E k))]
  exact c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem comp_congr {S : Set ℝ} {φ ψ : ℝ → ℝ} (h : E.LawSupportedIn S) {p : Score φ} {q : Score ψ} (e : ∀ x ∈ S, φ x = ψ x) : E.comp φ p = E.comp ψ q :=
  dist_eq_zero.1 <| by rw [dist_def, integral_joint_comp_self ..]; exact integral_eq_zero_of_ae (Filter.Eventually.mono h fun x m => by simp [e x m])

theorem score_exp_min_sub (b c : ℝ) : Score fun x => exp (min x b - c) :=
  .of_continuous (fun _ _ l => by gcongr) (by fun_prop) 0 (exp (b - c)) (by simp)

theorem score_log_max (h : 0 < a) : Score fun x => log (max x a) := by
  refine .of_continuous (fun _ _ l => by gcongr) (.log (by fun_prop) fun _ => by positivity) 1 (|log a| + a) fun x => abs_le.2 ⟨?_, ?_⟩
  · linarith [log_le_log h (le_max_right x a), neg_abs_le (log a), abs_nonneg x]
  · exact (log_le_self (by positivity)).trans (max_le (by linarith [le_abs_self x, abs_nonneg (log a)]) (by linarith [abs_nonneg x, abs_nonneg (log a)]))

scoped instance [Nontrivial α] : NeZero E.law := ⟨fun h => by simpa [h] using E.law_univ.symm⟩

instance {L : Lin} [Ranked L] : Nontrivial (L.Sub Unit) := ⟨⊤, ⊥, fun h => by simpa using congrArg rk h⟩

end Shadow
open Shadow

def logMeanExp (E : Flag α) : ℝ := log (∫ x, exp x ∂E.law)

open Classical in
def boltzmannNormalizedExp (E : Flag α) : Flag α := E.comp _ (score_exp_min_sub (Classical.epsilon fun b => E.LawSupportedIn (Iic b)) (logMeanExp E))

theorem boltzmannNormalizedExp_eq (h : E.LawSupportedIn (Icc a b)) : boltzmannNormalizedExp E = E.comp _ (score_exp_min_sub b (logMeanExp E)) :=
  comp_congr (S := _ ∩ _) (Filter.Eventually.and h (Classical.epsilon_spec (p := fun b => E.LawSupportedIn (Iic b)) ⟨b, h.mono Icc_subset_Iic_self⟩))
    fun x m => by rw [min_eq_left m.1.2, min_eq_left m.2]

theorem logMeanExp_map {f : Flag.Map α β} (e : f.IsSpec) : logMeanExp (E.map f) = logMeanExp E := by simp [logMeanExp, e.law]

theorem boltzmannNormalizedExp_map {f : Flag.Map α β} (e : f.IsSpec) : boltzmannNormalizedExp (E.map f) = (boltzmannNormalizedExp E).map f := by
  simp [boltzmannNormalizedExp, LawSupportedIn, logMeanExp, e.law]

theorem in_boltzmannNormalizedExp {P : α → Prop} (h : E.In P) (hP : IsLat P) : (boltzmannNormalizedExp E).In P := h.comp hP _

theorem exp_logMeanExp [Nontrivial α] (h : E.LawSupportedIn (Icc a b)) : exp (logMeanExp E) = ∫ x, exp x ∂E.law :=
  exp_log (integral_exp_pos (h.integrable continuous_exp))

theorem Shadow.integral_exp [Nontrivial α] (h : E.LawSupportedIn (Icc a b)) : ∫ x, exp (x - logMeanExp E) ∂E.law = 1 := by
  simp [exp_sub, integral_div, ← exp_logMeanExp h]

theorem integral_joint_boltzmannNormalizedExp (h : E.LawSupportedIn (Icc a b)) (ρ : Flag α) (f : ℝ × ℝ → ℝ) (m : Measurable f := by fun_prop) :
    ∫ p, f p ∂joint ρ (boltzmannNormalizedExp E) = ∫ p, f (p.1, exp (p.2 - logMeanExp E)) ∂joint ρ E := by
  nth_rw 1 [boltzmannNormalizedExp_eq h, ← ρ.comp_id .id, integral_joint_comp _ _ _ _ f m]
  exact integral_congr_ae ((ae_snd ρ E h).mono fun p m => by simp [m.2])

theorem integral_boltzmannNormalizedExp (h : E.LawSupportedIn (Icc a b)) (f : ℝ → ℝ) (m : Measurable f := by fun_prop) :
    ∫ x, f x ∂(boltzmannNormalizedExp E).law = ∫ x, f (exp (x - logMeanExp E)) ∂E.law := by
  rw [boltzmannNormalizedExp_eq h, Flag.integral_comp _ _ f m]; exact integral_congr_ae (Filter.Eventually.mono h fun p m => by simp [m.2])

theorem mean_boltzmannNormalizedExp [Nontrivial α] (h : E.LawSupportedIn (Icc a b)) : (boltzmannNormalizedExp E).mean = 1 := (integral_boltzmannNormalizedExp h fun x => x).trans (Shadow.integral_exp h)

theorem entropy_boltzmannNormalizedExp [Nontrivial α] (h : E.LawSupportedIn (Icc a b)) : entropy (boltzmannNormalizedExp E) + pair (boltzmannNormalizedExp E) E = logMeanExp E := by
  rw [Flag.pair_comm, pair, integral_joint_boltzmannNormalizedExp h E fun p => p.1 * p.2, joint_self, integral_map (by fun_prop) (by fun_prop), entropy,
    integral_boltzmannNormalizedExp h negMulLog, ← integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop))]
  refine .trans ?_ (show ∫ x, logMeanExp E * exp (x - logMeanExp E) ∂E.law = _ by simp [integral_const_mul, Shadow.integral_exp h])
  congr with x; simp [negMulLog]; ring

theorem gibbs_pinsker (r : ρ.LawSupportedIn (Icc 0 b')) (m : ρ.mean = 1) (h : E.LawSupportedIn (Icc a b)) :
    entropy ρ + pair ρ E ≤ logMeanExp E - dist ρ (boltzmannNormalizedExp E) ^ 2 / 2 := by
  have : Nontrivial α := ⟨⊤, ⊥, fun e => by simpa [e, m] using r.mean_mem⟩
  have d : dist ρ (boltzmannNormalizedExp E) = ∫ p, |p.1 - exp (p.2 - logMeanExp E)| ∂joint ρ E := integral_joint_boltzmannNormalizedExp h ρ fun p => |p.1 - p.2|
  generalize dist ρ (boltzmannNormalizedExp E) = c at d
  have i {f} := integrable_bounded (f := f) r h
  have := integral_mono_ae (i (by fun_prop)) (i (by fun_prop)) ((ae_fst ρ E r).mono fun p k => pinsker_negMulLog_add_abs_sub_exp_le k.1 (p.2 - logMeanExp E) c)
  simp only [mul_sub] at this
  rw [integral_add, integral_add, integral_add, integral_sub] at this
  · simp only [integral_const_mul, integral_mul_const, mean_fst, m, ← d, integral_fst ρ E negMulLog,
      integral_snd ρ E fun x => exp (x - logMeanExp E), Shadow.integral_exp h] at this
    rw [entropy, pair]; linarith
  all_goals exact i (by fun_prop)

theorem logMeanExp_le_add [Nontrivial α] (h : E.LawSupportedIn (Icc a b)) (h' : E'.LawSupportedIn (Icc a' b')) (l : E ≤ E'.shift c) : logMeanExp E ≤ logMeanExp E' + c := by
  have k : (E'.shift c).LawSupportedIn (Icc (a' + c) (b' + c)) := h'.comp _ measurableSet_Icc fun x m => by simpa using m
  rw [← exp_le_exp, exp_add, exp_logMeanExp h, exp_logMeanExp h', ← integral_mul_const, ← integral_fst E (E'.shift c) exp]
  refine (integral_mono_ae (integrable_bounded h k (by fun_prop)) (integrable_bounded h k (by fun_prop))
    ((le_iff_ae.1 l).mono fun _ => exp_le_exp.2)).trans ?_
  rw [integral_snd _ _ exp, shift, Flag.integral_comp _ _ exp]; simp [exp_add]

theorem boltzmannNormalizedExp_le [Nontrivial α] (h : E.LawSupportedIn (Icc a b)) (h' : E'.LawSupportedIn (Icc a' b')) (l : E ≤ E'.shift c) (l' : E' ≤ E.shift c') :
    boltzmannNormalizedExp E ≤ exp (c + c') • boltzmannNormalizedExp E' := by
  rw [boltzmannNormalizedExp_eq (h.mono (Icc_subset_Icc_right (show b ≤ max (b - c) b' + c by linarith [le_max_left (b - c) b']))),
    boltzmannNormalizedExp_eq (h'.mono (Icc_subset_Icc_right (le_max_right (b - c) b'))), smul_eq _ (exp_pos _).le]
  refine (comp_mono _ l).trans ?_
  rw [shift, comp_comp, comp_comp]
  exact comp_le_comp _ _ _ fun x => by rw [← exp_add, exp_le_exp, min_add_add_right]; linarith [logMeanExp_le_add h' h l']

theorem logMeanExp_mem_Icc (one : rk (⊤ : α) = 1) (h : E.LawSupportedIn (Icc a b)) : logMeanExp E ∈ Icc a b := by
  have : Nontrivial α := ⟨⊤, ⊥, fun e => by simp [e] at one⟩
  constructor <;> rw [← exp_le_exp, exp_logMeanExp h]
  · simpa [one] using integral_mono_ae (integrable_const (exp a)) (h.integrable continuous_exp) (Filter.Eventually.mono h fun _ m => exp_le_exp.2 m.1)
  · simpa [one] using integral_mono_ae (h.integrable continuous_exp) (integrable_const (exp b)) (Filter.Eventually.mono h fun _ m => exp_le_exp.2 m.2)

theorem lawSupportedIn_normalizedExp (one : rk (⊤ : α) = 1) (h : E.LawSupportedIn (Icc a b)) : (boltzmannNormalizedExp E).LawSupportedIn (Icc (exp (-(b - a))) (exp (b - a))) :=
  boltzmannNormalizedExp_eq h ▸ h.comp _ measurableSet_Icc fun x m => by have := logMeanExp_mem_Icc one h; simp only [mem_Icc, exp_le_exp] at *; grind

section
variable (p : 0 < a) (h : σ.LawSupportedIn (Icc a b))
include h

theorem Shadow.lawSupportedIn_comp_log : (σ.comp _ (score_log_max p)).LawSupportedIn (Icc (log a) (log b)) :=
  h.comp _ measurableSet_Icc fun x m => by simpa [m.1] using ⟨log_le_log p m.1, log_le_log (p.trans_le m.1) m.2⟩

theorem logMeanExp_comp_log : logMeanExp (σ.comp _ (score_log_max p)) = log σ.mean := by
  rw [logMeanExp, Flag.integral_comp _ _ exp]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.mono h fun x m => by simp [m.1, exp_log (p.trans_le m.1)]))

theorem boltzmannNormalizedExp_log (m : σ.mean = 1) : boltzmannNormalizedExp (σ.comp _ (score_log_max p)) = σ := by
  rw [boltzmannNormalizedExp_eq (lawSupportedIn_comp_log p h), comp_comp]
  exact (comp_congr h fun x k => by simp [logMeanExp_comp_log p h, m, k.1, log_le_log (p.trans_le k.1) k.2, exp_log (p.trans_le k.1)]).trans (σ.comp_id .id)

theorem Shadow.pair_log : pair σ (σ.comp _ (score_log_max p)) = -entropy σ := by
  nth_rw 1 [← σ.comp_id .id]
  rw [pair, integral_joint_comp_self _ _ _ fun p => p.1 * p.2, entropy, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.mono h fun x m => by simp [m.1, negMulLog])

theorem gibbs_log (r : ρ.LawSupportedIn (Icc 0 b')) (m : ρ.mean = 1) : entropy ρ + pair ρ (σ.comp _ (score_log_max p)) ≤ log σ.mean :=
  (gibbs_pinsker r m (lawSupportedIn_comp_log p h)).trans (logMeanExp_comp_log p h ▸ sub_le_self _ (by positivity))

theorem gibbs_pinsker_log (m' : σ.mean = 1) (r : ρ.LawSupportedIn (Icc 0 b')) (m : ρ.mean = 1) :
    entropy ρ + pair ρ (σ.comp _ (score_log_max p)) ≤ -(dist ρ σ ^ 2 / 2) := by
  simpa [logMeanExp_comp_log p h, boltzmannNormalizedExp_log p h, m'] using gibbs_pinsker r m (lawSupportedIn_comp_log p h)

end
end GaussianFoundations.Nullstellensatz
