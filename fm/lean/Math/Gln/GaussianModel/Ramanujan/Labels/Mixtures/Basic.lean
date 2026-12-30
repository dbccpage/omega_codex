import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
import Gln.GaussianModel.Foundations.Classes.GraphMaps
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis
import Gln.GaussianModel.Foundations.Flag.Integrals

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass MeasureTheory Set Real
open GaussianFoundations.Flag (Integrates)

variable {L : Lin} [Ranked L] {ι U : Type} [Finite ι] {f g : L.Sub ι → ℝ} {t c : ℝ} {X Y Z : L.Sub ι}

theorem piece_le {X' : L.Sub ι} (l : Y ≤ Z) (h : X ⊓ Z ≤ X' ⊔ Y) : rk (X ⊓ Z) - rk (X ⊓ Y) ≤ rk (X' ⊓ Z) - rk (X' ⊓ Y) := by
  have e (X : L.Sub ι) : rk (X ⊓ Z) - rk (X ⊓ Y) = rk (X ⊓ Z ⊔ Y) - rk Y := by rw [← exc, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]
  rw [e, e, sub_le_sub_iff_right, sup_comm (X' ⊓ Z), ← sup_inf_assoc_of_le _ l]; exact rk_mono (by order)

theorem rk_sup_le_sum (s : Finset U) (X : U → L.Sub ι) : rk (s.sup X) ≤ ∑ u ∈ s, rk (X u) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons u s _ ih => rw [Finset.sup_cons, Finset.sum_cons]; grw [rk_sup_le, ih]

structure IsMass (f : L.Sub ι → ℝ) : Prop where
  bot : f ⊥ = 0
  mono : Monotone f
  super (X Y : L.Sub ι) : f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y)
  lip : ∃ C, ∀ X Y, X ≤ Y → f Y - f X ≤ C * (rk Y - rk X)

namespace IsMass

theorem meet (A : L.Sub ι) : IsMass fun Z => rk (A ⊓ Z) where
  bot := by simp
  mono _ _ _ := by dsimp only; gcongr
  super X Y := by rw [← rk_sup_add_inf]; exact add_le_add (rk_mono le_inf_sup) (rk_mono (by order))
  lip := ⟨1, fun X Y l => by simpa using piece_le (X := A) (X' := ⊤) l (by simp)⟩

theorem add (h : IsMass f) (k : IsMass g) : IsMass fun Z => f Z + g Z :=
  have ⟨C, a⟩ := h.lip; have ⟨D, b⟩ := k.lip
  ⟨by simp [h.bot, k.bot], h.mono.add k.mono, fun X Y => by linarith [h.super X Y, k.super X Y], C + D, fun X Y l => by linarith [a X Y l, b X Y l]⟩

theorem mul (h : IsMass f) (l : 0 ≤ c) : IsMass fun Z => c * f Z :=
  have ⟨C, a⟩ := h.lip
  ⟨by simp [h.bot], h.mono.const_mul l, fun X Y => by nlinarith [h.super X Y], c * C, fun X Y l => by nlinarith [a X Y l]⟩

theorem sum (s : Finset U) {f : U → L.Sub ι → ℝ} (h : ∀ u, IsMass (f u)) : IsMass fun Z => ∑ u ∈ s, f u Z := by
  induction s using Finset.cons_induction with
  | empty => simpa using meet (⊥ : L.Sub ι)
  | cons u s _ ih => simpa using (h u).add ih

theorem nonneg (h : IsMass f) (Z) : 0 ≤ f Z := h.bot ▸ h.mono bot_le

theorem supermodular (h : IsMass f) (t : ℝ) : Supermodular (fun _ => True) fun Z => f Z - t * rk Z := by
  obtain ⟨C, l⟩ := h.lip
  have : Continuous f := LipschitzWith.continuous <| .of_le_add_mul' |C| fun X Y => by
    have := l _ X (inf_le_left (b := Y))
    rw [← excess_eq_rank_sub_rank_inf₂] at this; grw [le_abs_self C, excess_le_dist₂] at this
    · linarith [h.mono (inf_le_right (a := X) (b := Y))]
    · simp
  refine ⟨⟨⊥, trivial⟩, by simp, by simp, fun {X Y} _ _ => by linear_combination h.super X Y + t * rk_sup_add_inf X Y,
    fun c => by simpa using isClosed_le continuous_const (by fun_prop), f ⊤ + |t| * Nat.card ι, fun X _ => ?_⟩
  nlinarith [h.mono (le_top (a := X)), rk_le_card X, rk_nonneg X, neg_le_abs t, abs_nonneg t]

end IsMass

variable [Complete L]

def mixture (f : L.Sub ι → ℝ) (t : ℝ) : L.Sub ι := greatestMax (fun _ => True) fun Z => f Z - t * rk Z

def peak (f : L.Sub ι → ℝ) (t : ℝ) : ℝ := f (mixture f t) - t * rk (mixture f t)

def gibbs (f : L.Sub ι → ℝ) : ℝ := ∫ s, (peak f (exp s) - if s ≤ 0 then f ⊤ else 0)

theorem integrates_exp (B : ℝ) : Integrates (fun s => if s ≤ B then exp s else 0) (exp B) :=
  Integrates.congr (f := (Iic B).indicator exp) ⟨(integrableOn_exp_Iic B).integrable_indicator measurableSet_Iic,
    (integral_indicator measurableSet_Iic).trans (integral_exp_Iic B)⟩ (by simp [indicator_apply]) rfl

theorem integrates_comp_exp {k : ℝ → ℝ} (h : IntegrableOn k (Ioi 0)) : Integrates (fun s => exp s * k (exp s)) (∫ t in Ioi 0, k t) := by
  have d (s) (_ : s ∈ univ) := (hasDerivAt_exp s).hasDerivWithinAt (s := univ)
  exact ⟨by simpa [h] using integrableOn_image_iff_integrableOn_abs_deriv_smul .univ d exp_injective.injOn k,
    by simpa using (integral_image_eq_integral_abs_deriv_smul .univ d exp_injective.injOn k).symm⟩

namespace IsMass

variable (h : IsMass f)
include h

theorem le_peak (t Z) : f Z - t * rk Z ≤ peak f t := (h.supermodular t).greatest.le trivial

theorem sub_le (t Z) : f Z - f (mixture f t) ≤ t * (rk Z - rk (mixture f t)) := by linarith [h.le_peak t Z, peak.eq_1 f t]

theorem le_mixture (l : t * (rk Z - rk (Z ⊓ mixture f t)) ≤ f Z - f (Z ⊓ mixture f t)) : Z ≤ mixture f t :=
  le_sup_left.trans (IsMaximiser.of_le (X := mixture f t) (Y := Z ⊔ mixture f t) (h.supermodular t).greatest trivial
    (by linear_combination l + h.super Z (mixture f t) + t * rk_sup_add_inf Z (mixture f t))).le_greatestMax

theorem antitone : Antitone (mixture f) := fun s t l => h.le_mixture <| by
  nlinarith [h.sub_le t (mixture f t ⊓ mixture f s), rk_mono (inf_le_left (a := mixture f t) (b := mixture f s))]

theorem image_le (k : IsMass g) {a : L.Map ι ι} (inj : Function.Injective a) (l : ∀ X Y, X ≤ Y → f Y - f X ≤ g (a.image Y) - g (a.image X)) (t) :
    a.image (mixture f t) ≤ mixture g t := k.le_mixture <| by
  rw [← a.image_inf_preimage, a.rk_image_eq _ inj, a.rk_image_eq _ inj]
  exact le_trans (by linarith [h.sub_le t (mixture f t ⊓ a.preimage (mixture g t))]) (l _ _ inf_le_left)

theorem eventually_bot : ∀ᶠ t in .atTop, mixture f t = ⊥ := by
  obtain ⟨C, l⟩ := h.lip
  filter_upwards [Filter.eventually_gt_atTop C] with t k
  refine rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _))
  have a := l ⊥ (mixture f t) bot_le; have b := h.sub_le t ⊥
  rw [rk_bot] at a b; nlinarith

theorem peak_nonneg (t) : 0 ≤ peak f t := by simpa [h.bot] using h.le_peak t ⊥

theorem peak_le (l : 0 ≤ t) : peak f t ≤ f ⊤ := (sub_le_self _ (mul_nonneg l (rk_nonneg _))).trans (h.mono le_top)

theorem integrates_mixture : Integrates (fun s => exp s * rk (mixture f (exp s))) (f ⊤) := by
  have sub : HarderNarasimhanLattice.HasSubgradient (peak f) fun t => -rk (mixture f t) := fun s t => by linarith [h.le_peak t (mixture f s), peak.eq_1 f s]
  obtain ⟨B, l, e⟩ := ((Filter.eventually_ge_atTop 0).and h.eventually_bot).exists
  have z : ∀ t ∈ Ioi 0 \ Ioc 0 B, rk (mixture f t) = 0 := fun t m => rk_eq_zero.2 (le_bot_iff.1 (e ▸ h.antitone (by grind)))
  refine (integrates_comp_exp (((rk_strictMono.monotone.comp_antitone h.antitone).intervalIntegrable (a := 0) (b := B)).1.of_forall_sdiff_eq_zero
    measurableSet_Ioi z)).congr (fun _ => rfl) ((setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self z).trans ?_)
  have := sub.integral 0 B
  rw [(h.peak_le le_rfl).antisymm (by simpa using h.le_peak 0 ⊤), peak, e, intervalIntegral.integral_neg, intervalIntegral.integral_of_le l] at this
  simpa [h.bot] using this

theorem integrates : Integrates (fun s => peak f (exp s) - if s ≤ 0 then f ⊤ else 0) (gibbs f) := by
  obtain ⟨B, e⟩ := Filter.eventually_atTop.1 ((Filter.eventually_gt_atTop 0).and (tendsto_exp_atTop.eventually h.eventually_bot))
  have a : Antitone (peak f) := fun s t l => le_trans (by unfold peak; gcongr; simp) (h.le_peak s (mixture f t))
  refine ⟨((integrates_exp B).mul (f ⊤ + rk (⊤ : L.Sub ι))).integrable.mono'
    ((a.measurable.comp measurable_exp).sub (.ite measurableSet_Iic measurable_const measurable_const)).aestronglyMeasurable (.of_forall fun s => ?_), rfl⟩
  by_cases l : s ≤ B
  · have := h.le_peak (exp s) ⊤; have := h.peak_le (exp_pos s).le; have := h.peak_nonneg (exp s); have := exp_pos s
    have := rk_nonneg (⊤ : L.Sub ι); have := add_one_le_exp s
    rw [norm_eq_abs, abs_le]; split_ifs <;> constructor <;> nlinarith
  · simp [l, peak, (e s (not_le.1 l).le).2, (e s (not_le.1 l).le).1.not_ge, h.bot]

theorem peak_mul (l : 0 ≤ c) (t) : peak (fun Z => c * f Z) (c * t) = c * peak f t := by
  refine le_antisymm ?_ ?_
  · rw [peak, mul_assoc, ← mul_sub]; gcongr; exact h.le_peak ..
  · rw [peak, mul_sub, ← mul_assoc]; exact (h.mul l).le_peak ..

theorem gibbs_mul (l : 0 ≤ c) : gibbs (fun Z => c * f Z) = c * gibbs f - negMulLog c * f ⊤ := by
  obtain rfl | p := l.eq_or_lt
  · refine ((h.mul l).integrates.unique .zero fun s => ?_).trans (by simp)
    simpa using ((h.mul l).peak_nonneg (exp s)).antisymm' (by simpa using (h.mul l).peak_le (exp_pos s).le)
  have i : Integrates _ (gibbs f) := ⟨h.integrates.integrable.comp_sub_right (log c),
    integral_sub_right_eq_self (fun s => peak f (exp s) - if s ≤ 0 then f ⊤ else 0) _⟩
  refine ((h.mul l).integrates.unique ((i.mul c).add ((GaussianFoundations.Flag.const (α := L.Sub Unit) (log c)).integrates_mean.mul (c * f ⊤))) fun s => ?_).trans
    (by simp [negMulLog]; ring)
  rw [mul_sub, ← h.peak_mul l, exp_sub, exp_log p, mul_div_cancel₀ _ p.ne']
  simp only [GaussianFoundations.Flag.const_apply, sub_nonpos]; split_ifs <;> simp <;> ring

end IsMass

variable {f : U → L.Sub ι → ℝ} (h : ∀ u, IsMass (f u)) (s : Finset U)
include h

theorem integrates_gain : Integrates (fun x => peak (fun Z => ∑ u ∈ s, f u Z) (exp x) - ∑ u ∈ s, peak (f u) (exp x))
    (gibbs (fun Z => ∑ u ∈ s, f u Z) - ∑ u ∈ s, gibbs (f u)) :=
  ((IsMass.sum s h).integrates.sub (.sum s fun u => (h u).integrates)).congr (fun x => by split_ifs <;> simp) rfl

theorem overlap_le (t : ℝ) : t * (∑ u ∈ s, rk (mixture (f u) t) - rk (s.sup fun u => mixture (f u) t)) ≤
    peak (fun Z => ∑ u ∈ s, f u Z) t - ∑ u ∈ s, peak (f u) t := by
  have := Finset.sum_le_sum fun u (m : u ∈ s) => (h u).mono (Finset.le_sup (f := fun u => mixture (f u) t) m)
  simp only [peak.eq_1 (f _), Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [(IsMass.sum s h).le_peak t (s.sup fun u => mixture (f u) t)]

theorem sum_gibbs_le : ∑ u ∈ s, gibbs (f u) ≤ gibbs fun Z => ∑ u ∈ s, f u Z :=
  sub_nonneg.1 (Integrates.zero.le (integrates_gain h s) fun x => (mul_nonneg (exp_pos x).le (sub_nonneg.2 (rk_sup_le_sum ..))).trans (overlap_le h s _))

theorem gibbs_convex {w : U → ℝ} (l : ∀ u, 0 ≤ w u) (e : ∑ u ∈ s, w u = 1) : gibbs (fun Z => ∑ u ∈ s, w u * f u Z) ≤ ∑ u ∈ s, w u * gibbs (f u) := by
  refine (IsMass.sum s fun u => (h u).mul (l u)).integrates.le (.sum s fun u => (h u).integrates.mul (w u)) fun x => ?_
  rw [peak]; generalize mixture (L := L) (ι := ι) _ _ = Z
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ((h u).le_peak _ Z) _) (l u))
  split_ifs <;> simp [mul_sub, ← Finset.sum_mul, e]

theorem gibbs_sum_le {p : U → ℝ} (l : ∀ u, f u ⊤ ≤ p u) :
    gibbs (fun Z => ∑ u ∈ s, f u Z) ≤ ∑ u ∈ s, gibbs (f u) + ∑ u ∈ s, p u * log ((∑ v ∈ s, p v) / p u) := by
  have pos (u) := ((h u).nonneg ⊤).trans (l u)
  have le (u) (m : u ∈ s) := Finset.single_le_sum (fun u _ => pos u) m
  have zero {u} (e : p u ≤ 0) : f u = fun _ => 0 := funext fun Z => (((h u).mono le_top).trans ((l u).trans e)).antisymm ((h u).nonneg Z)
  obtain e | P := (Finset.sum_nonneg fun u (_ : u ∈ s) => pos u).eq_or_lt
  · have : gibbs (fun _ : L.Sub ι => 0) = 0 := by simpa using (IsMass.meet (⊥ : L.Sub ι)).gibbs_mul le_rfl
    rw [← e] at le ⊢; simp +contextual [fun u m => zero (le u m), this]
  set S := ∑ v ∈ s, p v
  have w (u) := div_nonneg (pos u) P.le
  have k (u) := (h u).mul (inv_nonneg.2 (w u))
  have e (u Z) : p u / S * ((p u / S)⁻¹ * f u Z) = f u Z := by
    obtain z | z := (pos u).eq_or_lt
    · simp [zero z.ge]
    · field_simp
  have c := gibbs_convex k s w (by rw [← Finset.sum_div, div_self P.ne'])
  have m (u) := (k u).gibbs_mul (w u)
  simp only [e] at c m
  rw [← Finset.sum_add_distrib]
  refine c.trans (Finset.sum_le_sum fun u i => ?_)
  rw [m u, negMulLog, ← inv_div (p u) S, log_inv]
  linear_combination mul_le_mul_of_nonpos_right (l u) (log_nonpos (w u) ((div_le_one P).2 (le u i))) - log (p u / S) * e u ⊤

end RamanujanBound.Labels
