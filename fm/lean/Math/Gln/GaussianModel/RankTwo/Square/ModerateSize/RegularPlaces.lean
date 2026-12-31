import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville
import Gln.GaussianModel.RankTwo.BaseField.Basic
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main
import Gln.GaussianModel.MaassForms.Reduction.Valuation.Excess

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set Real
open GaussianFoundations.Motives (RegularPlace Loc redAt)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  {G G' θ ε : ℝ} {p q : PrimePlace L → Prop} {x : PrimePlace L}

structure Regular (x : PrimePlace L) : Prop where
  regular : RegularPlace x.2
  pos : 0 < Q.unit x

abbrev red (x : PrimePlace L) (θ : ℝ) : Spec L (Loc x.2 (θ * Q.unit x)) := redAt x.2 (θ * Q.unit x)

def Save (G : ℝ) (p : PrimePlace L → Prop) : Prop := ∃ loss : L.Place → ℝ, 0 ≤ loss ∧ Integrable loss ∧ ∫ v, loss v ≤ G ∧
  ∀ᵐ v, RegularPlace v → ∀ r, loss v < Q.unit (r, v) → p (r, v)

variable {Q}

theorem Regular.reductionRankModulo_eq (r : Q.Regular x) (t : 0 < θ) (X Y : L.Sub ι) : Q.reductionRankModulo x θ X Y = exc (Q.red x θ X) (Q.red x θ Y) := by
  have p := mul_pos t r.pos
  have e (X Y : L.Sub ι) (a : Bdl X) (b : Bdl Y) : excessUpToDepth X Y x.2 (θ * Q.unit x) / (θ * Q.unit x) = exc (Q.red x θ X) (Q.red x θ Y) := by
    rw [div_eq_iff p.ne', excTo_eq a b _ p.le]; linarith [Maass.Reduction.Valuation.mul_excess_redAt r.regular p a b]
  exact le_antisymm (Maass.Reduction.Valuation.le_of_finiteHeight (fun X Y a b => (e X Y a b).le) (by fun_prop) (by fun_prop) X Y)
    (Maass.Reduction.Valuation.le_of_finiteHeight (fun X Y a b => (e X Y a b).ge) (by fun_prop) (by fun_prop) X Y)

namespace Save

theorem mono (h : Q.Save G p) (l : G ≤ G') (k : ∀ x, Q.Regular x → p x → q x) : Q.Save G' q :=
  let ⟨f, n, i, g, a⟩ := h
  ⟨f, n, i, g.trans l, a.mono fun v h r _ l => k _ ⟨r, (n v).trans_lt l⟩ (h r _ l)⟩

theorem and : Q.Save G p → Q.Save G' q → Q.Save (G + G') fun x => p x ∧ q x := fun ⟨f, n, i, g, a⟩ ⟨f', n', i', g', a'⟩ =>
  ⟨f + f', add_nonneg n n', i.add i', (integral_add' i i').trans_le (add_le_add g g'), by
    filter_upwards [a, a'] with v h k r s l
    exact ⟨h r s ((le_add_of_nonneg_right (n' v)).trans_lt l), k r s ((le_add_of_nonneg_left (n v)).trans_lt l)⟩⟩

theorem all {α : Type} {s : Finset α} {p : α → PrimePlace L → Prop} (h : ∀ a ∈ s, Q.Save G (p a)) : Q.Save (s.card * G) fun x => ∀ a ∈ s, p a x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, le_rfl, integrable_zero .., by simp, by simp⟩
  | cons a s _ k =>
    simp only [Finset.forall_mem_cons] at h ⊢
    exact (h.1.and (k h.2)).mono (by simp [add_mul, add_comm]) fun _ _ => id

theorem of_loss {f : L.Place → ℝ} (n : 0 ≤ᵐ[volume] f) (i : Integrable f) (g : ∫ v, f v ≤ G) (e : 0 < ε)
    (h : ∀ᵐ v, ∀ r, Q.Regular (r, v) → f v ≤ ε * Q.unit (r, v) → p (r, v)) : Q.Save (G / ε) p := by
  have a : ∀ᵐ v, |f v| = f v := n.mono fun _ => abs_of_nonneg
  refine ⟨fun v => |f v| / ε, fun v => by dsimp; positivity, i.abs.div_const ε, by rw [integral_div, integral_congr_ae a]; gcongr, ?_⟩
  filter_upwards [h, a] with v h a r s l
  exact h s ⟨r, lt_of_le_of_lt (by positivity) l⟩ (a ▸ (div_le_iff₀' e).1 l.le)

theorem sup {X Y : L.Sub ι} (a : Bdl X) (b : Bdl Y) (t : 0 < θ) (e : 0 < ε) :
    Q.Save ((ht X + ht Y) / (θ * ε)) fun x => exc (Q.red x θ (X ⊔ Y)) (Q.red x θ X ⊔ Q.red x θ Y) ≤ ε := by
  obtain ⟨f, i, n, g, h⟩ := Motives.cost_lengthBound_sup a b
  refine of_loss n i (by linarith [Degrees.ht_nonneg (Bdl.inf a b), Degrees.ht_nonneg (Bdl.sup a b)]) (by positivity) (h.mono fun v h s r l => ?_)
  have p := mul_pos t r.pos
  rw [excess_of_ge₂ (Lax.sup_le ..), Spec.rk_eq]
  exact le_of_mul_le_mul_left ((h r.regular _ p).trans (by linarith)) p

end Save

variable (Q)

theorem exists_window (e : 0 < ε) : ∃ c > 0, ∀ G s p, Q.Save G p → 1 ≤ G → c * G ≤ exp s → window Θ.primes 1 s {x | ¬p x} ≤ .ofReal ε := by
  obtain ⟨η, n, hn⟩ := exists_pos_mul_lt (half_pos e) (classDeg * log 4 * exp 1)
  obtain ⟨c, pc, hc⟩ := Crossings.comparable (Q := Q) (.ofReal η) (by simpa)
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 (eventually_primesIn hc 1)
  refine ⟨max (exp s₀) (4 / (c * ε)), by positivity, fun G s p ⟨f, z, i, g, h⟩ o l => ?_⟩
  have s1 : s₀ ≤ s := exp_le_exp.1 ((le_max_left ..).trans ((le_mul_of_one_le_right (by positivity) o).trans l))
  have s2 : 4 / (c * ε) * G ≤ exp s := le_trans (by gcongr; exact le_max_right ..) l
  let B : Set (PrimePlace L) := {x | 0 < Q.unit x ∧ c * (log x.1 * order (Θ.primes.div x.1) x.2) ≤ f x.2}
  let A : Set (PrimePlace L) := {x | Q.unit x / (log x.1 * order (Θ.primes.div x.1) x.2) ∉ Icc c c⁻¹}
  have a : window Θ.primes 1 s A ≤ .ofReal (ε / 2) :=
    (window_le (hs s s1)).trans (by rw [← ENNReal.ofReal_mul (by positivity)]; gcongr)
  have b : window Θ.primes 1 s B ≤ .ofReal (ε / 2) := by
    have m (r) : MeasurableSet {v | 0 < Q.unit (r, v)} := measurableSet_lt measurable_const (Crossings.measurable_unit r)
    rw [window_apply]
    refine (Finset.sum_le_sum (g := fun r => ∫⁻ v in {v | 0 < Q.unit (r, v)}, .ofReal (f v / (c * exp s))) fun r w => ?_).trans ?_
    · have : exp s ≤ r := (le_log_iff_exp_le (prime_pos r)).1 (mem_primesIn.1 w).1
      have n : NullMeasurableSet {v | (r, v) ∈ B} :=
        (m r).nullMeasurableSet.inter (nullMeasurableSet_le (((measurable_order (Θ.primes.div r)).const_mul (log r)).const_mul c).aemeasurable i.aemeasurable)
      rw [placesOver, withDensity_apply₀ _ n, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae ((ae_restrict_mem₀ n).mono fun v h => ?_)).trans (lintegral_mono_set fun _ h => h.1)
      have o := order_nonneg (Θ.primes.div r) v; have l := log_prime_pos r
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nth_grw 2 [← this]; grw [← show _ ≤ f v from h.2]; exact le_of_eq (by field_simp))
    · grw [← lintegral_biUnion_finset (t := fun r => {v | 0 < Q.unit (r, v)}) (fun _ _ _ _ n => disjoint_left.2 fun _ a b => n (Crossings.prime_eq a b))
        fun r _ => m r, setLIntegral_le_lintegral,
        ← ofReal_integral_eq_lintegral_ofReal (i.div_const _) (.of_forall fun v => div_nonneg (z v) (by positivity)), integral_div, g, ← s2]
      gcongr ENNReal.ofReal ?_; field_simp; norm_num
  rw [← add_halves ε, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add a b)
  simp only [window_apply, ← Finset.sum_add_distrib, ← mul_add]
  gcongr with r; refine (measure_mono_ae ?_).trans (measure_union_le ..)
  filter_upwards [(placesOver_ac Θ.primes r).ae_le (h.and (Motives.ae_hasOrder (Θ.primes.div_nonneg r))), ae_order_pos Θ.primes r] with v ⟨h, w⟩ o n
  refine or_iff_not_imp_left.2 fun u => ?_
  have := log_prime_pos r
  have u : c * (log r * order (Θ.primes.div r) v) ≤ Q.unit (r, v) := (le_div_iff₀ (by positivity)).1 (not_not.1 u).1
  exact ⟨lt_of_lt_of_le (by positivity) u, u.trans (not_lt.1 (mt (h (w.regular o) r) n))⟩

theorem exists_place : ∃ c > 0, ∀ G s p, Q.Save G p → 1 ≤ G → c * G ≤ exp s → ∃ x, log x.1 ∈ Ico s (s + 1) ∧ p x := by
  obtain ⟨c, pc, h⟩ := Q.exists_window (one_half_pos (α := ℝ))
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 ((Motives.PrimeWeights.tendsto_window Θ.primes zero_le_one).eventually_const_lt
    ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 one_half_lt_one))
  refine ⟨max (exp s₀) c, by positivity, fun G s p k o l => ?_⟩
  have s1 : s₀ ≤ s := exp_le_exp.1 ((le_max_left ..).trans ((le_mul_of_one_le_right (by positivity) o).trans l))
  by_contra! n
  refine (hs s s1).not_ge (le_trans ?_ (h G s p k o (le_trans (by gcongr; exact le_max_right ..) l)))
  simp only [window_apply]; gcongr 3 with r m
  exact fun v _ => n _ (mem_primesIn.1 m)

variable {Q}

theorem Save.frequently [Q.Taylor] (h : Q.Save G p) : ∃ᶠ x in Q.huge, p x := fun n => by
  obtain ⟨c, pc, k⟩ := Q.exists_window (one_half_pos (α := ℝ))
  have := le_of_tendsto_of_tendsto (Motives.PrimeWeights.tendsto_window Θ.primes zero_le_one) ((Taylor.most n 1).add_const (.ofReal (1 / 2))) <| by
    filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (c * max G 1)] with s l
    grw [← k _ s p (h.mono (le_max_left ..) fun _ _ => id) (le_max_right ..) l, ← measure_union_le]
    exact measure_mono fun x _ => by by_cases p x <;> simp [*]
  rw [zero_add, ENNReal.ofReal_le_ofReal_iff] at this <;> linarith

variable (Q)

def regular : Filter (PrimePlace L) := Q.huge ⊓ 𝓟 {x | Q.Regular x}

instance [Q.Taylor] : Q.regular.NeBot := frequently_iff_neBot.1 <| Save.frequently (G := 0)
  ⟨0, le_rfl, integrable_zero .., by simp, .of_forall fun _ r _ l => ⟨r, l⟩⟩

theorem eventually_regular : ∀ᶠ x in Q.regular, Q.Regular x := mem_inf_of_right (mem_principal_self _)

end RankTwoForms.Square
