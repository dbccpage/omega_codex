import Gln.GaussianModel.RankTwo.Heights.Sections.Square.WidthOneTestElements
import Gln.GaussianModel.RankTwo.Square.Interpolation.ZeroCount

noncomputable section
namespace RankTwoForms.Square.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor} {x y : ℝ × ℝ}
  {η κ s s' M M' : ℝ} {U V B : L.Sub Unit} {A : Posn → L.Sub Unit} [Q.Crossings]

open Interpolation

variable (Q) in
def periods (I : Set ℝ) : Set L.Place := ⋃ (p : RayPrime) (_ : log p ∈ I), {v | 0 < Q.unit (p, v)}

theorem measurableSet_periods (I) : MeasurableSet (periods Q I) :=
  .iUnion fun p => .iUnion fun _ => measurableSet_lt measurable_const (Crossings.measurable_unit p)

variable (F A) in
def Zeros (η s s' M : ℝ) (U : L.Sub Unit) : Prop := ∀ᶠ y in thinStripFilter, ∀ᶠ t in Posn.atTop, ∀ V B, Bdl V → V ≤ U → Bdl B → On F.sitesᶜ B →
  exp t.1 * M * (exc V (B ⊔ probe F y t) - area y * (exc (A t) B + 3 * η)) ≤ ∫ v in periods Q (Ioc (t.1 - s') (t.1 - s)), colength V (B ⊔ probe F y t) v

theorem Zeros.top : Zeros F A η s s 0 ⊤ := by simp [Zeros, periods]

theorem Zeros.inf {r r'} (u : Zeros F A η s s' M U) (v : Zeros F A η r r' M' V) (l : r' ≤ s) (a : r ≤ s) (b : r' ≤ s') :
    Zeros F A η r s' (M + M') (U ⊓ V) := by
  filter_upwards [u, v] with y u v
  filter_upwards [u, v] with t u v X B x le k o
  grw [mul_add, add_mul, u X B x (le_inf_iff.1 le).1 k o, v X B x (le_inf_iff.1 le).2 k o]
  have i := integrable_colength X (B ⊔ probe F y t)
  rw [← setIntegral_union _ (measurableSet_periods _) i.integrableOn i.integrableOn]
  · refine setIntegral_mono_set i.integrableOn (.of_forall (colength_nonneg _ _)) (LE.le.eventuallyLE (union_subset ?_ ?_)) <;>
      exact iUnion_mono fun p => iUnion_subset_iUnion_const fun m => ⟨by linarith [m.1], by linarith [m.2]⟩
  · simp only [periods, disjoint_iUnion_left, disjoint_iUnion_right]
    exact fun p m q n => disjoint_left.2 fun v c d => by cases eq_of_unit_pos c d; linarith [m.1, n.2]

theorem zeros_mark {P} (f : Q.IsFn P A) (w : F.width = 1) (e : 0 < η) : ∀ᶠ x in thinStripFilter, ∀ᶠ s in cocompact Posn, ∀ C, On F.sitesᶜ C → exc C (A s) ≤ η →
    Zeros F A η s.1 (s.1 + sideOf x.1) (area x) (C ⊔ probe F x s) := by
  obtain ⟨δ, d, con⟩ := f.exists_congruent e
  filter_upwards [fine w e, eventually_testElements_lt (sideOf ·.1) δ, eventually_testElements_lt (fun x => x.2 * exp (sideOf x.1)) δ, eventually_testElements_lt (sideOf ·.1) 2⁻¹ (by simp)] with x fx d₁ d₂ d₃
  filter_upwards [con] with s ⟨loss, nonneg, int, con⟩ C o near
  obtain ⟨κ, k, small⟩ := exists_pos_mul_lt (mul_pos fx.pos e) (2 + 2 * η)
  filter_upwards [fine w e, eventually_testElements_lt (sideOf ·.1) (sideOf x.1) (by simpa using sideOf_pos fx.long), eventually_testElements_lt (·.2) _ fx.thick,
    eventually_testElements_lt (fun y => |(x.2 - y.2) * volOf (sideOf x.1 - sideOf y.1) - area x|) κ (by simpa [area, mul_comm, volOf_sideOf fx.long.le])] with y fy short thin full
  have side := sideOf_volOf (sub_nonneg.2 short.le); have ℓ := volOf_nonneg (sub_nonneg.2 short.le)
  generalize volOf _ = l at side ℓ full
  let S t := primesInBox (t + (-s - (sideOf l, 0))) l
  have depth := ((Motives.PrimeWeights.tendsto_box ℓ).comp (Posn.tendsto_add_atTop (-s - (sideOf l, 0)))).const_mul (x.2 - y.2)
  have inside {t p} (m : p ∈ S t) : t - p.frob ∈ boxAt s l := by rwa [← neg_sub, neg_mem_boxAt, sub_mem_boxAt, add_comm, ← mem_primesInBox]
  have large : ∀ᶠ t in Posn.atTop, ∀ p ∈ S t, ∫ v, Q.unit (p, v) = log p := by
    filter_upwards [(tendsto_atTop_add_const_right _ (-s.1 - sideOf l) Posn.tendsto_fst_atTop).eventually (eventually_primesIn (Crossings.integral_unit (Q := Q)) (sideOf l))] with t h p m
    exact h p (by have := (inside m).1; simp at this ⊢; grind)
  filter_upwards [(depth.sub_const (area x)).abs.eventually_lt_const full, con.filter_mono Posn.atTop_le_cocompact,
    ((tendsto_exp_atTop.comp Posn.tendsto_fst_atTop).const_mul_atTop (f := (exp ·.1)) k).eventually_ge_atTop (∫ v, loss v), large] with t depth con big large V B v le b o'
  let τ (p : RayPrime) := (x.2 - y.2) * exp (t.1 - log p)
  have τ₀ p : 0 ≤ τ p := mul_nonneg (sub_nonneg.2 thin.le) (exp_pos _).le
  have m := fy.pos
  obtain ⟨c, hc⟩ : ∃ c, exc V (B ⊔ probe F y t) - area y * (exc (A t) B + 2 * η) = c := ⟨_, rfl⟩
  have i := (integrable_colength V (B ⊔ probe F y t)).indicator (measurableSet_periods (Q := Q) (Ioc (t.1 - (s.1 + sideOf x.1)) (t.1 - s.1)))
  have main := sum_integral_le Q (s := S t) (f := fun p v => c * (τ p * Q.unit (p, v))) (injOn_id _)
    (fun p => ((Crossings.integrable_unit _).const_mul _).const_mul _)
    (fun v => add_nonneg (indicator_nonneg (by simp) v) (mul_nonneg m.le (nonneg v))) (i.add (int.const_mul (area y))) (by simp +contextual) fun p n => by
      obtain ⟨lo, hi, turn, -⟩ := mem_boxAt.1 (inside n); have fst : (t - p.frob).1 = t.1 - log p := rfl; have := sideOf_pos fy.long; have := fy.thick
      filter_upwards [con, ae_le_excTo v (Bdl.sup b (fy.testElement_mem_class t))] with v con le' u
      have a := mul_nonneg (τ₀ p) (Crossings.unit_nonneg (Q := Q) (p, v))
      replace con := con p u (by linarith [norm_lt_of_mem_boxAt (inside n)]) (τ p) ⟨τ₀ p, by grw [← d₂, mul_assoc, ← exp_add]; simp only [τ]; gcongr <;> linarith⟩
      have z := Interpolation.zeros F (x := (p, v)) (U := V) (fx.profile s) (fy.profile t) (by simp [fy.mass_eq, w, fy.small]) le_rfl (by simp) o o' (τ₀ p)
        (enlargedScale_strip (log_prime_pos p).le thin.le (boxAt_subset (by linarith) (by linarith) (by linarith) (by linarith)) le_rfl) u
      simp only [F.T_width, inf_top_eq, pow_unit, excess_eq_zero₂.2 le, fy.mass_eq] at z
      grw [w, excessUpToDepth_le C B (A s) (A t) _ a, con, near] at z
      have mem : v ∈ periods Q (Ioc (t.1 - (s.1 + sideOf x.1)) (t.1 - s.1)) := mem_iUnion₂.2 ⟨p, ⟨by linarith, by linarith⟩, u⟩
      rw [indicator_of_mem mem, ← hc]
      linear_combination z + le' _ a
  rw [integral_add i (int.const_mul _), integral_indicator (measurableSet_periods _)] at main
  simp only [integral_const_mul, ← Finset.mul_sum] at main
  rw [Finset.sum_congr rfl fun p m => congrArg (τ p * ·) (large p m)] at main
  obtain ⟨D, near, sum⟩ : ∃ D, |D - area x| < κ ∧ ∑ p ∈ S t, τ p * log p = exp t.1 * D := ⟨_, depth, by
    simp only [Function.comp, id, Finset.mul_sum, τ, exp_sub, exp_log (prime_pos _), S]; congr! 1; ring⟩
  have bound : |c| ≤ area y * (1 + 2 * η) := by
    have a : exc V (B ⊔ probe F y t) ≤ area y := by simpa [fy.jets_eq, div_le_one m] using F.jets_le_card (fy.profile t) V B
    have b : exc (A t) B ≤ 1 := by simpa using (excess_le_rk₂ (A t) B).trans (rk_le_card _)
    have := exc_nonneg (A t) B; have := exc_nonneg V (B ⊔ probe F y t)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have err : |c * (D - area x)| ≤ area y * (1 + 2 * η) * κ := by grw [abs_mul, near, bound]
  rw [sum] at main
  linear_combination main + area y * big + exp t.1 * ((abs_le.1 err).1 + area x * hc + area y * small.le)

theorem Zeros.count (z : Zeros F A η s s' M U) (w : F.width = 1) (b : Bdl U) (k : 0 < κ) : ∀ᶠ y in thinStripFilter, ∀ᶠ t in Posn.atTop, ∀ u B, Bdl B → On F.sitesᶜ B →
    (M - 1 - u) * exc U (B ⊔ probe F y t) ≤ area y * (M * (exc (A t) B + 3 * η) + h0 B ⊤ (-(u * exp t.1)) / exp t.1 + κ) := by
  filter_upwards [z, fine w (half_pos k)] with y z f
  filter_upwards [z, ((tendsto_exp_atTop.comp Posn.tendsto_fst_atTop).const_mul_atTop (f := (exp ·.1)) (mul_pos f.pos (half_pos k))).eventually_ge_atTop (ht U)] with t z big u B c o
  have := (z U B b le_rfl c o).trans ((setIntegral_le_integral (integrable_colength ..) (.of_forall (colength_nonneg _ _))).trans (f.poles b c o t (u * exp t.1)))
  refine le_of_mul_le_mul_left ?_ (exp_pos t.1)
  linear_combination this + big - area y * mul_div_cancel₀ (h0 B ⊤ (-(u * exp t.1))) (exp_pos t.1).ne'

end RankTwoForms.Square.Narrow
