import Gln.GaussianModel.SteinbergForms.Descent.Classes.Basic

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

variable {Ω K K' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} [Tensor K]
  [Tensor K'] {j : PartialFieldEmb F.const K} {U V : Set Site} {M : Frame Ω G P} {v w ε : ℝ} {g : G} {e : G → ℝ} {y z : Cyc K F}

theorem exists_quadrature (n : Integrable e) {X : Type} [PseudoMetricSpace X] {D : G → X} (c : Continuous D) (B C : ℝ) (p : 0 < ε) :
    ∃ (s : Finset G) (a : G → ℝ), ∀ f : G → ℝ, (∀ g, |f g| ≤ B) → (∀ g h, |f g - f h| ≤ C * dist (D g) (D h)) →
      Integrable (fun g => e g * f g) ∧ |(∫ g, e g * f g) - ∑ g ∈ s, a g * f g| ≤ ε := by
  classical
  obtain ⟨u, t⟩ := stronglyMeasurable_id (α := G)
  let m (k g) := |e g| * min (2 * |B|) (|C| * dist (D g) (D (u k g)))
  have meas (k) : AEStronglyMeasurable (m k) := n.abs.1.mul (Continuous.comp_aestronglyMeasurable₂ (g := fun g h => min (2 * |B|) (|C| * dist (D g) (D h)))
    (by fun_prop) aestronglyMeasurable_id (u k).aestronglyMeasurable)
  have le (k) : ∀ᵐ g, ‖m k g‖ ≤ |e g| * (2 * |B|) := .of_forall fun g => by rw [Real.norm_of_nonneg (by positivity)]; simp only [m]; grw [min_le_left]
  obtain ⟨k, l⟩ := ((tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _ meas (n.abs.mul_const _) le (.of_forall fun g => by
    simpa using ((tendsto_const_nhds (x := 2 * |B|)).min (((tendsto_const_nhds (x := D g)).dist ((c.tendsto g).comp (t g))).const_mul |C|)).const_mul |e g|)).eventually_le_const
      (u := ε) (by simpa)).exists
  refine ⟨(u k).range, fun x => ∫ g, (u k ⁻¹' {x}).indicator e g, fun f b d => ?_⟩
  have cf : Continuous f := continuous_iff_continuousAt.2 fun g => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (d · g) (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
  have i := n.mul_bdd cf.aestronglyMeasurable (.of_forall b)
  have i' := n.mul_bdd (cf.comp_aestronglyMeasurable (u k).aestronglyMeasurable) (.of_forall fun _ => b _)
  have : ∑ x ∈ (u k).range, (∫ g, (u k ⁻¹' {x}).indicator e g) * f x = ∫ g, e g * f (u k g) := by
    simp only [← integral_mul_const]; rw [← integral_finsetSum _ fun x _ => (n.indicator ((u k).measurableSet_fiber x)).mul_const _]
    simp [Set.indicator]
  rw [this, ← integral_sub i i']
  refine ⟨i, (norm_integral_le_of_norm_le (f := fun g => e g * f g - e g * f (u k g)) ((n.abs.mul_const _).mono' (meas k) (le k)) (.of_forall fun g => ?_)).trans l⟩
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (le_min (by grw [Real.norm_eq_abs, abs_sub, b, b, ← le_abs_self, two_mul]) ((d ..).trans (by grw [← le_abs_self]))) (abs_nonneg _)

variable (F w U) in
structure Test where
  n : ℕ
  c : Fin n → ℝ
  M : Fin n → Frame Ω G P
  wide (i) : Wide F (M i) w U
  square (i) : ∃ x, (M i).width = fun _ => x
  sum_eq (p : MvPolynomial (Unit × Fin 2) ℝ) : (∀ k, p.degreeOf k ≤ G.m) → ∑ i, c i * p.eval ((M i).width ·.2) = p.eval 0

variable (F w) in
theorem exists_test (u : U.Countable) : Nonempty (Test F U w) := by
  obtain ⟨n, c, h⟩ := Cycle.exists_weights (Unit × Fin 2) G.m (max w 1)
  choose M m e d using fun i : Fin n => F.exists_frame_off u (w := fun _ => max w 1 + i.1) fun _ => by positivity
  exact ⟨n, c, M, fun i => ⟨m i, fun _ => e i ▸ le_add_of_le_of_nonneg (le_max_left ..) (by simp), (d i).symm⟩, fun i => ⟨_, e i⟩,
    fun p l => by simpa [e] using h p l 0⟩

def Test.mono (t : Test F V w) (l : U ⊆ V) (k : v ≤ w) : Test F U v :=
  { t with wide i := ⟨(t.wide i).mem, fun a => k.trans ((t.wide i).le a), (t.wide i).off.mono_left l⟩ }

theorem abs_number_le : |number j y z M g| ≤ 1 / (y.frame.unit * z.frame.unit * M.unit) := by
  have := mul_pos (mul_pos y.frame.unit_pos z.frame.unit_pos) M.unit_pos
  rw [number, Term.pairing, abs_div, abs_of_pos this, abs_of_nonneg (exc_nonneg ..)]; grw [excess_le_rk₂, rk_le_card]; simp

namespace Test
variable (t : Test F (U ∪ V) w)

def euler (j : PartialFieldEmb F.const K) (y z : Cyc K F) (g : G) : ℝ := ∑ i, t.c i * number j y z (t.M i) g

theorem exists_sum' (n : Integrable e) {u : ℝ} (pos : 0 < u) (q : z.Valid V) (r : ∀ i, Root F (t.M i) z.cell V) (p : 0 < ε) : ∃ (s : Finset G) (a : G → ℝ),
    ∀ {N : Lin} [Tensor N] (j : PartialFieldEmb F.const N) (y : Cyc N F) {Z}, u ≤ y.frame.unit → On V Z → Integrable (fun g => e g * t.euler j y (z.at' Z) g) ∧
      |(∫ g, e g * t.euler j y (z.at' Z) g) - ∑ g ∈ s, a g * t.euler j y (z.at' Z) g| ≤ ε := by
  let B := ∑ i, |t.c i| * (1 / (u * z.frame.unit * (t.M i).unit))
  obtain ⟨s, a, h⟩ := exists_quadrature n (D := fun g i => ((t.M i).translate g⁻¹).D z.frame z.cell)
    (continuous_pi fun i => (S.continuous_D (r i).fits q.fits ((r i).off.mono_left q.sites).symm).comp continuous_inv) B B p
  have := z.frame.unit_pos
  refine ⟨s, a, fun j y Z l o => h _ (fun g => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)) fun g h => ?_⟩
  · have := (t.M i).unit_pos; grw [abs_mul, abs_number_le, at'_frame, ← l]
  grw [euler, euler, ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := (t.M i).unit_pos
  have := mul_pos (mul_pos y.frame.unit_pos z.frame.unit_pos) this
  simp only [number, at'_frame, ← mul_sub, ← sub_div, abs_mul (t.c i), abs_div, abs_of_pos this]
  grw [(q.at' o).term.abs_pairing_sub (r i), ← dist_le_pi_dist _ _ i, mul_assoc |_|, one_div_mul_eq_div, ← l]; rfl

theorem exists_sum (n : Integrable e) (y : Cyc K' F) (q : z.Valid V) (r : ∀ i, Root F (t.M i) z.cell V) (p : 0 < ε) : ∃ (s : Finset G) (a : G → ℝ),
    ∀ {N : Lin} [Tensor N] (j : PartialFieldEmb F.const N) (X) {Z}, On V Z → Integrable (fun g => e g * t.euler j (y.at' X) (z.at' Z) g) ∧
      |(∫ g, e g * t.euler j (y.at' X) (z.at' Z) g) - ∑ g ∈ s, a g * t.euler j (y.at' X) (z.at' Z) g| ≤ ε :=
  let ⟨s, a, h⟩ := t.exists_sum' n y.frame.unit_pos q r p; ⟨s, a, fun j X _ => h j (y.at' X) le_rfl⟩

theorem tendsto_of_euler (n : Integrable e) (q : z.Valid V) (r : ∀ i, Root F (t.M i) z.cell V) {N : Lin} [Tensor N] {l : Filter I} {j : I → PartialFieldEmb F.const K'}
    {j' : PartialFieldEmb F.const N} {y : I → Cyc K' F} {y' : Cyc N F} {Z : I → _} {Z'} (u : Tendsto (y · |>.frame.unit) l (𝓝 y'.frame.unit)) (o : ∀ i, On V (Z i)) (o' : On V Z')
    (lim : ∀ g, Tendsto (fun i => t.euler (j i) (y i) (z.at' (Z i)) g) l (𝓝 (t.euler j' y' (z.at' Z') g))) :
    Tendsto (fun i => ∫ g, e g * t.euler (j i) (y i) (z.at' (Z i)) g) l (𝓝 (∫ g, e g * t.euler j' y' (z.at' Z') g)) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  have pos := y'.frame.unit_pos
  obtain ⟨s, a, h⟩ := t.exists_sum' n (half_pos pos) q r (ε := ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_finsetSum s fun g _ => (lim g).const_mul (a g)) (ε / 3) (by positivity), u.eventually_const_le (half_lt_self pos)] with i l k
  have x := abs_le.1 (h (j i) _ k (o i)).2; have y := abs_le.1 (h j' y' (half_le_self pos.le) o').2
  exact abs_lt.2 (by constructor <;> linarith [abs_lt.1 ((Real.dist_eq _ _).ge.trans_lt l)])

theorem tendsto_integral [Complete K'] (n : Integrable e) (y : Cyc K F) (q : z.Valid V) (r : ∀ i, Root F (t.M i) z.cell V) (p : y.Valid U) (s : ∀ i, Root F (t.M i) y.cell U)
    (𝒰 : Ultrafilter I) (j : I → PartialFieldEmb F.const K') (X : I → K'.Sub Unit) {Z : I → K'.Sub Unit} [HasLim X] [HasLim Z] (o : ∀ i, On V (Z i)) :
    Tendsto (fun i => ∫ g, e g * t.euler (j i) (y.at' (X i)) (z.at' (Z i)) g) 𝒰 (𝓝 (∫ g, e g * t.euler (.ulim 𝒰 j) (y.at' (ulim 𝒰 X)) (z.at' (ulim 𝒰 Z)) g)) := by
  have (g : G) : Tendsto (fun i => t.euler (j i) (y.at' (X i)) (z.at' (Z i)) g) 𝒰 (𝓝 (t.euler (.ulim 𝒰 j) (y.at' (ulim 𝒰 X)) (z.at' (ulim 𝒰 Z)) g)) :=
    tendsto_finsetSum _ fun k _ =>
      have l {A : Ω.Sub Unit} (c : F.const A) : Cycle.Lim (j · A) (PartialFieldEmb.ulim 𝒰 j A) := ⟨PartialFieldEmb.hasLim j c, rfl⟩
      have a := l (F.const_space y.mem); have b := l (F.const_space z.mem); have m := l (F.const_space (r k).mem)
      have a' := Cycle.Lim.top.inf a; have b' := Cycle.Lim.top.inf b
      ((((a'.inf m).inf b').exc (((((a.inf (Y := X) ⟨‹_›, rfl⟩).inf m).sup (a'.inf (l (p.const_D (s k))))).inf b').sup
        ((((b.inf (Y := Z) ⟨‹_›, rfl⟩).inf m).sup (b'.inf (l (q.const_D ((r k).translate g⁻¹))))).inf a'))).div_const _).const_mul _
  exact t.tendsto_of_euler n q r (y := fun i => y.at' (X i)) (y' := y.at' _) tendsto_const_nhds o (on_ultralimit (.of_forall o)) this

end Test

variable [Complete K] [IsRich K] [S.Smooth]

theorem IsBundle.pair_eq_test (b : y.IsBundle j v) (c : z.IsBundle j v) (p : y.Valid U) (q : z.Valid V) (d : Disjoint U V) (t : Test F (U ∪ V) (width G v)) :
    pair j e y z = ∫ g, e g * t.euler j y z g := by
  obtain ⟨R⟩ : Nonempty (F.Over j) := inferInstance
  simp only [b.pair_eq_integral c R, Test.euler, b.number_eq c R p q d (t.wide _), t.sum_eq _ (b.degreeOf_le c R)]

end SteinbergForms.Cyc
