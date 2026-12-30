import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.Bounds

noncomputable section
namespace RankTwoForms.Descent.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Finset Varieties
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f}
  {X Y : ℕ → Sys (Fun K)} {a : ℕ → ℝ} {p : ℕ → ℝ × ℝ} {s : ℝ × ℝ} {C : Type} [Fintype C] {c : Lattices.Lat → C} {α β α' β' : C → ℝ} {U : Set Lattices.Lat}

theorem mean_eq (μ : C → ℝ) : mean Q c μ = Q.w fun z => μ (c (Q.plane z)) := by
  classical
  simp only [mean, Weight.mass_restrict, Weight.prob, ← Q.w.const_mul, ← Q.w.map_sum]
  simp [Set.indicator_apply]

theorem mean_const (v : ℝ) : mean Q c (fun _ => v) = v := by simp [mean_eq]

theorem le_of_shrink {φ ψ : ℝ → ℝ} (h : ∀ θ ∈ Set.Ioo 0 1, φ θ ≤ ψ θ) (c : Continuous φ := by fun_prop) (c' : Continuous ψ := by fun_prop) : φ 1 ≤ ψ 1 :=
  le_on_closure h c.continuousOn c'.continuousOn (by simp)

variable (Q) in
def Sided (a : ℕ → ℝ) (p : ℕ → ℝ × ℝ) (c : Lattices.Lat → C) (X : ℕ → Sys (Fun K)) (α β : C → ℝ) : Prop := ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HasFibreRectangles Q a p c X (θ • α) (θ • β)

@[fun_prop] theorem continuous_mean : Continuous (mean Q c) := by unfold mean; fun_prop

namespace Sided
variable (x : Sided Q a p c X α β)
include x

theorem rational : (family S f).Rational X := (x (1 / 2) (by norm_num)).rational

theorem mul (y : Sided Q a p c Y α' β') : Sided Q a p c (X * Y) (α + α') (β + β') := fun θ m => by simpa using (x θ m).mul (y θ m)

theorem le_deg : mean Q c α ≤ (family S f).deg X 0 ∧ mean Q c β ≤ (family S f).deg X 1 := by
  simpa using And.intro (le_of_shrink (φ := fun θ => mean Q c (θ • α)) fun θ m => (x θ m).le_deg 0) (le_of_shrink (φ := fun θ => mean Q c (θ • β)) fun θ m => (x θ m).le_deg 1)

theorem le_hull : mean Q c (α * β) ≤ (family S f).hull X (mean Q c (α * β)) := by
  refine le_trans (by simp) (le_of_shrink (ψ := fun _ => (family S f).hull X (mean Q c (α * β))) fun θ m => (x θ m).le_hull.trans ?_)
  have pos : 0 ≤ mean Q c (θ • α * θ • β) := mean_nonneg fun i => mul_nonneg ((x θ m).pos i).1 ((x θ m).pos i).2
  refine hull_mono x.rational.over pos ?_
  rw [show mean Q c (θ • α * θ • β) = θ ^ 2 * mean Q c (α * β) by simp only [mean, mul_sum]; congr! 1; simp; ring] at pos ⊢
  exact mul_le_of_le_one_left (nonneg_of_mul_nonneg_right pos (pow_pos m.1 2)) (pow_le_one₀ m.1.le m.2.le)

theorem vol_eq {u v : ℝ} (y : Sided Q a p c Y α' β') (h : ∀ i, α i + α' i = u ∧ β i + β' i = v)
    (d : (family S f).degree 0 ((family S f).cls (X * Y)) * (family S f).degree 1 ((family S f).cls (X * Y)) ≤ u * v) :
    (family S f).vol ((family S f).cls X) = mean Q c (α * β) := by
  refine le_antisymm ?_ (le_vol x.rational x.le_hull)
  have k := le_of_shrink fun θ m => (x θ m).vol_le (y θ m)
  have l := (Nef.cls (𝓕 := family S f) (X * Y)).vol_le
  simp only [one_smul, show (α + α') * (β + β') = fun _ => u * v by ext; simp [h], mean_const, Fin.prod_univ_two] at k l
  linarith

end Sided

variable (Q) in
structure IsTyped (s : ℝ × ℝ) (a : ℕ → ℝ) (p : ℕ → ℝ × ℝ) (X : ℕ → Sys (Fun K)) (U : Set Lattices.Lat) : Prop where
  late : IsEventuallyLargeBlockSeq Q a p
  pos : 0 < s.1 ∧ 0 < s.2
  measurable : MeasurableSet U
  typed (n) : Q.Typed s (X n) U (a n) (p n) (1 / (n + 1))

namespace IsTyped
variable (x : IsTyped Q s a p X U)
include x

theorem sided (m : ∀ i, MeasurableSet (c ⁻¹' {i})) (V : Set C) (e : c ⁻¹' V = U) :
    Sided Q a p c X (fun i => s.1 * (2 - V.indicator 1 i)) fun i => s.2 * (1 + V.indicator 1 i) := fun θ ⟨t0, t1⟩ => by
  have ⟨s₁, s₂⟩ := x.pos
  subst e
  refine ⟨x.late, m, (rational_of_degrees (d := ![4 * s.1, 4 * s.2]) (fun n => (x.typed n).fixed) fun i d l => ?_).1,
    fun i => by by_cases h : i ∈ V <;> simp only [Pi.smul_apply, Set.indicator, h, Pi.one_apply, ↓reduceIte] <;> constructor <;> positivity, fun e => ?_⟩
  · filter_upwards [tendsto_small.eventually_le_const one_pos] with n k
    have h := x.typed n
    refine le_trans ?_ l.le
    fin_cases i <;> refine (div_le_iff₀ (by assumption)).1 ?_ <;> dsimp <;>
      linarith [h.degree, div_nonneg (degrees_nonneg h.fixed 0) s₁.le, div_nonneg (degrees_nonneg h.fixed 1) s₂.le]
  · filter_upwards [tendsto_small.eventually_le_const e, tendsto_small.eventually_le_const (sub_pos.2 t1), x.late.large 0] with n e t a0
    obtain ⟨M, l, h, h'⟩ := (x.typed n).lattice
    refine ⟨M, l, fun i => ?_⟩
    by_cases m : i ∈ V <;> simp only [Pi.smul_apply, Set.indicator, m, Pi.one_apply, ↓reduceIte, smul_eq_mul]
    · exact rect_mono (rect_subset h (by grind)) (by nlinarith) (by nlinarith) e a0
    · exact rect_mono (rect_subset h' (by grind)) (by nlinarith) (by nlinarith) e a0

theorem degrees (i) : (family S f).deg X i = ![s.1 * (2 - MeasureTheory.volume.real U), s.2 * (1 + MeasureTheory.volume.real U)] i ∧
    Tendsto (fun n => (S.surf.map f).degrees (X n) i) (hyperfilter ℕ) (𝓝 ((family S f).deg X i)) := by
  have ⟨s₁, s₂⟩ := x.pos
  have h := x.sided (c := (· ∈ U)) (fun _ => x.measurable.mem trivial) {i | i} rfl
  have ⟨l₀, l₁⟩ := h.le_deg
  have mass : (Q.w fun z => Set.indicator {i : Prop | i} 1 (Q.plane z ∈ U)) = MeasureTheory.volume.real U := by
    rw [← Q.mass_above x.measurable, Weight.mass_restrict]; rfl
  simp only [mean_eq, Q.w.const_mul, Q.w.map_sub, Q.w.map_add, Q.w.const, Weight.IsMean.mass_eq, one_mul, mass] at l₀ l₁
  have low (i) {d} (l : d < (family S f).deg X i) : ∀ᶠ n in hyperfilter ℕ, d < (S.surf.map f).degrees (X n) i :=
    (h.rational.over.eventually_lt_term_deg (.of_forall fun n => (x.typed n).fixed) l).mono fun n h => by simpa [← degree_cls (x.typed n).fixed] using! h
  have high {d} (l : ![s.1 * (2 - MeasureTheory.volume.real U), s.2 * (1 + MeasureTheory.volume.real U)] i < d) : ∀ᶠ n in hyperfilter ℕ, (S.surf.map f).degrees (X n) i < d := by
    obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (2 * ![s.1, s.2] i)
    filter_upwards [tendsto_small.eventually_le_const e, low 0 ((mul_lt_mul_of_pos_left (sub_lt_self _ e) s₁).trans_le l₀),
      low 1 ((mul_lt_mul_of_pos_left (sub_lt_self _ e) s₂).trans_le l₁)] with n k u v
    have := (x.typed n).degree
    rw [← lt_div_iff₀' (by assumption)] at u v
    have u' := (div_le_iff₀ s₁).1 (show (S.surf.map f).degrees (X n) 0 / _ ≤ 2 - MeasureTheory.volume.real U + 2 * ε by linarith)
    have v' := (div_le_iff₀ s₂).1 (show (S.surf.map f).degrees (X n) 1 / _ ≤ 1 + MeasureTheory.volume.real U + 2 * ε by linarith)
    fin_cases i <;> dsimp at small ⊢ <;> linarith
  have e : (family S f).deg X i = ![s.1 * (2 - MeasureTheory.volume.real U), s.2 * (1 + MeasureTheory.volume.real U)] i := by
    refine le_antisymm (le_of_not_gt fun l => ?_) (by fin_cases i <;> assumption)
    obtain ⟨d, u, v⟩ := exists_between l
    obtain ⟨n, u, v⟩ := ((high u).and (low i v)).exists
    exact u.not_gt v
  exact ⟨e, tendsto_order.2 ⟨fun _ => low i, fun _ l => high (e ▸ l)⟩⟩

theorem converges : (family S f).Converges X :=
  ⟨(x.sided (c := (· ∈ U)) (fun _ => x.measurable.mem trivial) {i | i} rfl).rational, .of_forall fun n => (x.typed n).fixed,
    fun i => (x.degrees i).2.congr fun n => by simpa using! degree_cls (x.typed n).fixed i⟩

theorem degree_cls (i) : (family S f).degree i ((family S f).cls X) = ![s.1 * (2 - MeasureTheory.volume.real U), s.2 * (1 + MeasureTheory.volume.real U)] i :=
  (Varieties.degree_cls x.converges.rational i).trans (x.degrees i).1

theorem degree_add (y : IsTyped Q s a p Y Uᶜ) (i) :
    (family S f).degree i ((family S f).cls X) + (family S f).degree i ((family S f).cls Y) = 3 * ![s.1, s.2] i := by
  rw [x.degree_cls, y.degree_cls, MeasureTheory.probReal_compl_eq_one_sub x.measurable]
  fin_cases i <;> dsimp <;> ring

end IsTyped
end RankTwoForms.Descent.Volumes
