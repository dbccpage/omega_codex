import Gln.GaussianModel.Foundations.Motives.GaloisCurves.HeightPreservingCopies
import Gln.GaussianModel.Foundations.Motives.Limits.Extensions
import Gln.GaussianModel.Foundations.Motives.Reductions.Basic
import Gln.GaussianModel.Foundations.Graphs.Excess

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Places MeasureTheory Filter Topology Set Graphs TopologicalSpace
open Integers (locDist placesOver)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L']

theorem reductionLE_iff_excTo {v : L.Place} {a : ℝ} {X Y} (p : 0 < a) : ReductionLE v a X Y ↔ excessUpToDepth X Y v a = 0 := by
  have e : excessUpToDepth X Y v (a * 1) = a * ∫ t in Ioc 0 1, (Integers.sumRk v (a * t) X Y - rk Y) := excessUpToDepth_mul X Y v p 1
  simp only [mul_one, mul_comm a, ← intervalIntegral.integral_of_le zero_le_one] at e
  rw [intervalIntegral.integral_sub (Integers.integrable_sumRk ..) (by simp), ← Integers.locRk] at e
  rw [ReductionLE, Integers.locDist_eq, show excessUpToDepth X Y v a = (Integers.locRk v a X Y - rk Y) * a by simpa using e, mul_eq_zero]; grind

theorem reductionLE_of_rat {v : L.Place} {a Δ : ℝ} {X Y} (p : 0 ≤ a) (d : 0 < Δ) (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 Δ → ReductionLE v (q * a) X Y) : ReductionLE v (Δ * a) X Y := by
  obtain rfl | p := p.eq_or_lt
  · simpa using h _ (exists_rat_btwn d).choose_spec
  have c : IsClosed {t | excessUpToDepth X Y v (t * a) = 0} := isClosed_eq (by fun_prop) continuous_const
  refine (reductionLE_iff_excTo (mul_pos d p)).2 (closure_minimal (s := Ioo 0 Δ) ?_ c (by simp [closure_Ioo d.ne, d.le]))
  refine (Dense.open_subset_closure_inter Rat.denseRange_cast isOpen_Ioo).trans (closure_minimal ?_ c)
  rintro _ ⟨m, q, rfl⟩; exact (reductionLE_iff_excTo (mul_pos m.1 p)).1 (h q m)

theorem tendsto_of_closure {α β : Type*} [PseudoMetricSpace α] {l : Filter β} {d : β → α → α → ℝ} {d' : α → α → ℝ} {S : Set α}
    (lip : ∀ b X Y X' Y', d b X Y ≤ d b X' Y' + (dist X X' + dist Y Y')) (lip' : ∀ X Y X' Y', d' X Y ≤ d' X' Y' + (dist X X' + dist Y Y'))
    (h : ∀ X Y : S, Tendsto (d · X Y) l (𝓝 (d' X Y))) {X Y} (x : X ∈ closure S) (y : Y ∈ closure S) {F} (t : Tendsto F l (𝓝 X)) :
    Tendsto (fun b => d b (F b) Y) l (𝓝 (d' X Y)) := Metric.tendsto_nhds.2 fun ε e => by
  replace e : 0 < ε / 6 := by positivity
  obtain ⟨X', x', a⟩ := Metric.mem_closure_iff.1 x _ e
  obtain ⟨Y', y', c⟩ := Metric.mem_closure_iff.1 y _ e
  filter_upwards [Metric.tendsto_nhds.1 (h ⟨X', x'⟩ ⟨Y', y'⟩) _ e, Metric.tendsto_nhds.1 t _ e] with b h k
  rw [Real.dist_eq, abs_lt] at h ⊢
  constructor <;> linarith [lip b (F b) Y X' Y', lip b X' Y' (F b) Y, lip' X Y X' Y', lip' X' Y' X Y, dist_triangle (F b) X X', dist_comm X X', dist_comm Y Y',
    dist_comm (F b) X']

variable (s : Span L' L) (D' : PrimeDivisors L' Nat.Primes) (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (S : Set (s.P.Sub Unit))

structure Approaches (l : Filter L'.Place) (v : L.Place) : Prop where
  redLE {X Y F} {Δ : ℝ} : X ∈ S → Y ∈ S → Tendsto F l (𝓝 X) → 0 < Δ → (∀ᶠ x in l, ReductionLE x (Δ * D'.ord p x) (s.i (F x)) (s.i Y)) →
    ReductionLE v (Δ * D.ord p v) (s.j X) (s.j Y)
  sup {X Y} : X ∈ S → Y ∈ S → (∀ᶠ x in l, val x (s.i X) ⊔ val x (s.i Y) = ⊤) → val v (s.j X) ⊔ val v (s.j Y) = ⊤

variable {s D' D p S} (sep : IsSeparable S) (div : ∃ U, s.i.div U = D'.div p ∧ s.j.div U = D.div p)
include sep div

theorem exists_approaches (G : Set L'.Place) : ∃ A, MeasurableSet A ∧ placesOver D' p G ≤ placesOver D p A ∧
    ∀ v ∈ A, ∃ l : Ultrafilter _, G ∈ l ∧ Approaches s D' D p S l v := by
  obtain ⟨C, c, sub⟩ := sep
  obtain ⟨U, e, e'⟩ := div
  have := c.to_subtype
  have h := SubspaceLimitRule.overSpan s.i s.j e e'
  let τ {L : Lin} [World L] [Sheaves L] [Places L] (j : Ext s.P L) (D : PrimeDivisors L Nat.Primes) (v : L.Place) (X Y : C) :=
    (fun q : {q : ℚ // (0 : ℝ) < q} => locDist v (q.1 * D.ord p v) (j X.1) (j Y.1), dist (val v (j X.1)) (val v (j Y.1)))
  have same : h.joint.Same (τ s.i D') (τ s.j D) := .pi fun X => .pi fun Y =>
    .prod (.pi fun q => h.same_locDist (SubspaceLimitRule.to_ofSpan ..) (SubspaceLimitRule.to_ofSpan ..) q.2) (h.same_dist_val (SubspaceLimitRule.to_ofSpan ..) (SubspaceLimitRule.to_ofSpan ..))
  have m := (isClosed_closure (s := τ s.i D' '' G)).measurableSet
  refine ⟨τ s.j D ⁻¹' _, m.preimage (measurable_pi_iff.2 fun X => measurable_pi_iff.2 fun Y => .prodMk (measurable_pi_iff.2 fun q =>
    Integers.measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _)) (continuous_dist_val ..).measurable),
    (measure_mono (image_subset_iff.1 subset_closure)).trans (same.measure_eq m).le, fun v m => ?_⟩
  have : (comap (τ s.i D') (𝓝 (τ s.j D v)) ⊓ 𝓟 G).NeBot := by
    rw [← map_neBot_iff (τ s.i D'), Filter.push_pull', map_principal]; exact mem_closure_iff_clusterPt.1 m
  obtain ⟨l, k⟩ := Ultrafilter.exists_le (comap (τ s.i D') (𝓝 (τ s.j D v)) ⊓ 𝓟 G)
  rw [le_inf_iff, ← tendsto_iff_comap, le_principal_iff] at k
  have t X Y := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 k.1 X) Y
  refine ⟨l, k.2, fun {X Y F Δ} x y f d h => reductionLE_of_rat (order_nonneg ..) d fun q m => ?_, fun {X Y} x y h => ?_⟩
  · have := tendsto_of_closure (d := fun x X Y => locDist x (q * D'.ord p x) (s.i X) (s.i Y)) (d' := fun X Y => locDist v (q * D.ord p v) (s.j X) (s.j Y))
      (fun x X Y X' Y' => by simpa using Integers.locDist_le_add x _ (s.i X) (s.i Y) (s.i X') (s.i Y'))
      (fun X Y X' Y' => by simpa using Integers.locDist_le_add v _ (s.j X) (s.j Y) (s.j X') (s.j Y'))
      (fun X Y => tendsto_pi_nhds.1 (t X Y).fst_nhds ⟨q, m.1⟩) (sub x) (sub y) f
    refine tendsto_nhds_unique this (Tendsto.congr' (h.mono fun x h => (ReductionLE.mono h (mul_le_mul_of_nonneg_right m.2.le (order_nonneg ..))).symm) ?_)
    simpa using ((continuous_rk.tendsto X).comp f).const_sub (rk Y)
  · have lip {L : Lin} [World L] [Sheaves L] [Places L] (j : Ext s.P L) (v : L.Place) (X Y X' Y' : s.P.Sub Unit) :
        dist (val v (j X)) (val v (j Y)) ≤ dist (val v (j X')) (val v (j Y')) + (dist X X' + dist Y Y') := by
      linarith [dist_triangle4_left (val v (j X')) (val v (j Y')) (val v (j X)) (val v (j Y)), (val v).dist_le (j X') (j X), (val v).dist_le (j Y') (j Y),
        j.dist_eq X' X, j.dist_eq Y' Y, dist_comm X X', dist_comm Y Y']
    have := tendsto_nhds_unique (tendsto_of_closure (lip s.i) (lip s.j v) (fun X Y => (t X Y).snd_nhds) (sub x) (sub y) tendsto_const_nhds)
      (tendsto_nhds_of_eventually_eq (x := 1 - rk Y + (1 - rk X)) (h.mono fun x h => by simp [dist_eq_excess_add_excess, exc, sup_comm (val x (s.i Y)), h]))
    simp only [dist_eq_excess_add_excess, exc, sup_comm (val v (s.j Y)), Spec.rk_eq, Emb.rk_eq] at this
    exact eq_of_le_of_rk_le le_top (by linarith [rk_le_one (⊤ : (Fib v).Sub Unit)])

theorem ae_approaches {G : L'.Place → Prop} (g : ∀ᵐ x ∂placesOver D' p, G x) :
    ∀ᵐ v ∂placesOver D p, ∃ l : Ultrafilter L'.Place, (∀ᶠ x in l, G x) ∧ Approaches s D' D p S l v := by
  obtain ⟨A, m, l, h⟩ := exists_approaches sep div {x | G x}
  rw [measure_congr (eventuallyEqSet_univ.2 g), measure_univ] at l
  exact mem_of_superset ((mem_ae_iff_prob_eq_one m).2 (l.antisymm' prob_le_one)) h

end GaussianFoundations.Motives.GaloisCurveConstruction
