import Gln.GaussianModel.Foundations.Motives.Limits.LengthLaws
import Gln.GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set

namespace Joint
variable {Ω Ω' E E' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace E'] {𝒰 : Ultrafilter ℕ}
  {μ : Measure Ω} {μ' : Measure Ω'} (J : Joint 𝒰 μ μ') {g : Ω → E} {g' : Ω' → E} {h : Ω → ℝ} {h' : Ω' → ℝ}

def zeroSets : Set (Set (Ω ⊕ Ω')) :=
  {s | ∃ (h : Ω → ℝ) (h' : Ω' → ℝ), Measurable h ∧ Measurable h' ∧ J.Law (fun _ => h) h' ∧ s = Sum.elim h h' ⁻¹' {0}}

@[reducible] def events : MeasurableSpace (Ω ⊕ Ω') := eventuallyMeasurableSpace (.generateFrom J.zeroSets) ((ae μ).map .inl ⊔ (ae μ').map .inr)

theorem measure_eq {s} (m : MeasurableSet[J.events] s) : μ (.inl ⁻¹' s) = μ' (.inr ⁻¹' s) := by
  obtain ⟨_, _⟩ := J.finite
  obtain ⟨t, m, e⟩ := m
  have le : MeasurableSpace.generateFrom J.zeroSets ≤ Sum.instMeasurableSpace :=
    MeasurableSpace.generateFrom_le fun _ ⟨_, _, a, b, _, e⟩ => e ▸ a.sumElim b (.singleton 0)
  have k : ∀ s ∈ J.zeroSets, μ.map .inl s = μ'.map .inr s := by
    rintro _ ⟨h, h', a, b, l, rfl⟩
    have : μ.map h = μ'.map h' := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
      rw [integral_map a.aemeasurable (by fun_prop), integral_map b.aemeasurable (by fun_prop)]
      exact tendsto_const_nhds_iff.1 ((l.comp f.continuous).tendsto_integral fun _ => by fun_prop)
    simpa only [Measure.map_apply, measurable_inl, measurable_inr, a, b, a.sumElim b (.singleton 0), MeasurableSet.singleton] using! congr($this {0})
  have := ext_on_measurableSpace_of_generate_finite _ _ k le rfl ?_ (k _ ⟨_, _, measurable_const, measurable_const, J.law_const 0, ?_⟩) m
  · rw [Measure.map_apply measurable_inl (le _ m), Measure.map_apply measurable_inr (le _ m)] at this
    exact (measure_congr e.1).trans (this.trans (measure_congr e.2).symm)
  · rintro _ ⟨h, h', a, b, l, rfl⟩ _ ⟨k, k', c, d, m, rfl⟩ -
    exact ⟨_, _, by fun_prop, by fun_prop, (l.mul l).add (m.mul m), by ext (v | v) <;> simp [mul_self_add_mul_self_eq_zero]⟩
  · ext (v | v) <;> simp

structure Same (g : Ω → E) (g' : Ω' → E) : Prop where
  measurable : Measurable[J.events] (Sum.elim g g')

variable {J}

theorem Law.same (l : J.Law (fun _ => h) h') (m : Measurable h) (m' : Measurable h') : J.Same h h' :=
  ⟨@measurable_of_Iic _ _ _ _ _ J.events _ _ _ _ fun c => le_eventuallyMeasurableSpace _ <| .basic _
    ⟨fun v => max (h v - c) 0, fun v => max (h' v - c) 0, by fun_prop, by fun_prop, l.comp (Φ := fun x => max (x - c) 0) (by fun_prop),
      by ext (v | v) <;> simp⟩⟩

namespace Same

theorem of {G : Ω ⊕ Ω' → E} (m : Measurable[J.events] G) : J.Same (fun v => G (.inl v)) fun v => G (.inr v) :=
  ⟨by convert m; ext (v | v) <;> rfl⟩

theorem const (c : E) : J.Same (fun _ => c) fun _ => c := of (G := fun _ => c) measurable_const
theorem comp (s : J.Same g g') {Φ : E → E'} (m : Measurable Φ) : J.Same (fun v => Φ (g v)) fun v => Φ (g' v) := of (m.comp s.1)

theorem prod (s : J.Same g g') {f : Ω → E'} {f'} (t : J.Same f f') : J.Same (fun v => (g v, f v)) fun v => (g' v, f' v) := of (s.1.prodMk t.1)

theorem pi {I : Type*} {E : I → Type*} [∀ i, MeasurableSpace (E i)] {g : ∀ i, Ω → E i} {g' : ∀ i, Ω' → E i} (s : ∀ i, J.Same (g i) (g' i)) :
    J.Same (fun v i => g i v) fun v i => g' i v := of (G := fun x i => x.elim (g i) (g' i)) ((@measurable_pi_iff _ _ _ J.events _ _).2 fun i => (s i).1)

theorem congr {f f'} (s : J.Same g g') (e : ∀ᵐ v ∂μ, g v = f v) (e' : ∀ᵐ v ∂μ', g' v = f' v) : J.Same f f' :=
  ⟨EventuallyMeasurable.congr s.1 (.symm ⟨e, e'⟩)⟩

theorem of_tendsto {k : ℕ → Ω → ℝ} {k' : ℕ → Ω' → ℝ} (s : ∀ n, J.Same (k n) (k' n)) (t : ∀ᵐ v ∂μ, Tendsto (k · v) atTop (𝓝 (h v)))
    (t' : ∀ᵐ v ∂μ', Tendsto (k' · v) atTop (𝓝 (h' v))) : J.Same h h' :=
  ((pi s).comp (Measurable.liminf measurable_pi_apply)).congr (t.mono fun _ t => t.liminf_eq) (t'.mono fun _ t => t.liminf_eq)

theorem measure_eq (s : J.Same g g') {S} (m : MeasurableSet S) : μ (g ⁻¹' S) = μ' (g' ⁻¹' S) := J.measure_eq (s.1 m)

theorem ae_iff (s : J.Same g g') {P : E → Prop} (m : MeasurableSet {x | P x}) : (∀ᵐ v ∂μ, P (g v)) ↔ ∀ᵐ v ∂μ', P (g' v) :=
  (s.measure_eq m.compl).congr_left

theorem identDistrib (s : J.Same g g') (m : AEMeasurable g μ) (m' : AEMeasurable g' μ') : ProbabilityTheory.IdentDistrib g g' μ μ' :=
  ⟨m, m', Measure.ext fun _ k => by rw [Measure.map_apply_of_aemeasurable m k, Measure.map_apply_of_aemeasurable m' k, s.measure_eq k]⟩

theorem exists_of_unique [StandardBorelSpace E] [StandardBorelSpace E'] [Nonempty E'] (s : J.Same g g') {R : Set (E × E')} (m : MeasurableSet R)
    (u : InjOn Prod.fst R) {θ : Ω → E'} (h : ∀ᵐ v ∂μ, (g v, θ v) ∈ R) :
    ∃ Φ : E → E', Measurable Φ ∧ (∀ x ∈ R, Φ x.1 = x.2) ∧ J.Same θ fun v => Φ (g' v) := by
  have := m.standardBorel
  obtain ⟨Φ, k, e⟩ := (measurable_subtype_coe.fst.measurableEmbedding u.injective).exists_measurable_extend measurable_subtype_coe.snd fun _ => ‹_›
  have e x (r : x ∈ R) : Φ x.1 = x.2 := congrFun e ⟨x, r⟩
  exact ⟨Φ, k, e, (s.comp k).congr (h.mono fun _ => e _) (by simp)⟩

end Same
end Joint

namespace SubspaceLimitRule
open Places
open Integers (locDist placesOver)
variable {P L L' : Lin} [World P] [World L] [World L'] {ι κ : Type} [Finite ι] [Finite κ] (i : Ext P L) (j : Ext P L')

def ofSpan : SubspaceLimitRule (hyperfilter ℕ) L L' where
  le_atTop := Nat.hyperfilter_le_atTop
  To X Y := ∃ Z, Tendsto X (hyperfilter ℕ) (𝓝 (i Z)) ∧ j Z = Y
  to_top := ⟨⊤, by simp⟩
  to_inf := fun ⟨Z, t, e⟩ ⟨Z', t', e'⟩ => ⟨Z ⊓ Z', by simpa [e, e'] using t.inf_nhds t'⟩
  to_map := fun f _ _ ⟨Z, t, e⟩ => ⟨Z.map f, by simpa [e] using! ((Lin.Sub.continuous_map f).tendsto _).comp t⟩
  to_comap := fun f _ _ ⟨Z, t, e⟩ => ⟨Z.comap f, by simpa [e] using! ((Lin.Sub.continuous_comap f).tendsto _).comp t⟩
  to_perm := fun g _ _ ⟨Z, t, e⟩ => ⟨perm g Z, by simpa [e, Ext.map_perm] using! ((perm g).continuous.tendsto _).comp t⟩
  tendsto_rk := fun ⟨Z, t, e⟩ => by simpa [← e] using Flag.tendsto_rk t
  complete {ι _ X} h := by
    have near ε (e : 0 < ε) : ∃ Z, ∀ᶠ n in hyperfilter ℕ, dist (X n) (i Z) < ε := by
      obtain ⟨X', _, ⟨Z, t, _⟩, d⟩ := h _ (half_pos e)
      exact ⟨Z, (d.and (Metric.tendsto_nhds.1 t _ (half_pos e))).mono fun n h => by linarith [dist_triangle_left (X n) (i Z) (X' n)]⟩
    obtain ⟨Y, t⟩ := CompleteSpace.complete (f := (hyperfilter ℕ).1.map X) <| Metric.cauchy_iff.2 ⟨inferInstance, fun ε e =>
      let ⟨Z, d⟩ := near _ (half_pos e)
      ⟨{x | dist x (i Z) < ε / 2}, d, fun x a y b => by linarith [dist_triangle_right x y (i Z), a.out, b.out]⟩⟩
    obtain ⟨Z, -, rfl⟩ := (Class.closed_top.image i.toEmb).of_dist (X := Y) fun ε e =>
      let ⟨Z, d⟩ := near _ (half_pos e)
      ⟨i Z, ⟨Z, trivial, rfl⟩, (le_of_tendsto (Tendsto.dist t tendsto_const_nhds) (d.mono fun _ => le_of_lt)).trans_lt (half_lt_self e)⟩
    exact ⟨_, Z, t, rfl⟩
  ht_le {_ _ X _ C} := by
    rintro ⟨Z, t, rfl⟩ h
    suffices Bdl (i Z) ∧ ht (i Z) ≤ C by revert this; simp +contextual [Ext.bdl_iff, Ext.ht_eq]
    refine bdl_and_height_le_of_approximation fun ε e => ?_
    obtain ⟨n, ⟨B, b, d, l⟩, _⟩ := ((h _ (half_pos e)).and (Metric.tendsto_nhds.1 t _ (half_pos e))).exists
    exact ⟨B, b, by linarith [dist_triangle B (X n) (i Z)], by linarith⟩
  divs := (i.div.prod j.div).range
  tendsto_vol {_ _ D D' X _} := by
    rintro ⟨Z, t, rfl⟩ m
    choose U b using m
    obtain rfl : (fun k => i.div (U k)) = D := funext fun k => congr($(b k).1)
    obtain rfl : (fun k => j.div (U k)) = D' := funext fun k => congr($(b k).2)
    rw [j.vol_eq, ← i.vol_eq]; exact ((continuous_vol _).tendsto _).comp t

theorem to_ofSpan (X : P.Sub ι) : (ofSpan i j).To (fun _ => i X) (j X) := ⟨X, tendsto_const_nhds, rfl⟩
theorem mem_ofSpan (U : P.Div) : (i.div U, j.div U) ∈ (ofSpan i j).divs := ⟨U, rfl⟩

variable [Sheaves L] [Sheaves L'] [Places L] [Places L']

theorem overSpan {D : PrimeDivisors L Nat.Primes} {D' : PrimeDivisors L' Nat.Primes} {p U} (e : i.div U = D.div p) (e' : j.div U = D'.div p) :
    (ofSpan i j).Over (D.div p) (D'.div p) (placesOver D p) (placesOver D' p) := ⟨D.div_nonneg p, D'.div_nonneg p, e ▸ e' ▸ mem_ofSpan i j U, rfl, rfl⟩

namespace Over
variable {𝒰 : Ultrafilter ℕ} {Λ : SubspaceLimitRule 𝒰 L L'} {V V' μ μ'} (h : Λ.Over V V' μ μ') {X X' : L.Sub ι} {Y Y' : L'.Sub ι} {Δ : ℝ}

theorem same_locDist (t : Λ.To (fun _ => X) Y) (t' : Λ.To (fun _ => X') Y') (p : 0 < Δ) :
    h.joint.Same (fun v => locDist v (Δ * order V v) X X') fun v => locDist v (Δ * order V' v) Y Y' :=
  (h.law_locDist t t' p).same (Integers.measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _))
    (Integers.measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _))

theorem same_dist_val (t : Λ.To (fun _ => X) Y) (t' : Λ.To (fun _ => X') Y') :
    h.joint.Same (fun v => dist (val v X) (val v X')) fun v => dist (val v Y) (val v Y') := by
  suffices k : ∀ {L : Lin} [World L] [Sheaves L] [Places L] (V) (X Y : L.Sub ι), ∀ᵐ v, 0 < order V v →
      Tendsto (fun n : ℕ => locDist v (1 / (n + 1) * order V v) X Y) atTop (𝓝 (dist (val v X) (val v Y))) from
    .of_tendsto (fun n => h.same_locDist t t' (Nat.one_div_pos_of_nat (n := n))) (h.ae_left.2 (k ..)) (h.ae_right.2 (k ..))
  refine fun V X Y => (ae_tailOf_zero (.fst + .snd) (X.prod Y)).mono fun v e p => ?_
  have l : Tendsto (fun n : ℕ => 1 / (n + 1) * order V v) atTop (𝓝[≥] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (order V v), .of_forall fun _ => mem_Ici.2 (by positivity)⟩
  have l := (((((continuousWithinAt_tailOf (.fst + .snd) (X.prod Y) v 0).tendsto.comp l).const_sub (Nat.card ι : ℝ)).const_mul 2).sub_const (rk X)).sub_const (rk Y)
  rw [show 2 * (Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v 0) - rk X - rk Y = dist (val v X) (val v Y) by
    simp [e, ← Lin.Sub.sup_eq_map, dist_eq_two_mul_excess, exc]; ring] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => Integers.le_locDist ..) fun n => ?_
  simp only [Integers.locDist_eq]; gcongr
  refine (intervalIntegral.integral_mono_on zero_le_one (Integers.integrable_sumRk ..) intervalIntegrable_const fun t m =>
    Integers.monotone_sumRk v X Y (mul_le_of_le_one_left (by positivity) m.2)).trans (by simp [Integers.sumRk])

theorem same_order {U U'} (p : 0 ≤ U) (p' : 0 ≤ U') (m : (U, U') ∈ Λ.divs) :
    h.joint.Same (fun v => order U v / order V v) fun v => order U' v / order V' v := by
  have k (x : ℝ) : Tendsto (fun n : ℕ => min x (n + 1)) atTop (𝓝 x) :=
    tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop x).mono fun n l => by grind)
  refine .of_tendsto (fun n => (h.law_order p p' m n.cast_add_one_pos).same ?_ ?_) (.of_forall fun _ => k _) (.of_forall fun _ => k _) <;>
    exact ((measurable_order _).div (measurable_order _)).min measurable_const

end Over
end SubspaceLimitRule
end GaussianFoundations.Motives
