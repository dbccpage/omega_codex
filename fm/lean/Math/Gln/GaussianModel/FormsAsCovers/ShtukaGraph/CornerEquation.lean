import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.FarCycleOverGraph

namespace FormsAsCovers.Graph
open Grand Grand.Limit NumberField IsDedekindDomain Tube Filter Topology
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P] {p : P} {h : linearGL n} {i : Fin (frank n)}

def InCorner (c : Chain n) (i : Fin (frank n)) : Prop := (∀ j ≠ i, 0 < left c j) ∧ ∀ j ≠ i, 0 < right c j

theorem InCorner.zero (k : InCorner (seen p h) i) (s : Stays (seen p h)) : left (seen p h) i = 0 ∧ right (seen p h) i = 0 := by
  obtain ⟨⟨a, x⟩, b, y⟩ := s.exists_left (pair p).fixed h.2, s.exists_right (pair p).fixed h.2
  exact ⟨not_not.1 (mt (k.1 a) x.not_gt) ▸ x, not_not.1 (mt (k.2 b) y.not_gt) ▸ y⟩

def facet (i : Fin (frank n)) : {j // j ≠ i} ⊕ {j // j ≠ i} → Module.Dual ℝ (Coord (frank n)) :=
  Sum.elim (entry ·.1 i - entry i i) (entry i ·.1 - entry i i)

theorem inCorner_iff (s : Stays (seen p h)) (t) : InCorner (seen p h) i ↔ ∀ a, 0 < facet i a (point (seen p h) t) := by
  refine ⟨fun k => by simpa [facet, k.zero s, InCorner] using k, fun k => ⟨fun j ne => ?_, fun j ne => ?_⟩⟩
  · exact lt_of_le_of_lt (b := left (seen p h) i) (s.age_nonneg _) (by simpa [facet] using k (.inl ⟨j, ne⟩))
  · exact lt_of_le_of_lt (b := right (seen p h) i) (s.mirror.age_nonneg _) (by simpa [facet] using k (.inr ⟨j, ne⟩))

theorem InCorner.le_sum (k : InCorner (seen p h) i) (s : Stays (seen p h)) (j) : left (seen p h) j + right (seen p h) j ≤ ∑ a, facet i a (point (seen p h) 0) := by
  have nn (a) (_ : a ∈ Finset.univ) := ((inCorner_iff s 0).1 k a).le
  obtain rfl | ne := eq_or_ne j i
  · exact le_trans (by simp [k.zero s]) (Finset.sum_nonneg nn)
  · exact le_trans (by simp [facet, k.zero s]) (Finset.add_le_sum nn (Finset.mem_univ (.inl ⟨j, ne⟩)) (Finset.mem_univ (.inr ⟨j, ne⟩)) nofun)

variable [IsGauss (Fld n)]

variable (P) in
theorem corner_cone (v : HeightOneSpectrum (𝓞 (Fld n))) (i) {C : ℝ} (zC : 0 < C) : ∀ᶠ p in almost P, ∀ h ∈ Set.univ, Stays (seen p h) → InCorner (seen p h) i →
    ∑ a, facet i a (point (seen p h) 0) < C * leg v p → order p h ≤ duration (seen p h) := by
  refine eventually_of_nhds fun h _ => ?_
  obtain ⟨B, flat, eq⟩ := exists_order P (position h.1)
  have mN := continuous_position.tendsto h (Metric.ball_mem_nhds (position h.1) (ε := 8⁻¹) (by simp))
  obtain ⟨χ⟩ := nonempty_chart P mN C
  have gaps (a) := χ.flat_form .zero (facet i a)
  let f (a : Option _) (p : P) := a.elim (leg v p - C⁻¹ * ∑ a, facet i a (point (seen p (χ.frame p)) 0)) (facet i · (point (seen p (χ.frame p)) 0))
  have flats : ∀ a, FlatOn {p | χ.Has p} (f a) := Option.forall.2 ⟨.sub ((FlatOn.of_unit (unit_leg v)).congr fun p m => by rw [m.1, mul_zero, sub_zero])
    ((FlatOn.sum fun a _ => gaps a).const_mul _), gaps⟩
  obtain ⟨D, div, D0, le, up, down⟩ := χ.exists_chamber_le_depth_and_min flats
  have inside (p) (z : pole p = 0) (l : 0 < D p) : InCorner (seen p (χ.frame p)) i ∧ f none p ≤ leg v p ∧
      ∀ j, left (seen p (χ.frame p)) j + right (seen p (χ.frame p)) j ≤ C * leg v p := by
    obtain ⟨m, -, low, -⟩ := down p z l
    have s := (χ.tube p m).1
    have k := (inCorner_iff s 0).2 fun a => l.trans_le (low (some a))
    have nn (a) (_ : a ∈ Finset.univ) := ((inCorner_iff s 0).1 k a).le
    have sum := (inv_mul_le_iff₀ zC).1 (sub_nonneg.1 (l.le.trans (low none)))
    exact ⟨k, sub_le_self _ (mul_nonneg (by positivity) (Finset.sum_nonneg nn)), fun j => (k.le_sum s j).trans sum⟩
  have main := (χ.flat_finite flat).sub (χ.flat i i)
  obtain ⟨H, _, c, -, e⟩ := id main
  have flat' : FlatOn {p | χ.Has p ∧ 0 ≤ H p} fun p => max (H p) 0 := (main.mono fun _ => And.left).congr fun p m => (e p m.1).1.trans (max_eq_left m.2).symm
  have value : ∀ᶠ p in almost P, pole p = 0 → 0 < D p → (χ.Has p ∧ 0 ≤ H p) ∧ H p = order p (χ.frame p) - duration (seen p (χ.frame p)) := by
    filter_upwards [eq, duration_le_order P] with p eq le z l
    have m := (down p z l).1
    obtain ⟨s, -, near⟩ := χ.tube p m
    simp [m, ← (e p m).1, (inside p z l).1.zero s, eq _ near s, le _ s]
  have null := (isVertical_of_leg v (C := 1) div D0 <| .of_forall fun p z pos => by
      rw [one_mul]; exact (le_or_gt _ 0).elim (·.trans pos.le) fun l => ((down p z l).2.2.1 none).trans (inside p z l).2.1).minimum
    (o := χ.centre) (r := χ.radius) χ.isLabel le (c.isDivisor.max .zero) (fun _ => le_max_right ..)
    (fun _ _ ε z => ⟨1, one_pos, _, _, flat', value.mono fun p k a _ _ b => ⟨(k a b).1, by simpa using (mul_pos z (majorant_pos p)).le⟩⟩)
    (χ.affine.mono (T := {p | χ.Has p ∧ 0 ≤ H p}) fun _ => And.left) (by have := fieldRank_pos n; simp; omega) (fun a => (flats a).mono fun _ => And.left) flat' <| by
      filter_upwards [value] with p value z near l pos
      obtain ⟨m, -, low, eq⟩ := down p z l
      obtain ⟨k, top, bound⟩ := inside p z l
      have s := (χ.tube p m).1
      have period := (periods v s).2 i k.1 k.2
      rw [(progression_of_stays v s (l.trans_le ((low none).trans top))).eq (period.trans_lt (by simpa [(value z l).2] using pos)), min_self] at period
      exact ⟨(value z l).1, eq none (by grw [top, period, χ.eq p m near fun j => by grw [bound, period]]), Set.forall_mem_range.2 low⟩
  refine ⟨_, inter_mem χ.near mN, ?_⟩
  filter_upwards [null, eq] with p null eq k near s corner lt
  by_contra! big
  have nn (a) (_ : a ∈ Finset.univ) := ((inCorner_iff s 0).1 corner a).le
  have period := (periods v s).2 i corner.1 corner.2
  rw [(progression_of_stays v s (pos_of_mul_pos_right ((Finset.sum_nonneg nn).trans_lt lt) zC.le)).eq (period.trans_lt big), min_self] at period
  obtain ⟨l, central, e₁, e₂, e₃⟩ := near.1 p s fun j => by grw [corner.le_sum s, lt, period]
  have m : χ.Has p := ⟨(isFinite_of_stays s).1, l⟩
  refine (null m.1 central).elim (up p m ?_).ne' (ne_of_gt ?_)
  · simp only [f, point, e₁, e₂, e₃]
    exact Option.forall.2 ⟨sub_pos.2 ((inv_mul_lt_iff₀ zC).2 lt), (inCorner_iff s 0).1 corner⟩
  · simpa [← (e p m).1, e₁, e₂, e₃, corner.zero s, eq k near.2 s] using big

variable (P) in
theorem corner_prime : ∀ᶠ p in almost P, ∀ v, 0 < (pair p).chain.zFin v → ∀ h, Stays (seen p h) → ∀ i, InCorner (seen p h) i → order p h ≤ duration (seen p h) := by
  have : Countable (𝓞 (Fld n)) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  have : Countable (Ideal (𝓞 (Fld n))) := Function.Surjective.countable (f := (Ideal.span {·})) fun I => ⟨_, I.span_singleton_generator⟩
  have : Countable (HeightOneSpectrum (𝓞 (Fld n))) := Function.Injective.countable fun _ _ => HeightOneSpectrum.ext
  filter_upwards [eventually_countable_forall.2 fun x : _ × _ × ℕ => corner_cone P x.1 x.2.1 x.2.2.cast_add_one_pos] with p k v z h s i corner
  have pos := mul_pos z (step_pos' v)
  obtain ⟨K, l⟩ := exists_lt_nsmul pos (∑ a, facet i a (point (seen p h) 0))
  exact k (v, i, K) h trivial s corner (l.trans (by simpa [add_mul] using pos))

end FormsAsCovers.Graph
