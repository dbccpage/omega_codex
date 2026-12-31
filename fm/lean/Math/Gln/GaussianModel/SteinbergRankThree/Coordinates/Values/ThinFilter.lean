import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] {p : Pattern K}
  {B ε ε' τ τ' : ℝ} {β β' : Addr → ℝ}

namespace Pattern

theorem IsThin.pos (h : p.IsThin B ε β) : 0 < ε := pos_of_mul_pos_left ((mul_pos four_pos h.probe.pos).trans_le (h.height 0 h.probe.pos)) p.height_pos.le

theorem IsThin.mass_pos (h : p.IsThin B ε β) : 0 < mass β := Coordinates.mass_pos h.probe.1 h.probe.pos

theorem IsThin.mono (h : p.IsThin B ε β) (e : ε ≤ ε') (b : IsBoundedThickness β') (l : β' ≤ β) : p.IsThin B ε' β' := by
  have := jetCostInterpolationConst_pos B; have := p.degree_pos; have := p.height_pos
  refine ⟨b, fun v q => ?_, fun v q => ?_, fun a u v v' q q' => ?_⟩
  · grw [l v, h.degree v (q.trans_le (l v)), e]
  · grw [l v, h.height v (q.trans_le (l v)), e]
  · linarith [h.thick a u v v' (q.trans_le (l v)) (q'.trans_le (l v'))]

theorem IsThin.map {K' : Lin} [Tensor K'] (h : p.IsThin B ε β) (j : SitedFieldEmbedding K K') : (p.map j).IsThin B ε β := ⟨h.1, h.2, h.3, h.4⟩

theorem IsThin.scale (h : p.IsThin B ε β) (s : ℝ) : (p.scale s s).IsThin B ε fun x => Real.exp s * β x := by
  have e := Real.exp_pos s
  have k {v} (q : 0 < Real.exp s * β v) := pos_of_mul_pos_right q e.le
  refine ⟨h.probe.const_mul e, fun v q => ?_, fun v q => ?_, fun a u v v' q q' => h.thick a u v v' (k q) (k q')⟩
  · rw [scale_degree]; linear_combination Real.exp s * h.degree v (k q)
  · rw [scale_height]; linear_combination Real.exp s * h.height v (k q)

theorem IsThin.pull (h : p.IsThin B ε β) (g : Addrˣ) (u : Addr) (s : ∀ x, 0 < β (x * g) → x ∈ Addr.small 1 1) :
    (p.pull g u).IsThin B ε fun x => β (x * g) :=
  ⟨⟨h.probe.1.comp_mul g, by simpa using h.probe.pos, s⟩, fun _ => h.degree _, fun _ => h.height _, fun a x v v' q q' =>
    (h.thick a (x * g + u) _ _ q q').trans_eq (congrArg (fun y => max (p.thick a y) 0) (by noncomm_ring))⟩

theorem IsThin.le_degreeAt (h : p.IsThin B ε β) (τ v) (b : 0 < β v) : jetCostInterpolationConst B * β v ≤ p.degreeAt τ :=
  (h.degree v b).trans <| (mul_le_of_le_one_left p.degree_pos.le (min_le_right ..)).trans (p.degree_le_degreeAt τ)

theorem IsThin.margin (h : p.IsThin B ε β) (t : 0 ≤ τ) (l : τ + ε ≤ τ') (ζ : Fin 3 → F) :
    Margin B β (p.degreeAt τ) (p.problem τ ζ) (p.degreeAt τ') (p.problem τ' ζ) := by
  have e := h.pos; have d := p.degree_pos; have k := p.height_pos
  have t' : 0 ≤ τ' := by linarith
  refine ⟨h.probe, p.isProblem .., p.isProblem .., fun v q => ⟨h.le_degreeAt τ v q, ?_⟩,
    forall_mem_range.2 fun a => ⟨_, ⟨a, rfl⟩, rfl, le_rfl, fun u v v' r q q' => ?_⟩⟩
  · grw [h.degree v q, min_le_left]; simp only [degreeAt, max_eq_left t, max_eq_left t']; nlinarith
  simp only [thickAt, max_eq_left t, max_eq_left t'] at r ⊢
  have r := pos_of_mul_pos_right r k.le
  have := (le_max_iff.1 (h.thick a u v v' q q')).resolve_right (by linarith)
  nlinarith [h.height v q, h.height v' q']

variable (p B) in
theorem eventually_isThin (e : 0 < ε) : ∀ᶠ β in thinThicknessFilter, p.IsThin B ε β := by
  have t : Tendsto (fun v : Addr × Addr => v.1 - v.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by rw [← nhds_prod_eq]; exact continuous_sub.tendsto' _ _ (sub_self _)
  obtain ⟨V, n, k⟩ := eventually_prod_self_iff'.1 (t.eventually (eventually_all.2 fun a => (p.isThickness a).eventually_le (half_pos e)))
  filter_upwards [eventually_isBoundedThickness, eventually_thin_mul_le (jetCostInterpolationConst B) (mul_pos (lt_min e one_pos) p.degree_pos),
    eventually_thin_mul_le 4 (mul_pos e p.height_pos), eventually_thin_mem n] with β a b c d
  exact ⟨a, b, c, fun a u v v' q q' => k v (d v q) v' (d v' q') a u⟩

variable (p B) in
theorem eventually_isThin_pull (e : 0 < ε) {C : Set Addrˣ} (c : IsCompact C) :
    ∀ᶠ β in thinThicknessFilter, ∀ g ∈ C, ∀ u s, ((p.pull g u).scale s s).IsThin B ε fun x => Real.exp s * β (x * g) := by
  have n : ∀ᶠ x in 𝓝 (0 : Addr), ∀ g ∈ C, x * g⁻¹.1 ∈ Addr.small 1 1 := c.eventually_forall_of_forall_eventually fun g _ =>
    (continuous_fst.mul Units.continuous_coe_inv.snd').tendsto' (0, g) (0 : Addr) (zero_mul _) (Addr.small_mem_nhds one_ne_zero one_pos)
  filter_upwards [p.eventually_isThin B e, eventually_thin_mem n] with β h k g m u s
  exact (h.pull g u fun x q => by simpa using k _ q g m).scale s

end Pattern

theorem tendsto_thinThicknessFilter (g : Addrˣ) {c : ℝ} (p : 0 < c) : Tendsto (fun (β : Addr → ℝ) x => c * β (x * g)) thinThicknessFilter thinThicknessFilter :=
  hasBasis_thinThicknessFilter.tendsto_right_iff.2 fun q ⟨v, e⟩ => by
    filter_upwards [eventually_isBoundedThickness, eventually_thin_le (div_pos e p),
      eventually_thin_mem ((continuous_mul_const g⁻¹.1).tendsto' 0 0 (zero_mul _) v)] with β a b k
    exact ⟨(a.1.comp_mul g).const_mul p.le, by simpa [p] using a.pos, fun u => (le_div_iff₀' p).1 (b _),
      fun u n => not_lt.1 fun l => n (by simpa using k _ (pos_of_mul_pos_right l p.le))⟩

end SteinbergRankThree.Coordinates
