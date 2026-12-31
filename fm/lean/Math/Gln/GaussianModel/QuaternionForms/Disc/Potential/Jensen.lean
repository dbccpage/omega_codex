import Gln.GaussianModel.QuaternionForms.Disc.Potential.LimitsOfZerosAndWalls

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

variable [VComplete F] {S : Scaling F D} {P : Profile D} {z : Point c} {σ : D}

namespace DiscPotential

variable {Δ : Disc S} {V : Vars c d Unit} {p : Pt R}

theorem depthAt_comap {x : Point d} {x' : Point d'} {φ : R →ᵣ R'} (h : ∀ a, φ (x a) = x' a) (p : Pt R') : x.depthAt (p.comap φ) = x'.depthAt p :=
  (x.depthAt_comap φ p).trans (congrArg (fun χ => (p.hom.comp χ).depth) (NHom.ext h))

theorem depthAt_of_comap_eq (m : p.comap V.alg = y) : (V.old z).depthAt p = z.depthAt y := m ▸ (depthAt_comap (by simp) p).symm
theorem point_eq : V.point y z = y.comap (V.lift (.id B) (fun _ => z) fun _ => NHom.id_apply) := rfl
theorem t_point : V.t (V.point y z) = z.depthAt y := depthAt_comap (V.lift_var _ _ _ ()) y

theorem point_mem (h : z.depthAt y ≠ 0) : V.point y z ∈ V.space y :=
  ⟨by ext; simp [point_eq], fun _ => pos_iff_ne_zero.2 (t_point.trans_ne h)⟩

theorem eqAt_iff (m : p.comap V.alg = y) : (V.var ()).EqAt (V.old z) p ↔ V.point y z = p := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [← m, point_eq, Pt.comap_comap, Pt.comap_eq]
    exact (congrArg NHom.pt (V.hom_ext (by simp) fun _ a => by simpa using congrArg (·.hom a) (Eq.symm h))).trans p.pt_hom
  · rintro rfl; rw [point_eq]; exact Point.ext fun a => by simp

variable (S V) in
theorem continuous_point (h : z.depthAt y ≠ 0) : Continuous fun σ => V.point y (S.move σ z) := by
  refine ((V.continuousOn_move S).comp_continuous (f := fun σ : D => (fun _ => σ, V.point y z)) (by fun_prop)
    fun _ => ⟨trivial, trivial, (point_mem h).2⟩).congr fun σ => ?_
  simp only [comp, point_eq, Pt.comap_comap]
  exact congrArg y.comap (V.hom_ext (by simp) (by simp))

theorem greenFunctionAt_eq_zero_of_depthAt_eq_zero (h : z.depthAt y = 0) (m : p ∈ V.space y) : Δ.GAt P (V.var ()) (V.old z) p = 0 := by
  rw [Δ.greenAt_eq_green_map, PreDisc.G, Δ.green_of_depth (.inr ((depthAt_of_comap_eq m.1).trans h)), lintegral_zero_measure]

theorem greenFunctionAt_point_eq_top (h : z.depthAt y ≠ 0) (k : 0 < P σ) : Δ.GAt P (V.var ()) (V.old z) (V.point y (S.move σ z)) = ∞ := by
  have m := (point_mem (V := V) (y := y) (z := S.move σ z) (by simpa)).1
  rw [Δ.greenAt_eq_green_map]
  exact Δ.G_pole ((depthAt_of_comap_eq m).trans_ne h) ((eqAt_iff m).2 rfl) k

theorem greenFunctionAt_ne_top_of_notMem_image (m : p ∈ V.space y) (h : p ∉ (fun σ => V.point y (S.move σ z)) '' tsupport P) : Δ.GAt P (V.var ()) (V.old z) p ≠ ∞ := by
  rw [Δ.greenAt_eq_green_map]
  refine ne_of_lt (Δ.G_lt_top fun σ i e => ?_)
  exact h ⟨σ, i, (eqAt_iff m.1).1 e⟩

variable (Δ) in
theorem eventually_continuous (h : z.depthAt y ≠ 0 → p ∉ (fun σ => V.point y (S.move σ z)) '' tsupport P) :
    ∀ᶠ q in 𝓝[V.space y] p, ContinuousWithinAt (Δ.GAt P (V.var ()) (V.old z)) (V.space y) q := by
  by_cases d : z.depthAt y = 0
  · exact eventually_mem_nhdsWithin.mono fun q m => continuousWithinAt_const.congr (fun _ => greenFunctionAt_eq_zero_of_depthAt_eq_zero d) (greenFunctionAt_eq_zero_of_depthAt_eq_zero d m)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((P.isCompact_tsupport.image (continuous_point S V d)).isClosed.compl_mem_nhds (h d))] with q m n
  exact (Δ.continuousAt_greenAt _ _ (t_pos m).ne' ((depthAt_of_comap_eq m.1).trans_ne d) fun σ i e =>
    n ⟨σ, closure_mono (fun _ => ne_of_gt) i.1, (eqAt_iff m.1).1 e⟩).continuousWithinAt

end DiscPotential

open DiscPotential

theorem Disc.hasMass_greenFunctionAt (Δ : Disc S) (V : Vars c d Unit) (h : 0 < s) (k : ∀ y ∈ K, .ofReal s ≤ z.depthAt y) :
    V.HasMass K (Δ.GAt P (V.var ()) (V.old z)) P.mass := by
  refine ⟨by simp, Δ.isPotential_greenAt _ _ _, fun ε e => ?_⟩
  obtain ⟨δ, d, b⟩ := Δ.G_boundary P e
  refine ⟨.ofReal δ * .ofReal s, by simp [h, d], fun p m l => ?_⟩
  rw [Δ.greenAt_eq_green_map]
  exact b _ _ _ _ (l.trans (mul_le_mul' le_rfl ((k _ m.1).trans (depthAt_of_comap_eq rfl).ge)))

theorem DiscPotential.hasMass_singleton_greenFunctionAt (Δ : Disc S) (V : Vars c d Unit) (h : z.depthAt y ≠ 0) (P : Profile D) : V.HasMass {y} (Δ.GAt P (V.var ()) (V.old z)) P.mass :=
  let ⟨s, _, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 h); Δ.hasMass_greenFunctionAt V (s := s) (by simpa using p) (by simp [l.le])

variable [y.IsAnchored]

theorem SeriesSpace.zeros_greenFunctionAt_of_coord (T : SeriesSpace F) {V : Vars c d Unit} (Δ : Disc S) (h : z.depthAt y ≠ 0)
    (k : ∀ P, (T.variety V).Coord y (Δ.GAt P (V.var ()) (V.old z))) :
    T.zeros V y (Δ.GAt P (V.var ()) (V.old z)) = P.measure.map fun σ => V.point y (S.move σ z) := by
  have i P := T.integrable_of_hasMass (hasMass_singleton_greenFunctionAt Δ V h P)
  refine Profile.eq_map_of_support (μ := fun P => T.zeros V y (Δ.GAt P (V.var ()) (V.old z))) (continuous_point S V h)
    (fun P Q => .trans (congrArg _ (funext fun p => by simp only [Δ.greenAt_eq_green_map, Δ.G_add])) (T.riesz_add (i P) (i Q)).2)
    (fun P => T.zeros_univ (hasMass_singleton_greenFunctionAt Δ V h P)) fun P => ?_
  have := T.zeros_walls (J := Unit) (fun _ => k P) (by simpa using i P)
  simp only [iInf_const] at this
  filter_upwards [this, T.ae_zeros] with p w m
  by_contra n
  simpa using w () ((eventually_continuous Δ fun _ => n).mono fun _ => (·.upperSemicontinuousWithinAt)) (greenFunctionAt_ne_top_of_notMem_image m n)

namespace Disc

variable (Δ : Disc S) (V : Vars c d Unit)

theorem zeros_greenFunctionAt (h : z.depthAt y ≠ 0) :
    Δ.zeros V y (Δ.GAt P (V.var ()) (V.old z)) = P.measure.map fun σ => V.point y (S.move σ z) :=
  Δ.zeros_greenFunctionAt_of_coord Δ h fun P => Δ.coord_GAt_var_extendedPoint V P () z

theorem poisson_jensen (h : z.depthAt y ≠ 0) (k : Δ.Integrable V y u) : ∫⁻ σ, u (V.point y (S.move σ z)) ∂P.measure =
    Δ.boundary V y u * .ofReal P.mass + ∫⁻ p, Δ.GAt P (V.var ()) (V.old z) p ∂Δ.zeros V y u := by
  rw [← Δ.reciprocity k (hasMass_singleton_greenFunctionAt Δ V h P), Δ.zeros_greenFunctionAt V h,
    lintegral_map' (Δ.zeros_greenFunctionAt V h ▸ k.1.aemeasurable Δ.ae_zeros) (continuous_point S V h).aemeasurable]

theorem lintegral_greenFunctionAt_gauss (h : 0 < s) :
    ∫⁻ p, Δ.GAt P (V.var ()) (V.old z) p ∂Δ.gauss V y s = ∫⁻ σ, min (.ofReal s) (.ofReal (expo σ) * z.depthAt y) ∂P.measure := by
  by_cases d : z.depthAt y = 0
  · simpa [d] using lintegral_eq_zero_of_ae_eq_zero (DiscPotential.ae_gauss.mono fun _ => greenFunctionAt_eq_zero_of_depthAt_eq_zero d)
  have m := (test_real (V := V) (y := y) h).hasMass
  simpa [Δ.boundary_of_hasMass m, Δ.zeros_min_t h, t_point, min_comm (ENNReal.ofReal s)] using (Δ.poisson_jensen V (P := P) d (Δ.integrable_of_hasMass m)).symm

theorem ae_not_eqAt (h : IsPot (V.space y) u) (k : ∀ p ∈ V.space y, u p ≤ .ofReal s) (z : Point c) :
    ∀ᵐ p ∂Δ.zeros V y u, ∀ σ, ¬(V.var ()).EqAt (S.move σ (V.old z)) p := by
  choose P e _ using fun j => Profile.exists_bump (isCompact_compactCovering D j) isOpen_univ (subset_univ _)
  have : ∀ᵐ p ∂Δ.zeros V y u, ∀ j, z.depthAt y ≠ 0 → Δ.GAt (P j) (V.var ()) (V.old z) p < ∞ := by
    refine ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun d => ae_lt_top (Δ.baire_greenAt _ _).borel (ne_of_lt ?_)
    refine (le_add_self.trans (Δ.poisson_jensen V d (integrable_of_le (DiscPotential.integrable_const _) h k)).ge).trans_lt ?_
    exact (lintegral_mono fun σ => k _ (point_mem (by simpa))).trans_lt (lintegral_const_lt_top (by simp))
  filter_upwards [this, Δ.ae_zeros] with p f m σ q
  obtain rfl := (eqAt_iff (z := S.move σ z) m.1).1 q
  have d : z.depthAt y ≠ 0 := by simpa [t_point] using (t_pos m).ne'
  obtain ⟨j, i⟩ := exists_mem_compactCovering σ
  exact (f j d).ne (greenFunctionAt_point_eq_top d (by simp [e j σ i]))

theorem ae_eq_of_min [Fintype ι] (P : ι → Profile D) (z : ι → Point c) (h : 0 < s) :
    ∀ᵐ p ∂Δ.zeros V y fun p => min (∑ i, Δ.GAt (P i) (V.var ()) (V.old (z i)) p) (.ofReal s), ∑ i, Δ.GAt (P i) (V.var ()) (V.old (z i)) p = .ofReal s := by
  have c := Variety.Coord.sum (s := .univ) fun i _ => Δ.coord_GAt_var_extendedPoint V (y := y) (P i) () (z i)
  have k := (Δ.variety_space V ▸ c.isPot).min (.const (.ofReal s))
  have w := Δ.zeros_walls (h := fun b p => bif b then ∑ i, Δ.GAt (P i) (V.var ()) (V.old (z i)) p else .ofReal s) (Bool.rec (.const _) c)
  simp only [iInf_bool_eq, Bool.cond_true, Bool.cond_false] at w
  filter_upwards [w (integrable_of_le (DiscPotential.integrable_const _) k fun _ _ => min_le_right ..), Δ.ae_zeros,
    ae_all_iff.2 fun i => Δ.ae_not_eqAt V k (fun _ _ => min_le_right ..) (z i)] with p w m n
  refine le_antisymm (by simpa using w false (.of_forall fun _ => upperSemicontinuousWithinAt_const) (by simp)) (le_of_not_gt fun l => l.not_ge ?_)
  have := eventually_all.2 fun i => eventually_continuous Δ (P := P i) (z := z i) fun _ ⟨σ, _, e⟩ => n i σ ((eqAt_iff m.1).2 e)
  simpa using w true (this.mono fun _ c => ContinuousWithinAt.upperSemicontinuousWithinAt (tendsto_finsetSum _ fun i _ => c i)) l.ne_top

end Disc
end QuaternionForms
