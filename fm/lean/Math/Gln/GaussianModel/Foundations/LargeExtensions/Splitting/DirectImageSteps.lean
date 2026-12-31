import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.CocycleSummands
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.CauchySequences

namespace GaussianFoundations.Splitting.Leg
open Lin.Sub Galois Roots Topology
open Filter hiding map comap
variable {L Ω : Lin} [World L] [Tensor Ω] {ι G : Type} [Finite ι] [Group G] [TopologicalSpace G] {ε : ℝ}

theorem eventually_near (ρ : Action G Ω) (e : 0 < ε) (Z : Ω.Sub ι) : ∀ᶠ g in 𝓝 1, dist (ρ g Z) Z ≤ ε :=
  (((ρ.continuous Z).dist (continuous_const (y := Z))).tendsto' 1 0 (by simp)).eventually_le_const e

variable [Complete Ω] [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
  {σ : Setting L Ω G} (a : Leg σ) {t : Tilt (Ω.Sub ι)} (o : t.All (On a.Tᶜ).Mem) (D : ι → L.Div) (s : ℝ)
include o

theorem copies_close (e : 0 < ε) : ∃ O ∈ 𝓝 1, ∀ {b : Leg σ} {W c}, b.Summand a W c → W ⊆ O → t.All (On b.Tᶜ).Mem →
    rk ((t.map (b.av ·)).step D s) = rk ((t.map (a.av ·)).step D s) →
      dist (c.part ((t.map (b.av ·)).step D s)) (c.part ((t.map (a.av ·)).step D s)) ≤ ε * rk c.E := by
  have e := div_pos e four_pos
  obtain ⟨s', r, l : s' < s⟩ := ((((t.map (a.av ·)).tendsto_rk_step D s).eventually_le_const (lt_add_of_pos_right _ e)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 l) e) (2 * t.weight)
  obtain ⟨O, m, near⟩ := eventually_smallSets.1 (t.all fun Z => eventually_smallSets_forall.2 (eventually_near σ.ρ p Z)).eventually
  refine ⟨O, m, fun {b W c} h w o' same => ?_⟩
  have x : (t.map (a.av ·)).All (a.Over b) := t.all_map.2 ((o.and o').imp fun _ z => a.over_directImage b h.disjoint.symm z.1 z.2)
  have y : (t.map (b.av ·)).All (b.Over a) := t.all_map.2 ((o.and o').imp fun _ z => b.over_directImage a h.disjoint z.2 z.1)
  have k := Tilt.excess_part_step_le D (y.imp fun _ => h.splits_over) (x.imp fun _ => h.symm.splits_over)
    (((o.and o').and (near W w)).imp fun _ z => h.dist_part_directImage_le z.1.2 z.1.1 z.2) s s'
  replace k := le_of_mul_le_mul_left (k.trans (by linear_combination mul_le_mul_of_nonneg_left q.le (rk_nonneg c.E) :
    _ ≤ _ * (ε / 4 * rk c.E))) (sub_pos.2 l)
  have u s := h.symm.rk_part (a.over_step b x D s)
  have i := excess_triangle₄ (c.part ((t.map (b.av ·)).step D s)) (c.part ((t.map (a.av ·)).step D s')) (c.part ((t.map (a.av ·)).step D s))
  rw [excess_of_ge₂ (c.mono (Tilt.step_anti _ D l.le)), u, u] at i
  rw [dist_eq_two_mul_excess, u, h.rk_part (b.over_step a y D s), same]
  linarith [mul_le_mul_of_nonneg_left r (rk_nonneg c.E)]

theorem exists_limit_step : ∃ Y, On a.Tᶜ Y ∧ ∀ ε > 0, Within a.u (𝓝 1).smallSets ε Y (σ.j ((t.map (a.av ·)).step D s)) := by
  obtain ⟨R, cR, k⟩ := Site.exists_large (t.all eventually_on).eventually
  have on := (o.and k).imp fun Z z => And.intro z.1 (On.inter z.2 z.1)
  have x : On (R ∩ a.Tᶜ ∪ a.T) ((t.map (a.av ·)).step D s) :=
    Tilt.All.on_step D (t.all_map.2 (on.imp fun _ z => a.on_directImage z.1 Set.subset_union_right (On.inl z.2))) s
  refine exists_limit a.on (cR.mono Set.inter_subset_left) a.countable (disjoint_compl_left.mono_left Set.inter_subset_right) (σ.j.on x)
    (a.frequently_pos.mono fun _ => And.right) fun ε e => ?_
  obtain ⟨O, m, close⟩ := a.copies_close o D s (half_pos e)
  obtain ⟨V, n, v, l⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 m)
  have p := a.pos v.measurableSet n
  obtain ⟨W, l', w, small⟩ := V.exists_isOpen_lt_of_lt (μ := a.u.law) (.ofReal (2 * rk (a.u V)))
    (by rw [← MeasureTheory.ofReal_measureReal, ← a.u.rk_eq v.measurableSet, ENNReal.ofReal_lt_ofReal_iff] <;> linarith)
  replace small := (rk_mono (a.u.mono w.measurableSet (Set.inter_subset_left (t := interior O)))).trans
    ((a.u.rk_eq w.measurableSet).trans_le (ENNReal.toReal_lt_of_lt_ofReal small).le)
  replace w := w.inter (isOpen_interior (s := O))
  obtain ⟨U, n', mul⟩ := compact_open_separated_mul_right v.isCompact w (Set.subset_inter l' l)
  refine ⟨V, v.measurableSet, p, fun g f d => ?_⟩
  obtain ⟨c, h⟩ := (a.copy g).exists_summand a d.symm w.measurableSet
  have o' : t.All (On (a.copy g).Tᶜ).Mem := on.imp fun Z z => On.fixed z.2 f ▸ g.image_compl _ ▸ On.image z.1 g
  have copy : (t.map ((a.copy g).av ·)).step D s = perm g ((t.map (a.av ·)).step D s) := by
    rw [← Tilt.step_perm, Tilt.map_map, (on.imp fun Z z => (congrArg _ (On.fixed z.2 f).symm).trans (a.copy_av_perm z.1 g)).map_eq]
  have k := close h (Set.inter_subset_right.trans interior_subset) o' (by rw [copy, Emb.rk_eq])
  have i : a.u.Inv (σ.j c.E) := h.eq ▸ a.inv_directImage h.off
  have part {X : L.Sub ι} (x : a.u.Inv (σ.j X)) : a.u.Inv (σ.j (c.part X)) := by simpa [Cut.part] using a.u.Inv.inf x (a.u.Inv.pow i)
  have even := a.dist_event (part (a.inv_off ((a.copy g).over_step a (t.all_map.2 ((o.and o').imp fun _ z => (a.copy g).over_directImage a d.symm z.2 z.1)) D s).off))
    (part (a.hasCocycle.inv_step (t.all_map.2 (o.imp fun _ => a.inv_directImage)) D s))
  rw [copy] at k even; rw [← σ.j.map_perm]
  generalize (t.map (a.av ·)).step D s = X at k even
  filter_upwards [eventually_smallSets_subset.2 (inv_mem_nhds_one G n')] with V' u
  by_cases v' : MeasurableSet V'; swap; simp [a.u.junk v']
  have le := pow_mono (κ := ι) (h.inf_le v.measurableSet v' fun _ x _ y => mul (Set.mul_mem_mul x (u y)))
  have e (X : L.Sub ι) : σ.j X ⊓ (perm g (a.u V)).pow ι ⊓ (a.u V').pow ι = σ.j (c.part X) ⊓ (a.u V').pow ι ⊓ (perm g (a.u V)).pow ι := by
    simp only [Lin.Sub.pow_inf, Leg.copy, Label.image_apply] at le
    simp only [Cut.part, Hom.map_inf, Lax.map_pow]; clear * - le; order
  rw [e, e]
  refine (dist_inf_inf ..).trans ?_
  rw [dist_self, add_zero, even, Emb.dist_eq]
  exact mul_le_mul_of_nonneg_right (k.trans (by rw [h.rk_eq.trans ((perm g).rk_eq _)]; linear_combination ε / 2 * small)) (rk_nonneg _)

theorem exists_directImage_eq_step : ∃ Y, On a.Tᶜ Y ∧ a.av Y = (t.map (a.av ·)).step D s := by
  obtain ⟨Y, y, h⟩ := a.exists_limit_step o D s
  refine ⟨Y, y, σ.j.eq_iff.1 (eq_of_forall_dist_le fun ε e => ?_)⟩
  have k : Within a.u (𝓝 1).smallSets (ε / 2) (σ.j (a.av Y)) Y := (eventually_smallSets_forall.2 (eventually_near σ.ρ (half_pos e) Y)).mono fun W n => by
    by_cases w : MeasurableSet W
    exacts [dist_event_le (a.hasIntegral y) a.on y w n, by simp [a.u.junk w]]
  exact ((k.trans (h _ (half_pos e))).le (add_halves ε).le).dist_le (a.frequently_pos.mono fun _ => And.right)
    (a.dist_event (a.inv_directImage y) (a.hasCocycle.inv_step (t.all_map.2 (o.imp fun _ => a.inv_directImage)) D s))

end GaussianFoundations.Splitting.Leg
