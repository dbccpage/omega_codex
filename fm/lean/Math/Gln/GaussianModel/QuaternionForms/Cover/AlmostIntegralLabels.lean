import Gln.GaussianModel.QuaternionForms.Cover.SymmetryLifts

noncomputable section
namespace QuaternionForms.Covering
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Label
open scoped Pointwise symmDiff

variable {F L N T G : Type} [VField F] [VField L] [VField N] [MeasurableSpace T] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {b : T → L}

theorem rks_directIntegral {w : Label L T} (h : ∀ V, 0 ≤ v (w V)) (i : w.Integrand b) (s : ℝ) : rks s (w.directIntegral₂ b) = ∫ t, rks s (b t) ∂w.law := by
  classical
  obtain ⟨f, a, -⟩ := i.exists_approx
  have c := continuous_rks (E := L) s
  refine tendsto_nhds_unique ((c.tendsto _).comp (i.tendsto a)) ((tendsto_integral_of_dominated_convergence (F := fun n t => rks s (f n t)) 1
    (fun n => (c.comp_stronglyMeasurable (f n).stronglyMeasurable).aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun _ => by simpa [abs_of_nonneg] using rks_le_one _ _) (.of_forall fun t => (c.tendsto _).comp (a.2 t))).congr fun n => ?_)
  have m := (f n).measurableSet_fiber
  have o : OrthogonalIdempotents fun y => w (f n ⁻¹' {y}) :=
    ⟨fun _ => w.idem _, fun _ _ k => by simp only [w.mul (m _) (m _), (pairwise_disjoint_fiber (f n) k).inter_eq, Label.empty]⟩
  have k t V := apply_apart (B := V) (a.1 n t).symm
  rw [comp_apply, Riemann.sum, rks_sum_of_blocks o o (SimpleFunc.forall_mem_range.2 fun t =>
    ⟨h _, h _, by rw [← mul_assoc, idem], by rw [(k t _).commute.eq, mul_assoc, idem]⟩), ← setIntegral_univ, ← Riemann.cover (f n),
    integral_biUnion_finset (f := fun t => rks s (f n t)) _ (fun _ _ => m _) (pairwiseDisjoint_fiber _ _) fun _ _ => ((f n).map (rks s)).integrable_of_isFiniteMeasure]
  refine Finset.sum_congr rfl (SimpleFunc.forall_mem_range.2 fun t => ?_)
  rw [rks_idem_mul (k ..) (w.idem _) (h _), w.rank (m _), setIntegral_congr_fun (g := fun _ => rks s (f n t)) (m _) fun _ h => congrArg (rks s) h]; simp

theorem norm_directIntegral_sub_riemannSum {E : Type} [OpField E] {w : Label E T} {b} (i : w.Integrand b) {f : SimpleFunc T E} (a : ∀ t, f t ⫫ w) :
    ‖w.directIntegral₂ b - Riemann.sum w f‖ = ∫ t, ‖b t - f t‖ ∂w.law := by
  obtain ⟨s, p, -⟩ := i.exists_approx
  simpa using (p.sub (s' := fun _ => f) ⟨fun _ => a, fun _ => tendsto_const_nhds⟩).rank (x := w.directIntegral₂ b - Riemann.sum w f)
    (by simpa only [Riemann.sum_sub] using (i.tendsto p).sub_const _) .univ

structure IsPure (ρ : OpAction G L) (u : ℕ → Label L G) : Prop where
  normal (n) : ρ.IsNormal (u n)
  tendsto (V) {s : ℝ} : s < 0 → Tendsto (fun n => rks s (u n V)) atTop (𝓝 0)

namespace IsPure
variable {ρ : OpAction G L} {u : ℕ → Label L G} (h : IsPure ρ u) {b : G → L} {γ : Type*} [MulAction 𝔖 γ] {z : γ}
include h

theorem smul (g : 𝔖) : IsPure ρ (g • u) :=
  ⟨fun n d => by simpa using congrArg (g • ·) (h.normal n d), fun V _ l => by simpa using h.tendsto V l⟩

theorem image (j : L →ᵥ N) {ρ' : OpAction G N} (e : ∀ g a, ρ' g (j a) = j (ρ g a)) : IsPure ρ' fun n => (u n).image j.toOpHom :=
  ⟨fun n d => by rw [← image_map, ← h.normal n d]; ext; simp [e], fun V _ l => by simpa using h.tendsto V l⟩

theorem tight (V) : Tight (hyperfilter ℕ) (u · V) := .of_tendsto ((h.tendsto V neg_one_lt_zero).mono_left Nat.hyperfilter_le_atTop)

def limit : Label (HyperfilterUltrapower L) G where
  toFun V := ulim _ (u · V)
  law := haarLaw G
  mul a b := by simp only [← Lim.map_mul _ (h.tight _) (h.tight _), Label.mul _ a b]
  compl a := by simp only [Label.compl _ a, Lim.map_sub _ .one (h.tight _), Lim.map_one]
  rank a := tendsto_nhds_unique (((ulim _).lawTo (h.tight _)).tendsto_rank_idem (by simp)) (by simp [Label.rank _ a, (h.normal _).law])
  junk a := by simp [Label.junk _ a]

theorem limit_apply (V) : h.limit V = ulim _ (u · V) := rfl
theorem v_limit (V) : 0 ≤ v (h.limit V) := ((ulim _).lawTo (h.tight V)).le_v_iff.2 fun _ l => (h.tendsto V l).mono_left Nat.hyperfilter_le_atTop

theorem limit_apart (p : u ⫫ z) : h.limit ⫫ z := p.of fun g e => Label.ext fun V _ => by
  rw [Label.smul_apply, limit_apply, ← Lim.map_smul]; exact congrArg (fun u : ℕ → Label L G => ulim _ (u · V)) e

theorem integrand (m : StronglyMeasurable b) (p : b ⫫ u) : h.limit.Integrand fun g => Ultra.diag _ (b g) :=
  ⟨(Ultra.diag _).toOpHom.continuous.comp_stronglyMeasurable m, (h.limit_apart p.symm).symm.of (by simp +contextual [funext_iff, ← map_smul])⟩

theorem tight_and_ulim_directIntegral (m : StronglyMeasurable b) (p : b ⫫ u) :
    Tight (hyperfilter ℕ) (fun n => (u n).directIntegral₂ b) ∧ ulim _ (fun n => (u n).directIntegral₂ b) = h.limit.directIntegral₂ fun g => Ultra.diag _ (b g) := by
  classical
  have i n : (u n).Integrand b := ⟨m, (p.symm.apply n).symm⟩
  have near ε (e : 0 < ε) : ∃ c : ℕ → L, Tight (hyperfilter ℕ) c ∧ (∀ n, ‖(u n).directIntegral₂ b - c n‖ ≤ ε) ∧ ‖(h.limit.directIntegral₂ fun g => Ultra.diag _ (b g)) - ulim _ c‖ ≤ ε := by
    obtain ⟨f, a, r⟩ := (i 0).exists_approx
    obtain ⟨k, l⟩ := (Metric.tendsto_nhds.1 ((i 0).tendsto a) ε e).exists
    have q t : f k t ⫫ u := let ⟨s, e⟩ := r k t; e ▸ p.apply s
    rw [dist_eq_norm', norm_directIntegral_sub_riemannSum (i 0) (a.1 k), (h.normal 0).law] at l
    have t y := (h.tight (f k ⁻¹' {y})).mul (.const y)
    refine ⟨fun n => Riemann.sum (u n) (f k), .sum fun y _ => t y, fun n => ?_, ?_⟩
    · rw [norm_directIntegral_sub_riemannSum (i n) fun t => ((q t).symm.apply n).symm, (h.normal n).law]; exact l.le
    have j : Injective (Ultra.diag (K := L) (hyperfilter ℕ)) := (Ultra.diag _).toOpHom.injective
    have : ulim _ (fun n => Riemann.sum (u n) (f k)) = Riemann.sum h.limit ((f k).map (Ultra.diag _)) := by
      simp only [Riemann.sum]
      rw [Lim.map_sum _ fun y _ => t y, SimpleFunc.range_map, Finset.sum_image j.injOn]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Lim.map_mul _ (h.tight _) (.const y)]; simp [limit_apply, preimage, j.eq_iff]
    rw [this, norm_directIntegral_sub_riemannSum (h.integrand m p) fun t => (h.limit_apart ((Ultra.diag _).apart (q t)).symm).symm]
    simpa [← map_sub, limit] using l.le
  have t : Tight (hyperfilter ℕ) fun n => (u n).directIntegral₂ b :=
    .of_near fun ε e => let ⟨c, t, l, _⟩ := near ε e; ⟨c, 0, t, .of_forall fun n => (rks_le_rank ..).trans (l n)⟩
  refine ⟨t, eq_of_forall_dist_le fun ε e => ?_⟩
  obtain ⟨c, k, l, r⟩ := near _ (half_pos e)
  have := (ulim (hyperfilter ℕ)).rank_le (.of_forall l)
  rw [Lim.map_sub _ t k] at this
  simpa [dist_eq_norm] using norm_sub_le_of_le this r

theorem exists_near {φ : F →ₒ L} (o : ρ.Over φ) {a : L} {s ε : ℝ} (k : ∀ g, rks s (ρ g a - a) = 0) (e : 0 < ε) : ∃ y, rks s (a - φ y) < ε := by
  obtain ⟨g, p⟩ := exists_apart_copy u a
  replace h := h.smul g
  generalize g • u = u at h p
  have q n := (p.apply n).symm
  have m := ((ρ.integrand_conj (q 0)).sub (integrand_const (q 0))).1
  have r : (fun g : G => ρ g⁻¹ a - a) ⫫ u := p.symm.of (by simp +contextual [funext_iff, smul_sub, ← map_smul])
  obtain ⟨t, w⟩ := h.tight_and_ulim_directIntegral m r
  obtain ⟨n, l⟩ := (((ulim _).lawTo t).lt (s := s) (r := ε) (by simpa only [w, rks_directIntegral h.v_limit (h.integrand m r), ValuedFieldHom.rks_map, k, integral_zero] using e)).exists
  obtain ⟨y, z⟩ := (h.normal n).directIntegral_mem_range o (q n)
  rw [(ρ.integrand_conj (q n)).directIntegral_sub (integrand_const (q n)), directIntegral_const (q n), ← z, rks_sub_comm] at l
  exact ⟨y, l⟩

end IsPure

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling L D'} {φ : F →ᵥ L} {π : ScaledHom D' D}

theorem scales (S : Scaling F D) (σ : D) : Scales (expo σ) (S σ) := ⟨expPosition_pos σ, S.v_apply σ⟩

theorem _root_.QuaternionForms.Scaling.Covers.exists_pure (c : S'.Covers S φ π) : ∃ u, IsPure c.action u := by
  classical
  obtain ⟨u, n, -⟩ := c.galois.exists_isNormal c.faithful (0 : L)
  obtain ⟨θ, p⟩ := Scaled.exists_pos (D := D')
  let k (σ : D') : π.gal →* π.gal := (MulAut.conjNormal σ).toMonoidHom
  have val σ g : (k σ g : D') = σ * g * σ⁻¹ := rfl
  have m σ : Measurable (k σ) := (((IsTopologicalGroup.continuous_conj σ).comp continuous_subtype_val).subtype_mk _).measurable
  let w σ := (u.image (S' σ⁻¹)).map (k σ) (m σ)
  have nor σ : c.action.IsNormal (w σ) := fun g => by
    have e : (c.action g).comp (S' σ⁻¹) = (S' σ⁻¹).comp (c.action (k σ⁻¹ g)) := by
      ext; simp only [OpHom.comp_apply, c.action_apply, ← S'.mul_apply, val]; group
    have f : k σ (k σ⁻¹ g) = g := by ext; simp only [val]; group
    simp only [w, image_map, Label.image_image, e]
    rw [← Label.image_image, n]; simp [f]
  refine ⟨fun i => w (θ ^ i), fun _ => nor _, fun V s l => ?_⟩
  by_cases v : MeasurableSet V
  swap; · simp [Label.junk _ v]
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (rks_nonneg ..), fun ε e => ?_⟩
  have e' : ENNReal.ofReal (ε / 3) ≠ 0 := by simpa using e
  obtain ⟨K, kv, ck, lk⟩ := v.exists_isCompact_sdiff_lt (measure_ne_top (haarLaw _) _) e'
  obtain ⟨U, vu, ou, -, lu⟩ := v.exists_isOpen_sdiff_lt (measure_ne_top (haarLaw _) _) e'
  obtain ⟨W, nw, sub⟩ := compact_open_separated_mul_right ck ou (kv.trans vu)
  obtain ⟨W', nw', sub'⟩ := (mem_nhds_subtype _ _ _).1 nw
  obtain ⟨A, na, oa, sp⟩ : ∃ A : Set π.gal, 1 ∈ A ∧ IsOpen A ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ σ, k σ (x⁻¹ * y) ∈ W := by
    obtain ⟨A, o, i, h⟩ := exists_open_nhds_one_split (c.small nw')
    exact ⟨A ∩ A⁻¹, by simpa using i, o.inter o.inv, fun x a y b σ => sub' (h _ a.2 _ b.1 σ)⟩
  have op (y : π.gal) := oa.preimage (continuous_const_mul y)
  obtain ⟨t, cov⟩ := isCompact_univ.elim_finite_subcover _ op fun x _ => mem_iUnion.2 ⟨x⁻¹, by simpa using na⟩
  have lim : Tendsto (fun i : ℕ => s / expo (θ ^ i)⁻¹) atTop atBot := by
    simpa using (tendsto_pow_atTop_atTop_of_one_lt (r := expo θ) (Real.one_lt_exp_iff.2 p)).const_mul_atTop_of_neg l
  filter_upwards [(eventually_all_finset t.powerset).2 fun r _ => ((tendsto_rks_atBot (u (⋃ y ∈ r, (y * ·) ⁻¹' A))).comp lim).eventually_lt_const
    (show 0 < ε / 3 by positivity)] with i h
  simp only [comp_apply] at h
  generalize θ ^ i = σ at h
  let r := t.filter fun y => ∃ x, y * x ∈ A ∧ k σ x ∈ K
  have near : ‖u (k σ ⁻¹' V) - u (⋃ y ∈ r, (y * ·) ⁻¹' A)‖ ≤ ε / 3 + ε / 3 := by
    rw [u.rank_sub (m σ v) (r.measurableSet_biUnion fun y _ => (op y).measurableSet)]
    refine le_trans (measureReal_mono (s₂ := k σ ⁻¹' (V \ K ∪ U \ V)) ?_) ?_
    · rintro x (⟨a, b⟩ | ⟨a, b⟩)
      · obtain ⟨y, d, f⟩ := mem_iUnion₂.1 (cov (mem_univ x))
        exact .inl ⟨a, fun z => b (mem_iUnion₂.2 ⟨y, Finset.mem_filter.2 ⟨d, x, f, z⟩, f⟩)⟩
      · obtain ⟨y, d, f⟩ := mem_iUnion₂.1 a
        obtain ⟨-, z, g, j⟩ := Finset.mem_filter.1 d
        exact .inr ⟨sub ⟨_, j, _, sp _ g _ f σ, by simp [mul_assoc]⟩, b⟩
    rw [← map_measureReal_apply (m σ) ((v.diff ck.measurableSet).union (ou.measurableSet.diff v)), show u.law.map (k σ) = _ from (nor σ).law]
    exact (measureReal_union_le ..).trans (add_le_add (ENNReal.toReal_lt_of_lt_ofReal lk).le (ENNReal.toReal_lt_of_lt_ofReal lu).le)
  rw [map_apply _ v, image_apply, (scales S' _).rks_map]
  linarith [h r (by simp [r]), (le_abs_self _).trans ((abs_rks_sub_le (s / expo σ⁻¹) ..).trans ((rks_le_rank ..).trans near))]

end QuaternionForms.Covering
