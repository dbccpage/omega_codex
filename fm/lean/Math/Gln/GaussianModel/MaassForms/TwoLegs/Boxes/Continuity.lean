import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.ChangingMarks

noncomputable section
namespace Maass.Legs.Pattern
open GaussianFoundations Filter Topology Finset MeasureTheory NumberField NumberField.mixedEmbedding Metric Box
open GaussianFoundations.Ideles hiding Class fine box jumps
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} {s δ ε : ℝ}
  (P : Pattern L (mixedSpace F)) {z : Adele F}

theorem isCompact_jumps : IsCompact P.jumps := by
  refine P.bounded.isCompact_closure.of_isClosed_subset (IsOpen.isClosed_compl <| isOpen_iff_eventually.2 fun y (h : ∀ᶠ y' in 𝓝 y, _) =>
    h.eventually_nhds.mono fun _ k => k.mono fun _ e => e.trans k.self_of_nhds.symm) fun y h => ?_
  rw [mem_closure_iff_frequently]
  exact fun n => h (n.mono fun _ e => (not_not.1 e).trans (not_not.1 n.self_of_nhds).symm)

theorem eq_of_far {y y'} (h : y ∉ cthickening δ P.jumps) (l : dist y' y ≤ δ) : P y' = P y := by
  have := isPreconnected_iff_preconnectedSpace.1 (convex_closedBall y δ).isPreconnected
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun t : closedBall y δ => P t) ?_ ⟨y', l⟩ ⟨y, mem_closedBall_self (dist_nonneg.trans l)⟩
  exact (IsLocallyConstant.iff_eventually_eq _).2 fun t => continuous_subtype_val.continuousAt.eventually (p := fun y => P y = P t)
    (not_not.1 fun n => h (mem_cthickening_of_dist_le _ t.1 _ _ n (mem_closedBall'.1 t.2)))

theorem exists_steady (p : 0 < ε) : ∃ δ > 0, ∀ᶠ x in Ideles.fine F, ∀ z, ∃ E : Finset F, #E ≤ ε / inorm x ∧
    ∀ a ∉ E, ∀ w, w - site x z a ∈ small F 1 δ → P.mark (site x z a) = P.mark w := by
  have t := tendsto_measure_cthickening_of_isCompact (μ := volume) P.isCompact_jumps
  rw [P.null_jumps] at t
  obtain ⟨δ, l, d⟩ := (((((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).div_const (covol F)).eventually_lt_const (u := ε)
    (by simpa)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have c := isCompact_cylinder (P.isCompact_jumps.cthickening (r := δ))
  refine ⟨δ, d, (sites_lt c ((volume_cylinder isClosed_cthickening.measurableSet).trans_lt l)).mono fun x h z =>
    ⟨(finite_sites c x z).toFinset, ?_, fun a n w m => ?_⟩⟩
  · rw [le_div_iff₀' (inorm_pos x), ← Set.ncard_eq_toFinset_card _ (finite_sites c x z)]; exact (h z).le
  rw [small_one] at m
  have i : w ∈ Ideles.integral F ↔ site x z a ∈ Ideles.integral F := by rw [← add_mem_cancel_left m.2 (y := site x z a), sub_add_cancel]
  refine ite_congr (propext i.symm) (fun k => (P.eq_of_far (δ := δ) (fun j => n ?_) ?_).symm) fun _ => rfl
  exacts [(Set.Finite.mem_toFinset _).2 ⟨j, i.1 k⟩, by simpa [dist_eq_norm] using m.1]

theorem differ_address (p : 0 < ε) : ∃ δ > 0, ∀ᶠ x in Ideles.fine F, ∀ z z', z' - z ∈ small F 1 δ →
    Differ (P.line x z) (P.line x z') (ε / inorm x) :=
  (P.exists_steady p).imp fun _ h => ⟨h.1, h.2.mono fun x h z z' m => (h z).imp fun _ h => ⟨h.1, fun a n => h.2 a n _ (by simpa [site] using m)⟩⟩

theorem differ_idele (p : 0 < ε) (z) : ∃ O ∈ 𝓝 (1 : Idele F), ∀ᶠ x in Ideles.fine F, ∀ w ∈ O,
    Differ (P.line x z) (P.line (x * w) z) (ε / inorm x) := by
  obtain ⟨δ, d, h⟩ := P.exists_steady p
  obtain ⟨r, c⟩ := P.exists_cube
  have n : ∀ᶠ w : Idele F in 𝓝 1, ∀ y ∈ cube F r, (w.1 - 1) * (y - z) ∈ small F 1 δ :=
    isCompact_cube.eventually_forall_of_forall_eventually fun y _ =>
      Continuous.tendsto' (f := fun q : Idele F × Adele F => (q.1.1 - 1) * (q.2 - z)) (by fun_prop) (1, y) 0 (by simp) (small_mem_nhds one_ne_zero d)
  refine ⟨_, n.and (continuous_inv.tendsto' 1 1 inv_one n), h.mono fun x h w m => (h z).imp fun E h => ⟨h.1, fun a n => ?_⟩⟩
  rw [line_toFun, line_toFun]
  by_contra e
  refine e (h.2 a n _ ?_)
  obtain k | k := Ne.ne_or_ne ⊤ e
  · rw [show site (x * w) z a - site x z a = (w.1 - 1) * (site x z a - z) by rw [site, site, Units.val_mul]; ring]
    exact m.1 _ (c _ k)
  · rw [show site (x * w) z a - site x z a = -((w⁻¹.1 - 1) * (site (x * w) z a - z)) by
      rw [site, site, Units.val_mul]; linear_combination x.1 * algebraMap F _ a * w.inv_mul]
    exact neg_mem_small.2 (m.2 _ (c _ k))

variable (H : ExactLine 𝓜) (u : Dial L)
include H

theorem count_address (p : 0 < ε) : ∀ᶠ x in Ideles.fine F, ∀ z z' D, count 𝓜 (P.line x z) 1 D ≤ count 𝓜 (P.line x z') 1 D + ε / inorm x := by
  obtain ⟨δ, d, h⟩ := P.differ_address p
  filter_upwards [h, exists_round (small_mem_nhds one_ne_zero d)] with x h r z z' D
  obtain ⟨g, m, -⟩ := r z
  rw [← count_affine H one_pos one_ne_zero (X := P.line x z) (X' := P.line x (site x z (g z'))) (a := g z') (by simp), ← one_mul (ε / _)]
  exact (h _ _ (m z')).count_le H one_pos

theorem box_level (m : P.mark z = ⊤) : ∃ M ≠ 0, ∀ w ∈ U F M, ∀ c, ∀ s > 0, P.box 𝓜 u z (c * w) s = P.box 𝓜 u z c s := by
  obtain ⟨M, n, i⟩ := exists_nat_mul_integral z
  refine ⟨M, n, ?_⟩
  rintro _ ⟨w, h, rfl⟩ c s p
  obtain ⟨a, k⟩ := mem_level.1 h
  refine P.box_unit H u m p (mem_level.2 ⟨a, fun v => ⟨(k v).1, (k v).2.trans ?_⟩⟩) (fun v => le_trans ?_ (i v)) c
  · simpa using IsUltrametricDist.norm_natCast_le_one (v.adicCompletion F) M
  · simp only [map_mul, map_sub, map_one, map_natCast, norm_mul]; grw [(k v).2]

variable (o : ∀ y, On u.sitesᶜ (P y))
include o

theorem box_on (m : P.mark z = ⊤) : ∃ R : Set Site, R.Countable ∧ ∀ c, ∀ s > 0, On R (P.box 𝓜 u z c s) := by
  choose S c e using fun Y : L.Sub Unit => Sited.exists_fixed Y
  exact ⟨_, (P.finite.countable.biUnion fun Y _ => c Y).union u.countable, fun _ s p => H.on_value u p (by simpa) (fun _ => P.class_mark o _)
    fun _ => P.class_mark (C := On _) (fun y => ⟨_, Set.subset_biUnion_of_mem (Set.mem_range_self y), c _, e _⟩) _⟩

theorem value_near (p : 0 < ε) : ∃ e > 0, ∀ᶠ x in Ideles.fine F, ∀ z X, Differ (P.line x z) X (e / inorm x) → (∀ b, On u.sitesᶜ (X b)) →
    P.mark z = ⊤ → X 0 = ⊤ → ∀ s > 0, dist (value 𝓜 u (P.line x z) s 0) (value 𝓜 u X s 0) ≤ ε := by
  have := P.mass_pos
  refine ⟨ε / 9 * (P.mass / 2), by positivity, (P.card_support_near (half_pos this)).mono fun x h z X d o' m m' s s0 => ?_⟩
  refine ((d.mono ?_).dist_value_le (δ := ε / 9) H s0 (by simpa) m' (fun _ => P.class_mark o _) o' (by positivity)).trans (by linarith)
  rw [div_le_iff₀ (inorm_pos x)]
  linear_combination ε / 9 * (abs_lt.1 (h z)).1.le

theorem near_address (p : 0 < ε) : ∃ δ > 0, ∀ᶠ x in Ideles.fine F, ∀ z z', P.mark z = ⊤ → P.mark z' = ⊤ → z' - z ∈ small F 1 δ → ∀ s > 0,
    dist (value 𝓜 u (P.line x z) s 0) (value 𝓜 u (P.line x z') s 0) ≤ ε := by
  obtain ⟨e, p, h⟩ := P.value_near H u o p
  obtain ⟨δ, d, k⟩ := P.differ_address p
  exact ⟨δ, d, (h.and k).mono fun x h z z' m m' n => h.1 z _ (h.2 z z' n) (fun _ => P.class_mark o _) m (by simpa)⟩

theorem near_class (m : P.mark z = ⊤) (p : 0 < ε) :
    ∃ O ∈ 𝓝 (1 : Cl F), ∀ᶠ c in fine F, ∀ w ∈ O, ∀ s > 0, dist (P.box 𝓜 u z (c * w) s) (P.box 𝓜 u z c s) ≤ ε := by
  obtain ⟨e, p, h⟩ := P.value_near H u o p
  obtain ⟨O, n, k⟩ := P.differ_idele p z
  refine ⟨_, QuotientGroup.isOpenMap_coe.image_mem_nhds n, eventually_class.2 ((h.and k).mono ?_)⟩
  rintro x h _ ⟨w, i, rfl⟩ s p
  rw [← QuotientGroup.mk_mul, P.box_mk H u m p, P.box_mk H u m p, dist_comm]
  exact h.1 z _ (h.2 w i) (fun _ => P.class_mark o _) m (by simpa) s p

end Maass.Legs.Pattern
