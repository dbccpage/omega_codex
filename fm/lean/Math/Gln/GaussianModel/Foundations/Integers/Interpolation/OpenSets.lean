import Gln.GaussianModel.Foundations.CodesAndCurves.RichnessConsequences
import Gln.GaussianModel.Foundations.Places.Values

noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Sheaf Places Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι]

theorem subset_of_ae {O E : Set L.Place} (o : IsOpen O) (c : IsClosed E) (h : ∀ᵐ v, v ∈ O → v ∈ E) : O ⊆ E :=
  sdiff_eq_empty.1 ((o.sdiff c).eq_empty_of_measure_zero (ae_le_set.1 h))

theorem nonempty_interior {α : Type} {E : α → Set L.Place} (cl : ∀ a, IsClosed (E a)) {J : L.Place → ENNReal} (m : Measurable J)
    [IsFiniteMeasure (volume.withDensity J)] {c} (pos : 0 < c) (h : ∀ s : Finset α, c ≤ volume.withDensity J (⋂ a ∈ s, E a)) :
    (interior (⋂ a, E a)).Nonempty := by
  classical
  obtain ⟨D, sub, count, most⟩ := (volume.withDensity J).exists_ae_subset_biUnion_countable (C := range fun a => (E a)ᶜ)
    (forall_mem_range.2 fun a => (cl a).measurableSet.compl)
  have := count.to_subtype
  choose a e using fun s : D => sub s.2
  have meas : MeasurableSet (⋂ s, E (a s)) := .iInter fun _ => (cl _).measurableSet
  have large : c ≤ volume.withDensity J (⋂ s, E (a s)) := by
    rw [iInter_eq_iInter_finset, Antitone.measure_iInter (s := fun t : Finset D => ⋂ s ∈ t, E (a s)) (fun _ _ l => biInter_subset_biInter_left l)
      (fun t => (isClosed_biInter fun _ _ => cl _).nullMeasurableSet) ⟨∅, measure_ne_top _ _⟩]
    exact le_iInf fun t => by simpa only [Finset.set_biInter_finset_image] using h (t.image a)
  obtain ⟨g, cont, eq⟩ := Orders.exists_continuous (m.indicator meas)
  refine Nonempty.mono (interior_maximal (subset_iInter fun b => subset_of_ae cont.isOpen_support (cl b) ?_) cont.isOpen_support) ?_
  · filter_upwards [eq, (ae_withDensity_iff m).1 (most _ ⟨b, rfl⟩)] with v eq k n
    obtain ⟨t, j⟩ := indicator_apply_ne_zero.1 (eq.trans_ne n)
    by_contra out
    obtain ⟨s, d, x⟩ := k j out
    exact (e ⟨s, d⟩).ge x (mem_iInter.1 t _)
  rw [withDensity_apply _ meas, ← lintegral_indicator meas, lintegral_congr_ae eq] at large
  exact Function.support_nonempty_iff.2 fun z => pos.not_ge (by simpa [z] using large)

theorem nonempty_interior_eq_one {T : Type} [TopologicalSpace T] {I : Set T} (k : IsCompact I) (ne : I.Nonempty) (V : L.Div) {c : ℝ} (pos : 0 < c)
    (Q : Submonoid (L.Place → T → ℝ)) (cont : ∀ q ∈ Q, Continuous ↿q) (bound : ∀ q ∈ Q, ∀ v σ, q v σ ∈ Icc 0 1)
    (mean : ∀ q ∈ Q, ∀ f : L.Place → ℝ, Continuous f → (∀ v, |f v| ≤ 1) → (∀ v, ∀ σ ∈ I, q v σ ≤ f v) → c ≤ ∫ v, order V v * f v) :
    (interior {v | ∃ σ, ∀ q ∈ Q, q v σ = 1}).Nonempty := by
  have m := (measurable_order V).ennreal_ofReal
  have := isFiniteMeasure_withDensity_ofReal (integrable_order V).2
  let E (q : Q) := {v | ∃ σ ∈ I, q.1 v σ = 1}
  have key (q : Q) : IsClosed (E q) ∧ c ≤ (volume.withDensity fun v => .ofReal (order V v)).real (E q) := by
    have cM := k.continuous_sSup (cont q q.2)
    choose σ mem e max using fun v => k.exists_sSup_image_eq_and_ge ne ((cont q q.2).uncurry_left v).continuousOn
    simp only [e] at cM
    have b v := bound q q.2 v (σ v)
    have abs (n : ℕ) v : |q.1 v (σ v) ^ n| ≤ 1 := by rw [abs_pow, abs_of_nonneg (b v).1]; exact pow_le_one₀ (b v).1 (b v).2
    rw [show E q = {v | q.1 v (σ v) = 1} from ext fun v => ⟨fun ⟨τ, i, e⟩ => (b v).2.antisymm (e ▸ max v τ i), fun e => ⟨_, mem v, e⟩⟩]
    have cl := isClosed_eq cM (continuous_const (y := 1))
    rw [← integral_indicator_one cl.measurableSet]
    refine ⟨cl, ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (cM.fun_pow n).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (abs n)) (.of_forall fun v => ?_)) fun n => ?_⟩
    · obtain e | l := (b v).2.eq_or_lt
      · simp [e]
      · simpa only [indicator_apply, mem_ofPred_eq, l.ne, ite_false] using tendsto_pow_atTop_nhds_zero_of_lt_one (b v).1 l
    rw [integral_withDensity_eq_integral_toReal_smul m (by simp)]
    simpa [order_nonneg] using mean _ (Q.pow_mem q.2 n) _ (cM.fun_pow n) (abs n) fun v τ i => pow_le_pow_left₀ (bound q q.2 v τ).1 (max v τ i) n
  have prod (s : Finset Q) : ∃ q : Q, ∀ v σ, q.1 v σ = 1 → ∀ p ∈ s, p.1 v σ = 1 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨1, by simp⟩
    | cons p s _ ih =>
      obtain ⟨q, h⟩ := ih
      refine ⟨p * q, fun v σ (e : p.1 v σ * q.1 v σ = 1) => Finset.forall_mem_cons _ _ |>.2 ⟨?_, h v σ ?_⟩⟩ <;>
        nlinarith [(bound p p.2 v σ).1, (bound p p.2 v σ).2, (bound q q.2 v σ).1, (bound q q.2 v σ).2]
  choose q prod using prod
  refine (nonempty_interior (fun q => (key q).1) m (ENNReal.ofReal_pos.2 pos) fun s => (ENNReal.ofReal_le_of_le_toReal (key (q s)).2).trans
    (measure_mono fun v ⟨σ, i, e⟩ => mem_iInter₂.2 fun p h => ⟨σ, i, prod s v σ e p h⟩)).mono (interior_mono fun v h => ?_)
  obtain ⟨σ, -, e⟩ := k.inter_iInter_nonempty (fun q : Q => {σ | q.1 v σ = 1}) (fun q => isClosed_eq ((cont q q.2).uncurry_left v) continuous_const)
    fun s => (mem_iInter.1 h (q s)).imp fun σ e => ⟨e.1, mem_iInter₂.2 (prod s v σ e.2)⟩
  exact ⟨σ, fun q m => mem_iInter.1 e ⟨q, m⟩⟩

theorem eventually_rk_val {α : Type} {O : α → Set L.Place} (o : ∀ i, IsOpen (O i)) (d : Pairwise (Function.onFun Disjoint O)) {X Y : L.Sub ι}
    (x : Bdl X) (y : Bdl Y) : ∀ᶠ i in cocountable, ∀ v ∈ O i, rk (val v X ⊓ val v Y) = rk (X ⊓ Y) := by
  set F := sheaf X ⊔ sheaf Y
  have := isFiniteMeasure_withDensity_ofReal (integrable_locLen F).2
  filter_upwards [mem_cocountable.2 ((Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume.withDensity fun v => .ofReal (locLen F v))
    (fun i => (o i).measurableSet) d).mono (compl_compl _).le)] with i z v m
  have : share F v = sheafCorank F := subset_of_ae (o i) (isClosed_eq (continuous_share F) continuous_const) (by
    filter_upwards [(ae_withDensity_iff (by fun_prop)).1 (measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 z))), ae_mul_tail_le F,
      ae_tail_zero F] with v z l e m
    refine e.symm.trans ((corank_le_tail ..).eq_of_not_lt' fun h => ?_)
    obtain ⟨b, p, h⟩ := exists_lt_tail h
    exact z (ENNReal.ofReal_pos.2 ((mul_pos p (sub_pos.2 h)).trans_le (l b p.le))).ne' m) m
  simp only [share, sheafCorank, F, image_sup, image_sheaf, Hom.map_sup, sat_sheaf, x, y] at this
  linarith [rk_sup_add_inf X Y, rk_sup_add_inf (val v X) (val v Y), (val v).rk_eq X, (val v).rk_eq Y]

end GaussianFoundations.Integers.Interpolation
