import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.AdditiveFamilies

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Set Filter Topology Metric MeasureTheory

variable {L L' : Lin} {T U : Type*} {V V' : Set T} {ε δ : ℝ}

namespace Rough
variable (v : Rough L T) (w : Rough L U) {t : T}

theorem le_iff {X} : v V ≤ X ↔ ∀ t ∈ v.values, t ∈ V → v.part t ≤ X := by simp [event]

theorem le (m : t ∈ v.values) (h : t ∈ V) : v.part t ≤ v V := v.le_iff.1 le_rfl t m h

@[gcongr] theorem mono (l : V ⊆ V') : v V ≤ v V' := v.le_iff.2 fun _ m h => v.le m (l h)

theorem union (V V') : v (V ∪ V') = v V ⊔ v V' := eq_of_forall_ge_iff fun _ => by simp only [sup_le_iff, le_iff]; grind

theorem unions [MeasurableSpace T] : Unions v := fun _ _ _ _ => v.union ..

theorem event_univ : v univ = v.values.sup v.part := by simp [event]

theorem mem {P : Class L} (h : ∀ t ∈ v.values, P (v.part t)) (V) : P (v V) := P.finsetSup fun t m => h t (by simp_all)

theorem prod_fst_le : v.prod w (Prod.fst ⁻¹' V) ≤ v V := (le_iff _).2 fun _ m h => inf_le_of_left_le (v.le (Finset.mem_product.1 m).1 h)

theorem prod_snd_le {V} : v.prod w (Prod.snd ⁻¹' V) ≤ w V := (le_iff _).2 fun _ m h => inf_le_of_right_le (w.le (Finset.mem_product.1 m).2 h)

section
variable [Ranked L] [Ranked L'] (φ : Emb L L')

@[simp] theorem image_apply : v.image φ V = φ (v V) := by simp [event, image]

theorem coe_image : ⇑(v.image φ) = fun V => φ (v V) := funext fun _ => v.image_apply φ

@[simp] theorem errorLe_image : (v.image φ).ErrorLe δ ↔ v.ErrorLe δ := by
  simp only [ErrorLe, ← event_univ]; simp

theorem image_prod : (v.prod w).image φ = (v.image φ).prod (w.image φ) := by simp [image, prod]

variable {v}

theorem ErrorLe.mono (h : v.ErrorLe δ) (l : δ ≤ ε) : v.ErrorLe ε := ⟨by linarith [h.1], by linarith [h.2]⟩

theorem ErrorLe.rk_inf (h : v.ErrorLe δ) (V) : rk (v V ⊓ v Vᶜ) ≤ 2 * δ := by
  classical
  have k (s : Finset T) : rk (s.sup v.part) ≤ ∑ t ∈ s, rk (v.part t) := Finset.apply_sup_le_sum rk_bot (rk_sup_le _ _) s
  have a : rk (v V) + rk (v Vᶜ) ≤ ∑ t ∈ v.values, rk (v.part t) :=
    (add_le_add (k _) (k _)).trans_eq (by convert Finset.sum_filter_add_sum_filter_not v.values (· ∈ V) _)
  have b := rk_sup_add_inf (v V) (v Vᶜ)
  rw [← union, union_compl_self, event_univ] at b
  linarith [h.1, h.2]

end

theorem prod_univ [Tensor L] (h : ∀ s ∈ v.values, ∀ t ∈ w.values, Indep (v.part s) (w.part t)) : v.prod w univ = v univ ⊓ w univ := by
  have pow (X : L.Sub Unit) : X.pow Unit = X := by ext; simp
  simp only [event_univ, prod, Finset.sup_product_left]
  rw [← pow (w.values.sup _), finsetSup_inf_pow fun s m => ((Apart _).finsetSup fun t k => (h s m t k).symm).symm]
  exact Finset.sup_congr rfl fun s m => by rw [inf_pow_finsetSup (h s m)]; simp only [pow]

end Rough

variable [Ranked L] [Ranked L'] [MetricSpace T] [MetricSpace U] {e e' e'' : Set T → L.Sub Unit}

theorem Within.symm (h : Within ε e e') : Within ε e' e := fun V c => (h V c).symm

theorem Within.nonneg (h : Within ε e e') : 0 ≤ ε := (exc_nonneg ..).trans (h ∅ isClosed_empty).1

theorem within_emb (φ : Emb L L') : Within ε (fun V => φ (e V)) (fun V => φ (e' V)) ↔ Within ε e e' := by simp [Within]

variable [MeasurableSpace T] [BorelSpace T] {u u' : Label L T}

theorem Within.mono (h : Within δ e e') (a : Unions e) (b : Unions e') (l : δ ≤ ε) : Within ε e e' := fun V c =>
  have k {e : Set T → L.Sub Unit} (a : Unions e) : e (cthickening δ V) ≤ e (cthickening ε V) :=
    a.mono isClosed_cthickening.measurableSet isClosed_cthickening.measurableSet (cthickening_mono l V)
  ⟨(excess_mono₃ le_rfl (k b)).trans ((h V c).1.trans l), (excess_mono₃ le_rfl (k a)).trans ((h V c).2.trans l)⟩

theorem Within.trans (h : Within δ e e') (h' : Within ε e' e'') (a : Unions e) (b : Unions e'') : Within (δ + ε) e e'' := fun V c =>
  have k {e e'' δ ε} (h : Within δ e e') (h' : Within ε e' e'') (b : Unions e'') : exc (e V) (e'' (cthickening (δ + ε) V)) ≤ δ + ε :=
    (excess_mono₃ le_rfl (b.mono isClosed_cthickening.measurableSet isClosed_cthickening.measurableSet
      (add_comm ε δ ▸ cthickening_cthickening_subset h'.nonneg h.nonneg V))).trans
        ((excess_triangle₄ ..).trans (add_le_add (h V c).1 (h' _ isClosed_cthickening).1))
  ⟨k h h' b, add_comm ε δ ▸ k h'.symm h.symm a⟩

theorem exists_within_comap [CompactSpace T] {f : T → U} (c : Continuous f) (p : 0 < ε) : ∃ δ > 0, δ ≤ ε ∧ ∀ {L : Lin} [Ranked L]
    {e e' : Set T → L.Sub Unit}, Unions e → Unions e' → Within δ e e' → Within ε (fun V => e (f ⁻¹' V)) fun V => e' (f ⁻¹' V) := by
  obtain ⟨η, q, k⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous c) ε p
  refine ⟨min (η / 2) ε, by positivity, min_le_right .., fun {L _ e e'} a b h V v => ?_⟩
  have s {e : Set T → L.Sub Unit} (a : Unions e) : e (cthickening (min (η / 2) ε) (f ⁻¹' V)) ≤ e (f ⁻¹' cthickening ε V) :=
    a.mono isClosed_cthickening.measurableSet (isClosed_cthickening.preimage c).measurableSet fun x m =>
      let ⟨y, m, l⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' q (min_lt_of_left_lt (half_lt_self q)) _ m)
      mem_cthickening_of_dist_le _ (f y) _ _ m (k l).le
  replace h := h _ (v.preimage c)
  exact ⟨(excess_mono₃ le_rfl (s b)).trans (h.1.trans (min_le_right ..)), (excess_mono₃ le_rfl (s a)).trans (h.2.trans (min_le_right ..))⟩

theorem within_map {A : Type*} [MeasurableSpace A] (w : Label L A) {f f' : A → T} (m : Measurable f) (m' : Measurable f')
    (h : w.law.real {x | ε < dist (f x) (f' x)} ≤ ε) : Within ε (w.map f m) (w.map f' m') := fun V c =>
  have k {f f' : A → T} (m : Measurable f) (m' : Measurable f') (h : w.law.real {x | ε < dist (f x) (f' x)} ≤ ε) :
      exc (w.map f m V) (w.map f' m' (cthickening ε V)) ≤ ε := by
    have a := c.measurableSet; have b := (isClosed_cthickening (δ := ε) (E := V)).measurableSet
    rw [w.map_apply a, w.map_apply b, excess_eq_rank_sub_rank_inf₂, ← w.inter (m a) (m' b), w.rk_eq (m a), w.rk_eq ((m a).inter (m' b)),
      ← measureReal_inter_add_diff (m' b), add_sub_cancel_left]
    exact (measureReal_mono fun x k => lt_of_not_ge fun l => k.2 (mem_cthickening_of_dist_le _ _ _ _ k.1 (dist_comm (f x) _ ▸ l))).trans h
  ⟨k m m' h, k m' m (by simpa only [dist_comm] using h)⟩

theorem within_round (u : Label L T) {f : T → T} (m : Measurable f) (h : ∀ t, dist (f t) t ≤ ε) : Within ε (u.map f m) u := by
  have p : 0 ≤ ε := u.nonempty.elim fun t => dist_nonneg.trans (h t)
  simpa using within_map u m measurable_id' (ε := ε) (by simp [not_lt.2 (h _), p])

theorem exists_cthickening (u : Label L T) (c : IsClosed V) (p : 0 < ε) : ∃ η > 0, η ≤ ε ∧ dist (u (cthickening (η + η) V)) (u V) ≤ ε := by
  obtain ⟨η, q, k⟩ := Metric.tendsto_nhds_nhds.1 (tendsto_cthickening u c) ε p
  refine ⟨min (η / 3) ε, by positivity, min_le_right .., (k ?_).le⟩
  rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)]; linarith [min_le_left (η / 3) ε]

theorem in_of_within {P : Class L} (c : P.Closed) (h : ∀ ε > 0, ∃ e : Set T → L.Sub Unit, (∀ V, P (e V)) ∧ Within ε e u) : u.In P := by
  refine in_of_closed c fun V v => (c _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨η, q, l, k⟩ := exists_cthickening u v (ε := ε / 4) (by positivity)
  obtain ⟨e, m, w⟩ := h η q
  refine ⟨_, m (cthickening η V), ?_⟩
  have := (excess_mono₃ le_rfl (u.mono isClosed_cthickening.measurableSet (cthickening_cthickening_subset q.le q.le V))).trans
    (w _ isClosed_cthickening).1
  rw [dist_eq_excess_add_excess]
  linarith [(w V v).2, excess_triangle₄ (e (cthickening η V)) (u (cthickening (η + η) V)) (u V), (excess_le_dist₂ ..).trans k]

end GaussianFoundations.Nullstellensatz
