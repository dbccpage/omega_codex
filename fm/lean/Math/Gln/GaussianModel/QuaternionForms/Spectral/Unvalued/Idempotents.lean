import Gln.GaussianModel.QuaternionForms.Spectral.Unvalued.Measure

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Act

variable {K K' R R' : Type} [OpField K] [OpField K'] [NRing R] [NRing R'] [HasConst R] [HasConst R'] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ}
  {ρ ρ' ρ'' τ : Act R K} {a b : R} {f p q : K} {V W : Set (RankType R)}

namespace Plain

structure Cuts (ρ : Act R K) (V : Set (RankType R)) (p : K) : Prop where
  measurable : MeasurableSet V
  unit : ρ 1 * p = p
  comm (a : R) : ρ a * p = p * ρ a
  idem : p * p = p
  rank (a : R) : ‖fittingProjection ρ a * p‖ = ρ.spectrum.real (regular a ∩ V)

namespace Cuts
variable (h : Cuts ρ V p)
include h

theorem maps : ρ.Maps ρ p := .of () h.unit fun a _ => h.comm a

theorem rank_add (l : p * q = 0) (r : q * p = 0) : ‖fittingProjection ρ a * (p + q)‖ = ρ.spectrum.real (regular a ∩ V) + ‖fittingProjection ρ a * q‖ := by
  rw [mul_add, rank_add_of_blocks (e := p) (f := p), h.rank] <;> simp only [← mul_assoc p, ← fitting_mul_of_maps h.maps, mul_assoc (fittingProjection ρ a), h.idem, l, r, mul_zero]

theorem compl : Cuts ρ Vᶜ (ρ 1 - p) := by
  refine ⟨h.measurable.compl, by simp [mul_sub, h.unit], by simp [mul_sub, sub_mul, h.comm], by simp [mul_sub, sub_mul, h.unit, h.maps.right, h.idem], fun a => ?_⟩
  have := h.rank_add (a := a) (q := ρ 1 - p) (by simp [mul_sub, h.maps.right, h.idem]) (by simp [sub_mul, h.unit, h.idem])
  rw [add_sub_cancel, fitting_mul_act_one, norm_fitting_eq_sInf_ranks.trans (ρ.isSpectrum.2 a).symm, ← measureReal_inter_add_sdiff h.measurable] at this
  exact (add_left_cancel this).symm

theorem exists_isSummandQuotient {δ : Type*} [MulAction 𝔖 δ] {w : δ} (a : ρ ⫫ w) (b : p ⫫ w) : ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ.IsSummandQuotient ρ'' ρ' ∧ ρ' 1 = p ∧
    ρ'.spectrum = ρ.spectrum.restrict V ∧ ρ''.spectrum = ρ.spectrum.restrict Vᶜ ∧ ρ' ⫫ w ∧ ρ'' ⫫ w := by
  obtain ⟨ρ', ρ'', d, d', rfl, r⟩ := exists_summand h.maps h.idem a b
  have k {ρ' ρ'' V} (d : ρ.IsSummandQuotient ρ' ρ'') (h : Cuts ρ V (ρ' 1)) : ρ'.spectrum = ρ.spectrum.restrict V :=
    spectrum_eq (regular_of_le Measure.restrict_le_self) fun a => by simp [fittingProjection_summand d, h.rank, h.measurable]
  exact ⟨ρ', ρ'', d, d', rfl, k d h, k d' (d.quot_one ▸ h.compl), r⟩

theorem rank_eq : ‖p‖ = ρ.spectrum.real V := by
  obtain ⟨ρ', -, -, -, rfl, e, -⟩ := h.exists_isSummandQuotient apart_unit apart_unit
  rw [measureReal_def, ← Measure.restrict_apply_univ, ← e, spectrum_univ]; simp

theorem eq_zero (k : Cuts τ W q) (d : Disjoint V W) (m : ρ.Maps τ f) : q * f * p = 0 := by
  obtain ⟨ρ', _, a, -, rfl, e, -⟩ := h.exists_isSummandQuotient apart_unit apart_unit
  obtain ⟨τ', _, -, b, rfl, e', -⟩ := k.exists_isSummandQuotient apart_unit apart_unit
  obtain ⟨ν, l, l', r⟩ := ((b.quot.mul m).mul a.sub).exists_spectrum
  have s : ρ'.spectrum ⟂ₘ τ'.spectrum := ⟨W, k.measurable, by simp [e, k.measurable, d.symm.inter_eq], by simp [e', k.measurable]⟩
  simpa [(Measure.MutuallySingular.self_iff _).1 (s.mono l l')] using r.symm

theorem natural (k : Cuts τ V q) (m : ρ.Maps τ f) : f * p = q * f := by
  linear_combination (norm := noncomm_ring) h.eq_zero k.compl disjoint_compl_right m - h.compl.eq_zero k disjoint_compl_left m + q * m.right - m.left * p

theorem mul (k : Cuts ρ W q) (d : Disjoint V W) : q * p = 0 := by simpa [k.maps.right] using h.eq_zero k d (.refl ρ)
theorem unique (k : Cuts ρ V q) : p = q := by simpa [k.maps.right, h.unit] using h.natural k (.refl ρ)

theorem add (k : Cuts ρ W q) (d : Disjoint V W) : Cuts ρ (V ∪ W) (p + q) :=
  ⟨h.measurable.union k.measurable, by simp [mul_add, h.unit, k.unit], by simp [mul_add, add_mul, h.comm, k.comm],
    by simp [mul_add, add_mul, h.idem, k.idem, h.mul k d, k.mul h d.symm], fun a => by
      rw [h.rank_add (k.mul h d.symm) (h.mul k d), k.rank, inter_union_distrib_left,
        measureReal_union (d.mono inter_subset_right inter_subset_right) ((isClosed_regular a).measurableSet.inter k.measurable)]⟩

theorem congr (m : MeasurableSet W) (e : ∀ᵐ x ∂ρ.spectrum, x ∈ W ↔ x ∈ V) : Cuts ρ W p :=
  { h with measurable := m, rank a := (h.rank a).trans (measureReal_congr (.inter .rfl (eventuallyEqSet_iff.2 e).symm)) }

end Cuts

theorem cuts_regular_fitting : Cuts ρ (regular a) (fittingProjection ρ a) := by
  refine ⟨(isClosed_regular a).measurableSet, by simp, act_mul_fitting_comm, by simp, fun b => ?_⟩
  obtain ⟨ρ', ρ'', d, d', e, -⟩ := exists_summand (maps_fitting (ρ := ρ) (a := a)) fitting_mul_self apart_unit apart_unit
  rw [measureReal_def, d.spectrum, Measure.add_apply, measure_inter_conull, measure_inter_null_of_null_right]
  · simp [spectrum_regular, fittingProjection_summand d, e]
  · simp [spectrum_regular, fittingProjection_summand d', ← e, d.sub_mul_quot]
  · simp [measure_compl (isClosed_regular a).measurableSet, spectrum_regular, spectrum_univ, fittingProjection_summand d, e]

theorem exists_cuts (ρ : Act R K) (m : MeasurableSet V) : ∃ p, Cuts ρ V p := by
  obtain ⟨W, b, e⟩ := exists_baire_ae_eq ρ.spectrum m
  refine Exists.imp (fun _ h => Cuts.congr h m e) (MeasurableSpace.induction_on_inter (m := baire _) (C := fun W _ => ∃ p, Cuts ρ W p) baire_eq isPiSystem_regular
    ⟨_, by simpa using (cuts_regular_fitting (ρ := ρ) (a := 1)).compl⟩ (fun _ ⟨_, e⟩ => ⟨_, e ▸ cuts_regular_fitting⟩) (fun _ _ ⟨_, h⟩ => ⟨_, h.compl⟩) (fun U d _ h => ?_) W b)
  choose p h using h
  have s (n) : Cuts ρ (⋃ i < n, U i) (∑ i ∈ .range n, p i) := by
    induction n with
    | zero => constructor <;> simp
    | succ n k => rw [biUnion_lt_succ, Finset.sum_range_succ]; exact k.add (h n) (disjoint_iUnion₂_left.2 fun i l => d l.ne)
  obtain ⟨q, t⟩ : Summable p := .of_norm ((summable_measure_toReal (μ := ρ.spectrum) (h · |>.measurable) d).congr fun i => (h i).rank_eq.symm)
  replace t := t.tendsto_sum_nat
  refine ⟨q, .iUnion (h · |>.measurable), tendsto_nhds_unique ((t.const_mul _).congr (s · |>.unit)) t,
    fun a => tendsto_nhds_unique ((t.const_mul _).congr (s · |>.comm a)) (t.mul_const _), tendsto_nhds_unique ((t.mul t).congr (s · |>.idem)) t,
    fun a => tendsto_nhds_unique ((t.const_mul _).norm.congr (s · |>.rank a)) ((ENNReal.tendsto_toReal (by simp)).comp ?_)⟩
  rw [← biUnion_lt_eq_iUnion, inter_iUnion]
  exact tendsto_measure_iUnion_atTop fun _ _ l => inter_subset_inter_right _ (biUnion_subset_biUnion_left (Iio_subset_Iio l))

theorem eq_of_isEvent (h : ρ.IsEvent V f) (a : ρ'.Maps ρ p) (b : ρ''.Maps ρ q) (e : p + q = ρ 1) (s : ρ'.spectrum Vᶜ = 0) (t : ρ''.spectrum V = 0) :
    f = p := by rw [← h.1, ← e, mul_add, (h.2 _ _ a).1 s, (h.2 _ _ b).2 t, add_zero]

theorem rank_act (σ : Act K K') (a : K) : ‖σ a‖ = ‖σ 1‖ * ‖a‖ := by
  obtain e | n := eq_or_ne (σ 1) 0
  · rw [← σ.one_mul_apply a, e]; simp
  obtain ⟨τ, q, u, u', _, -, p, -, r, -, e, h⟩ := exists_unital (.id K') σ (by simp) n rfl apart_unit apart_unit
  obtain ⟨g, k⟩ := exists_apart_copy a (σ, τ, q, u, u')
  have mono {x y : K} (l : ‖x‖ ≤ ‖y‖) : ‖σ x‖ ≤ ‖σ y‖ := by obtain ⟨a, b, rfl⟩ := exists_factor l; simpa using rank_mul_le_mid ..
  rw [(mono (rank_smul g a).ge).antisymm (mono (rank_smul g a).le), ← rank_smul g a]
  generalize g • a = a at k
  rw [← r, ← rank_ringHom τ.toRingHom a, coe_toRingHom, ← Apart.rank_mul (apply_apart p.symm (by clear h; apart!)).symm, show q * τ a = u * σ a * u' from h a k]
  refine le_antisymm ?_ (rank_mul_le_mid ..)
  have := rank_mul_le_mid u' (u * σ a * u') u
  simp only [← mul_assoc, e] at this
  simpa [mul_assoc, e] using this

end Plain

namespace Act
open Plain

theorem isEvent_event (ρ : Act R K) (m : MeasurableSet V) : ρ.IsEvent V (ρ.event V) := by
  have k {V p τ f} (h : Cuts ρ V p) (m : Maps τ ρ f) (e : τ.spectrum V = 0) : p * f = 0 := by
    obtain ⟨q, k⟩ := exists_cuts τ h.measurable
    simp [← k.natural h m, show q = 0 by simpa [measureReal_def, e] using k.rank_eq]
  have : ∃ p, ρ.IsEvent V p := (exists_cuts ρ m).imp fun p h =>
    ⟨h.maps.right, fun τ f m => ⟨fun e => .symm (by simpa [sub_mul, m.left, sub_eq_zero] using k h.compl m e), k h m⟩⟩
  simpa [event, this] using this.choose_spec

theorem _root_.QuaternionForms.Plain.cuts (ρ : Act R K) (m : MeasurableSet V) : Cuts ρ V (ρ.event V) := by
  obtain ⟨p, h⟩ := exists_cuts ρ m
  obtain ⟨ρ', ρ'', d, d', rfl, s, t, -⟩ := h.exists_isSummandQuotient apart_unit apart_unit
  rwa [eq_of_isEvent (ρ.isEvent_event m) d.sub d'.sub d.add (by simp [s, m]) (by simp [t, m])]

theorem rank_event (m : MeasurableSet V) : ‖ρ.event V‖ = ρ.spectrum.real V := (cuts ρ m).rank_eq
theorem event_compl (m : MeasurableSet V) : ρ.event Vᶜ = ρ 1 - ρ.event V := (cuts ρ m.compl).unique (cuts ρ m).compl
@[simp] theorem event_empty : ρ.event ∅ = 0 := by simpa using ρ.rank_event .empty
@[simp] theorem event_univ : ρ.event univ = ρ 1 := by simpa using ρ.event_compl .empty

theorem event_add (m : MeasurableSet V) (n : MeasurableSet W) (d : Disjoint V W) : ρ.event V + ρ.event W = ρ.event (V ∪ W) :=
  ((cuts ρ m).add (cuts ρ n) d).unique (cuts ρ (m.union n))

theorem event_mul (m : MeasurableSet V) (n : MeasurableSet W) : ρ.event V * ρ.event W = ρ.event (V ∩ W) := by
  have a := ρ.event_add (m.inter n) (m.diff n) (by grind)
  have b := ρ.event_add (m.inter n) (n.diff m) (by grind)
  rw [inter_union_sdiff] at a
  rw [show V ∩ W ∪ W \ V = W by grind] at b
  rw [← b, mul_add, (cuts ρ (n.diff m)).mul (cuts ρ m) (by grind), ← a, add_mul, (cuts ρ (m.inter n)).mul (cuts ρ (m.diff n)) (by grind)]
  simp [(cuts ρ (m.inter n)).idem]

theorem event_congr (m : MeasurableSet V) (n : MeasurableSet W) (e : ∀ᵐ x ∂ρ.spectrum, x ∈ V ↔ x ∈ W) : ρ.event V = ρ.event W :=
  (cuts ρ m).unique ((cuts ρ n).congr m e)

theorem smul_event (m : MeasurableSet V) (g : 𝔖) : g • ρ.event V = (g • ρ).event V := by
  obtain ⟨ρ', ρ'', d, d', e, s, t, -⟩ := (cuts ρ m).exists_isSummandQuotient apart_unit apart_unit
  have k {τ f} (m : Maps τ ρ f) : Maps (g • τ) (g • ρ) (g • f) := let ⟨z, e⟩ := m.exists_frame
    ⟨by simp [smul_apply, ← smul_mul', m.left], g • z, fun a p => by simp [smul_apply, ← smul_mul', e _ (by simpa using p.smul g⁻¹)]⟩
  rw [eq_of_isEvent ((g • ρ).isEvent_event m) (k d.sub) (k d'.sub) (by simp [smul_apply, ← d.add]) (by simp [s, m]) (by simp [t, m]), e]

theorem event_apart (m : MeasurableSet V) (p : ρ ⫫ z) : ρ.event V ⫫ z := p.of fun g e => by rw [smul_event m, e]
theorem commute_event (m : MeasurableSet V) (p : a ⫫ ρ) : Commute (ρ.event V) (ρ a) := ((cuts ρ m).comm a).symm

theorem exists_event (m : MeasurableSet V) (p : ρ ⫫ z) : ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ.IsSummandQuotient ρ'' ρ' ∧ ρ' 1 = ρ.event V ∧
    ρ'.spectrum = ρ.spectrum.restrict V ∧ ρ''.spectrum = ρ.spectrum.restrict Vᶜ ∧ ρ' ⫫ z ∧ ρ'' ⫫ z := (cuts ρ m).exists_isSummandQuotient p (event_apart m p)

theorem Maps.mul_event (h : ρ.Maps τ f) (m : MeasurableSet V) : f * ρ.event V = τ.event V * f := (cuts ρ m).natural (cuts τ m) h

theorem event_comap {τ : Act R' K} {φ : R →ᵣ R'} (e : ∀ a, a ⫫ z → ρ a = τ (φ a)) (m : MeasurableSet V) : ρ.event V = τ.event (RankType.comap φ ⁻¹' V) := by
  have c := (RankType.continuous_comap φ).measurable
  obtain ⟨τ', τ'', d, d', r, s, t, -⟩ := (cuts τ (c m)).exists_isSummandQuotient apart_unit apart_unit
  have k {σ f} (m : Maps σ τ f) : Maps (σ.comp φ.toAct) ρ f := let ⟨w, h⟩ := m.exists_frame
    .of (z, w) (by simp [e, m.left]) fun a p => e a (apart_prod.1 p).1 ▸ h _ (φ.apart (apart_prod.1 p).2)
  have u (σ : Act R' K) := spectrum_eq_map (ρ := σ) (τ := σ.comp φ.toAct) (φ := φ) (z := ()) fun _ _ => rfl
  rw [eq_of_isEvent (ρ.isEvent_event m) (k d.sub) (k d'.sub) (by simp [e, d.add]) (by simp [u, s, m, c, c m]) (by simp [u, t, m, c, c m]), r]

theorem act_event (σ : Act K K') (p : ρ ⫫ σ) (m : MeasurableSet V) : σ (ρ.event V) = (σ.comp ρ).event V := by
  obtain ⟨ρ', ρ'', d, d', e, s, t, -⟩ := (cuts ρ m).exists_isSummandQuotient apart_unit apart_unit
  have u (τ : Act R K) := spectrum_eq_of_rank (ρ := τ) (τ := σ.comp τ) (z := ()) (norm_nonneg (σ 1)) fun _ _ => rank_act σ _
  rw [eq_of_isEvent ((σ.comp ρ).isEvent_event m) (d.sub.push σ) (d'.sub.push σ) (d.push σ).add (by simp [u, s, m]) (by simp [u, t, m]), e]

theorem map_event (j : K →ᵣ K') (m : MeasurableSet V) : j (ρ.event V) = (j.toAct.comp ρ).event V := act_event j.toAct (by apart) m

end Act
end QuaternionForms
