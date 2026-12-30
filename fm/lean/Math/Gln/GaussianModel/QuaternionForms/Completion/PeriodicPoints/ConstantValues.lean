import Gln.GaussianModel.QuaternionForms.Completion.PeriodicPoints.Finiteness
import Gln.GaussianModel.QuaternionForms.Completion.PeriodicPoints.Nilpotent
import Gln.GaussianModel.QuaternionForms.Completion.PeriodicPoints.Roots
import Gln.GaussianModel.QuaternionForms.Completion.Basic

noncomputable section
namespace QuaternionForms.Periods
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Global Pointwise
open GaussianFoundations (Flow)
open PowerSeries (X C constantCoeff)
open scoped ENNReal PowerSeries
variable {L E : Type} [CField L] [OpField E] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {e : Const L →ᵣ E} {Γ : Ideals α} {Θ : Set Z}

theorem rank_sub_le (y : Var e) (a b) : ‖y a - y b‖ ≤ ‖(a : L) - b‖ := by simpa using y.hom.tp.rank_le (a - b)

section
variable (T : Chart Γ κ (α.periodic Θ)) (h : IsClasses Θ)
include h T

theorem exists_compact {y : Var e} (m : y.hom.tp ∈ α.periodic Θ) : ∃ K : Set Z, IsCompact K ∧ ∀ σ, ∃ θ ∈ K, α.move σ y = α.move θ y := by
  obtain ⟨V, k, n⟩ := exists_compact_mem_nhds (1 : Z)
  obtain ⟨s, net⟩ := exists_net T h n (α.move · y) (h.type_action_mem_periodic m)
  exact ⟨V * s, k.mul s.finite_toSet.isCompact, fun σ => let ⟨θ, i, τ, m, q⟩ := net σ; ⟨_, mul_mem_mul m i, by simpa using q⟩⟩

theorem frequently_return {I : Type} [Finite I] (y : I → Var e) (m : ∀ i, (y i).hom.tp ∈ α.periodic Θ) {V} (n : V ∈ 𝓝 (1 : Z)) :
    ∃ᶠ t in atTop, ∀ i, ∃ σ ∈ V, α.move (Z.real t) (y i) = α.move σ (y i) := by
  choose K k θ mem eq using fun i => exists_compact T h (m i)
  obtain ⟨x, -, φ, mono, lim⟩ := (isCompact_univ_pi k).tendsto_subseq (x := fun n i => θ i (Z.real n)) fun _ _ _ => mem ..
  have : ∀ᶠ p in 𝓝 (x, x), ∀ i, (p.1 i)⁻¹ * p.2 i ∈ V := eventually_all.2 fun i =>
    Continuous.tendsto' (f := fun p : (I → Z) × (I → Z) => (p.1 i)⁻¹ * p.2 i) (by fun_prop) _ _ (by simp) n
  obtain ⟨a, this⟩ := (lim.eventually this.curry_nhds).exists
  refine (tendsto_atTop_add_const_right _ (-φ a : ℝ) (tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop)).frequently
    ((lim.eventually this).mono fun b m i => ⟨_, m i, ?_⟩).frequently
  have back := congrArg (α.move (θ i (Z.real (φ a)))⁻¹) (eq i (Z.real (φ a)))
  simp only [move_move, inv_mul_cancel, move_one, comp_apply] at back ⊢
  nth_rw 1 [← back]
  rw [← move_move _ (θ i _), ← eq, move_move, move_move, Z.real_comm, mul_assoc, ← Z.real_add]; simp

variable [AlgClosed (Const L)]

theorem mem_range_of_large (large : ∀ (K : Type) [OpField K] (ψ : E →ᵣ K) (x : Var (ψ.comp e)), x.hom.tp ∈ α.periodic Θ → ∃ y : Var e, ∀ a, x a = ψ (y a))
    {z : Var e} (per : z.hom.tp ∈ α.periodic Θ) (a : Entire L) : z a ∈ range e := by
  obtain ⟨χ, j⟩ := exists_joins_id T.toLine e
  obtain ⟨w, hw⟩ := j.fibre_x
  wlog fresh : a ⫫ (fibre χ, w) generalizing a
  · obtain ⟨g, p⟩ := exists_apart_copy a (fibre χ, w)
    obtain ⟨q, eq⟩ := this _ p
    exact ⟨g⁻¹ • q, by simp [eq]⟩
  have closed : IsClosed (range e) := e.toOpHom.isometry.isClosedEmbedding.isClosed_range
  let O := RankType.comap (Ext.x e).hom ⁻¹' α.periodic Θ
  have cl : IsClosed O := (isClosed_periodic h.compact).preimage (by fun_prop)
  have ex (τ : O) : ∃ y : Var e, y.hom.tp ∈ α.periodic Θ ∧ ∀ a u, τ.1.rank (Ext.x e a - Ext.j e u) = ‖y a - u‖ := by
    obtain ⟨τ, m⟩ := τ
    obtain ⟨K, _, ψ, rfl⟩ := τ.exists_eq_type
    obtain ⟨y, eq⟩ := large K (ψ.comp (Ext.j e)) ((Ext.x e).map ψ _ fun _ => rfl) m
    have this a u : ψ.tp.rank (Ext.x e a - Ext.j e u) = ‖y a - u‖ := by rw [← (ψ.comp (Ext.j e)).rank_map, map_sub, ← eq]; exact congrArg norm (map_sub ψ ..)
    exact ⟨y, by convert mem_preimage.1 m; ext a; simpa using (this a 0).symm, this⟩
  choose y mem value using ex
  classical
  let b τ := if m : τ ∈ O then y ⟨τ, m⟩ a else 0
  have dist {τ} (m : τ ∈ O) (u) : ‖b τ - u‖ = τ.rank (Ext.x e a - Ext.j e u) := by simp [b, m, ← value]
  have cont : ContinuousOn b O := fun τ m => tendsto_iff_norm_sub_tendsto_zero.2 <| tendsto_nhdsWithin_congr (fun _ m => (dist m _).symm)
    (tendsto_nhdsWithin_of_tendsto_nhds ((RankType.continuous_rank _).tendsto' _ _ (by simp [← dist m])))
  have comp := (cl.isCompact.image_of_continuousOn cont).insert 0
  have into τ : b τ ∈ insert 0 (b '' O) := (em (τ ∈ O)).symm.imp (by simp +contextual [b]) (mem_image_of_mem b)
  let u : Label E (RankType (Ext e)) := ⟨fun W => if MeasurableSet W then (fibre χ).event W else 0, (fibre χ).spectrum,
    fun m n => by simp [m, n, Act.event_mul], fun m => by simp [m, Act.event_compl, j.one], fun m => by simp [m, Act.rank_event], by simp +contextual⟩
  have event {W} (m : MeasurableSet W) : u W = (fibre χ).event W := ite_eq_left_iff.2 (absurd m)
  have int : u.Integrand b := by
    constructor
    · borelize E
      refine stronglyMeasurable_iff_measurable_separable.2 ⟨?_, comp.isSeparable.mono (range_subset_iff.2 into)⟩
      convert cont.measurable_piecewise (continuousOn_const (c := 0)) cl.measurableSet
      ext τ; by_cases m : τ ∈ O <;> simp [b, m]
    · refine (Apart.of (Apart.of (apart_prod.1 fresh).1 fun g eq => funext fun τ => ?_).symm fun g eq => Label.ext fun W m => ?_).symm
      · by_cases m : τ ∈ O <;> simp [b, m, -map_smul, ← map_smul, eq]
      · rw [Label.smul_apply, event m, Act.smul_event m, eq]
  have thin {ε : ℝ} (o : 0 < ε) : {σ | ‖α σ a - a‖ < ε} ∈ 𝓝 (1 : Z) := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa)
  have close {V ε τ} {z : Var e} (per : z.hom.tp ∈ α.periodic Θ) (s : V ⊆ {σ | ‖α σ a - a‖ < ε}) (m : τ ∈ near α V (Ext.x e).hom (up z).hom) :
      ‖b τ - z a‖ < ε := by
    obtain ⟨σ, -, eq⟩ := comap_of_near m
    have i : τ ∈ O := mem_preimage.2 (eq ▸ h.type_action_mem_periodic per σ)
    obtain ⟨σ, m, eq⟩ := m
    exact norm_sub_eq_zero_iff.1 ((dist i _).trans (eq a)) ▸ (rank_sub_le z _ _).trans_lt (s m)
  suffices u.directIntegral₂ b ∈ range e by
    refine closed.closure_subset (Metric.mem_closure_iff.2 fun ε o => ?_)
    obtain ⟨V, ⟨n, k⟩, s⟩ := (compact_basis_nhds _).mem_iff.1 (thin o)
    obtain ⟨δ, p, mass⟩ := exists_mass T h n k
    obtain ⟨τ, m, i⟩ := ((frequently_ae_mem_iff.2 (ENNReal.toReal_pos_iff.1 (p.trans_le (mass z j per))).1.ne').and_eventually
      (ae_mem_range e.toOpHom int comp into this)).exists
    exact ⟨_, i, by simpa [dist_eq_norm'] using close per s m⟩
  refine closed.closure_subset (Metric.mem_closure_range_iff.2 fun ε o => ?_)
  obtain ⟨ε, o, five⟩ := exists_pos_mul_lt o 4
  obtain ⟨U, n, contr⟩ := exists_contracts j a o
  obtain ⟨V, ⟨n, k⟩, sub⟩ := (compact_basis_nhds _).mem_iff.1 (inter_mem n (thin o))
  obtain ⟨sub, small⟩ := subset_inter_iff.1 sub
  obtain ⟨s, net⟩ := exists_net T h n y mem
  obtain ⟨δ, p, tiny⟩ := exists_pos_mul_lt o s.card
  obtain ⟨t, ret, contr⟩ := ((frequently_return T h (fun i : s => y i) (mem ·) n).and_eventually
    (s.eventually_all.2 fun i _ => contr (y i) (h.type_action_mem_periodic (mem i)) δ p)).exists
  let x := u.directIntegral₂ b - fibre χ (Ext.x e (α.ent (Z.real t) a))
  let N i := near α V (Ext.x e).hom (up (y i)).hom
  have piece {i W} (l : i ∈ s) (sub' : W ⊆ N i) (m : MeasurableSet W) : ‖u W * x‖ ≤ 3 * ε * u.law.real W + δ := by
    have h₁ := (int.sub (Label.integrand_const (int.apart.apply i.1))).norm_mul_directIntegral m
    rw [int.directIntegral_sub (Label.integrand_const (int.apart.apply i.1)), Label.directIntegral_const (int.apart.apply i.1), show b i = y i a by simp [b]] at h₁
    replace h₁ := h₁.trans_le ((le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (f := fun t => ‖b t - y i a‖) (C := ε) (measure_lt_top u.law W)
      fun τ m => by simpa using (close (mem i) small (sub' m)).le))
    have h₂ : ‖u W * (y i a - y i (α.ent (Z.real t) a))‖ ≤ u.law.real W * ε := by
      obtain ⟨σ, v, eq⟩ := ret ⟨i, l⟩
      have := (apart_prod.1 fresh).1.symm
      rw [Apart.rank_mul (event m ▸ Act.event_apart m (sub_apart ((y i).hom.apart this.symm) ((y i).hom.apart (NHom.apart _ this.symm))).symm), u.rank m, show y i (α.ent _ a) = y i (α.ent σ a) from congr($eq a)]
      rw [norm_sub_rev]; gcongr; exact (rank_sub_le ..).trans (le_of_lt (small v))
    have h₃ := contr i l W (sub'.trans fun _ => Exists.imp fun _ => And.imp_left (@sub _)) m
    rw [← event m, map_sub, ← norm_neg, ← mul_neg, neg_sub, show fibre χ (up (y i) (α.ent _ a)) = y i (α.ent _ a) from
      Act.Agrees.apply_hom (φ := Ext.j e) (agrees_iff.2 j.fibre_j) (NHom.apart _ (NHom.apart _ (apart_prod.1 fresh).1)) (by apart)] at h₃
    have := norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃
    simp only [← mul_add, sub_add_sub_cancel] at this
    exact this.trans_eq (by dsimp only [u]; ring)
  have all (r) (l : r ⊆ s) : ∀ W ⊆ ⋃ i ∈ r, N i, MeasurableSet W → ‖u W * x‖ ≤ 3 * ε * u.law.real W + r.card * δ := by
    induction r using Finset.induction with
    | empty => simp
    | insert i r new ih =>
      intro W sub m
      have n : MeasurableSet (N i) := (isClosed_near k ..).measurableSet
      have := norm_add_le_of_le (piece (l (by simp)) inter_subset_right (m.inter n))
        (ih ((Finset.subset_insert ..).trans l) _ (sdiff_le_iff.2 (by simpa using sub)) (m.diff n))
      rw [← add_mul, u.add (m.inter n) (m.diff n) disjoint_inf_sdiff, inter_union_sdiff] at this
      exact this.trans_eq (by rw [← measureReal_inter_add_sdiff (s := W) n, Finset.card_insert_of_notMem new]; push_cast; ring)
  replace all := all s le_rfl O (fun τ m => let ⟨i, l, σ, v, eq⟩ := net ⟨τ, m⟩
    mem_biUnion l ⟨σ, v, fun a => (value ⟨τ, m⟩ ..).trans (by simp [eq])⟩) cl.measurableSet
  have out : u O * u.directIntegral₂ b = u.directIntegral₂ b := by
    have := int.norm_mul_directIntegral cl.measurableSet.compl
    rwa [setIntegral_eq_zero_of_forall_eq_zero (by simp +contextual [b]), u.compl cl.measurableSet, one_sub_mul, norm_sub_eq_zero_iff, eq_comm] at this
  refine ⟨T.fibre.event (α.periodic Θ) * T.fibre (α.ent (Z.real t) a), ?_⟩
  have m := (isClosed_periodic (α := α) h.compact).measurableSet
  rw [map_mul, ← hw _ (NHom.apart _ (apart_prod.1 fresh).2), Act.map_event e m, Act.event_comap (τ := fibre χ) (φ := (Ext.x e).hom) (fun a p => (hw a p).symm) m,
    ← event cl.measurableSet, ← out, dist_eq_norm, ← mul_sub]
  nlinarith [(u.rank cl.measurableSet).ge.trans (rank_le_one _)]

theorem mem_range {z : Var e} (m : z.hom.tp ∈ α.periodic Θ) (a : Entire L) : z a ∈ range e := by
  obtain ⟨K, _, φ, l⟩ := exists_large T h e
  exact (mem_range_of_large T h l (z := z.map φ (φ.comp e)) (by convert m using 1; ext; exact φ.rank_map _) a).imp fun _ k => φ.toOpHom.injective k

end

def point (z : Special L E) : Var z.const.toNHom := ⟨z.hom, fun q => (z.const_apply q).symm⟩

theorem mem_periods {z : Special L E} {σ} : σ ∈ α.periods z ↔ α.move σ (point z) = point z := by
  refine ⟨fun h => Var.ext fun a => h a, fun h a => ?_⟩
  have : z.comp (α σ) (fun _ h => (α.const σ h).symm ▸ z.finite.const_mem h) = z :=
    Special.ext_entire fun a m => (Special.comp_apply ..).trans congr($h (.mk a m))
  simpa using congr($this a)

theorem type_mem_periodic_of_mem_periods {z : Special L E} {θ} (m : θ ∈ Θ) (p : θ ∈ α.periods z) : z.tp ∈ α.periodic Θ :=
  ⟨θ, m, fun a => show ‖z.hom _‖ = 0 by rw [map_sub]; simp [p a]⟩

end QuaternionForms.Periods

namespace QuaternionForms.GlobalCurve
open GaussianFoundations.Laurent Set MeasureTheory Global Periods
variable {L E : Type} [CField L] [OpField E] {Z : GaussianFoundations.Flow} {α : Translations L Z} {κ : Measure Z} (G : GlobalCurve α κ)
include G

theorem exists_place [AlgClosed (Const L)] {z : Special L E} (h : α.periods z ≠ ⊥) : ∃ o : α.Place, o.z.map z.const = z := by
  obtain ⟨θ, p, n⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left h
  obtain ⟨Θ, s, h⟩ := exists_isClasses (isCompact_singleton (x := θ)) n.symm
  obtain ⟨T⟩ := G.chart h
  have m := type_mem_periodic_of_mem_periods (s rfl) p
  obtain ⟨y, e⟩ := z.exists_map_eq z.const fun a i => Periods.mem_range T h (z := point z) m (.mk a i)
  have value a : z.const (y a) = z a := (Special.map_apply ..).symm.trans congr($e a)
  have same : α.periods y = α.periods z := by ext; simp only [Translations.mem_periods, ← value, z.const.injective.eq_iff]
  refine ⟨⟨y, fun q => z.const.injective ((value q).trans (z.const_apply q).symm), same ▸ ⟨?_, ?_⟩⟩, e⟩
  · convert isClosed_iInter fun a : Entire L => isClosed_eq (z.continuousOn.comp_continuous (α.continuous a) fun σ => z.coe_entire_mem (α.ent σ a))
      (continuous_const (y := z a))
    exact Set.ext fun σ => mem_periods.trans ⟨fun h => mem_iInter.2 fun a => congr($h a), fun h => Var.ext (mem_iInter.1 h)⟩
  obtain ⟨K, k, all⟩ := Periods.exists_compact T h (y := point z) m
  obtain ⟨t, l⟩ := k.bddAbove_image Z.continuous_pos.continuousOn
  obtain ⟨σ, i, e⟩ := all (Z.real (t + 1))
  exact ⟨σ⁻¹ * Z.real (t + 1), mem_periods.2 (by simpa using congrArg (α.move σ⁻¹) e), by simp; linarith [l (mem_image_of_mem _ i)]⟩

theorem finite_orbits {C : Set Z} (h : IsClasses C) : ∃ s : Finset α.Place, ∀ o : α.Place, (∃ θ ∈ C, θ ∈ o.D) → ∃ σ : Z, σ • o ∈ s := by
  obtain ⟨T⟩ := G.chart h
  obtain ⟨s, net⟩ := exists_net T h Filter.univ_mem (fun o : {o : α.Place // ∃ θ ∈ C, θ ∈ o.D} => o.1.var) fun ⟨_, _, m, p⟩ => type_mem_periodic_of_mem_periods m p
  refine ⟨s.map (.subtype _), fun o m => ?_⟩
  obtain ⟨j, i, σ, -, e⟩ := net ⟨o, m⟩
  have : o.z = (σ • j.1).z := Special.ext_entire fun a m => Eq.trans congr($e (.mk a m)) (j.1.smul_apply a).symm
  exact ⟨σ⁻¹, Finset.mem_map.2 ⟨j, i, eq_inv_smul_iff.2 (Translations.Place.ext fun a => congr($(this.symm) a))⟩⟩

end QuaternionForms.GlobalCurve
