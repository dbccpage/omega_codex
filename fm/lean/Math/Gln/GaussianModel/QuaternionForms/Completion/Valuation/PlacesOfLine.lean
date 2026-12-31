import Gln.GaussianModel.QuaternionForms.Completion.Valuation.SeriesCorank
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Proportional

noncomputable section
namespace QuaternionForms.Global.Orders
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open scoped ENNReal PowerSeries
variable {L : Type} [CField L] {T : Line L} {V : Set (RankType (Entire L))} {a : Entire L} {r : ℝ}

theorem exists_pt {R : Type} [NRing R] (τ : RankType R) : ∃ x : Pt R, ∀ a, rks 0 (x a) = τ.rank a := by
  obtain ⟨E, _, z, rfl⟩ := τ.exists_eq_type
  obtain ⟨Q⟩ := nonempty_puiseux E
  exact ⟨((series Q).comp ((Series.constHom Unit E).comp z)).pt, fun a => (Pt.rks_pt _).trans ((rks_series Q (.C (z a))).trans (by simp))⟩

structure Spread (e : T.Parts) where
  μ : Set (RankType (Entire L)) → Measure (Pt (Entire L))
  order {a : Entire L} {V : Set _} : a ⫫ T.act → MeasurableSet V → e.order a V = ∫⁻ x, x.len a ∂μ V
  add {V W : Set _} : MeasurableSet V → MeasurableSet W → Disjoint V W → μ (V ∪ W) = μ V + μ W
  isometry (a : Entire L) {V : Set _} : MeasurableSet V → μ V {x | x.len a = 0} = .ofReal T.unit * T.fibre.spectrum.restrict V {τ | τ.rank a = 1}
  unit {V : Set _} : MeasurableSet V → ∀ᵐ x ∂μ V, ∀ a, (∀ τ ∈ V, τ.rank a = 1) → x.len a = 0

theorem gauge_img_eq_of_idempotent {B : Type} [Ring B] (G : Gauge Bᵐᵒᵖ) {e f : B} (i : e * e = e) (c : Commute e f) : G (img e) (img f) = G ⊤ (img (f * e + (1 - e))) := by
  rw [G.img_left]; congr 1
  refine le_antisymm (fun g m => ?_) (img_le.2 (mem_img.2 ⟨e, by simp [mul_add, mul_sub, c.left_comm, i]⟩))
  obtain ⟨h, q⟩ := mem_img.1 m
  have j (x) : e * (e * x) = e * x := by rw [← mul_assoc, i]
  exact mem_img.2 ⟨e * h + (1 - e) * g, by simp [mul_add, add_mul, sub_mul, mul_sub, mul_assoc, j, ← c.left_comm, ← q]⟩

theorem nonempty_spread (e : T.Parts) : Nonempty (Spread e) := by
  obtain ⟨Q⟩ := nonempty_puiseux (Const L)
  have ex (V) (m : MeasurableSet V) : ∃ ρ : Act (Entire L) (𝒪 Q.carrier), ∃ z : Frame, ∀ a, a ⫫ z → ρ a = series Q (T.act a * e V) := by
    obtain ⟨τ, _, d, o, -⟩ := Act.exists_isSummandQuotient_idem (ρ := T.act) (e := e V) (z := T.act) (w := ()) (by simp [e.mul m m]) (by simp) (by simp)
      (fun a p => ⟨_, (e.commute V p).symm⟩) apart_unit apart_unit
    obtain ⟨z, l⟩ := exists_frame (T.act, τ)
    exact ⟨(series Q).toAct.comp τ, z, fun a p => have p := apart_prod.1 (l.of_frame p); congrArg (series Q) (o ▸ d.sub_apply p.1 p.2)⟩
  choose! ρ z h using ex
  have one {V} (m : MeasurableSet V) : ρ V 1 = series Q (e V) := by simpa using h V m 1 one_apart
  have fib (V) (m : MeasurableSet V) : ∃ (τ : Act (Entire L) (Const L)) (w : Frame), τ.spectrum = T.fibre.spectrum.restrict V ∧
      ∀ a, a ⫫ w → a ⫫ τ ∧ a ⫫ ρ V ∧ rks 0 (ρ V a : Q.carrier) = ‖τ a‖ ∧ rks 0 ((ρ V).pad a : Q.carrier) = ‖τ.pad a‖ := by
    obtain ⟨τ, _, d, -, o, s, -⟩ := T.fibre.exists_event m apart_unit
    obtain ⟨w, l⟩ := exists_frame (T.fibre, τ, ρ V, z V)
    refine ⟨τ, w, s, fun a p => ?_⟩
    obtain ⟨p, q, r, s⟩ : a ⫫ T.fibre ∧ a ⫫ τ ∧ a ⫫ ρ V ∧ a ⫫ z V := by simpa using l.of_frame p
    simp only [Act.pad, h V m a s, one m, d.sub_apply p q, o]
    rw [← map_one (series Q), ← map_sub, ← map_add, rks_series, rks_series]
    simp [q, r, e.constantCoeff m]
  refine ⟨fun V => ENNReal.ofReal T.unit • (ρ V).measure, fun {a V} p m => ?_, fun {V W} m n d => ?_, fun a V m => ?_, fun {V} m => ?_⟩
  · obtain ⟨g, f, q⟩ := p.exists_away (ρ V, z V)
    rw [apart_prod] at q
    have := Act.len_pad q.1
    simp only [Pt.len_smul] at this
    rw [lintegral_smul_measure, ← this, Line.Parts.order, gauge_img_eq_of_idempotent _ (by simp [e.mul m m]) (e.commute V p), corank_eq_len_series Q, ← len_smul g, ← 𝒪.coe_smul,
      ← map_smul]
    simp [Act.pad, h V m _ q.2, one m, smul_sub, e.smul V f, Act.smul_eq_iff.1 f]
  · have u := m.union n
    have maps {V W} (m : MeasurableSet V) (n : MeasurableSet W) : (ρ V).Maps (ρ W) (series Q (e (V ∩ W))) :=
      .of (z V, z W, T.act) (by rw [one n, ← map_mul, e.mul n (m.inter n)]; congr 2; grind) fun a p => by
        simp only [apart_prod] at p
        rw [h V m a p.1, h W n a p.2.1, ← map_mul, ← map_mul, (e.commute _ p.2.2).left_comm, mul_assoc, e.mul n (m.inter n), e.mul (m.inter n) m]
        congr 3; grind
    rw [← smul_add, Act.IsSummandQuotient.measure (ρ' := ρ V) (ρ'' := ρ W)]
    exact ⟨by rw [one m, one n, one u, ← map_add, e.add m n d], by simpa [one m, inter_eq_left.2] using maps m u, by simpa [one n, inter_eq_right.2] using maps u n⟩
  · obtain ⟨τ, w, s, k⟩ := fib V m
    replace k n := k (standardTensorPower w n a) (by simp)
    have := tendsto_nhds_unique ((Act.tendsto_rks_pow_const (isPow_tensorPower w · a) (fun n => (k n).2.1) le_rfl).congr fun n => (k n).2.2.1)
      (Act.tendsto_rank_pow (isPow_tensorPower w · a) fun n => (k n).1)
    rw [← s, ← (measureReal_eq_measureReal_iff).1 this]; rfl
  · obtain ⟨τ, w, s, k⟩ := fib V m
    refine Measure.ae_smul_measure ((ρ V).ae_mem_support.mono fun x mem a u => ?_) _
    obtain ⟨g, p⟩ := exists_apart_copy a w
    obtain ⟨p, q, -, r⟩ := k _ p
    rw [← x.len_smul g, ← Pt.len_hom, 𝒪.len_eq_zero]
    refine Act.isUnit_of_support mem q ?_
    rw [← 𝒪.len_eq_zero, len_eq_zero_iff, r, ← isUnit_iff_rank, Act.isUnit_pad_iff p, s]
    refine (ae_restrict_mem m).mono fun τ mem => ?_
    obtain ⟨E, _, y, rfl⟩ := τ.exists_eq_type
    simpa using u _ mem

namespace Spread
variable {e : T.Parts} (S : Spread e)

theorem mass (m : MeasurableSet V) : S.μ V univ = .ofReal T.unit * T.fibre.spectrum V := by
  have (τ : RankType (Entire L)) : τ.rank 1 = 1 := by obtain ⟨E, _, y, rfl⟩ := τ.exists_eq_type; simp
  simpa [this] using S.isometry 1 m

theorem inter_add_diff {W} (m : MeasurableSet V) (n : MeasurableSet W) : S.μ V = S.μ (V ∩ W) + S.μ (V \ W) := by
  simpa using S.add (m.inter n) (m.diff n) (by grind)

theorem ae_rks_le (m : MeasurableSet V) (p : 0 ≤ r) (h : ∀ τ ∈ V, τ.rank a < r) : ∀ᵐ x : Pt (Entire L) ∂S.μ V, rks 0 (x a) ≤ r := by
  obtain l | l := le_total 1 r
  · exact .of_forall fun _ => (rks_le_one ..).trans l
  obtain ⟨b, k⟩ := Pt.exists_lowest a p l
  have : {τ : RankType (Entire L) | τ.rank b = 1} ∩ V = ∅ := eq_empty_of_forall_notMem fun τ ⟨o, mem⟩ => by
    obtain ⟨x, q⟩ := exists_pt τ
    have := k x 0 le_rfl; have := h τ mem; grind
  refine measure_mono_null (t := {x | x.len b = 0}) (fun x (n : ¬_ ≤ r) => len_eq_zero.2 ?_) (by simp [S.isometry b m, Measure.restrict_apply' m, this])
  simp [k x 0 le_rfl, le_of_not_ge n]

theorem ae_above (c : IsCompact V) : ∀ᵐ x ∂S.μ V, ∃ τ ∈ V, Above x τ := by
  refine (S.unit c.measurableSet).mono fun x u => by_contra fun n => ?_
  suffices ∃ b, x.len b ≠ 0 ∧ ∀ τ ∈ V, τ.rank b = 1 from let ⟨b, h, k⟩ := this; h (u b k)
  choose y q using exists_pt (R := Entire L)
  refine c.induction_on ⟨0, by simp⟩ (fun _ _ s ⟨b, h, k⟩ => ⟨b, h, fun τ m => k τ (s m)⟩) (fun U W ⟨a, h, k⟩ ⟨b, h', k'⟩ => ?_) fun τ m => ?_
  · obtain ⟨d, r⟩ := exists_meet a b
    simp only [← q, ← len_eq_zero] at k k' ⊢
    exact ⟨d, (r x).2.2 h h', fun τ m => m.elim (fun m => by simpa [k τ m] using (r (y τ)).1) fun m => by simpa [k' τ m] using (r (y τ)).2.1⟩
  · obtain ⟨a, l⟩ : ∃ a, rks 0 (x a) < τ.rank a := by simpa [Above] using (fun h => n ⟨τ, m, h⟩ : ¬Above x τ)
    obtain ⟨r, l, l'⟩ := exists_between l
    obtain ⟨b, k⟩ := Pt.exists_lowest a ((rks_nonneg ..).trans l.le) (l'.le.trans (by simp))
    refine ⟨_, nhdsWithin_le_nhds ((RankType.continuous_rank a).continuousAt.eventually_const_lt l'), b, ?_, fun τ (h : r < _) => ?_⟩
    · rw [Ne, len_eq_zero, k x 0 le_rfl]; grind
    · rw [← q, k _ 0 le_rfl, q]; grind

end Spread
end QuaternionForms.Global.Orders
