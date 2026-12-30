import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Orbit
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.PlacesOfLine
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Lemmas

noncomputable section
namespace QuaternionForms.Global.Orders
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Translations
open GaussianFoundations (Flow)
open scoped ENNReal
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {Γ : Ideals α} {κ : Measure Z} {Ω V : Set (RankType (Entire L))} {T : Chart Γ κ Ω}
  {e : T.Parts} (S : Spread e) {o : α.Place} {P : Profile Z} {y : Pt (Entire L)} {U : Set Z}

theorem ae_forall {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → Z → Prop} (c : ∀ x, IsClosed {σ | p x σ}) (h : ∀ σ, ∀ᵐ x ∂μ, p x σ) :
    ∀ᵐ x ∂μ, ∀ σ, p x σ :=
  (ae_all_iff.2 fun n => h (TopologicalSpace.denseSeq Z n)).mono fun x k σ => (TopologicalSpace.denseRange_denseSeq Z).induction_on σ (c x) k

theorem exists_measure_ne_zero (u : U ∈ 𝓝 1) : ∃ P : Profile Z, P.measure (orb o ⁻¹' (orb o '' U)) ≠ 0 := by
  obtain ⟨P, n, s⟩ := ((Profile.thin_ne_zero 1).and (Profile.thin_subset u)).exists
  refine ⟨P, fun z => ?_⟩
  simpa [z, (Profile.mass_pos.2 n).not_ge] using
    measure_mono_ae (s := univ) (t := orb o ⁻¹' (orb o '' U)) (P.ae_pos.mono fun σ p _ => mem_image_of_mem _ (s (Profile.mem_tsupport p)))

namespace Spread

theorem ae_finite (m : MeasurableSet V) {b} (p : b ⫫ T.act) (fin : SRk ⊤ (img (T.act b)) ≠ ∞) : ∀ᵐ x ∂S.μ V, x.len b < ∞ :=
  ae_lt_top (by fun_prop) ((S.order p m).symm.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top fin (SRk.mono_left le_top))))

theorem ae_above_of (m : MeasurableSet V) : ∀ᵐ x ∂S.μ V, ∃ τ ∈ V, Above x τ := by
  refine le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
  obtain ⟨K, s, c, l⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top T.fibre.spectrum V) (ε := ε / .ofReal T.unit) (by simpa using p.ne')
  rw [S.inter_add_diff m c.measurableSet, inter_eq_right.2 s, Measure.add_apply,
    mem_ae_iff.1 ((S.ae_above c).mono fun _ => Exists.imp fun _ h => And.intro (s h.1) h.2), zero_add]
  exact (measure_mono (subset_univ _)).trans ((S.mass (m.diff c.measurableSet)).trans_le (ENNReal.mul_le_of_le_div' l.le))

variable (o) in
def Carries (y : Pt (Entire L)) : Prop :=
  ∀ ⦃U⦄, MeasurableSet (orb o '' U) → ∀ᵐ x ∂S.μ (orb o '' U), ∃ σ ∈ U, ∃ c > 0, x = (tr α σ y).scale c

variable {S} in
theorem Carries.scale (h : S.Carries o y) {d : ℝ} (p : 0 < d) : S.Carries o (y.scale d) := fun _ m => (h m).mono fun _ ⟨σ, u, c, q, e⟩ =>
  ⟨σ, u, c / d, by positivity, by rwa [tr, Pt.comap_scale p, Pt.scale_scale (by positivity) p, div_mul_cancel₀ _ p.ne']⟩

variable (h : o.orbit ⊆ Ω)
include h

theorem jets (P : Profile Z) : (∀ f ∈ Γ.I P, ∀ V, MeasurableSet V → P.measure (orb o ⁻¹' V) ≤ ∫⁻ x, x.len (atPlace o f) ∂S.μ V) ∧
    ∀ ε > 0, ∃ f ∈ Γ.I P, ∫⁻ x, x.len (atPlace o f) ∂S.μ univ ≤ .ofReal (P.mass + ε) := by
  have const : Over (OpHom.id (Const L)) o.z.hom.toAct := fun _ _ => by simp
  have mem : o.z.tp ∈ Ω := h ⟨1, by simp [tp]⟩
  have supp : o.z.hom.toAct.spectrum.support ⊆ {o.z.tp} := Measure.support_subset_of_isClosed isClosed_singleton (by simp [Special.tp])
  have joint : Joint (fun a => (OpHom.id (Const L)).toNHom.series (T.act a)) o.z.hom.toAct (T.act.comp (atPlace o).toAct) :=
    let ⟨z, l⟩ := exists_frame T.act
    ⟨z, fun a p => ⟨by ext; simp, by simpa using T.const _ (by have := l.of_frame p; apart)⟩⟩
  refine ⟨fun f m V n => ?_, fun ε p => ?_⟩
  · obtain ⟨g, p⟩ := exists_apart_copy f T.act
    refine (T.jets_part e _ const (by simp) mem supp joint P n).ge.trans (le_trans ?_ ((S.order ((atPlace o).apart p) n).le.trans (by simp)))
    exact mul_le_mul' le_rfl (SRk.anti_right (img_le.2 (RIdeal.mem_push (T.act.comp (atPlace o).toAct) (Γ.smul_mem g m))))
  · obtain ⟨f, m, l⟩ := T.equation P p
    obtain ⟨g, p⟩ := exists_apart_copy f T.act
    refine ⟨f, m, le_trans ?_ (l _ const (by simp) (supp.trans (by simpa)) joint g (by apart))⟩
    simpa [Line.Parts.order, e.univ] using (S.order ((atPlace o).apart p) .univ).ge

theorem exists_equation (P : Profile Z) (m : MeasurableSet V) {ε : NNReal} (p : 0 < ε) :
    ∃ f ∈ Γ.I P, ∫⁻ x, x.len (atPlace o f) ∂S.μ V ≤ P.measure (orb o ⁻¹' V) + ε := by
  obtain ⟨f, mem, l⟩ := (S.jets h P).2 ε p
  rw [← union_compl_self V, S.add m m.compl disjoint_compl_right, lintegral_add_measure, ENNReal.ofReal_add (by simp) (by simp), ← P.measure_univ,
    ← measure_add_measure_compl ((continuous_orb o).measurable m), add_right_comm, ENNReal.ofReal_coe_nnreal] at l
  exact ⟨f, mem, ENNReal.le_of_add_le_add_right (measure_ne_top _ _) ((add_le_add le_rfl ((S.jets h P).1 f mem _ m.compl)).trans l)⟩

theorem lintegral_green (P : Profile Z) (m : MeasurableSet V) :
    AEMeasurable (green Γ o P) (S.μ V) ∧ ∫⁻ x, green Γ o P x ∂S.μ V = P.measure (orb o ⁻¹' V) := by
  obtain ⟨t, mem, l⟩ := S.exists_equation h P m one_pos
  obtain ⟨d, rfl, md, k⟩ := exists_seq Γ o mem
  have fin := ne_top_of_le_ne_top (by finiteness) l
  have eq := (ae_lt_top (by fun_prop) fin).mono fun x f => (k x).2 f.ne
  refine ⟨AEMeasurable.congr (by fun_prop) eq, le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_) ?_⟩
  · obtain ⟨f, mem, l⟩ := S.exists_equation h P m p
    exact (lintegral_mono fun _ => iInf₂_le f mem).trans l
  · rw [← lintegral_congr_ae eq, lintegral_iInf (fun _ => by fun_prop) (fun _ _ l x => (k x).1 l) fin]
    exact le_iInf fun n => (S.jets h P).1 _ (md n) V m

theorem neBot (m : MeasurableSet (orb o '' U)) (u : U ∈ 𝓝 1) : (ae (S.μ (orb o '' U))).NeBot :=
  let ⟨P, n⟩ := exists_measure_ne_zero (o := o) u
  ae_neBot.2 fun z => n (by rw [← (S.lintegral_green h P m).2, z, lintegral_zero_measure])

theorem exists_carries : ∃ y, S.Carries o y ∧ Above y o.z.tp ∧ ∀ θ ∈ o.D, ∃ c > 0, tr α θ y = y.scale c := by
  obtain ⟨b, p, fin, sing⟩ : ∃ b, b ⫫ T.act ∧ SRk ⊤ (img (T.act b)) ≠ ∞ ∧ ∀ σ, (orb o σ).rank b < 1 / 2 := by
    obtain ⟨θ, m, p⟩ := Cocompact.exists_pos (D := o.D)
    obtain ⟨a, u, l⟩ := exists_singular α (Z.isCompact_preimage_pos (isCompact_singleton (x := Z.pos θ))) (by simpa using p.ne) (ε := 1 / 4) (by simp)
    obtain ⟨g, q⟩ := exists_apart_copy a T.act
    obtain ⟨b, r, near, fin⟩ := T.finite (by simpa) q (ε := 1 / 4) (by simp)
    refine ⟨b, r, fin, fun σ => ?_⟩
    have k : (orb o σ).rank (g • a) ≤ 1 / 4 := by
      simpa using l (orb o σ) ⟨σ * θ * σ⁻¹, by simp, fun a => by
        simp only [orb, RankType.rank_comap, Special.tp, RankType.rank_type_hom, map_sub]; simp [mul_apply, o.mem_D.1 m]⟩
    linarith [(abs_le.1 ((orb o σ).abs_rank_sub_le (g • a) b)).1]
  let Good (x) := Above x o.z.tp ∧ (∀ σ, x.len (α.ent σ b) ≠ 0) ∧ ∃ σ, x.len (α.ent σ b) ≠ ∞
  have same {x y} : Good y → Good x → ∃ c > 0, x = y.scale c := fun ⟨a, n, _, f⟩ ⟨a', n', _, f'⟩ => a.eq_scale a' ⟨n _, f⟩ ⟨n' _, f'⟩ (n' _) (n _)
  have good {U} (m : MeasurableSet (orb o '' U)) : ∀ᵐ x ∂S.μ (orb o '' U), ∃ σ ∈ U, Good (tr α σ⁻¹ x) := by
    filter_upwards [S.ae_above_of m, S.ae_finite m p fin,
      ae_forall (fun x => isClosed_le ((continuous_rks 0).comp (continuous_ent (α := α) x b)) continuous_const) fun σ =>
        S.ae_rks_le (r := 1 / 2) m (by simp) (forall_mem_image.2 fun τ _ => by simpa [mul_apply] using sing (σ * τ))]
    rintro x ⟨_, ⟨σ, u, rfl⟩, a⟩ f l
    refine ⟨σ, u, fun c => by simpa using a (α.ent σ⁻¹ c), fun τ z => ?_, σ, by simpa [← α.ent_mul] using f.ne⟩
    rw [Pt.len_comap, ← α.ent_mul, len_eq_zero] at z
    exact absurd (z ▸ l _ : (1 : ℝ) ≤ 1 / 2) (by norm_num)
  have m := measurableSet_image o isClosed_univ
  have := S.neBot h m univ_mem
  obtain ⟨y, g⟩ : ∃ y, Good y := let ⟨_, _, _, g⟩ := (good m).exists; ⟨_, g⟩
  refine ⟨y, fun U m => (good m).mono fun x ⟨σ, u, k⟩ => ?_, g.1, fun θ m => same g ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨c, p, e⟩ := same g k
    exact ⟨σ, u, c, p, by rw [← Pt.comap_scale p, ← e, ← tr, tr_tr]; simp [tr]⟩
  · exact fun a => by simpa [o.mem_D.1 m] using g.1 (α.ent θ a)
  · simp [← α.ent_mul, g.2.1]
  · obtain ⟨σ, f⟩ := g.2.2; exact ⟨σ * θ⁻¹, by simpa [← α.ent_mul]⟩

theorem exists_centre : ∃ y, S.Carries o y ∧ IsCentre o y := by
  obtain ⟨y, car, above, per⟩ := S.exists_carries h
  refine ⟨y, car, fun a => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r l => not_lt.1 fun k => ?_) (above a), fun {a} u => ?_, per _⟩
  · obtain ⟨U, u, c, s⟩ := exists_mem_nhds_isClosed_subset <|
      ((((RankType.continuous_rank a).comp (continuous_orb o)).tendsto 1).eventually_lt_const (u := r) (by simpa)).and
        ((((continuous_rks 0).comp (continuous_ent (α := α) y a)).tendsto 1).eventually_const_lt (u := r) (by simpa))
    have m := measurableSet_image o c
    have := S.neBot h m u
    obtain ⟨x, ⟨σ, mem, c, p, rfl⟩, le⟩ := ((car m).and (S.ae_rks_le m ((norm_nonneg _).trans l.le) (forall_mem_image.2 fun _ m => (s m).1))).exists
    exact (s mem).2.not_ge (by simpa [Pt.rks_scale p] using le)
  · have m := measurableSet_image o isClosed_univ
    have := S.neBot h m univ_mem
    have all {a : Entire L} (u : IsUnit (a : L)) {ε} (p : 0 < ε) : ∀ᵐ x : Pt (Entire L) ∂S.μ (orb o '' univ), 1 ≤ ‖x a‖ + ε := by
      obtain ⟨g, q⟩ := exists_apart_copy a T.act
      obtain ⟨b, r, near, fin⟩ := T.finite (by simpa) q p
      filter_upwards [S.ae_finite m r fin] with x f
      have k := rank_le x (g • a - b)
      have l := norm_sub_norm_le (x b) (g • x a)
      rw [isUnit_iff_rank.1 (isUnit_of_len (by simpa using f.ne)), rank_smul, norm_sub_rev] at l
      simp at k near; linarith
    refine (GaussianFoundations.Laurent.rank_le_one _).antisymm (le_of_forall_pos_le_add fun ε p => ?_)
    obtain ⟨x, ⟨σ, -, c, q, rfl⟩, le⟩ := ((car m).and (ae_forall (p := fun (x : Pt (Entire L)) σ => 1 ≤ ‖x (α.ent σ a)‖ + ε)
      (fun x => isClosed_le continuous_const ((continuous_ent x a).norm.add_const _)) fun σ => all (a := α.ent σ a) (u.map (α σ)) p)).exists
    simpa [rank_scale q, ← α.ent_mul] using le σ⁻¹

end Spread
end QuaternionForms.Global.Orders
