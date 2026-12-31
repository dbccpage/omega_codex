import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Centre

noncomputable section
namespace QuaternionForms.Global.Orders
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Translations
open GaussianFoundations (Flow)
open scoped ENNReal
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {Γ : Ideals α} {κ : Measure Z} {Ω V : Set (RankType (Entire L))} {T : Chart Γ κ Ω}
  {e : T.Parts} {S : Spread e} {o : α.Place} {P P' Q Q' w : Profile Z} {y : Pt (Entire L)} {σ : Z}

theorem massOn_sharp (c : IsCut o.D w) (σ : Z) : massOn o (w.sharp σ) = .ofReal (expo σ) := by
  simp [massOn, Profile.mass, integral_const_mul, c σ]

theorem massOn_cut (c : IsCut o.D w) : massOn o w = 1 := by simpa using massOn_sharp c 1

theorem IsCentre.tr_eq (h : IsCentre o y) (n : ∀ P, green Γ o P y = massOn o P) (m : σ ∈ o.D) : tr α σ y = y.scale (expo σ) := by
  obtain ⟨c, p, e⟩ := h.period m
  obtain ⟨w, cut⟩ := exists_isCut o.D
  have : expo σ = c := by simpa [green_tr, green_scale _ _ p, n, massOn_sharp cut, massOn_cut cut, p.le] using congrArg (green Γ o w) e
  rwa [this]

namespace Spread.Carries
variable (car : S.Carries o y) (h : o.orbit ⊆ Ω)
include car h

theorem green_ne_top (Q : Profile Z) : green Γ o Q y ≠ ∞ := by
  obtain ⟨P, i⟩ := Q.exists_inside
  obtain ⟨U, u, c, s⟩ := exists_mem_nhds_isClosed_subset <|
    (Continuous.tendsto' (f := P.sharp) (by fun_prop) 1 P (by simp)).eventually i.eventually_right
  have m := measurableSet_image o c
  have := S.neBot h m u
  obtain ⟨a, e⟩ := S.lintegral_green h P m
  obtain ⟨x, ⟨σ, mem, c, p, rfl⟩, f⟩ := ((car m).and (ae_lt_top' a (e ▸ measure_ne_top _ _))).exists
  rw [green_scale _ _ p, green_tr] at f
  exact ne_top_of_le_ne_top (ENNReal.lt_top_of_mul_ne_top_right f.ne (by simpa)).ne (green_mono _ _ (Profile.Inside.le (s mem)))

theorem green_le (i : Q ⋐ P) (j : P' ⋐ Q') : green Γ o Q y * massOn o P' ≤ green Γ o Q' y * massOn o P := by
  by_contra! l
  let F (Q P : Profile Z) (σ : Z) := green Γ o Q y * .ofReal (∫ δ : o.D, P (σ * δ) ∂haar o.D)
  have cont (Q P : Profile Z) : Continuous (F Q P) :=
    (ENNReal.continuous_const_mul (car.green_ne_top h Q)).comp (ENNReal.continuous_ofReal.comp (continuous_coset o.D P))
  have near (P : Profile Z) := Continuous.tendsto' (f := P.sharp) (by fun_prop) 1 P (by simp)
  obtain ⟨U, u, c, s⟩ := exists_mem_nhds_isClosed_subset <| (((near P).eventually i.eventually_right).and ((near P').eventually j.eventually_left)).and <|
    ((cont Q' P).tendsto 1).eventually_lt ((cont Q P').tendsto 1) (by simpa [F, massOn, Profile.mass] using l)
  have m := measurableSet_image o c
  have n := (continuous_orb o).measurable m
  obtain ⟨w, cut⟩ := exists_isCut o.D
  have weil (P : Profile Z) : P.measure (orb o ⁻¹' (orb o '' U)) = ∫⁻ σ in orb o ⁻¹' (orb o '' U), .ofReal (∫ δ : o.D, P (σ * δ) ∂haar o.D) ∂w.measure := by
    rw [← lintegral_indicator_one n, cut.lintegral_profile P (measurable_one.indicator n), ← lintegral_indicator n]
    · simp [← indicator_mul_right (f := fun σ => ENNReal.ofReal (∫ δ : o.D, P (σ * δ) ∂haar o.D))]
    · exact fun σ δ m => congrArg ((orb o '' U).indicator (1 : RankType (Entire L) → ℝ≥0∞)) (orb_mul o m)
  have eq (Q P : Profile Z) : ∫⁻ σ in orb o ⁻¹' (orb o '' U), F Q P σ ∂w.measure = green Γ o Q y * P.measure (orb o ⁻¹' (orb o '' U)) := by
    rw [weil, lintegral_const_mul' _ _ (car.green_ne_top h Q)]
  refine (setLIntegral_strict_mono (μ := w.measure) (f := F Q' P) n (fun z => ?_) (cont Q P').measurable
    (eq .. ▸ ENNReal.mul_ne_top (car.green_ne_top h _) (measure_ne_top _ _)) (.of_forall fun τ ⟨σ, mem, e⟩ => ?_)).not_ge ?_
  · obtain ⟨P, k⟩ := exists_measure_ne_zero (o := o) u
    exact k ((weil P).trans (setLIntegral_measure_zero _ _ z))
  · have (Q P : Profile Z) : F Q P σ = F Q P τ := by
      simp [F, ← integral_mul_left_eq_self (fun δ : o.D => P (σ * δ)) ⟨_, orb_eq o e⟩, mul_assoc]
    exact this Q' P ▸ this Q P' ▸ (s mem).2
  · simp only [eq, ← (S.lintegral_green h _ m).2, ← lintegral_const_mul' _ _ (car.green_ne_top h _)]
    refine lintegral_mono_ae ((car m).mono ?_)
    rintro _ ⟨σ, mem, c, p, rfl⟩
    simp only [green_scale _ _ p, green_tr, mul_left_comm _ (ENNReal.ofReal c), mul_comm (green Γ o Q' y) (green ..)]
    exact mul_le_mul' le_rfl (mul_le_mul' (green_mono _ _ (s mem).1.1.le) (green_mono _ _ (s mem).1.2.le))

theorem green_eq (c : IsCut o.D w) (P : Profile Z) : green Γ o P y = green Γ o w y * massOn o P := by
  have (Q Q' : Profile Z) : green Γ o Q y * massOn o Q' ≤ green Γ o Q' y * massOn o Q :=
    have cont (Q : Profile Z) := (ENNReal.continuous_const_mul (car.green_ne_top h Q)).comp (continuous_massOn o)
    (Q.frequently_outside.mono fun _ i => (Q'.frequently_inside.mono fun _ => car.green_le h i).mem_of_closed
      (isClosed_le (cont Q) continuous_const)).mem_of_closed (isClosed_le continuous_const (cont Q'))
  simpa [massOn_cut c] using (this P w).antisymm (this w P)

theorem exists_normal : ∃ c > 0, ∀ P, green Γ o P (y.scale c) = massOn o P := by
  obtain ⟨w, cut⟩ := exists_isCut o.D
  have t := car.green_ne_top h w
  have n : green Γ o w y ≠ 0 := fun z => by
    have m := measurableSet_image o isClosed_univ
    obtain ⟨P, k⟩ := exists_measure_ne_zero (o := o) univ_mem
    refine k ((S.lintegral_green h P m).2.symm.trans (lintegral_eq_zero_of_ae_eq_zero ((car m).mono ?_)))
    rintro _ ⟨σ, -, c, p, rfl⟩
    simp [green_scale _ _ p, green_tr, car.green_eq h cut (P.sharp σ), z]
  have p : 0 < (green Γ o w y)⁻¹.toReal := ENNReal.toReal_pos (by simpa) (by simpa)
  exact ⟨_, p, fun P => by rw [green_scale _ _ p, ENNReal.ofReal_toReal (by simpa), car.green_eq h cut P, ENNReal.inv_mul_cancel_left n t]⟩

theorem lintegral_len (cen : IsCentre o y) (n : ∀ P, green Γ o P y = massOn o P) (cut : IsCut o.D w) (a : Entire L) (m : MeasurableSet V)
    (s : V ⊆ o.orbit) : ∫⁻ x, x.len a ∂S.μ V = ∫⁻ σ in orb o ⁻¹' V, .ofReal (expo σ)⁻¹ * y.len (α.ent σ a) ∂w.measure := by
  let π (x : Pt (Entire L)) := (red.comp x.hom).tp
  have pi (σ : Z) {c : ℝ} (p : 0 < c) : π ((tr α σ y).scale c) = orb o σ := RankType.ext (funext fun a => by simp [π, Pt.rks_scale p, cen.red])
  have ae {V} (m : MeasurableSet V) (s : V ⊆ o.orbit) : ∀ᵐ x ∂S.μ V, π x ∈ V ∧ ∃ σ, ∃ c > 0, x = (tr α σ y).scale c := by
    obtain ⟨U, rfl⟩ := subset_range_iff_exists_image_eq.1 s
    exact (car m).mono fun x ⟨σ, u, c, p, e⟩ => ⟨⟨σ, u, e ▸ (pi σ p).symm⟩, σ, c, p, e⟩
  have all {H : RankType (Entire L) → ℝ≥0∞} (k : Measurable H) : AEMeasurable (fun x => H (π x) * green Γ o w x) (S.μ V) ∧
      ∫⁻ x, H (π x) * green Γ o w x ∂S.μ V = ∫⁻ τ in V, H τ ∂w.measure.map (orb o) := by
    refine k.ennreal_induction (motive := fun H => AEMeasurable (fun x => H (π x) * green Γ o w x) (S.μ V) ∧
      ∫⁻ x, H (π x) * green Γ o w x ∂S.μ V = ∫⁻ τ in V, H τ ∂w.measure.map (orb o)) (fun c W k => ?_) (fun f g _ k _ p q => ?_) fun f k l p => ?_
    · have p : (c * green Γ o w ·) =ᵐ[S.μ (V ∩ W)] fun x => W.indicator (fun _ => c) (π x) * green Γ o w x :=
        (ae (m.inter k) (inter_subset_left.trans s)).mono fun x i => by simp [i.1.2]
      have q : 0 =ᵐ[S.μ (V \ W)] fun x => W.indicator (fun _ => c) (π x) * green Γ o w x :=
        (ae (m.diff k) fun _ i => s i.1).mono fun x i => by simp [i.1.2]
      obtain ⟨g, e⟩ := S.lintegral_green h w (m.inter k)
      rw [S.inter_add_diff m k, lintegral_add_measure, ← lintegral_congr_ae p, ← lintegral_congr_ae q, lintegral_const_mul'' _ g, e]
      exact ⟨((g.const_mul c).congr p).add_measure (aemeasurable_const.congr q), by simp [k, m, (continuous_orb o).measurable, inter_comm]⟩
    · simp only [Pi.add_apply, add_mul]
      exact ⟨p.1.add q.1, by rw [lintegral_add_left' p.1, lintegral_add_left k, p.2, q.2]⟩
    · simp only [ENNReal.iSup_mul]
      refine ⟨.iSup fun n => (p n).1, ?_⟩
      rw [lintegral_iSup k l, lintegral_iSup' (fun n => (p n).1) (.of_forall fun x _ _ i => mul_le_mul' (l i _) le_rfl)]
      exact iSup_congr fun n => (p n).2
  let f (σ : Z) := ((tr α σ y).scale (expo σ)⁻¹).len a
  have inv : FactorsThrough f (orb o) := fun σ τ e => by
    have := congrArg (tr α σ) (cen.tr_eq n (orb_eq o e))
    rw [tr_tr, mul_inv_cancel_left] at this
    simp only [f, this, tr, Pt.comap_scale (expPosition_pos _), Pt.scale_scale (inv_pos.2 (expPosition_pos τ)) (expPosition_pos _)]
    simp [mul_left_comm (expo τ)⁻¹]
  have lsc : LowerSemicontinuous f := (Pt.lowerSemicontinuous_len a).comp <|
    Pt.continuousOn_scale.comp_continuous ((continuous_expMap₂.inv₀ discExp_ne_zero).prodMk (continuous_tr y)) (by simp)
  have k : Measurable (extend (orb o) f ⊤) := measurable_of_Iic fun c => by
    obtain rfl | t := eq_or_ne c ⊤
    · simp
    convert measurableSet_image o (lsc.isClosed_preimage c)
    refine subset_antisymm (fun τ l => ?_) (image_subset_iff.2 fun σ l => by simpa only [mem_preimage, inv.extend_apply] using l)
    obtain ⟨σ, rfl⟩ : ∃ σ, orb o σ = τ := by_contra fun n => by simp [extend_apply' _ _ _ n, t] at l
    exact ⟨σ, by simpa only [mem_preimage, inv.extend_apply] using l, rfl⟩
  refine .trans (lintegral_congr_ae ((ae m s).mono ?_)) ((all k).2.trans ?_)
  · rintro _ ⟨-, σ, c, p, rfl⟩
    simp only [pi σ p, inv.extend_apply, green_scale _ _ p, green_tr, n, massOn_sharp cut, f, Pt.len_scale p, Pt.len_scale (inv_pos.2 (expPosition_pos σ))]
    rw [mul_right_comm, ← ENNReal.ofReal_mul p.le, ← ENNReal.ofReal_mul (by simp), mul_left_comm]; simp
  · rw [setLIntegral_map m k (continuous_orb o).measurable]
    simp only [inv.extend_apply]; simp [f, Pt.len_scale]

end Spread.Carries
end QuaternionForms.Global.Orders
