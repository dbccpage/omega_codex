import Gln.GaussianModel.SteinbergRankThree.Generation.Uniformity.RescaledLimit
import Gln.GaussianModel.SteinbergRankThree.Generation.SmallDegreeEquation
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Generation

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology SteinbergRankThree.Frame CoordinateGeneration

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P I J ι : Type} [MulAction G P] [Finite ι] {𝒰 : Ultrafilter I} {t : I → ℝ} {c : ℝ}

theorem Frame.IsLim.tendsto_jets {T : I → Frame Ω G P} {U : Frame (FieldUltrapower 𝒰 Ω) G (I → P)} (h : IsLim t T U) (ψ : Profile G) :
    Tendsto (fun i => (T i).unit * (t i • ψ).area) 𝒰 (𝓝 (U.unit * ψ.area)) := by
  simpa [area_smul, (h.pos _).le, mul_assoc] using h.tendsto_unit.mul_const ψ.area

namespace Surface.Var
variable [Complete Ω] [IsRich Ω] {S : Surface Ω G P} (v : S.Var)

theorem mul_dist_jets_le {T E n} {A : Ω.Sub ι} (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) {x : Fin n → P}
    (b : T.unit * (n * E.area) ≤ exc T.space (Finset.univ.inf fun j => T.K (x j) E)) :
    n * dist (v.Γ T A ⊔ (T.K v.pt E).pow ι) (v.jets T E A) ≤ rk T.space * v.deficit T A := by
  obtain ⟨X, c, o, i⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const a.1) T.countable a.2
  have s := v.isSection_const m c; have y := v.isSection_Γ m a
  have z := (y.inf s a.2 o).rk_le m (Class.inf _ a.2 o)
  have r := rk_sup_add_inf A X; have r' := rk_sup_add_inf (v.Γ T A) (X ⊓ T.space.pow ι)
  simp only [i.inf_eq_bot, i.sup_eq_top, rk_bot, rk_top, mul_zero, add_zero] at z r
  rw [rk_inf_pow (Frame.off_indep_space o)] at r'
  have u : exc (X ⊓ T.space.pow ι) _ ≤ _ := (excess_mono₃ le_sup_right le_rfl).trans (S.excess_mark_kernel e v.pt o).le
  have k := excess_triangle₄ (T.space.pow ι) (v.Γ T A ⊔ X ⊓ T.space.pow ι) ((Finset.univ.inf fun j => T.K (x j) E).pow ι)
  grw [excess_pow, ← b, pow_finsetInf, Jets.excess_finsetInf_le_sum₉, Finset.sum_le_sum fun j _ => v.excess_kernel_pow_le m e (y.sup s).const (x j),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, excess_of_ge₂ (y.sup s).le, excess_sup_le₂, u, rk_pow, r, exc] at k
  have l := sup_le (v.Γ_le_jets m e a) (v.K_le_jets T E A)
  rw [dist_eq_rk, sup_eq_right.2 l, inf_eq_left.2 l, v.rk_jets m e a, deficit, mul_sub (rk _), mul_div_cancel₀ _ T.rk_pos.ne']; linarith

structure Tame (t : I → ℝ) (B : I → Ω.Sub ι) : Prop where
  degree : ∀ ε > 0, ∀ᶠ w in atTop, ∀ i, (v.degreeGauge (t i * w)).IsBoundedOnFrames (B i) (t i * w * ε)
  slow : ∀ ε > 0, ∀ᶠ β in thin G, ∀ᶠ w in atTop, ∀ i, (v.jetGauge (t i * w) (t i • β)).IsBoundedOnFrames (B i) ε

variable {v} {B : I → Ω.Sub ι}

theorem Tame.comp (h : v.Tame t B) (f : J → I) : v.Tame (fun j => t (f j)) fun j => B (f j) :=
  ⟨fun ε p => (h.degree ε p).mono fun _ k _ => k _, fun ε p => (h.slow ε p).mono fun _ k => k.mono fun _ k _ => k _⟩

theorem Tame.of_mul (h : v.Tame (t · * c) B) (p : ∀ i, 0 < t i) (q : 0 < c) : v.Tame t B := by
  have l := tendsto_id.const_mul_atTop (inv_pos.2 q)
  have k := (⊥ : Level G).tendsto_smul (inv_pos.2 q)
  rw [Level.thin_bot] at k
  refine ⟨fun ε e => ?_, fun ε e => (k.eventually (h.slow ε e)).mono fun β k => ?_⟩
  · simpa only [id, mul_assoc (t _) c, mul_inv_cancel_left₀ q.ne'] using l.eventually (h.degree ε e)
  · simpa [scale_scale (mul_pos (p _) q).le, mul_assoc (t _) c, q.ne'] using l.eventually k

namespace Limit
variable [Countable I] (Λ : v.Limit 𝒰 t)

theorem field_ultralimit_of_tame (b : v.Tame t B) : Λ.var.field (ulim 𝒰 B) := Λ.var.field.closed.of_dist fun ε p => by
  obtain ⟨Z, z, o⟩ := HasLim.exists_on B
  obtain ⟨β, slow, ne, small⟩ := ((b.slow (ε / 4) (by positivity)).and (thin_ne_zero.and (Maass.thin_support S.nhd_mem))).exists
  obtain ⟨δ, q, w, grid⟩ := S.grids small
  have a := area_pos.2 ne
  obtain ⟨W, pos, wide, fit, slow, deg⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop w).and <|
    (eventually_ge_atTop (S.bound * β.peak)).and <| slow.and <| b.degree (δ * (ε / 4) * β.area) (by positivity)).exists
  obtain ⟨U, u, rfl, d⟩ := Λ.var.exists_frame_off z pos
  obtain ⟨T, m, h⟩ := Λ.frames.1 u
  replace o (i) := On.compl (o i) d
  refine (Λ.var.exists_near_of_mark (ε := ε / 2) u (on_ultralimit (.of_forall o)) ne ⟨Λ.var.subset u, Λ.nhd ▸ small, Λ.bound ▸ fit⟩
    (Class.sup _ (Λ.var.const_le (Λ.const_ulim_of_forall_const fun i => v.const_Γ (T i) (B i))) (Class.pow _ (Λ.var.field_K u β))) ?_).imp
      fun _ k => ⟨k.1, k.2.trans_lt (half_lt_self p)⟩
  simp only [mark, h.K, h.space, Λ.pt, ← ultralimit_pow, ← ultralimit_inf, ← ultralimit_sup]
  refine le_of_tendsto_of_tendsto' (tendsto_dist_ultralimit ..) ((h.tendsto_jets β).const_mul _) fun i => ?_
  have s := Λ.pos i; have := (T i).unit_pos
  have f := h.fits (v.subset (m i)) small fit
  have o := On.mono (o i) (Set.compl_subset_compl.2 (h.sites i))
  obtain ⟨n, x, many, k⟩ := grid _ s _ f.mem (by rw [h.width]; gcongr)
  have k := v.mul_dist_jets_le (m i) f ⟨(deg i).1, o⟩ k
  have deg := le_of_mul_le_mul_left (((deg i).2 _ ⟨m i, (h.width i).ge⟩ o).trans_eq (by rw [← h.width])) (T i).width_pos
  have area : (t i • β).area = t i ^ 2 * β.area := by simp [area_smul, s.le]
  have slow := (div_le_iff₀ (by rw [area]; positivity)).1 ((slow i).2 _ ⟨m i, f, (h.width i).ge⟩ o)
  grw [← many, mul_le_mul_of_nonneg_left deg (rk_nonneg _), rk_space, h.width, mul_div_cancel_left₀ _ s.ne'] at k
  grw [← mark, dist_triangle _ (v.jets (T i) (t i • β) (B i)), slow, area]
  exact le_of_mul_le_mul_left (a := δ * U.width ^ 2) (by linarith) (by positivity)

theorem varies {𝔽 : SubField (FieldUltrapower 𝒰 Ω)} {u : J → ℝ} {B : J → I → Ω.Sub Unit} (l : Filter J) (pos : ∀ j, 0 < u j) (p : 0 < c)
    (b : v.Tame (fun a : J × I => t a.2 * u a.1) fun a => B a.1 a.2) (mem : ∀ j, 𝔽 (ulim 𝒰 (B j))) {g}
    (far : ∀ j i, c ≤ dist (B j i) (v.act g (B j i))) : Varies Λ.var 𝔽 (l.map u) := by
  refine ⟨2 * (c / 8), by positivity, ?_⟩
  filter_upwards [b.slow (c / 8) (by positivity), Maass.thin_support S.nhd_mem, thin_ne_zero] with α slow small n δ q
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (S.bound * α.peak), slow, b.degree _ (half_pos q)] with w z fit slow deg
  refine eventually_map.2 (.of_forall fun j => ?_)
  have s := pos j
  obtain ⟨R, r, o⟩ := HasLim.exists_on (B j)
  obtain ⟨U, k, e, off⟩ := Λ.var.exists_frame_off r (mul_pos s z)
  obtain ⟨U', k', e', off'⟩ := Λ.var.exists_frame_off (r.union U.countable) (mul_pos s z)
  obtain ⟨T, m, h⟩ := Λ.frames.1 k; obtain ⟨T', m', h'⟩ := Λ.frames.1 k'
  have d : Disjoint U.sites U'.sites := by sites
  replace o (i) : On (U.sites ∪ U'.sites)ᶜ (B j i) := by have := o i; sites
  replace small := (tsupport_smul_subset (u j) α).trans small
  replace fit : S.bound * (u j • α).peak ≤ u j * w := by simpa [s.le, s, mul_left_comm S.bound] using fit
  have a : 0 < (u j • α).area := by have := area_pos.2 n; rw [area_smul]; positivity
  have wd (i) : (T i).width = t i * u j * w := by rw [h.width, e, mul_assoc]
  choose Y y oy fill miss using fun i => exists_equation v (h.fits (v.subset (m i)) small (e ▸ fit)) (h'.fits (v.subset (m' i)) small (e' ▸ fit))
    (m i) (m' i) (h.disjoint h' d i) (area_pos.1 (by have := Λ.pos i; rw [area_smul]; positivity)) (U.countable.union U'.countable)
    (Set.union_subset_union (h.sites i) (h'.sites i)) (o i) (g := g) (c := c / 8) (δ := δ) (by rw [h.width, h'.width, e, e']) (wd i).ge
    (by linarith [far j i]) (wd i ▸ deg (j, i)) (scale_scale (Λ.pos i).le (u j) α ▸ slow (j, i))
  have on {T : Frame Ω G P} {Z} (s : T.sites ⊆ Z) (i) := On.mono (v.on_Γ T (o i)) (Set.union_subset_union_left _ s)
  have le (T : I → Frame Ω G P) := ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall fun i => (v.Γ_le (T i) (B j i)).trans_eq (pow_unit _))
  refine ⟨U, k, U', k', e, e', d, _, _, _, _, mem j, Λ.const_ulim_of_forall_const y, Λ.const_ulim_of_forall_const fun i => v.const_Γ (T i) (B j i),
    Λ.const_ulim_of_forall_const fun i => v.const_Γ (T' i) (B j i), on_ultralimit (.of_forall o), on_ultralimit (.of_forall oy),
    on_ultralimit (.of_forall fun i => by have := on (h.sites i) i; sites), on_ultralimit (.of_forall fun i => by have := on (h'.sites i) i; sites),
    h.space ▸ le T, h'.space ▸ le T', ?_, ?_⟩ <;> simp only [h.space, h'.space, h.K, h'.K, Λ.pt, ← ultralimit_inf, ← ultralimit_sup]
  · exact le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit ..) (((tendsto_rk_ultralimit ..).mul (tendsto_rk_ultralimit ..)).const_mul _) fill
  · exact le_of_tendsto' ((((tendsto_rk_ultralimit ..).add (tendsto_rk_ultralimit ..)).add ((tendsto_exc_ultralimit ..).div (h.tendsto_jets _)
      (mul_pos U.unit_pos a).ne')).add ((tendsto_exc_ultralimit ..).div (h'.tendsto_jets _) (mul_pos U'.unit_pos a).ne')) miss

end Limit
end Surface.Var
end SteinbergRankThree
