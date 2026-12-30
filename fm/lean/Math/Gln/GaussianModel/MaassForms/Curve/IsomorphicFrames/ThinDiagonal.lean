import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames.IsomorphismsWithAuxiliarySubspacesWitness
import Gln.GaussianModel.MaassForms.Curve.Values

namespace Maass.Copying

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function MulAction

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {T T' U U' : Frame Ω G P} {η : ℝ}

abbrev boxes (T T' : Frame Ω G P) (s : Finset (Divisor G P × Divisor G P)) : Ω.Sub Unit := T.K 0 ⊓ T'.K 0 ⊓ s.inf fun p => T.box T' p.1 p.2

theorem latPoly_boxes (s : Finset (Divisor G P × Divisor G P)) : ∃ f : (Divisor G P × Divisor G P → Ω.Sub Unit) → Ω.Sub Unit, LatPoly f ∧
    ∀ T T' : Frame Ω G P, boxes T T' s = f fun a => T.K a.1 ⊓ T'.K a.2 :=
  ⟨_, (LatPoly.var (0, 0)).finsetInf s fun p => (LatPoly.var (p.1, 0)).sup (.var (0, p.2)), fun _ _ => rfl⟩

theorem rk_box (d : Disjoint T.sites T'.sites) (A B) :
    rk (T.box T' A B) = rk (T.K A) * rk (T'.K 0) + (rk (T.K 0) - rk (T.K A)) * rk (T'.K B) := by
  have := rk_sup_add_inf (T.K A ⊓ T'.K 0) (T.K 0 ⊓ T'.K B)
  rw [inf_inf_inf_comm, inf_eq_left.2 (T.K_le A), inf_eq_right.2 (T'.K_le B)] at this
  simp only [(On.indep (T.on_K _) (T'.on_K _) d).rk_inf] at this
  rw [Frame.box]; linarith

theorem excess_box_le (d : Disjoint T.sites T'.sites) {A A'} (l : A ≤ A') (B) :
    exc (T.box T' A B) (T.box T' A' B) ≤ T.unit * T'.unit * (A'.mass - A.mass) * B.mass := by
  have h := mul_le_mul (T.excess_kernel_le A A') (T'.excess_kernel_le 0 B) (exc_nonneg ..) (mul_nonneg T.unit_pos.le (Divisor.mass_nonneg _))
  rw [excess_of_ge₂ (T'.K_le B), tsub_zero, excess_of_ge₂ (T.K_anti l), Divisor.mass_sub l] at h
  rw [excess_of_ge₂ (by unfold Frame.box; gcongr), rk_box d, rk_box d]; linarith

variable [Complete Ω]

theorem D_le_boxes {ψ s} (h : ∀ p ∈ s, IsBox ψ (Prod.fst p) p.2) : T.D T' ψ ≤ boxes T T' s :=
  le_inf (T.D_le T' ψ) (Finset.le_inf fun p m => T.D_le_box T' (h p m))

theorem eq_of_boxes {f g : Ω.Sub Unit → ℝ} (h : ∀ s, f (boxes U U' s) = g (boxes T T' s)) (c : Continuous f) (c' : Continuous g) (ψ) :
    f (U.D U' ψ) = g (T.D T' ψ) := by
  have t (T T' : Frame Ω G P) : Tendsto (fun s : Finset (Frames.Boxes P ψ) => boxes T T' (s.map (.subtype _))) atTop (𝓝 (T.D T' ψ)) := by
    simpa [boxes, comp_def, inf_eq_right.2 (T.D_le T' ψ)] using (tendsto_const_nhds (x := T.K 0 ⊓ T'.K 0)).inf_nhds (Frames.tendsto_D T T' ψ)
  exact tendsto_nhds_unique (((c.tendsto _).comp (t U U')).congr fun _ => h _) ((c'.tendsto _).comp (t T T'))

variable (C) in
theorem exists_congruent {Z : Divisor G P} (z : 0 < Z.mass) {s : Set (Divisor G P)} (f : s.Finite) (p : 0 < η) : ∃ (α : Profile G) (c : ℝ),
    0 < α.mass ∧ (c • Z).mass = Z.mass - α.mass ∧ ∀ T ∈ C.frames, ∀ T' ∈ C.frames, Disjoint T.sites T'.sites → T.width = Z.mass → T'.width = Z.mass →
      ∀ E ∈ s, dist (T.K E ⊓ T'.K (c • Z) ⊔ T.D T' α) (T'.K E ⊓ T.K (c • Z) ⊔ T.D T' α) ≤ T.unit * T'.unit * (η * α.mass) := by
  have u := (Divisor.Uniform.of_finite f).union ((Divisor.Uniform.of_finite (Set.finite_singleton Z)).smul 1)
  have room : ∀ᶠ α : Profile G in thin G, ∀ E ∈ insert 0 s, E.mass < Z.mass → α.mass ≤ Z.mass - E.mass :=
    (f.insert 0).eventually_all.2 fun E _ => eventually_imp_distrib_left.2 fun l => tendsto_mass_thin.eventually_le_const (sub_pos.2 l)
  obtain ⟨α, h, a, l⟩ := ((C.excess_move_zeros_le u (Z.mass + Z.mass) (half_pos p)).and (thin_mass_pos.and room)).exists
  have e : ((1 - α.mass / Z.mass) • Z).mass = Z.mass - α.mass := by
    rw [Divisor.mass_smul, max_eq_left (sub_nonneg.2 ((div_le_one z).2 (by simpa [z] using l 0)))]; field_simp
  have b : (1 - α.mass / Z.mass) • Z ∈ s ∪ .image2 (· • ·) (.Iic (1 : ℝ)) {Z} := .inr ⟨_, sub_le_self _ (div_pos a z).le, Z, rfl, rfl⟩
  refine ⟨α, _, a, e, fun T m T' m' d w w' E n => ?_⟩
  obtain big | small := le_or_gt Z.mass E.mass
  · have := T.unit_pos; have := T'.unit_pos
    rw [T.K_eq_bot.2 (w ▸ big), (T'.K_eq_bot (E := E)).2 (w' ▸ big), bot_inf_eq, bot_inf_eq, dist_self]; positivity
  have l := l E (.inr n) small
  have h := h T m T' m' d (by rw [w, w'])
  have x := h E (.inl n) _ b _ b E (.inl n) (add_comm ..).le α.mass ⟨a.le, le_rfl⟩ (by linarith) (by linarith)
  have y := h _ b E (.inl n) E (.inl n) _ b (add_comm ..).le α.mass ⟨a.le, le_rfl⟩ (by linarith) (by linarith)
  grw [dist_eq_excess_add_excess, inf_comm (T'.K E), excess_sup_le₂, excess_sup_le₂, x, y, excess_eq_zero₂.2 le_sup_right, excess_eq_zero₂.2 le_sup_right]
  linarith

variable [IsRich Ω]

theorem exists_boxes_orbit (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (ψ) (x : P) (p : 0 < η) :
    ∃ s, dist (boxes T T' s) (T.D T' ψ) ≤ η ∧ ∀ p ∈ s, IsBox ψ p.1 p.2 ∧ support p.1 ⊆ orbit G x := by
  let B (p : {p : Divisor G P × Divisor G P // IsBox ψ p.1 p.2 ∧ support p.1 ⊆ orbit G x}) := T.box T' p.1.1 p.1.2
  have e : T.K 0 ⊓ T'.K 0 ⊓ ⨅ p, B p = T.D T' ψ := by
    refine le_antisymm (Curve.le_D_of_far m m' d inf_le_left fun ε q => ?_) (le_inf (T.D_le ..) (le_iInf fun p => T.D_le_box T' p.2.1))
    obtain ⟨δ, a, b⟩ := (((ψ.tendsto_mass_lower.const_sub ψ.mass).const_mul (T.unit * T'.unit)).eventually_le_const (u := ε) (by simpa)).exists_gt
    refine (Divisor.thin_isBox (P := P) ψ a).frequently.mono fun β h => (Points.unbounded x).mono fun y o => ?_
    refine (excess_mono₃ (inf_le_right.trans (iInf_le B ⟨(_, _), h y, (Divisor.support_about ..).trans (orbit_eq_iff.2 o).le⟩)) le_rfl).trans ?_
    refine (excess_box_le d (Divisor.about_mono (Divisor.le_def.2 (by simp)) y) (β.about y)).trans ?_
    simpa using mul_le_mul_of_nonneg_right b β.mass_nonneg
  obtain ⟨s, l⟩ := exists_finsetInf_near B p
  refine ⟨s.map (.subtype _), ?_, Finset.forall_mem_map.2 fun p _ => p.2⟩
  grw [← e, boxes, dist_inf_inf, dist_self, zero_add, Finset.inf_map]; exact l.le

theorem rigid {w : ℝ} (h : ∀ T ∈ C.frames, ∀ T' ∈ C.frames, ∀ U ∈ C.frames, ∀ U' ∈ C.frames, U.width = T.width → U'.width = T'.width →
      Disjoint T.sites T'.sites → Disjoint U.sites U'.sites → ∀ s, rk (boxes U U' s) / (U.unit * U'.unit) = rk (boxes T T' s) / (T.unit * T'.unit))
    (x : P) (E : Divisor G P) (p : 0 < η) : ∃ (s : Finset (Divisor G P)) (k : ℝ), (∀ A ∈ s, support A ⊆ orbit G x) ∧ ∀ T ∈ C.frames, ∀ U ∈ C.frames,
      T.width = w → U.width = w → ∀ e, (∀ A ∈ s, dist (T.K A) (U.K A) ≤ e) → dist (T.K E) (U.K E) ≤ η * (T.unit + U.unit) + k * e := by
  classical
  obtain z | z := le_or_gt w 0
  · refine ⟨∅, 0, by simp, fun T _ U _ a b e _ => ?_⟩
    have := T.unit_pos; have := U.unit_pos
    rw [T.K_eq_bot.2 (a ▸ z.trans E.mass_nonneg), U.K_eq_bot.2 (b ▸ z.trans E.mass_nonneg), dist_self, zero_mul]; positivity
  obtain ⟨Z, o, rfl⟩ : ∃ Z : Divisor G P, support Z ⊆ orbit G x ∧ Z.mass = w :=
    (exists_profile_mass G z.le).elim fun ψ e => ⟨_, ψ.support_about x, by simpa⟩
  obtain ⟨α, c, a, b, near⟩ := exists_congruent C z (Set.finite_singleton E) (half_pos p)
  obtain ⟨V, v, wV, -⟩ := C.exists_frame Z.mass Set.countable_empty
  obtain ⟨V', v', wV', dV⟩ := C.exists_frame Z.mass V.countable
  have := V.unit_pos; have := V'.unit_pos
  obtain ⟨s, good, box⟩ := exists_boxes_orbit (η := η / 2 * α.mass * (V.unit * V'.unit)) v v' dV.symm α x (by positivity)
  refine ⟨insert 0 (insert (c • Z) (s.image Prod.fst)), (2 + 2 * s.card) / (V'.unit * α.mass), ?_⟩
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
  refine ⟨⟨fun _ n => absurd rfl n, fun _ n => o (right_ne_zero_of_mul n), fun p m => (box p m).2⟩, fun T m U u wT wU e ⟨d₀, d₁, ds⟩ => ?_⟩
  obtain ⟨T', m', w', u', dT, dU⟩ : ∃ T' ∈ C.frames, T'.width = Z.mass ∧ T'.unit = V'.unit ∧ Disjoint T.sites T'.sites ∧ Disjoint U.sites T'.sites :=
    (Site.exists_disjoint V'.countable (T.countable.union U.countable)).elim fun g d => ⟨_, C.move_mem v' g, wV', rfl, Set.disjoint_union_left.1 d⟩
  let f (T : Frame Ω G P) := (T'.K E ⊓ T.K (c • Z) ⊔ boxes T T' s) ⊓ T'.K (c • Z)
  have formula {T : Frame Ω G P} (m : T ∈ C.frames) (w : T.width = Z.mass) (d : Disjoint T.sites T'.sites) :
      dist (T.K E ⊓ T'.K (c • Z)) (f T) ≤ T.unit * T'.unit * (η * α.mass) := by
    have q : dist (T.D T' α) (boxes T T' s) ≤ η / 2 * α.mass * (T.unit * T'.unit) := by
      rw [dist_comm] at good
      rw [dist_of_le (D_le_boxes fun p m => (box p m).1), ← div_le_iff₀ (mul_pos (Frame.unit_pos _) (Frame.unit_pos _)), sub_div] at good ⊢
      rwa [h V v V' v' T m T' m' (wV ▸ w) (wV' ▸ w') dV.symm d, Curve.rk_D_eq v v' dV.symm m m' d (wV ▸ w) (wV' ▸ w')]
    have k : T.K E ⊓ T'.K (c • Z) = (T.K E ⊓ T'.K (c • Z) ⊔ T.D T' α) ⊓ T'.K (c • Z) := by
      rw [sup_inf_assoc_of_le _ inf_le_right, Frame.D_inf_K d (by linarith), sup_bot_eq]
    grw [k, dist_inf_inf, dist_triangle _ (T'.K E ⊓ T.K (c • Z) ⊔ T.D T' α), near T m T' m' d w w' E rfl, dist_sup_sup, q]
    simp only [dist_self]; linarith
  have close : dist (f T) (f U) ≤ (2 + 2 * s.card) * e := by
    have := (dist_finsetInf s (fun p => T.box T' p.1 p.2) fun p => U.box T' p.1 p.2).trans <| Finset.sum_le_card_nsmul _ _ (e + e) fun p m => by
      grw [Frame.box, Frame.box, dist_sup_sup, dist_inf_inf, dist_inf_inf, ds m, d₀]; simp
    grw [dist_inf_inf, dist_sup_sup, dist_inf_inf, dist_inf_inf, dist_inf_inf, this, d₀, d₁]
    simp only [dist_self, nsmul_eq_mul]; linarith
  have t := dist_triangle4 (T.K E ⊓ T'.K (c • Z)) (f T) (f U) (U.K E ⊓ T'.K (c • Z))
  rw [dist_inf (On.indep (T.on_K _) (T'.on_K _) dT) (On.indep (U.on_K _) (T'.on_K _) dU), T'.rk_K_of_le (by linarith), b, w', dist_comm (f U)] at t
  have pos := mul_pos T'.unit_pos a
  rw [← u', ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ pos]
  linarith [formula m wT dT, formula u wU dU]

end Maass.Copying
