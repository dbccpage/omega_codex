import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Positions

namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms Filter Topology Set Filling SteinbergForms.Atom MeasureTheory
open SteinbergRankThree.Datum (ℓ)
open Cover.Points (step)
open IsLattice (prob)
open scoped MatrixGroups NNReal Pointwise

variable [SteinbergRankThree.Datum] {n : ℕ} {Λ G : Type} [Group Λ] [Countable Λ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasureSpace (G × SL(n, ℚ_[ℓ]))] [BorelSpace (G × SL(n, ℚ_[ℓ]))] [(volume : Measure (G × SL(n, ℚ_[ℓ]))).IsHaarMeasure]
  [(volume : Measure (G × SL(n, ℚ_[ℓ]))).IsMulRightInvariant] {d : Λ →* G × SL(n, ℚ_[ℓ])} [IsLattice d] (gap : IsLattice.Gap d fun s : G => (s, 1))
include gap

theorem spreads_prob : Cover.Points.Spreads d.range (prob d) := fun U u ε e => by
  obtain ⟨W, l, o, m⟩ := mem_nhds_iff.1 u
  obtain ⟨S, p, a, b, h⟩ := Ergodic.exists_walk (ι := .inl _ _) gap (π := Prod.fst) (continuous_fst.prodMk continuous_const) rfl (fun _ _ => Prod.ext (by simp) (by simp)) o m e
  refine ⟨S, p, a, b, fun A C o i s w => ?_⟩
  simpa [integral_indicator_one o.measurableSet] using h (C.indicator fun _ => 1) (A.indicator 1) 0
    ⟨fun γ x => indicator_eq_indicator (i _ ⟨γ, rfl⟩ x) rfl, measurable_one.indicator o.measurableSet, fun x => by unfold indicator; split <;> simp⟩
    (fun x u m => indicator_apply_le' (fun k => by simp [s _ k _ (l m)]) fun _ => by simp [indicator_nonneg]) w

set_option maxHeartbeats 600000 in
theorem hasTubes [two : n.AtLeastTwo] (big : (10 * n) ^ 6 ≤ ℓ) (L : Embeds d.range) (j : ℕ) : HasTubes d.range j := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos n)
  have : NeZero m := ⟨by have := two.1; omega⟩
  obtain ⟨X, haar⟩ := exists_spectralGapData gap
  have det : (Matrix.diagonal (step (n := m + 1) j)).det = (ℓ : ℚ_[ℓ])⁻¹ ^ j := by simp [Cover.Points.step]
  have ne := det_ne (norm_det det)
  let φ := (Homeomorph.refl G).prodCongr (conjugate ne).toHomeomorph
  have φ1 : φ 1 = 1 := Prod.ext rfl (map_one (conjugate ne))
  obtain ⟨_, H, slim, -⟩ := (eventually_level ne (eventually_isCongruentToOne 3)).exists
  obtain ⟨N, cN, nN⟩ := exists_compact_mem_nhds (1 : G × SL(m + 1, ℚ_[ℓ]))
  obtain ⟨D, D0, law⟩ := exists_law d cN
  refine ⟨Prod.snd ⁻¹' H ∩ φ '' N, inter_mem (continuous_snd.tendsto 1 H.mem_nhds_one) (φ1 ▸ φ.isOpenMap.image_mem_nhds nN), fun N₀ n₀ => ?_⟩
  obtain ⟨N₁, n₁, sub, c₁⟩ := local_compact_nhds (φ.continuous.tendsto' 1 1 φ1 n₀)
  have v₁ : 0 < volume.real N₁ := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n₁).ne' c₁.measure_ne_top
  obtain ⟨C, C₁, C₂, C₃, C₄⟩ := ((eventually_ge_atTop (20 : ℝ)).and ((eventually_ge_atTop (16 * ((3 * m + 5) * (ℓ ^ j : ℕ)) : ℝ)).and
    ((eventually_ge_atTop (6 * D * D)).and (eventually_ge_atTop (8 * D / volume.real N₁))))).exists
  refine ⟨C, by linarith, fun Ω W σ cΩ oW ΩW WN σ0 ⟨F, q, _, one, share⟩ => ?_⟩
  replace cΩ := φ.isCompact_preimage.2 cΩ
  replace share := share_le_volume cΩ c₁ one φ.symm fun u h => (share _ (sub h)).trans_eq (by
    have this (g) : φ (u * g) = φ u * φ g := Prod.ext rfl (map_mul (conjugate ne) ..)
    simp only [mem_preimage, this, φ.apply_symm_apply])
  replace ΩW := preimage_mono (f := φ) ΩW
  generalize φ ⁻¹' Ω = A at *
  have s0 := (mul_pos σ0 v₁).trans_le share
  obtain ⟨E, AE, oE, vE⟩ := A.exists_isOpen_lt_add (μ := volume) cΩ.measure_ne_top (ε := volume A) fun h => by simp [Measure.real, h] at s0
  have small : volume.real E ≤ 2 * volume.real A := by
    simpa [← two_mul, Measure.real] using ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨cΩ.measure_ne_top, cΩ.measure_ne_top⟩) vE.le
  obtain ⟨T, B, Q, P, S, ⟨cT, cB, oQ, cP⟩, nP, ⟨AT, TB, BQ, QW⟩, TW, cover⟩ := exists_net d cΩ (oE.inter (oW.preimage φ.continuous)) (subset_inter AE ΩW)
  choose k cell cover using cover
  replace TW : φ '' T ⊆ W := image_subset_iff.2 (TW.trans inter_subset_right)
  have cpt := cT.image φ.continuous
  replace slim (u) (h : u ∈ φ '' T) : IsCongruentToOne₂ 3 u.2.1 ∧ IsCongruentToOne₂ 3 u.2⁻¹.1 := ⟨slim (WN (TW h)).1, slim (inv_mem (WN (TW h)).1)⟩
  obtain ⟨W', cW, -, WW, thick⟩ := exists_thick cpt oW TW
  obtain ⟨P', nP', -, thick⟩ := thick.exists_mem_of_smallSets
  have inr : Tendsto (Prod.mk 1) (𝓝 1) (𝓝 (1 : G × SL(m + 1, ℚ_[ℓ]))) := (Continuous.prodMk_right _).tendsto 1
  have inv {p A} : ∀ γ ∈ d.range, ∀ w, γ * w ∈ orbit d p A ↔ w ∈ orbit d p A := forall_mem_range.2 fun γ _ => mul_mem_orbit γ
  have rungs : Tendsto rung atTop atTop := Tendsto.comp (g := fun k => k - k / 4 - 3) (tendsto_atTop_atTop.2 fun k => ⟨2 * k + 8, by omega⟩) tendsto_nat_floor_atTop
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) (inr nP), eventually_ge_atTop 25, rungs.eventually ((eventually_ge_atTop 3).and (eventually_mem_of_slim (inr (inv_mem_nhds_one _ nP')))),
    eventually_all.2 fun p : S => exists_form_unit_on_compact_deep_off (j := j) big L (X.compact.diff (isOpen_orbit (d := d) (p := p.1) oQ)) (isClosed_orbit (d := d) (p := p.1) cB).isOpen_compl
      (fun γ h w => mt (inv γ h w).1) fun _ h => mt (orbit_mono BQ ·) h.2,
    eventually_all.2 fun J : range fun x => {p : S | x ∈ orbit d p Q} => prob_position (j := j) big L (spreads_prob gap) (J.1.toFinite.isCompact_biUnion fun p _ => cP.smul p.1)
      (isOpen_orbit (d := d) (p := J.2.choose) oE.inv) inv (iUnion₂_subset fun p h => smul_set_subset_iff.2 fun u i =>
        orbit_symm (orbit_trans (QW.trans inter_subset_left) ⟨1, by simpa⟩ (J.2.choose_spec.ge h))) (mul_pos D0 s0)]
    with M ⟨s, U, fine, cU, deep, nigh⟩ large ⟨three, near⟩ shield bound I O 𝒰 _ K _ _ V _ out b Y bumps circle sound
  replace nigh := nigh bumps (det ▸ circle); replace shield (p) := shield p Y bumps circle; replace bound (J) := bound J Y bumps circle
  obtain ⟨c, set⟩ := nigh.setup det sound.potentials circle three (mod_cast (by linarith : (5 : ℝ) ≤ s)) (by linarith)
  have spot := (shield (k 1) 0 le_rfl).choose_spec.2.1.mono fun _ h => h.2.1
  obtain ⟨Z, good⟩ := Eventually.choice (show ∀ᶠ y in Y.gauss.mean.ae, ∃ Z : Centre m (rung M) 𝒰 out c Y.disc,
      (Z.A = .diagonal (step j) ∧ Z.y = fun i => Matrix.diagonal (step j) • (position j Y M y).2⁻¹ • (Y.pt y i).2) ∧ HasGaussianSequences Y ((Z.move (position j Y M y).2).ball · 10⁻¹) by
    filter_upwards [spot, sound.tidy, Y.incidence j] with y spot ty inc
    obtain ⟨Z, a, e⟩ := set.exists_centre det (sound.sized.smul ty.1 (isCompact_singleton (x := (position j Y M y).2⁻¹)) (γ := fun _ => _) (.of_forall fun _ => rfl))
      (by simpa [Leaf.Shtuka.incidence, Leaf.Shtuka.dual_sl_smul, fun (γ : SL(m + 1, ℚ_[ℓ])) (z : Leaf.Pt (m + 1)) =>
        show (γ • z).period = _ from z.period_smul γ.det_ne_zero] using inc) spot.close
    exact ⟨Z, ⟨a, e⟩, Centre.calm_ball_of_gaussian _ sound.sized (norm_det ((Z.det_move _).trans (a ▸ det))) ty.1 (by simpa only [Centre.move_smul, a] using! e)⟩)
  replace good := good.and (sound.tidy.and spot)
  refine ⟨fun y => ((Z y).move (position j Y M y).2).tubes (φ '' T) y, fun _ => Centre.tubes_anti _, good.mono fun y h x => Centre.tidy_tubes _ h.1.2 h.2.1 cpt,
    good.mono fun y h x k => ?_, fun U nU a => ?_, good.mono fun y h v hv d hd _ _ _ _ _ p l =>
      Centre.circles _ h.1.2 h.2.1 cpt sound.potentials sound.stationary slim hv hd p (one_pos.trans_le l.1) l.2, fun v hv θ θ0 => ?_⟩
  · exact h.1.1.1 ▸ ((Z y).spot_tubes cpt (h.1.1.1 ▸ h.2.2) k).imp fun _ => And.imp_left (TW ·)
  · obtain ⟨F, l, H⟩ := exists_meets (Y := Y) set.pos cpt cW (fun u h k s => thick (mul_mem_mul (near k s) h)) slim nU a
    refine ⟨F, l.trans WW, good.mono fun y h => ?_⟩
    filter_upwards [H y ((Z y).move (position j Y M y).2) (by rw [show ((Z y).move _).A.det = _ from (Z y).det_move _, h.1.1.1, norm_det det]; exact mod_cast NeZero.one_le)
      (fun i => by rw [Centre.move_smul, h.1.1.1]; exact congrFun h.1.1.2 i), eventually_ge_atTop 0] with s H p x k
    exact H x (Centre.tubes_anti _ (mul_le_mul_of_nonneg_right C₁ p) k)
  obtain ⟨μ, bd, μ0, mean, H⟩ := exists_local_mean (p := ((↑) : S → _)) (k := (k <| position j Y M ·)) (Q := Q) (s := 3 * D * volume.real A) haar sound ⟨cU, nigh.level⟩ set det spot cΩ cT AT
    fine cB nP TB (fun _ => cover _) (fun x => by
      refine le_trans (Weight.prob_mono _ fun y h => ?_) ((bound ⟨_, x, rfl⟩).trans (by grw [(law _).2 E oE vE.ne_top, small]; linarith))
      obtain ⟨γ, i⟩ := cell (position j Y M y)
      exact ⟨_, ⟨γ, rfl⟩, mem_iUnion₂.2 ⟨_, h, mem_smul_set_iff_inv_smul_mem.2 i⟩⟩) hv θ0.le fun p => (shield p θ θ0.le).imp fun σ ⟨a, b, c⟩ =>
        ⟨a, b.mono fun x h => ⟨h.1, fun o => h.2.2 _ (X.back_mem _) ⟨X.mem _, mt (inv _ (X.back_mem _) _).1 o⟩⟩, c.mono fun x h t w i => h t w (not_not.2 i)⟩
  refine ⟨((3 * D * volume.real A)⁻¹ * μ ·), by fun_prop, fun y => mul_nonneg (by positivity) (μ0 y), by rwa [Weight.const_mul, inv_mul_le_iff₀ (by positivity)],
    good.mono fun y h δ δ0 f hf a ha t high => ?_⟩
  replace H := H y h.2.1 h.2.2 _ h.1.1.1 h.1.1.2 δ δ0.le f hf a ha t <| high.mono fun x high k => high <| by
    have e : conjugate (Z y).det = conjugate ne := by simp only [h.1.1.1]
    have := (Z y).patch_subset _ (fun u h => by rw [e]; exact (slim _ ⟨u, h, rfl⟩).1) k
    rwa [e] at this
  have low := (law (k (position j Y M y))).1 A (fun _ h => φ.injective.mem_set_image.1 (WN (ΩW h)).2) cΩ
  have w0 := Y.gauss.mean.const_le (fun x => add_nonneg (cost_potential_mem_Icc θ0.le (f x)).1 ((defect_spec ha).2 x)) (.add (by unfold cost; fun_prop) (defect_spec ha).1)
  generalize (Y.gauss.mean fun x => cost θ (f x) + a x) = w at H w0 ⊢
  generalize (prob d).real _ = P at H low
  obtain ⟨z, z0, e⟩ : ∃ z ≥ 0, μ y = 3 * D * volume.real A * z := ⟨μ y / _, div_nonneg (μ0 y) (by positivity), (mul_div_cancel₀ _ (by positivity)).symm⟩
  have P0 := pos_of_mul_pos_right (s0.trans_le low) D0.le; have C0 : 0 ≤ C := by linarith only [C₁]
  beta_reduce; rw [e, inv_mul_cancel_left₀ (by positivity)]
  replace H : (t - C * (δ + z)) * P ≤ 8 * w := by linear_combination H + 2 * e + 6 * D * z * low + z * P * C₃ + δ * P * C₂
  generalize t - C * (δ + z) = t at H ⊢
  obtain neg | pos := le_total t 0; · exact (mul_nonpos_of_nonneg_of_nonpos σ0.le neg).trans (by positivity)
  exact le_of_mul_le_mul_right (by linear_combination t * share + t * low + D * H + w * (div_le_iff₀ v₁).1 C₄) v₁

end SteinbergForms.Canonical.Graph
