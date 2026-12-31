import Gln.GaussianModel.QuaternionForms.Completion.Twist.TwistedAction
import Gln.GaussianModel.QuaternionForms.Completion.Twist.SeriesSpace
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Theorems

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Global Translations
open PowerSeries (X C)
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries PowerSeries.WithPiTopology
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {o : α.Place} {A : o.Germ} {Γ : Ideals α} {κ : Measure Z} {Ω : Set (RankType (Entire L))}

theorem Measured.exists_seed {T : Line L} {e : T.Parts} {μ} (H : Measured A e μ) (pos : μ ≠ 0) : ∃ τ, Seed A τ := by
  have := H.finite
  have : NeZero μ := ⟨pos⟩
  have m := measurableSet_orbit o
  obtain ⟨R, big⟩ := exists_return o ((μ.real univ)⁻¹ * sSup ((fun σ => (expo σ)⁻¹) '' H.compact.choose))
  have low : 1 ≤ R.factor μ := by
    refine le_trans (b := ∫⁻ _, .ofReal (μ.real univ)⁻¹ ∂μ) ?_ (lintegral_mono_ae (H.compact.choose_spec.2.mono fun σ i => ENNReal.ofReal_le_ofReal ?_))
    · simp [ENNReal.ofReal_inv_of_pos measureReal_univ_pos, ENNReal.inv_mul_cancel, pos]
    · grw [exponent_mul₂, ← big, ← le_csSup (H.compact.choose_spec.1.bddAbove_image (f := fun σ => (expo σ)⁻¹) (continuous_expMap₂.inv₀ (by simp)).continuousOn) ⟨σ, i, rfl⟩] <;> simp
  have fin : R.factor μ ≠ ∞ := let ⟨M, b⟩ := H.bounded R
    ne_top_of_le_ne_top (b := ∫⁻ _, .ofReal M ∂μ) (by simp; finiteness) (lintegral_mono_ae (b.mono fun _ => ENNReal.ofReal_le_ofReal))
  obtain ⟨τ, t⟩ := exists_limit e α m R.near
  have const (q) (p : q ⫫ (T.act, τ)) : τ ((entire L).ofConst q) = e o.orbit * C q := tendsto_nhds_unique (t _ (by apart!) (by apart!)) <| by
    simp [glue, T.const q (by apart!), ← Finset.sum_mul, sum_parts e _ m]
  have one : τ 1 = e o.orbit := by simpa using const 1 (by apart)
  have seriesRank_eq_length {a : Entire L} {s} (p : a ⫫ T.act) (q : a ⫫ τ) (w : Within 0 s (A.ι a)) : SRk ⊤ (img (τ.pad a)) = R.factor μ * len (A.ι a) := by
    refine le_antisymm ((corank_eq_iSup _).trans_le (iSup_le fun N => ?_)) ((H.factor_mul_len_le_seriesRank R p w (t a p q)).trans ?_)
    · grw [← H.level_le R p w (t a p q) N, Act.pad, gauge_pad _ (by simp) (by simp), ← one]
      exact SRk.anti_right (sup_le_sup_right (img_le_img.2 ⟨τ 1, by simp [add_mul, sub_mul]⟩) _)
    · exact (corner_le _ (part_idem e m) (img_le_colon (q := 1) (by simp [← one, Act.pad, mul_add, mul_sub]) (self_mem_img _))).trans (SRk.mono_left le_top)
  obtain ⟨q, ⟨i, r⟩, p⟩ := (apart_unit (z := τ)).symm.exists_fresh
    (exists_idempotent (Const L) ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal (a := (R.factor μ)⁻¹) zero_le_one (by simpa)))
    (by simp [← smul_mul'])
  have idem : (C q : (Const L)⟦X⟧) * C q = C q := by rw [← map_mul, i]
  obtain ⟨ρ, -, c⟩ := (Act.preserves_img_of_apart (by apart : C q ⫫ τ)).exists_sub idem apart_unit apart_unit
  have cut (a) (d : a ⫫ (ρ, τ, q)) : ρ a = C q * τ a := by
    rw [c (by apart!) (by apart!) (Series.C_apart₁ (by apart!)).symm, (Series.C_apart₁ (by apart! : τ a ⫫ q).symm).symm.comm.right_comm, idem]
  refine ⟨A.const.toNHom.series.toAct.comp ρ, .of_fresh ((ρ, τ, q), T.act) (fun x d => ?_) fun a s d w => ?_⟩
  · have : ρ ((entire L).ofConst x) = C x * ρ 1 := by
      rw [(Series.C_apart₁ (Act.apply_apart (by apart!) one_apart : ρ 1 ⫫ x).symm).comm.eq, cut _ (by apart!), cut 1 (by apart), const x (by apart!), one, mul_assoc]
    simp [this]
  · have : ρ.pad a = C q * τ.pad a + (1 - C q) := by rw [Act.pad, Act.pad, cut a (by apart!), cut 1 (by apart)]; noncomm_ring
    rw [Act.pad_comp, Act.pad_eq]
    refine (seriesRank_map_of_surjective _ A.surjective_const _).trans ?_
    rw [this, seriesRank_idempotent_mul_add i (by apart!), seriesRank_eq_length (by apart!) (by apart!) w, r, ENNReal.ofReal_toReal (by simpa using (one_pos.trans_le low).ne'),
      ENNReal.inv_mul_cancel_left (one_pos.trans_le low).ne' fin]

theorem nonempty_seriesSpace (T : Chart Γ κ Ω) (h : o.orbit ⊆ Ω) (n : A.Normal Γ) : Nonempty (SeriesSpace A.F) := by
  obtain ⟨⟨e⟩, w, c⟩ := T.nonempty_parts, exists_isCut o.D
  have u : ENNReal.ofReal T.unit ≠ 0 := by simpa using T.unit_pos
  let w' : Profile Z := ⟨fun σ => w σ * (expo σ)⁻¹, by fun_prop (disch := simp), by simp, w.compact.mul_right⟩
  have H : Measured A e (T.unit⁻¹ • w').measure := ⟨inferInstance, ⟨_, Profile.isCompact_tsupport _, (Profile.ae_pos _).mono fun _ => Profile.mem_tsupport⟩,
    fun p m s => by
      have k := (continuous_spot o).measurable m
      rw [Profile.measure_smul, setLIntegral_smul_measure, ENNReal.ofReal_inv_of_pos T.unit_pos, ← ENNReal.mul_right_inj u (by simp), smul_eq_mul,
        ENNReal.mul_inv_cancel_left u (by simp)]
      refine (T.order_eq e h n c p m s).trans ((lintegral_indicator k _).symm.trans (.trans ?_ (lintegral_indicator k _)))
      simp [Profile.lintegral_measure, indicator, w', ENNReal.ofReal_mul, mul_assoc]⟩
  obtain ⟨σ, p⟩ := Profile.ne_zero_iff.1 (Profile.mass_pos.1 (c.mass ▸ covolume_pos o.D))
  obtain ⟨τ, s⟩ := H.exists_seed (Profile.measure_zero (D := Z) ▸ Profile.measure_injective.ne
    (Profile.smul_ne_zero (inv_pos.2 T.unit_pos) (Profile.ne_zero_iff.2 ⟨σ, by simpa [w']⟩)))
  exact s.nonempty_seriesSpace

end QuaternionForms.Twist
