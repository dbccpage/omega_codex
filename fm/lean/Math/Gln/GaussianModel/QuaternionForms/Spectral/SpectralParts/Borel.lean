import Gln.GaussianModel.QuaternionForms.Spectral.SpectralParts.ExpandingSubmodule

noncomputable section
namespace QuaternionForms.Parts
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E R : Type} [VField E] [NRing R] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} {ρ ρ' ρ'' τ σ : Act R (𝒪 E)} {f : E} {ε : ℝ}
  {V : Set (Pt R)}

theorem maps_congr (m : ρ.gen.Maps τ.gen f) (e : ∀ a, a ⫫ z → σ a = τ a) : ρ.gen.Maps σ.gen f :=
  let ⟨w, k⟩ := m.exists_frame
  .of (z, w) (by simpa [e 1 one_apart] using m.left) fun a p => by simpa [e a (apart_prod.1 p).1] using k a (apart_prod.1 p).2

theorem isSummandQuotient_congr (d : ρ.IsSummandQuotient ρ' ρ'') (e : ∀ a, a ⫫ z → τ a = ρ a) : τ.IsSummandQuotient ρ' ρ'' :=
  let ⟨u, h⟩ := d.sub.exists_frame
  let ⟨w, k⟩ := d.quot.exists_frame
  ⟨e 1 one_apart ▸ d.add, .of (z, u) (e 1 one_apart ▸ d.sub.left) fun a p => e a (apart_prod.1 p).1 ▸ h a (apart_prod.1 p).2,
    .of (z, w) d.quot.left fun a p => e a (apart_prod.1 p).1 ▸ k a (apart_prod.1 p).2⟩

theorem rank_le (m : ρ.gen.Maps τ.gen f) (V) : ‖f‖ ≤ τ.measure.real V + ρ.measure.real Vᶜ := by
  obtain ⟨ν, l, k, e⟩ := m.exists_measure
  simpa [e, Measure.real] using ENNReal.toReal_le_add ((measure_univ_le_add_compl V).trans (add_le_add (k V) (l Vᶜ))) (by simp) (by simp)

theorem real_le (d : ρ.IsSummandQuotient ρ' ρ'') (m : τ.gen.Maps ρ.gen (τ 1)) (V) : τ.measure.real V ≤ ρ'.measure.real V + ‖(ρ'' 1 * τ 1 : E)‖ := by
  have M := d.quot.gen.mul m
  set h : E := ρ'' 1 * τ 1
  obtain ⟨t, q⟩ := OpField.regular h
  have K {x : E} (l : τ 1 * x = x) : τ 1 * (1 - t * h) ∣ x ↔ h * x = 0 :=
    ⟨fun ⟨y, e⟩ => by simp [e, ← mul_assoc, maps_right M, mul_sub, q], fun e => ⟨x, by simp [mul_assoc, sub_mul, e, l]⟩⟩
  obtain ⟨τ', τ'', D, u, w, -⟩ := Act.exists_isSummandQuotient (ρ := τ) (z := (τ, ρ'', h)) (f := τ 1 * (1 - t * h)) (by simp [← mul_assoc]) (fun a p => by
    obtain ⟨p, q, r⟩ := by simpa only [apart_prod] using p
    rw [K (by simp [← mul_assoc]), ← mul_assoc, ← maps_apply M p q r, mul_assoc, (K (by simp [← mul_assoc])).1 dvd_rfl, mul_zero])
    apart_unit apart_unit
  have L := maps_left D.sub.gen
  have N := L ▸ m.mul D.sub.gen
  have l := (d.gen.maps_sub N (unit_dvd.2 <| (quot_mul_eq_zero d N.left).1 (by simpa [h, mul_assoc, L] using (K L).1 w))).measure_le_of_injective le_rfl V
  have k := (quot_mul_eq_zero D (by simp [← mul_assoc])).2 (unit_dvd.1 u)
  rw [← mul_assoc, maps_right D.quot.gen, mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at k
  rw [D.measure, measureReal_add_apply]
  exact add_le_add (ENNReal.toReal_mono (by simp) l) (by grw [measureReal_mono (subset_univ V), real_univ, k, rank_mul_le_right])

variable [VComplete E]

theorem exists_near (ρ : Act R (𝒪 E)) (m : MeasurableSet V) (p : 0 < ε) :
    ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ'.measure.real Vᶜ ≤ ε ∧ ρ''.measure.real V ≤ ε := by
  obtain ⟨A, _, _, χ, φ, ι, e, -, I⟩ := exists_algebra ρ
  obtain ⟨K, s, c, l⟩ := m.exists_isClosed_sdiff_lt (measure_ne_top ρ.measure _) (ENNReal.ofReal_pos.2 p).ne'
  obtain ⟨K', s', c', l'⟩ := m.compl.exists_isClosed_sdiff_lt (measure_ne_top ρ.measure _) (ENNReal.ofReal_pos.2 p).ne'
  obtain ⟨u, u₀, u₁, -⟩ := exists_continuous_zero_one_of_isClosed c c' (disjoint_compl_right.mono s s')
  obtain ⟨F, G, f, g, N⟩ := Pt.exists_sub_near (u := fun x => 6 * u x - 3) (by fun_prop) one_pos
  obtain ⟨a, -, -, A⟩ := (f.isContinuousPotential₂.comap φ (mapsTo_univ _ _)).exists_len (Pt.anchored_above ι) subset_rfl one_pos
  obtain ⟨b, C, W, B⟩ := (g.isContinuousPotential₂.comap φ (mapsTo_univ _ _)).exists_len (Pt.anchored_above ι) subset_rfl one_pos
  obtain ⟨χ', χ'', D, P, Q⟩ := exists_expanding (ρ := χ) (b := b) a <| ne_top_of_le_ne_top (lintegral_const_lt_top (ENNReal.ofReal_ne_top (r := C))).ne
    (lintegral_mono_ae (I.mono fun x i => by simpa using (W x i).len_le))
  have d := isSummandQuotient_congr (D.pull φ) e
  rw [D.measure, ae_add_measure_iff] at I
  have T {ν : Measure (Pt _)} {K V} (c : IsClosed K) (l : ρ.measure (V \ K) < .ofReal ε) (k : ν.map (Pt.comap φ) ≤ ρ.measure)
      (h : ∀ᵐ x ∂ν, x.comap φ ∉ K) : (ν.map (Pt.comap φ)).real V ≤ ε := ENNReal.toReal_le_of_le_ofReal p.le <| by
    rw [← measure_sdiff_null (t := K) (by rwa [Measure.map_apply (by fun_prop) c.measurableSet, measure_eq_zero_iff_ae_notMem])]
    exact (k _).trans l.le
  have M := d.measure
  refine ⟨_, _, d, ?_⟩
  simp only [Act.measure_comp_toAct] at M ⊢
  refine ⟨T c' l' (M ▸ Measure.le_add_right le_rfl) ?_, T c l (M ▸ Measure.le_add_left le_rfl) ?_⟩
  · filter_upwards [I.1, P] with x i h k
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith [g.nonneg (x.comap φ)])).1 ((A x i).1.trans (h.trans (B x i).2))
    linarith [show u _ = 1 from u₁ k, (abs_le.1 (N (x.comap φ))).2]
  · filter_upwards [I.2, Q] with x i h k
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith [f.nonneg (x.comap φ)])).1 ((B x i).1.trans (h.trans (A x i).2))
    linarith [show u _ = 0 from u₀ k, (abs_le.1 (N (x.comap φ))).1]

theorem exists_exact (ρ : Act R (𝒪 E)) (m : MeasurableSet V) : ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ'.measure Vᶜ = 0 ∧ ρ''.measure V = 0 := by
  obtain ⟨δ, a, p, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose σ τ d S T using fun n => exists_near ρ m (p n)
  let A (k) := {x : E | ∃ n ≥ k, σ n 1 * x = x}
  have B {k x} : x ∈ A k → ρ 1 * x = x ∧ ∀ l ≥ k, ‖τ l 1 * x‖ ≤ 2 * δ k := fun ⟨n, g, e⟩ => by
    refine ⟨by rw [← e, ← mul_assoc, maps_left (d n).sub.gen], fun l f => ?_⟩
    grw [← e, ← mul_assoc, rank_mul_le_left, rank_le ((d l).quot.gen.mul (d n).sub.gen) V, S, T, a.antitone g, a.antitone f, two_mul]
  have small {ε} (p : 0 < ε) : ∀ᶠ k in atTop, δ k < ε / 2 := t.eventually_lt_const (half_pos p)
  let I : RIdeal E := .mk' {x | ρ 1 * x = x ∧ Tendsto (fun n => τ n 1 * x) atTop (𝓝 0)} (by simp)
    (fun _ h _ k => by simpa [mul_add, h.1, k.1] using h.2.add k.2) fun _ h b => by simpa [← mul_assoc, h.1] using h.2.mul_const b
  have C {x : E} (h : ∀ ε > 0, ∃ y : E, dist x y < ε ∧ ρ 1 * y = y ∧ ∀ᶠ n in atTop, ‖τ n 1 * y‖ < ε) : x ∈ I := by
    refine ⟨(isClosed_eq (continuous_const_mul (ρ 1 : E)) continuous_id).closure_subset
      (Metric.mem_closure_iff.2 fun ε p => (h ε p).imp fun _ k => ⟨k.2.1, k.1⟩), NormedAddGroup.tendsto_nhds_zero.2 fun ε p => ?_⟩
    obtain ⟨y, l, -, k⟩ := h _ (half_pos p)
    filter_upwards [k] with n k
    grw [norm_le_norm_add_norm_sub' _ (τ n 1 * y), ← mul_sub, rank_mul_le_right _ (x - y), ← dist_eq_norm]
    linarith
  obtain ⟨e, X⟩ := exists_img (I := I) <| isClosed_of_closure_subset fun x i => C fun ε p =>
    (Metric.mem_closure_iff.1 i ε p).imp fun _ k => ⟨k.2, k.1.1, NormedAddGroup.tendsto_nhds_zero.1 k.1.2 ε p⟩
  have J {x} : e ∣ x ↔ x ∈ I := by rw [← X, mem_img]
  obtain ⟨O, Z⟩ := J.1 dvd_rfl
  obtain ⟨ρ', ρ'', D, u, w, -⟩ := Act.exists_isSummandQuotient (z := (ρ, τ)) O (fun a p => J.2 ⟨by simp [← mul_assoc], by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 Z)
    grw [← mul_assoc, quot_apply (d n) (apart_prod.1 p).1 ((apart_prod.1 p).2.symm.apply n).symm, ← Act.coe_mul_unit, mul_assoc, rank_mul_le_right]⟩)
    apart_unit apart_unit
  have l : ρ'.measure.real Vᶜ ≤ 0 := ge_of_tendsto' (by simpa using t.add (J.1 w).2.norm) fun n => by grw [real_le (d n) D.sub.gen, S]
  have k : ρ.measure.real V ≤ ‖(ρ' 1 : E)‖ := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨k, c⟩ := exists_closure (A := A) (fun _ _ g _ ⟨n, f, e⟩ => ⟨n, g.trans f, e⟩) (fun ε p => (small p).exists.imp fun k g x i l =>
      ⟨σ (max l k) 1 * x, ⟨_, le_max_left l k, by simp [← mul_assoc]⟩, by
        have := (B i).2 _ (le_max_right l k)
        rw [quot_one (d _), sub_mul, (B i).1, ← dist_eq_norm] at this
        linarith⟩) (half_pos p)
    obtain ⟨n, g, f⟩ := ((small p).and (eventually_ge_atTop k)).exists
    obtain ⟨y, i, q⟩ := c (σ n 1) ⟨n, f, Act.coe_unit_mul⟩
    have Y := rank_le_of_dvd <| u.trans <| J.2 <| C (x := y) fun ε p =>
      let ⟨k, g⟩ := (small p).exists
      (Metric.mem_closure_iff.1 (i k) ε p).imp fun _ h => ⟨h.2, (B h.1).1, eventually_atTop.2 ⟨k, fun n f => by linarith [(B h.1).2 n f]⟩⟩
    grw [(d n).measure, measureReal_add_apply, T, measureReal_mono (subset_univ V), real_univ, norm_le_norm_add_norm_sub' _ y, ← dist_eq_norm]
    linarith
  rw [D.measure, measureReal_add_apply, ← real_univ, ← measureReal_add_measureReal_compl m] at k
  exact ⟨ρ', ρ'', D, (measureReal_eq_zero_iff).1 (l.antisymm measureReal_nonneg), (measureReal_eq_zero_iff).1 (le_antisymm (by linarith) measureReal_nonneg)⟩

end QuaternionForms.Parts
