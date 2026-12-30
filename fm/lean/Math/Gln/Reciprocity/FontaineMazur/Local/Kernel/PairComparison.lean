import Gln.Reciprocity.FontaineMazur.Local.Kernel.TameDivisors
import Gln.Reciprocity.FontaineMazur.Cover.Square.Defs
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Square

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K}

theorem exists_excess_le (G : Ground Λ) (V : Places P law) (Q Q' : Form K) (C : ℝ) :
    ∃ d₀, ∀ {d d'} {S S' : (Pt K → ℝ) → G.Sub}, d₀ ≤ d → d₀ ≤ d' → IsCurve V Q d S → IsCurve V Q' d' S' →
    ∀ {D F x}, Tame Q C D → Tame Q' C F → x ∉ tsupport D → ∀ ε > 0, ∃ θ > 0, ∀ {L ξ D'}, Tame Q C L → Tame Q C ξ →
    Thin θ x ξ → IsBump D' → (S' D').FinDeg → Fits F D D' →
    excess (S (L + D)) (S (L + ξ)) (S' (left x F)) (S' D') ≤ ε * deg ξ := by
  obtain ⟨c, hc, c0, above⟩ := exists_base_above K (C + 1) 1
  obtain ⟨A, tc, CA⟩ := ((eventually_tame_base Q' hc c0).and (eventually_ge_atTop C)).exists
  obtain ⟨b, b0, fibres⟩ := exists_isHomogeneous G V Q' (C + A)
  obtain ⟨N, hN, heavy, below⟩ := exists_null_above Q (C + C) (3 * C)
  obtain ⟨d₀, large⟩ := eventually_atTop.1 (fibres.and ((eventually_gt_atTop (2 * (C + A) * (C + A))).and
    ((eventually_gt_atTop (2 * (C + C + C) * (C + C + C))).and ((eventually_ge_atTop (3 * C + 2 * b)).and (eventually_gt_atTop (Weil.deg N + b))))))
  refine ⟨d₀, fun {d d' S S'} hd hd' h h' D F x tD tF hx ε pos => ?_⟩
  obtain ⟨fibres, room', -⟩ := large d' hd'
  obtain ⟨-, -, room, d₁, d₂⟩ := large d hd
  have C0 := tD.zero_le
  have A0 := tc.zero_le
  have x0 := x.frequency_pos₂
  have d0 := h.pos
  have d0' := h'.pos
  obtain ⟨M, M0, hM⟩ := exists_deg_jets_le h C
  obtain ⟨M', -, hM'⟩ := exists_deg_jets_le h' A
  obtain ⟨m, y⟩ := fibres h' (tF.mono (by linarith))
  obtain ⟨η, small, ⟨η0, η1⟩, -, ηx⟩ := ((((Continuous.tendsto' (f := fun η : ℝ => η * Weil.deg c / d' * (M + Weil.wt N) +
    (M' * (η * Weil.deg c) / d' - (S' F).deg) * (x.freq + η) + (S' F).deg * x.freq) (by fun_prop) 0 0 (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).eventually_le_const (mul_pos d0 pos)).and
    (Eventually.and (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT (half_pos x0)))).exists
  have tη : Tame Q' A (η • base c) := tc.smul η0.le (by nlinarith) tc.livesNear
  have tF' := tF.add tη
  obtain ⟨m', y'⟩ := fibres h' tF'
  have w := areSections_square h h' tF'.isBump y' (by linarith)
  have dim := val_jets h' tF.isDivisor tη.isDivisor (tF'.admissible room')
  have height := hM' (tF.mono CA) tη (tF'.admissible room')
  have c1 := tη.isDivisor.deg_nonneg
  rw [deg_smul, deg_base] at dim height c1
  rw [mul_comm, ← eq_div_iff d0'.ne'] at dim
  rw [← le_div_iff₀' d0'] at height
  obtain ⟨r, hr, freq⟩ := Metric.continuous_iff.1 Pt.continuous_frequency x η η0
  obtain ⟨θ, apart, fits, θ0, θr⟩ := ((eventually_apart hx).and ((eventually_fits tF.isBump tF.livesNear above η0).and (Ioo_mem_nhdsGT hr))).exists
  refine ⟨θ, θ0, fun {L ξ D'} tL tξ thin hD' fin fits' => ?_⟩
  have freq {y} (hy : 0 < ξ y) := abs_lt.1 (freq y ((thin.near y hy.ne').trans_lt θr))
  have adm := ((tL.add tD).add tξ).admissible room
  have adm' : Admissible d (L + ξ) := ((tL.add tξ).mono (by linarith)).admissible room
  have sup := pair_sup h tL.isDivisor tD.isDivisor tξ.isDivisor (apart ξ thin) adm
  have lo := h.slopesGE (a := b * x.freq - Weil.wt N) (tL.add tD).1 tξ.1 adm fun t ht y hy => by
    rw [← Lowering.fibreSlope]
    linarith [(abs_le.1 ((tL.add tD).abs_fibreSlope_sub_le tξ ht d y)).1, mul_le_mul_of_nonneg_right d₁ y.frequency_pos₂.le,
      mul_le_mul_of_nonneg_left (by linarith [(freq hy).1] : x.freq ≤ 2 * y.freq) b0]
  rw [h.map_add_add tL.isDivisor tD.isDivisor tξ.isDivisor (apart ξ thin)] at lo
  have inside {X X'} (hX : IsBump X) (hX' : IsBump X') (f : Fits (F + η • base c) X X') :
      G.tensor.square S S' (F + η • base c) ⊓ G.tensor.left (S L) ≤ G.tensor.left (S (L + X)) ⊔ G.tensor.right (S' X') := by
    simpa only [h'.map_zero, TopHomClass.map_top, inf_top_eq, zero_add] using
      h.isWeakCurve.square_inf_le h'.isWeakCurve G.tensor hX hX' f tL.isDivisor .zero
  have key := excess_le (s := Weil.wt N) lo.finDeg_right (h.finDeg (tL.add tξ).1 adm') (y.slopesGE x).finDeg_right fin
    (w.degGE.finDeg.inf (G.tensor.finDeg_left (h.finDeg tL.1 (adm'.of_add_left tξ.nonneg)))) (by rw [sup]; exact inf_le_right)
    (le_inf (inside tD.isBump hD' (fits'.mono (le_add_of_nonneg_right tη.nonneg) le_rfl le_rfl))
      (inside tξ.isBump (tF.isBump.left x) (fits thin))) lo (y.slopesGE x) (by linarith)
  rw [sup, y.val_eq, y.deg_eq] at key
  have tL' : Tame Q (C + C) L := tL.mono (by linarith)
  have full := sub_nonneg.2 (w.slack_le h hN b0 tL' (tL.add tξ) (below tL') (below (tL.add tξ)) (by linarith) (by linarith) (by linarith))
  rw [slack_sub h tL.isBump tξ.isBump] at full
  have weight : wt ξ ≤ (x.freq + η) * deg ξ := tξ.isDivisor.integral_mul_le tξ.integrable_wt fun y hy => by linarith [(freq hy).2]
  have ξ0 := tξ.isDivisor.deg_nonneg
  refine le_of_mul_le_mul_left ?_ d0
  linear_combination mul_le_mul_of_nonneg_left key d0.le + full +
    ((S' F).deg * x.freq + Weil.wt N * val (S' F)) * val_jets h tL.isDivisor tξ.isDivisor adm' +
    (d * ((S L).deg - (S (L + ξ)).deg) + Weil.wt N * deg ξ) * dim +
    mul_le_mul_of_nonneg_left (hM tL tξ adm') (div_nonneg c1 d0'.le) + mul_le_mul_of_nonneg_left weight y'.height_nonneg +
    mul_le_mul_of_nonneg_left height (by positivity : 0 ≤ (x.freq + η) * deg ξ) + mul_le_mul_of_nonneg_left small ξ0

end FontaineMazurTheory.Local.Kernel
