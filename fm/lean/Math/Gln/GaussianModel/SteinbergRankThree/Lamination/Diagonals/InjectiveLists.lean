import Gln.GaussianModel.SteinbergRankThree.Surface.Ultraproduct
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass Maass.Divisor Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

def Listed (S : Set (Frame Ω G P)) : Prop := ∀ (w : ℝ) (ψ C : Profile G), C ≠ 0 → ∃ (n : ℕ) (x : Fin n → P), ∀ t > (0 : ℝ), ∀ T ∈ S, ∀ T' ∈ S,
  Disjoint T.sites T'.sites → T.width + T'.width ≤ t * w → T.space ⊓ T'.space ⊓ ⨅ j, T.D T' (t • ψ) ⊔ T.K (x j) (t • C) ⊓ T'.space ≤ T.D T' (t • ψ)

theorem thin_fits_smul (S : Surface Ω G P) {w : ℝ} (p : 0 < w) :
    ∀ᶠ C : Profile G in thin G, ∀ t > (0 : ℝ), ∀ T ∈ S.frames, T.width = t * w → S.Fits T (t • C) := by
  filter_upwards [thin_support S.nhd_mem, (tendsto_peak_thin.const_mul S.bound).eventually_le_const ((mul_zero _).trans_lt p)] with C s l t q T m e
  exact ⟨m, (tsupport_smul_subset ..).trans s, by grw [peak_smul, max_eq_left q.le, mul_left_comm, l, e]⟩

theorem Listed.exists_excess_layer_le (h : Listed S.frames) {w : ℝ} (p : 0 < w) (w') (ψ : Profile G) : ∃ c : ℝ, ∀ φ ≤ ψ, ∀ t > (0 : ℝ), ∀ T T', S.Fits T (t • ψ) →
    S.Fits T' (t • ψ) → Disjoint T.sites T'.sites → T.width = t * w → T'.width = t * w' →
      exc (T.D T' (t • φ)) (T.D T' (t • ψ)) ≤ T.unit * T'.unit * t ^ 4 * (c * (ψ.area - φ.area)) := by
  obtain ⟨C, z, c⟩ := (thin_ne_zero.and (thin_fits_smul S p)).exists
  obtain ⟨n, x, h⟩ := h (w + w') ψ C z
  refine ⟨n * C.area, fun φ l t q T T' f f' d e e' => ?_⟩
  have l : t • φ ≤ t • ψ := le_def.2 fun g => mul_le_mul_of_nonneg_left (l g) (le_max_right ..)
  have c := c t q T f.mem e
  have k (j) : exc (T.D T' (t • φ)) (T.D T' (t • ψ) ⊔ T.K (x j) (t • C) ⊓ T'.space) ≤ T.unit * T'.unit * t ^ 4 * (C.area * (ψ.area - φ.area)) := by
    have a := S.excess_diagonal_jets₂ f f' d c (x j)
    have b := S.excess_diagonal_jets₂ (f.mono l) (f'.mono l) d c (x j)
    rw [excess_of_ge₂ (sup_le (Frame.D_le ..) (inf_le_inf_right _ (T.K_le ..)))] at a b
    refine (excess_mono₃ (le_sup_left (b := T.K (x j) (t • C) ⊓ T'.space)) le_rfl).trans ?_
    rw [excess_of_ge₂ (by gcongr)]
    simp only [area_smul, max_eq_left q.le] at a b; linarith
  refine (excess_mono₃ le_rfl (h t q T f.mem T' f'.mem d (by linarith))).trans ?_
  grw [excess_inf_le₂, excess_eq_zero₂.2 (Frame.D_le ..), excess_iInf_le_sum k (hasSum_fintype _)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith

theorem Listed.boxed (h : Listed S.frames) : S.Boxed := by
  intro w w' ψ ε p
  by_cases k : 0 < w ∧ 0 < w'; swap
  · exact ⟨0, 0, 0, nofun, fun t q T T' _ _ _ e e' =>
      (k ⟨pos_of_mul_pos_right (e ▸ T.width_pos) q.le, pos_of_mul_pos_right (e' ▸ T'.width_pos) q.le⟩).elim⟩
  obtain ⟨k, k'⟩ := k
  obtain ⟨c, layer⟩ := h.exists_excess_layer_le k w' ψ
  obtain ⟨δ, l, q⟩ := (((((ψ.tendsto_area_lower.const_sub ψ.area).const_mul c).eventually_le_const
    (u := ε * (w * w') ^ 2) (by rw [sub_self, mul_zero]; positivity)).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨η, r, i⟩ := (ψ.inside_lower q).exists_between
  obtain ⟨A, z, a, m, i⟩ := (thin_ne_zero.and ((thin_fits_smul S k).and (i.margin_right.and (thin_inGraphs ψ r)))).exists
  obtain ⟨n, x, h⟩ := h (w + w') (ψ.lower δ) A z
  refine ⟨n, _, _, fun _ => i, fun t q T T' f f' d e e' => ⟨x, ?_⟩⟩
  have s : t • ψ.lower δ ≤ t • ψ := le_def.2 fun g => mul_le_mul_of_nonneg_left (ψ.lower_le_self δ g) (le_max_right ..)
  refine (excess_mono₃ (le_trans ?_ (h t q T f.mem T' f'.mem d (by linarith))) le_rfl).trans ((layer _ (ψ.lower_le_self δ) t q T T' f f' d e e').trans ?_)
  · refine inf_le_inf_left _ (le_iInf fun j => (Finset.inf_le (mem_univ j)).trans (sup_le le_sup_right ?_))
    refine T.K_zero (x j) ▸ S.mul_le (f.mono s) (f'.mono s) d (a t q T f.mem e) (x j) fun u v => ?_
    simp only [Divisor.zero_apply, Divisor.smul_apply, max_eq_left q.le, mul_pos_iff_of_pos_left q, sub_zero, ← mul_add]
    exact fun a b => mul_le_mul_of_nonneg_left ((add_comm ..).trans_le (m v u b a)) q.le
  have := T.unit_pos; have := T'.unit_pos
  grw [l, T.rk_space, T'.rk_space, e, e']; linarith

end SteinbergRankThree.Lam
