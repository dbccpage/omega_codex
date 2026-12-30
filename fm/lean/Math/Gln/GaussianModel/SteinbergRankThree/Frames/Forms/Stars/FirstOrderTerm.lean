import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Stars.SpanningCount
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Stars.BoxBounds

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology Finset Upper

variable [Datum] (σ : Scale)

theorem Upper.spanning_sharp {h : ℝ} (ph : 0 < h) : ∃ c > (0 : ℝ), ∃ M, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], M ≤ Fintype.card ι →
    ∀ {w t : ι → ℝ} {o τ s ε}, (∀ b, 0 < w b) → (∀ b ≠ o, 0 < t b) → (∀ b ≠ o, t b ≤ τ) → ∑ b ∈ univ.erase o, t b ≤ s → 0 < τ → 0 < ε →
      Spanning σ w o t (c * Fintype.card ι * τ) ((chi + ε) * (∑ b, w b + s / 3 + h * Fintype.card ι * τ) ^ 2 + ε) := by
  obtain ⟨C, Δ, k⟩ := exists_span_sharp chi_pos spans_chi Casimir.hasDuals
  obtain ⟨c, pc, l⟩ := exists_pos_mul_lt ph C
  refine ⟨c, pc, (k _ (half_pos pc)).imp fun M k ι _ _ big w t o τ s ε pw pt le sum pτ pε => ?_⟩
  have : Nonempty ι := ⟨o⟩
  have W : 0 < ∑ b, w b := sum_pos (fun b _ => pw b) univ_nonempty
  have u : 0 < c * Fintype.card ι * τ := by positivity
  have q (b) (m : b ∈ univ.erase o) := (pt b (ne_of_mem_erase m)).le
  have ps := (sum_nonneg q).trans sum
  refine .of_tendsto (Δ := Δ) (x := fun i => (chi + ε) * (expo (∑ b, w b) i + expo s i / 3 + C * expo (c * Fintype.card ι * τ) i) ^ 2) pt
    ((((((tendsto_exponent_div W.le).add ((tendsto_exponent_div ps).div_const 3)).add ((tendsto_exponent_div u.le).const_mul (C : ℝ))).pow 2).const_mul
      (chi + ε)).congr fun _ => by ring) (lt_add_of_le_of_pos ?_ pε) fun 𝕜 => ?_
  · have := chi_pos; simp only [← mul_assoc]; gcongr
  filter_upwards [(tendsto_exponent_atTop W).eventually (k ε pε 𝕜), scaledExponent_sum (S := univ) fun b _ => (pw b).le, (tendsto_exponent_atTop u).eventually_ge_atTop 3,
    eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => scaledExponent_mono (σ := σ) (le b n),
    ((tendsto_exponent_div pτ.le).const_mul (c / 2 * Fintype.card ι)).eventually_lt (tendsto_exponent_div u.le) (by gcongr; linarith),
    eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => scaledExponent_pos (σ := σ) (pt b n), scaledExponent_sum q, scaledExponent_mono sum] with i k s three le lt pos e sum
  refine k ι big _ _ o (expo τ i) _ _ s.symm (ord_root ..) (le_trans ?_ sum) (fun b => ?_) ?_ three
  · rw [e, ← sum_erase (a := o) _ (by simp)]; exact sum_le_sum fun b m => by simp [ord, ne_of_mem_erase m]
  · by_cases n : b = o <;> simp [ord, n, pos, Nat.le_succ_of_le, le]
  · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by simpa using σ.N_pos i)] at lt; exact lt.le

variable {σ} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_star_sharp {h : ℝ} (ph : 0 < h) : ∃ M, ∀ (ι : Type) [Fintype ι], M ≤ Fintype.card ι → ∀ {T} {L : ι → _}, T ∈ frames K →
    (∀ i, L i ∈ frames K) → (∀ i, Disjoint T.sites (L i).sites) → (Pairwise fun i j => Disjoint (L i).sites (L j).sites) →
      ∀ {α φ : ι → Profile 𝔾} {β}, (∀ i, InGraphs (α i) β (φ i)) → ∀ t > 0, (∀ i, (α i).peak ≤ t) →
        exc (T.space ⊓ univ.inf fun i => (L i).space) (⨅ x, T.K x β ⊔ univ.sup fun i => (L i).K x (φ i)) ≤
          T.unit * (T.width + ∑ i, ((L i).width + rate / 3 * (α i).peak + h * t)) ^ 2 * ∏ i, ((L i).unit * (α i).area) := by
  classical
  have := rate_pos; have := chi_pos
  obtain ⟨h, ph, l⟩ := exists_pos_mul_lt ph (4 * rate)
  obtain ⟨c, pc, M, span⟩ := spanning_sharp σ ph
  refine ⟨M + 1, fun ι _ big T L m n root leaves α φ β i t pt le => ?_⟩
  have := T.unit_pos; have := T.width_pos; have := sum_nonneg (s := univ) fun i _ => (L i).width_pos.le
  have : 0 ≤ ∑ i, (α i).peak := sum_nonneg (by simp)
  trans T.unit * (T.width + ∑ i, (L i).width + rate / 3 * ∑ i, (α i).peak + rate * h * Fintype.card (Option ι) * t) ^ 2 * ∏ i, ((L i).unit * (α i).area)
  · refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ ?_))
      (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => excess_frames_le m n root leaves i (μ := c * Fintype.card (Option ι) * (t + ε))
        (r := (chi + ε) * ((T.width + ∑ i, (L i).width) / rate + (∑ i, ((α i).peak + ε)) / 3 + h * Fintype.card (Option ι) * (t + ε)) ^ 2 + ε) e
        (by positivity) (by positivity) fun w _ a x q l => x ▸ span _ (by simp; omega) a q ?_ ?_ (by positivity) e)
    · fun_prop
    · simp only [add_zero]; field_simp; rw [rate_sq]
    · rintro (_ | i) n; exacts [(n rfl).elim, by linarith [l i, le i]]
    · simpa [Fintype.sum_option] using sum_le_sum (s := univ) fun i _ => l i
  simp only [sum_add_distrib, ← add_assoc, sum_const, card_univ, nsmul_eq_mul, ← mul_sum _ _ (rate / 3)]; gcongr _ * (_ + ?_) ^ 2 * _
  · exact prod_nonneg fun i _ => mul_nonneg (L i).unit_pos.le (α i).area_nonneg
  have : (Fintype.card (Option ι) : ℝ) ≤ 4 * Fintype.card ι := by norm_cast; simp; omega
  grw [← l.le, this]; apply le_of_eq; ring

end SteinbergRankThree.Lam
