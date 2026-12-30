import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Main

noncomputable section

namespace SteinbergRankThree.Coordinates.Thin
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real Matrix Many
open Fintype (card)

variable [Datum] {σ : Scale} {J α β γ : Type} {ι ι' κ κ' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {𝕜 : Coef} {M C p q r s : ℝ}

omit [Datum] in
theorem tendsto_ratio {d} (s : HasSize ι d p) (t : HasSize ι' d q) (h : 0 < q) : Tendsto (fun i => (card (ι i) / card (ι' i) : ℝ)) σ.𝒰 (𝓝 (p / q)) :=
  (s.tendsto.div t.tendsto h.ne').congr' <| (t.tendsto.eventually_ne h.ne').mono fun _ n => div_div_div_cancel_right₀ (div_ne_zero_iff.1 n).2 ..

def Entries (𝕜 : Coef) (r : ℝ) (T : Matrix α β Cl) : Prop := ∀ u v, T u v ∈ 𝕜 ∧ ‖T u v‖ ≤ r

theorem Entries.mulVec [Fintype β] {T : Matrix α β Cl} {x : β → Cl} (h : Entries 𝕜 (exp r) T) (k : ∀ v, x v ∈ 𝕜 ∧ ‖x v‖ ≤ s) (p : 0 ≤ s) (u) :
    (T *ᵥ x) u ∈ 𝕜 ∧ ‖(T *ᵥ x) u‖ ≤ exp r * s :=
  ⟨sum_mem fun v _ => mul_mem (h u v).1 (k v).1,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun v _ => by grw [norm_mul, (h u v).2, (k v).2]⟩

theorem over_mul {b : Tests J κ ι} {b' : Tests J κ' ι'} (h : Over 𝕜 b) (h' : Over 𝕜 b') {T : ∀ i, Matrix (ι i) (ι' i) Cl}
    (t : ∀ᶠ i in σ.𝒰, Entries 𝕜 (exp (C * σ.N i)) (T i)) : Over 𝕜 fun a i => b a i * T i := by
  obtain ⟨B, l⟩ := h.bounded
  have k : ∀ᶠ i in σ.𝒰, ∀ a, Entries 𝕜 (exp ((B + C) * σ.N i)) (b a i * T i) := by
    filter_upwards [l, t, h.mem] with i l t m a u v
    rw [add_mul, exp_add]
    exact Entries.mulVec (fun u v => ⟨m a u v, l a u v⟩) (t · v) (exp_nonneg _) u
  exact ⟨h'.poly, h'.nonempty, ⟨_, k.mono fun _ k a u v => (k a u v).2⟩, k.mono fun _ k a u v => (k a u v).1⟩

theorem exists_equations [Fintype α] [Fintype β] [DecidableEq α] {T : Matrix β α Cl} {L : Matrix α β Cl} (t : Entries 𝕜 r T) (l : Entries 𝕜 r L)
    (e : L * T = 1) : ∃ s : Finset (β → Cl), s.card + card α ≤ card β ∧ (∀ v ∈ s, ∀ u, v u ∈ 𝕜) ∧ ∀ x, (∀ v ∈ s, v ⬝ᵥ x = 0) → T *ᵥ L *ᵥ x = x := by
  classical
  obtain ⟨s, sub, c, span, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn Cl (Set.range (T * L - 1).row)
  refine ⟨s, ?_, fun v m u => ?_, fun x h => ?_⟩
  · grw [c, ← rank_eq_finrank_span_row, ← rank_one (R := Cl) (n := α), ← e, rank_mul_le_right]
    exact rank_add_rank_le_card_of_mul_eq_zero (by simp [Matrix.sub_mul, Matrix.mul_assoc, e])
  · obtain ⟨v, rfl⟩ := sub m
    refine sub_mem (sum_mem fun k _ => mul_mem (t v k).1 (l k u).1) ?_
    rw [Matrix.one_apply]; split; exacts [one_mem _, zero_mem _]
  · have : (T * L - 1) *ᵥ x = 0 := funext fun u =>
      Submodule.span_le (p := LinearMap.ker ((dotProductBilin Cl Cl).flip x)) |>.2 h (span.ge (Submodule.subset_span ⟨u, rfl⟩))
    simpa [sub_mulVec, sub_eq_zero] using this

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Finite J] [∀ i, DecidableEq (ι i)] (Y : J → K.Sub Unit)

theorem length_le_of_split {b : Tests J κ ι} {b' : Tests J κ' ι'} (hb : Over 𝕜 b) (hb' : Over 𝕜 b') {d} (s : HasSize ι d p) (s' : HasSize ι' d q)
    (p₀ : 0 < p) (q₀ : 0 < q) (l : AtMost b' C) (c : 0 ≤ C) (n : 0 ≤ M)
    (h : ∀ᶠ i in σ.𝒰, ∃ (T : Matrix (ι' i) (ι i) Cl) (L : Matrix (ι i) (ι' i) Cl), Entries 𝕜 (exp (C * σ.N i)) T ∧ Entries 𝕜 (exp (C * σ.N i)) L ∧
      L * T = 1 ∧ ∀ a x, (∀ u, x u ∈ 𝕜 ∧ ‖x u‖ ≤ exp (C * σ.N i)) →
        (∀ r, ‖(b a i *ᵥ x) r‖ ≤ exp (-(M + C) * σ.N i)) → ∀ r, ‖(b' a i *ᵥ T *ᵥ x) r‖ ≤ exp (-M * σ.N i)) :
    q * length Y M b' ≤ p * length Y M b + (q - p) * M + (p + q) * C := by
  obtain ⟨T, h⟩ := skolem.1 h
  obtain ⟨L, h⟩ := skolem.1 h
  have o := over_mul (over_mul hb' hb (h.mono fun _ h => h.1)) hb' (h.mono fun _ h => h.2.1)
  have a := Many.length_le Y (M := M) o hb (tendsto_ratio s' s p₀) c <| h.mono fun i h => ⟨L i, h.2.1, fun a x m k r => by
    simpa only [← mulVec_mulVec] using h.2.2.2 a _ (by simpa only [mul_one] using h.2.1.mulVec m zero_le_one) k r⟩
  have k (ε) (e : 1 - p / q < ε) := length_le_add Y (M := M) (ε := ε) hb' o l (by positivity) <| by
    filter_upwards [h, (tendsto_ratio s s' q₀).eventually_const_le (sub_lt_comm.1 e), hb'.nonempty] with i h r _
    obtain ⟨t, c, m, e⟩ := exists_equations h.1 h.2.1 h.2.2.1
    rw [le_div_iff₀ (by positivity)] at r
    exact ⟨t, by rify at c; linarith, m, fun a x _ z => by simp only [← mulVec_mulVec, e x z, imp_self]⟩
  grw [ge_of_tendsto (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _).const_add _)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (1 - p / q)) (a := 1 - p / q) k)]
  rw [div_mul_eq_mul_div, div_le_iff₀ p₀] at a
  rw [mul_add, ← mul_assoc, mul_sub, mul_div_cancel₀ _ q₀.ne']; linarith

end SteinbergRankThree.Coordinates.Thin
