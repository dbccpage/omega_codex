import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.FrameIndependence

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Set

theorem exists_second_difference_le {H : ℝ → ℝ} {p D : ℝ} {N : ℕ} (c : ConcaveOn ℝ (Ioi 0) H) (m : MonotoneOn H (Ioi 0)) (b : ∀ x > 0, H x ∈ Icc 0 D) (p0 : 0 < p) (n : 0 < N) :
    ∃ x ∈ Ioc p (2 * p), 2 * H x - H (x - p / N) - H (x + p / N) ≤ 2 * D / N ^ 2 := by
  have s : 0 < p / N := by positivity
  let Δ (j : ℕ) := H (p + j * (p / N) + p / N) - H (p + j * (p / N))
  have first : Δ 0 ≤ 2 * D / N := by
    have := c.slope_anti_adjacent (half_pos p0) (add_pos p0 s) (half_lt_self p0) (lt_add_of_pos_right p s)
    rw [add_sub_cancel_left, sub_half, div_le_iff₀ s] at this
    simp only [Δ, Nat.cast_zero, zero_mul, add_zero]
    grw [this, (b p p0).2, ← (b _ (half_pos p0)).1]; apply le_of_eq; field_simp; ring
  have last : 0 ≤ Δ N := sub_nonneg.2 (m (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) (by linarith))
  obtain ⟨j, l, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 n.ne') (f := fun j => Δ j - Δ (j + 1)) (g := fun _ => 2 * D / N ^ 2) <| by
    rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (sub_le_self _ last).trans (first.trans_eq (by field_simp))
  refine ⟨p + (j + 1 : ℕ) * (p / N), ⟨lt_add_of_pos_right _ (by positivity), ?_⟩, h.trans_eq' ?_⟩
  · grw [show j + 1 ≤ N from Finset.mem_range.1 l, mul_div_cancel₀ _ (by positivity), two_mul]
  · simp only [Δ, Nat.cast_succ, add_one_mul, ← add_assoc, add_sub_cancel_right]; ring

variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} {𝓢 : Surface K P} {𝓕 : Frames 𝓢} {T : Set Site} {τ τ' : Kind}

theorem Frame.Valid.len_rel_rel {X : Frame K P} {Y : K.Mod Unit} {l Λ d s : ℝ} (x : X.Valid) (w : Y ≲ X.lat) (p : 0 < d) (o : 2 * d ≤ s) (q : s ≤ Λ) :
    s * X.len (X.rel 𝓢 l (Λ - d) Y) (X.rel 𝓢 l (Λ + d) Y) ≤ 3 * Λ * (2 * X.hull 𝓢 l Λ Y - X.hull 𝓢 l (Λ - s) Y - X.hull 𝓢 l (Λ + s) Y) := by
  have p₁ : 0 ≤ Λ - d := by linarith
  have p₂ : 0 ≤ Λ - s := by linarith
  have p₃ : 0 ≤ s := by linarith
  have p₄ := p₃.trans q; have := x.κ_pos
  have lo := x.isLenMinimiser 𝓢 l (Λ - d) Y; have hi := x.isLenMinimiser 𝓢 l (Λ + d) Y
  have le := lo.le_of_lt hi (by gcongr; linarith) le_rfl (.vanish (.const l) w)
  have := lo.le; have := lo.within
  have add := x.len_sup_add lo.le hi.le hi.within; rw [sup_of_le_left le] at add
  have cost := x.hull_le 𝓢 l (Λ + d) Y (X.rel 𝓢 l (Λ - d) Y); rw [x.hull_eq_rel 𝓢 l _ Y] at cost
  have mono := sub_nonneg.2 (x.share_mono 𝓢.g le fun _ => le_refl l)
  have bend := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (x.mul_share_rel_le 𝓢 l (Λ - d) (Λ - s) Y) (x.mul_share_rel_le 𝓢 l (Λ + d) (Λ + s) Y))
    (add_le_add (x.mul_share_rel_le 𝓢 l Λ (Λ - d) Y) (x.mul_share_rel_le 𝓢 l Λ (Λ + d) Y))) p₄
  rw [← add] at cost
  linarith [mul_le_mul_of_nonneg_left cost p₃, mul_le_mul_of_nonneg_right (by nlinarith : s * (Λ + d) ≤ 3 * Λ * (s - d)) mono]

theorem Frames.Below.eventually_alike [Counted 𝓢] [Finite α] {V : α → Space K P} {Λ : Option α → ℝ} {s : α → ℝ} {θ N u : ℝ} (b : 𝓕.Below τ τ') (v : τ.Valid)
    (p : 0 < θ) (pads : 𝓕.Pads T V) (Λ0 : 0 < Λ none) (above : ∀ σ ∈ ({τ, τ'} : Set Kind), 𝓕.vol (σ.raise θ) < Λ none) (n : 1 ≤ N) (u0 : 0 < u)
    (hs : ∀ i : α, s i ∈ Ioo 0 (Λ i) ∧ Λ i ≤ 2 * N * s i) (jump : θ * (𝓕.dim τ' θ - 𝓕.dim τ θ) ≤ u)
    (jumps : ∀ i, girth (V i) * (θ * (𝓕.dim τ' θ - 𝓕.dim τ θ)) ≤ u) (bend : ∀ i : α, 𝓕.hullSecondDifference τ' θ (V i) (Λ i) (s i) ≤ 6 * u) :
    ∀ᶠ y in 𝓕.complete τ, Off T y → letI J (t : ℝ) (i : α) := (V i • y.1).rel 𝓢 (τ.k + θ) (t * Λ i) ((V i).lat * y.2)
      (∀ i, (V i • y.1).len (J (1 - (4 * N)⁻¹) i) (J (1 + (4 * N)⁻¹) i) ≤ 72 * N * u) ∧ ∀ᶠ y' in 𝓕.complete τ', Off T y' →
        FinModule.Alike T (24 * (35 * N * u)) (y.1.module 𝓢 V (τ.k + θ) Λ y.2) (y'.1.module 𝓢 V (τ'.k + θ) Λ y'.2) := by
  have pos (i) := (hs i).1.1.trans (hs i).1.2
  obtain ⟨𝒴, late, 𝒴', highIterateCombination_smul, alike⟩ := b.alike (ε := 35 * N * u) v p pads Λ0 above (fun i => (hs i).1) (by nlinarith) fun i =>
    (mul_le_mul_of_nonneg_left (by linarith [bend i, jumps i] : _ ≤ 17 * u) (pos i).le).trans_lt (by nlinarith [(hs i).2, pos i])
  have near (i) {x} (q : 0 < x) := 𝓕.eventually_padHull v p (pads.valid i) (pads.pad i) q u0
  filter_upwards [late, 𝓕.eventually_holds τ one_pos, Filter.eventually_all.2 fun i =>
    (near i (pos i)).and ((near i (sub_pos.2 (hs i).1.2)).and (near i (add_pos (pos i) (hs i).1.1)))] with y m ⟨x, h⟩ all o
  refine ⟨fun i => ?_, mem_of_superset highIterateCombination_smul fun y' m' => alike y m y' m' o⟩
  obtain ⟨⟨s0, s1⟩, s2⟩ := hs i; have := pos i; have a := pads.valid i
  replace o := o.mono (pads.sites i)
  obtain ⟨h₀, h₁, h₂⟩ := all i
  have mem {x} (q : 0 < x) := b.hull_mem v p a (pads.pad i) q
  rw [one_sub_mul, one_add_mul]
  refine le_of_mul_le_mul_left (((x.smul a o.disjoint).len_rel_rel (.of_le (Space.mul_le_lat a x.1 o.disjoint le_rfl h.le a.lies o.lies)) (by positivity)
    (by rw [inv_mul_eq_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith) s1.le).trans ((mul_le_mul_of_nonneg_left (c := 12 * u) ?_ (by positivity)).trans (by nlinarith))) s0
  have := bend i; unfold Frames.hullSecondDifference at this
  linarith [(abs_lt.1 (h₀ o)).2, (abs_lt.1 (h₁ o)).1, (abs_lt.1 (h₂ o)).1, (mem (pos i)).1, (mem (sub_pos.2 s1)).2, (mem (add_pos (pos i) s0)).2, jumps i]

end RankTwoForms.Heights.Complete
