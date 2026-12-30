import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.NewtonInequality
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P β : Type} {v w : Weight P} {Λ ρ ε δ : ℝ}

theorem lenHull_le_sum [Fintype β] (c : P → β) {Y : K.Mod Unit} {B} (u : Y ≲ᵤ B) (p : 0 ≤ Λ) :
    w.lenHull Λ Y B ≤ ∑ b, (w.restrict {z | c z = b}).lenHull Λ Y B := by
  nth_rw 1 [← w.sum_cells c]
  refine Finset.le_sum_of_subadditive (Weight.lenHull · Λ Y B) ((Weight.lenHull_le_mul _ Λ Y B).trans (by simp [Weight.lenShare])) (fun v w => ?_) _ _
  obtain ⟨i, _, e⟩ := v.isLenMinimiser Λ Y B
  obtain ⟨i', _, e'⟩ := w.isLenMinimiser Λ Y B
  generalize v.lenMinimiser Λ Y B = J, w.lenMinimiser Λ Y B = J' at *
  have s : (v + w).lenShare B (J ⊓ J') = v.lenShare B (J ⊓ J') + w.lenShare B (J ⊓ J') := by simp [Weight.lenShare]
  linear_combination (v + w).lenHull_le Λ B (inf_le_of_left_le (b := J') i) + len_inf_le Y J J' + e + e' +
    Λ * (s + v.lenShare_le_lenShare B (inf_le_left (a := J) (b := J')) + w.lenShare_le_lenShare B (inf_le_right (a := J) (b := J')))

theorem LayerData₂.hull_le_sum [Fintype β] (D : LayerData₂ K P) (w : Weight P) (c : P → β) (p : 0 ≤ Λ) : D.hull w 1 Λ ≤ ∑ b, D.hull (w.restrict {z | c z = b}) 1 Λ := by
  have ⟨_, _, _⟩ := D.pos
  simp only [hull, D.layer.hull_one, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (lenHull_le_sum c D.layer.within (by positivity)) (by positivity)

theorem thin_split {Z : Samp K P} {J} {s : Set P} (i : Samp.IsSub J (Z.map red)) (st : Z.Steady v) (r : ∀ z, Z.rank z = ρ) (ρ0 : 0 < ρ) (p : 0 ≤ Λ)
    (h : (v fun z => |ρ⁻¹ * J.rank z - s.indicator 1 z|) < ε) :
    ∀ᶠ D in thin K v, D.hull (v.restrict s) 1 Λ + D.hull (v.restrict sᶜ) 1 Λ ≤ D.hull v Z Λ / ρ + 2 * Λ * ε := by
  have b : Bdd (s.indicator (1 : P → ℝ)) := (Bdd.const 1).indicator s
  replace h (t) := (v.restrict_le t _ (by fun_prop) fun _ => abs_nonneg _).trans_lt h
  have h₁ := (v.restrict_mono (s := s) (f := fun z => 1 - ρ⁻¹ * J.rank z) fun z m => by simp [m, abs_sub_comm, le_abs_self, -tsub_le_iff_right]).trans_lt (h s)
  have h₂ := (v.restrict_mono (s := sᶜ) (f := fun z => ρ⁻¹ * J.rank z) fun z m => by simp [Set.indicator_of_notMem m, le_abs_self, -abs_mul]).trans_lt (h sᶜ)
  rw [Weight.map_sub, Weight.const_mul, Weight.const, sub_lt_comm, lt_inv_mul_iff₀ ρ0] at h₁
  rw [Weight.const_mul, inv_mul_lt_iff₀ ρ0] at h₂
  obtain ⟨N, A, T, t, -, -, a, l, rfl⟩ := Z.exists_off Set.countable_empty
  have := HasLim.of_on t a
  rw [Samp.map_sampled_of_le _ l] at i
  obtain ⟨J, j, rfl⟩ := Samp.isSub_iff.1 i
  obtain ⟨C, le, rfl⟩ := exists_red_le j
  have e (v : Weight P) : v (sampledSystem₂ (red C) fun z => red (A z)).rank = v.share (fun z => red (A z)) (red C) := congrArg v (funext fun _ => Samp.rank_sampledSystem ..)
  rw [e] at h₁ h₂
  filter_upwards [thin_le s (thin_generates (c := ρ * ε) (st.restrict s) l (by simpa using r) le (by linarith) Λ), thin_eq l,
    thin_le sᶜ (thin_small (((st.restrict sᶜ).limShare_le C).trans_lt (by simpa only [inf_of_le_right (l _)] using h₂)))] with D gen eq small
  have ⟨_, _, _⟩ := D.pos
  have := D.layer.within
  have rest := D.mul_hull_le (v := v.restrict sᶜ) r p ρ0.le
  rw [eq] at rest ⊢
  suffices D.part (v.restrict s) C A Λ + D.part (v.restrict sᶜ) N A Λ ≤ D.part v N A Λ + Λ * (ρ * ε) by
    rw [← sub_le_iff_le_add, le_div_iff₀ ρ0]; linarith
  have m (s) (Y : K.Mod Unit) (B) (u : Y ≲ᵤ B) : (v.restrict s).lenHull (Λ * D.κ) Y B ≤ v.lenHull (Λ * D.κ) Y B + 0 :=
    Weight.lenHull_le_lenHull_add _ fun J j _ => by grw [v.lenShare_restrict_le s B J, add_zero]
  unfold LayerData₂.part
  rw [← add_div, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
  linear_combination v.lenHull_add_quot (Λ * D.κ) (inf_le_inf_left D.Y (sub.mono le)) (fun z => D.B z ⊔ sub (A z)) + Λ * D.κ * small +
    (v.restrict sᶜ).lenHull_le_quot_add (Λ * D.κ) (D.Y ⊓ sub N) (D.Y ⊓ sub C) (fun z => D.B z ⊔ sub (A z)) +
    m s (D.Y ⊓ sub C) (fun z => D.B z ⊔ sub (A z)) (by within_all) + m sᶜ (D.Y ⊓ sub N) (fun z => D.B z ⊔ sub (A z) ⊔ D.Y ⊓ sub C) (by within_all)

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w : Weight Q.P} {plane : Q.P → Lattices.Lat}

theorem thin_cells (h : Q.Separates w plane) (st : ∀ s, (Q.plain s).Steady w) {c : Lattices.Lat → β} (m : ∀ b, MeasurableSet {x | c x = b}) (F : Finset β)
    (p : 0 < Λ) (ε0 : 0 < ε) (δ0 : 0 < δ) : ∃ s, Member.total s ≤ δ ∧ ∀ᶠ D in thin K w,
      ∑ b ∈ F, D.hull (w.restrict {z | c (plane z) = b}) 1 Λ ≤ D.hull (w.restrict {z | c (plane z) ∈ F}) (Q.plain s) Λ / (1 / 2) ^ s.card + ε := by
  induction F using Finset.cons_induction generalizing ε δ with
  | empty => exact ⟨0, by simp [Member.total, δ0.le], .of_forall fun D => by simpa using add_nonneg (D.hull_nonneg 0 1 Λ) ε0.le⟩
  | cons b F n ih =>
    obtain ⟨s, l, ih⟩ := ih (half_pos ε0) (half_pos δ0)
    obtain ⟨t, l', J, i, k⟩ := h (m b) (lt_min (half_pos δ0) (show 0 < ε / 4 / Λ / 2 by positivity))
    have : Bdd fun z => {x | c x = b}.indicator (1 : Lattices.Lat → ℝ) (plane z) := ((Bdd.const 1).indicator _).comp plane
    have := (thin_split (s := {z | c (plane z) = b}) (ε := ε / 4 / Λ) i ((st t).restrict {z | c (plane z) ∈ F.cons b n}) (fun _ => Q.rank_plain) (by positivity) p.le
      (by rw [one_div, inv_pow, inv_inv]; exact (((w.restrict_le _ _ (by fun_prop) fun _ => abs_nonneg _).trans k).trans inf_le_right).trans_lt (half_lt_self (by positivity)))
      ).filter_mono (thin_le _)
    rw [w.restrict_restrict, w.restrict_restrict, show {z | c (plane z) ∈ F.cons b n} ∩ {z | c (plane z) = b} = {z | c (plane z) = b} by ext; simp +contextual,
      show {z | c (plane z) ∈ F.cons b n} ∩ {z | c (plane z) = b}ᶜ = {z | c (plane z) ∈ F} by ext; simp; grind] at this
    refine ⟨t + s, by have := l'.trans inf_le_left; simp only [Member.total, Multiset.map_add, Multiset.sum_add] at *; linarith, ?_⟩
    filter_upwards [ih, thin_mul (Z := Q.plain s) (p := fun H => H _ 1 Λ + H _ 1 Λ ≤ H _ _ Λ / _ + _) this (fun _ => Q.rank_plain) (by positivity)] with D ih k
    have own := (le_div_iff₀' (by positivity)).2 (D.mul_hull_le (v := w.restrict {z | c (plane z) = b}) (M := Q.plain s) (fun _ => Q.rank_plain) p.le (by positivity))
    rw [one_mul, show 2 * Λ * (ε / 4 / Λ) = ε / 2 by field_simp; ring, div_div] at k
    rw [Finset.sum_cons, Q.plain_add, Multiset.card_add, add_comm t.card, pow_add]
    linarith

end RankTwoForms.Same.Twist
