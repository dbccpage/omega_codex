import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Product
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.SingleDegree
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionLimits

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

def fast : Filter (ℕ → ℕ) := countableGenerate (.range fun B : (iteratedPairUltrafilter : Filter (ℕ × ℕ)).sets => {j | ∀ᶠ m in late, (m, j m) ∈ B.1})

instance : CountableInterFilter fast := inferInstanceAs (CountableInterFilter (countableGenerate _))

instance : fast.NeBot := forall_mem_nonempty_iff_neBot.1 fun s m => by
  obtain ⟨S, sub, c, l⟩ := mem_countableGenerate_iff.1 m
  have := c.to_subtype
  choose B e using fun A : S => sub A.2
  obtain ⟨j, h⟩ := exists_fast (p := fun A q => q ∈ (B A).1) fun A => (B A).2
  exact ⟨j, l fun A k => (e ⟨A, k⟩).le (h _)⟩

theorem eventually_fast {p : ℝ → ℕ → ℕ → Prop} (h : ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ j in late, p ε m j) (mono : ∀ ε δ m j, ε ≤ δ → p ε m j → p δ m j) :
    ∀ᶠ j in fast, ∀ ε > 0, ∀ᶠ m in late, p ε m (j m) :=
  Model.eventually_pos (fun ε z => CountableGenerateSets.basic ⟨⟨{q | p ε q.1 q.2}, eventually_pair_iff_eventually_eventually.2 (h ε z)⟩, rfl⟩) fun _ _ _ l k => k.mono fun _ => mono _ _ _ _ l

theorem exists_diagonal {α : Type} [Nonempty α] {p : ℝ → ℕ → α → Prop} (h : ∀ ε > 0, ∀ᶠ m in late, ∃ z, p ε m z) (mono : ∀ ε δ m z, ε ≤ δ → p ε m z → p δ m z) :
    ∃ z : ℕ → α, ∀ ε > 0, ∀ᶠ m in late, p ε m (z m) := by
  choose z k using fun n : ℕ => (h _ (Nat.one_div_pos_of_nat (n := n))).choice
  obtain ⟨k, h⟩ := (Model.eventually_pos (fun ε q => Model.eventually_slow (p := fun n m => p ε m (z n m)) <|
    ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).eventually_le_const q).mono fun n l => (k n).mono fun _ => mono _ _ _ _ l)
      fun _ _ _ l k => k.mono fun _ => mono _ _ _ _ l).exists
  exact ⟨_, h⟩

variable {K F₁ F : Type} [OpField K] [OpField F₁] [OpField F] [Consts K F₁] [Consts K F] [Consts F₁ F] {d : ℕ} {ε δ r μ : ℝ} {A B : Set F}

theorem Close.wider {n : ℕ} (h : Close K ε (n * (r + ε)) A B) (l : ε ≤ δ) : Close K δ (n * (r + δ)) A B := h.weaken l (by gcongr)

abbrev Tower.pad₁ (X : Tower K F₁ late Unit d) (t : ℝ) (m i : ℕ) : Set F₁ := X.pad (approx (const Unit t) m) i

namespace IsSquare
variable {y : F₁ →ₒ F} (h : IsSquare K y) (X : Tower K F₁ late Unit d)

local notation "x" => emb F₁ F

abbrev mixed : Tower K F iteratedPairUltrafilter (Fin 2) d := h.prod X tendsto_fst_pairFilter tendsto_snd_pairFilter

variable (y) in
abbrev _root_.FormsAsCovers.Blur.True.Tower.both (D : Fin 2 → ℝ) (m j i : ℕ) : Set F := tens (y '' X.pad₁ (D 0) m j) (x '' X.pad₁ (D 1) m i)

variable [NeZero d]
include h

theorem dim (D) (p : 0 < ε) : ∀ᶠ m in late, ∀ᶠ j in late, ∀ᶠ i in late,
    Close K ε ((X.κ j * X.κ i : ℕ) * (X.len (const _ (D 0)) * X.len (const _ (D 1)) + ε)) (od '' X.both y D m j i) ∅ := by
  obtain ⟨η, z, s₁, s₂⟩ : ∃ η > 0, η < ε / 2 ∧ (X.len (const _ (D 0)) + η) * (X.len (const _ (D 1)) + η) < X.len (const _ (D 0)) * X.len (const _ (D 1)) + ε :=
    ((eventually_lt_nhds (half_pos p)).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa))).exists_gt
  have this (t) := eventually_pair_iff_eventually_eventually.1 (stable_close (X.stable_real (const _ t)) (X.len_nonneg _) z)
  filter_upwards [this (D 0), this (D 1)] with m a b
  refine a.mono fun j a => b.mono fun i b => (Close.move_iff _ (finite_tens ((X.finite ..).image _) ((X.finite ..).image _))).2 ?_
  replace a := (Close.move_iff _ (X.finite ..)).1 a; replace b := (Close.move_iff _ (X.finite ..)).1 b
  exact (((a.hom y h.y_emb).tens (image_empty x ▸ b.hom x h.x_emb)).subset le_rfl (by simp)).weaken (by linarith) (by grw [← s₂]; push_cast; linarith)

variable [Serves K F] {X} {X₂ : Tower K F late (Fin 2) d} (down : (h.mixed X).Above X₂) {z : ℕ → F} {D₀ : Fin 2 → ℝ} (mem : UltraPower.mk late z ∈ X₂.𝒜 D₀)
include down mem

theorem keeps (D) (p : 0 < ε) : ∀ᶠ m in late, ∀ᶠ j in late, ∀ᶠ i in late,
    excess K (X.κ j * X.κ i : ℕ) (tens {z m} (X.both y D m j i)) (od '' X.both y (D₀ + D) m j i) ≤ ε := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p ((h.mixed X).v / X₂.v + 3)
  have v := X₂.v_pos; have v' := (h.mixed X).v_pos
  refine ((X₂.Rk_le_iff (ι := Unit) (ι' := Unit) (s := fun _ => z) (s' := fun _ => 1) (t := fun _ => D) (t' := fun _ => D₀ + D) le_rfl).1 ?_ η q).mono fun m l => ?_
  · rw [X₂.image_unit, X₂.image_unit, map_one, X₂.im_one]; exact (Rk.eq_zero (X₂.mem_𝒜.1 mem D)).trans_le zero_le
  simp only [Tower.row.eq_1 _ fun _ => z m, iUnion_const, zero_add] at l
  refine (eventually_pair_iff_eventually_eventually.1 (down.close q.le l q)).mono fun j l => l.mono fun i l => le_trans (le_of_eq ?_) ((l.excess (by positivity)).trans (by linarith))
  rw [Tower.row, iUnion_const, ← one_tens]; rfl

set_option maxHeartbeats 400000 in
theorem keeps_over {t : ℝ} (pt : 0 < t) (p : 0 < ε) : ∀ᶠ m in late, ∀ᶠ j in late,
    excess F₁ (X.κ j) (tens {z m} (y '' X.pad₁ (t - D₀ 0) m j)) (od '' (y '' X.pad₁ t m j)) ≤ ε := by
  have len {t : ℝ} (p : 0 < t) : X.len (const _ t) = X.v * t ^ d := by simp [X.len_of_pos (t := const _ t) fun _ => p]
  have v := X.v_pos
  have stable := h.stable (X.stable_real (const _ t)) (fun _ => (X.finite ..).image _) fun _ => X.κ_pos _
  simp only [image_comm (map_oddEmbedding y)] at stable
  have dim (e) {η} := h.dim X ![t, e] (ε := η)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at dim
  have pv := X.len_nonneg (const _ t)
  generalize X.len (const _ t) = vol at stable dim pv
  suffices k : DimLe F₁ iteratedPairUltrafilter (X.κ ·.2) (fun q => od '' (y '' X.pad₁ t q.1 q.2) ∪ tens {z q.1} (y '' X.pad₁ (t - D₀ 0) q.1 q.2)) (fun _ => ∅) vol by
    have := eventually_excess_of_dimLe (ε := ε) (fun q : ℕ × ℕ => X.κ_pos q.2) stable k (by linarith)
    rwa [eventually_pair_iff_eventually_eventually] at this
  refine fun Λ pΛ ε p => eventually_pair_iff_eventually_eventually.2 ?_
  dsimp only
  obtain ⟨B, pB, big⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (D₀ 1))).exists
  obtain ⟨e, pe, small⟩ : ∃ e > 0, vol * (B / e + 1) ^ d < vol + ε := ((eventually_gt_atTop 0).and <|
    (((tendsto_id.const_div_atTop _).add_const 1).pow d |>.const_mul _).eventually_lt_const (by simpa)).exists
  replace small : vol * (X.v * (B + e) ^ d) / (X.v * e ^ d) < vol + ε := by convert small using 1; rw [div_add_one pe.ne', div_pow]; field_simp
  obtain ⟨τ, lτ, pτ, small⟩ : ∃ τ < (1 : ℝ), 0 < τ ∧ vol * (X.v * (B + e) ^ d) / (X.v * e ^ d) / τ < vol + ε :=
    ((eventually_gt_nhds one_pos).and ((tendsto_const_nhds.div tendsto_id one_ne_zero).eventually_lt_const (by simpa))).exists_lt
  obtain ⟨η, q, small⟩ : ∃ η > 0, Λ * ((vol * (X.v * (B + e) ^ d) + 2 * η) / (X.v * e ^ d) / τ / Λ + (η + η) + η / (1 - τ)) < vol + ε :=
    ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa [mul_div_cancel₀ _ pΛ.ne'])).exists_gt
  have pos {t : ℝ} (p : 0 < t) := approx_pos (t := const Unit t) fun _ => p
  filter_upwards [h.keeps down mem ![t - D₀ 0, B - D₀ 1 + e] (half_pos q), dim (B + e) q, pos pB, pos (sub_pos.2 big), pos pe,
    eventually_pair_iff_eventually_eventually.1 (stable_lower (X.stable_real (const _ e)) (by positivity) (len pe).ge (sub_lt_self 1 q))] with m keeps dim p₂ p₁ p₀ low
  obtain ⟨θ₁, m₁⟩ := X.nonempty p₁; obtain ⟨θ₂, m₂⟩ := X.nonempty p₂
  filter_upwards [keeps, dim] with j keeps dim
  obtain ⟨i, keeps, dim, low, s₁, s₂⟩ := (keeps.and (dim.and (low.and ((X.smul p₀ m₁).and (X.smul p₀ m₂))))).exists
  rw [show D₀ + ![t - D₀ 0, B - D₀ 1 + e] = ![t, B + e] by ext k; fin_cases k <;> simp; ring] at keeps
  rw [← approx_add] at s₁ s₂
  have := (Close.of_excess (Nat.cast_nonneg _) (keeps.trans_lt (half_lt_self q))).union.trans dim
  obtain ⟨g, eq⟩ := exists_assoc
  have assoc (A B C : Set F) : (g⁻¹ • ·) '' tens A (tens B C) = tens (tens A B) C := by
    simp only [tens_eq, image_image2]
    exact (image2_assoc fun a b c => by simp only [eq_inv_smul_iff, map_mul, smul_mul' g, (eq _).1, (eq _).2.1, (eq _).2.2, mul_assoc]).symm
  replace this := this.copy g⁻¹
  rw [← one_tens, image_union, assoc, assoc, image_empty, one_tens, len (by positivity)] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  have f := ((X.finite (approx (const _ t) m) j).image y).image od
  have f' := finite_tens (finite_singleton (z m)) ((X.finite (approx (const _ (t - D₀ 0)) m) j).image y)
  simp only [Tower.pad₁] at this ⊢
  generalize od '' (y '' X.pad _ j) = T, tens {z m} _ = V at this f f' ⊢
  have sub {θ : F₁} {A A'} (s : IsScalar θ) (l : (θ * ·) '' A ⊆ A') (V) : tens ((x θ * ·) '' V) (x '' A) ⊆ tens V (x '' A') := by
    rw [(s.map x).tens_left, ← (s.map x).tens_right]; exact tens_mono le_rfl (by simpa only [image_image, map_mul] using image_mono (f := x) l)
  have unit {θ : F₁} (s : IsScalar θ) {V V' : Set F} (l : (x θ * ·) '' V ⊆ V') : V ⊆ span F₁ᵐᵒᵖ V' := fun u k => by
    obtain ⟨b, e⟩ := s.isUnit.exists_right_inv
    simpa [((s.map x).commute u).eq, mul_assoc, ← map_mul, e] using Submodule.smul_mem _ (MulOpposite.op b) (subset_span (l ⟨u, k, rfl⟩))
  have κ₁ := X.κ_pos j; have κ₂ := X.κ_pos i
  refine le_trans (mul_le_mul_of_nonneg_left ?_ pΛ.le) small.le
  refine (excess_le_of_span (union_subset (unit (X.scalar m₂) subset_union_left) (unit (X.scalar m₁) subset_union_right)) (empty_subset _)).trans <|
    (le_excess_tens (Λ' := X.κ i * (X.v * e ^ d)) h.x_emb ((f.image _).union (f'.image _)) (X.finite (approx (const _ e) m) i) (by positivity) (by positivity) ⟨pτ, lτ⟩).trans <|
      add_le_add (Close.excess ((this.subset ?_ le_rfl).weaken le_rfl (le_of_eq (by push_cast; field_simp; ring))) (by positivity)) ?_
  · rw [tens_eq, image2_union_left, ← tens_eq, ← tens_eq]; exact union_subset_union (sub (X.scalar m₂) s₂ _) (sub (X.scalar m₁) s₁ _)
  · exact div_le_div_of_nonneg_right (sub_le_comm.1 (low.trans_eq (by simpa using excess_image_oddEmbedding (K := K) (X.finite _ i) finite_empty))) (sub_pos.2 lτ).le

end IsSquare
end FormsAsCovers.Blur.True
