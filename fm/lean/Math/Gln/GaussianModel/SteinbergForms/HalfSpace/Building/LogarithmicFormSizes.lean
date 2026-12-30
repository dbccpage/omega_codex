import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.OrthogonalBases

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [SteinbergRankThree.Datum] {m : ℕ} {α β : Type*} {Y : Set (Hs m)} {ρ σ : α → Hs m → ℝ≥0}


def FiniteUpToPowers (Y : Set (Hs m)) (ρ : α → Hs m → ℝ≥0) : Prop :=
  ∃ F : Set (Hs m → ℝ≥0), F.Finite ∧ ∀ a, ∃ φ ∈ F, ∃ k : ℕ, ∀ z ∈ Y, ρ a z = (ℓ : ℝ≥0)⁻¹ ^ k * φ z

namespace FiniteUpToPowers

theorem ell (k : α → ℕ) : FiniteUpToPowers Y fun a _ => (ℓ : ℝ≥0)⁻¹ ^ k a := ⟨{1}, by simp, fun a => ⟨1, rfl, k a, by simp⟩⟩
theorem comp (h : FiniteUpToPowers Y ρ) (f : β → α) : FiniteUpToPowers Y fun b => ρ (f b) := h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

theorem mul : FiniteUpToPowers Y ρ → FiniteUpToPowers Y σ → FiniteUpToPowers Y fun a z => ρ a z * σ a z := fun ⟨_, f, h⟩ ⟨_, g, k⟩ => ⟨_, f.image2 (· * ·) g, fun a =>
  let ⟨φ, M, i, h⟩ := h a; let ⟨ψ, n, j, k⟩ := k a
  ⟨_, mem_image2_of_mem M n, i + j, fun z r => by simp only [h z r, k z r, Pi.mul_apply]; ring⟩⟩

theorem pow (h : FiniteUpToPowers Y ρ) (n : ℕ) : FiniteUpToPowers Y fun a z => ρ a z ^ n :=
  n.rec (by simpa using ell (Y := Y) fun _ : α => 0) fun _ k => by simpa only [pow_succ] using k.mul h

theorem exists_finset (h : FiniteUpToPowers Y ρ) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, ∃ k : ℕ, ∀ z ∈ Y, ρ a z = (ℓ : ℝ≥0)⁻¹ ^ k * ρ b z := by
  obtain ⟨F, f, h⟩ := h
  choose φ M k e using h
  have := (f.subset (range_subset_iff.2 M)).to_subtype
  have h (u : range φ) : ∃ b, φ b = u ∧ ∀ a, φ a = u → k b ≤ k a := ⟨_, argminOn_mem k (φ ⁻¹' {u.1}) u.2, fun _ => (argminOn_le k _ ·)⟩
  choose b p l using h
  refine ⟨(finite_range b).toFinset, fun a => ⟨b ⟨_, a, rfl⟩, (Finite.mem_toFinset _).2 (mem_range_self _), ?_⟩⟩
  exact (Nat.exists_eq_add_of_le' (l ⟨_, a, rfl⟩ a rfl)).imp fun j h z r => by rw [e a z r, e _ z r, p, h, pow_add, mul_assoc]

theorem exists_le (h : FiniteUpToPowers Y ρ) : ∃ s : Finset α, ∀ a, ∀ z ∈ Y, ∃ b ∈ s, ρ a z ≤ ρ b z :=
  h.exists_finset.imp fun _ h a z r => (h a).imp fun _ ⟨M, _, e⟩ =>
    ⟨M, e z r ▸ mul_le_of_le_one_left' (pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) _)⟩

theorem finite (h : FiniteUpToPowers Y ρ) {C ε : ℝ≥0} (c : ∀ a, ∀ z ∈ Y, ρ a z ≤ C) (p : 0 < ε) :
    ((fun a (z : Y) => ρ a z) '' {a | ∃ z ∈ Y, ε ≤ ρ a z}).Finite := by
  obtain ⟨s, h⟩ := h.exists_finset
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (C / ε) one_lt_ell
  refine (s.finite_toSet.image2 (fun b k (z : Y) => (ℓ : ℝ≥0)⁻¹ ^ k * ρ b z) (finite_Iio n)).subset ?_
  rintro _ ⟨a, ⟨z, r, q⟩, rfl⟩
  obtain ⟨b, M, k, e⟩ := h a
  refine ⟨b, M, k, (pow_lt_pow_iff_right₀ one_lt_ell).1 (lt_of_le_of_lt ?_ l), funext fun z => (e z z.2).symm⟩
  grw [le_div_iff₀ p, q, e z r, c b z r, inv_pow, mul_inv_cancel_left₀ (pow_pos ell_pos k).ne']

end FiniteUpToPowers

theorem exists_finite_rows (R) : ∃ S : Set (Fin (m + 1) → ℚ_[ℓ]), S.Finite ∧ ∀ a, ‖a‖ = 1 → ∃ b ∈ S, ∀ z ∈ region (Hs m) R, ‖z.form a‖₊ = ‖z.form b‖₊ := by
  have p := ell_pos
  obtain ⟨S, i, f, c⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : Fin (m + 1) → ℚ_[ℓ]) 1) (e := ((ℓ ^ R * ℓ ^ R)⁻¹ : ℝ≥0)) (by positivity)
  refine ⟨S, f, fun a n => ?_⟩
  obtain ⟨b, M, l⟩ := mem_iUnion₂.1 (c (mem_sphere_zero_iff_norm.2 n))
  refine ⟨b, M, fun z r => ?_⟩
  rw [mem_region_iff_height] at r
  replace l : ‖a - b‖₊ < (ℓ ^ R * ℓ ^ R : ℝ≥0)⁻¹ := mem_ball_iff_norm.1 l
  have h : ‖z.form (a - b)‖₊ < ‖z.form b‖₊ := lt_of_mul_lt_mul_left' (a := (ℓ : ℝ≥0) ^ R) <| calc
    _ ≤ ℓ ^ R * ℓ ^ R * ‖a - b‖₊ := by grw [form_le_height, r, mul_assoc]
    _ < ‖b‖₊ := by rwa [show ‖b‖₊ = 1 from NNReal.eq (mem_sphere_zero_iff_norm.1 (i M)), ← lt_inv_mul_iff₀ (by positivity), mul_one]
    _ ≤ _ := by grw [z.le_height_mul_form b, r]
  rw [← sub_add_cancel a b, map_add, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm h.ne, max_eq_right h.le]

theorem finiteUpToPowers_logForm (R) : FiniteUpToPowers (region (Hs m) R) fun γ z => ‖logForm γ z‖₊ := by
  obtain ⟨S, f, h⟩ := exists_finite_rows R
  refine ⟨_, (Finite.pi' fun _ : Fin (m + 1) => f).image fun M (z : Hs m) => (∏ i, ‖z.form (M i)‖₊)⁻¹, fun γ => ?_⟩
  obtain ⟨δ, n, e⟩ := exists_unit_rows γ
  choose b M h using fun i => h _ (n i)
  have l : ‖δ.1.det‖₊ ≤ 1 := by
    simpa using det_mul_le (M := δ.1) (w := 1) (r := 1) fun i j => (mul_one _).trans_le ((norm_le_pi_norm (δ i) j).trans (n i).le)
  obtain ⟨k, d⟩ : ∃ k : ℕ, ‖δ.1.det‖₊ = (ℓ : ℝ≥0)⁻¹ ^ k := (Int.eq_ofNat_of_zero_le ((Padic.norm_le_one_iff_val_nonneg _).1 l)).imp fun k h =>
    NNReal.eq (by simp [Padic.norm_eq_zpow_neg_valuation δ.det_ne_zero, h])
  exact ⟨_, ⟨b, M, rfl⟩, k, fun z r => by simp only [← e, nnnorm_logForm δ, d, h _ z r, div_eq_mul_inv]⟩

theorem nef_canon (𝕜) : Nef 𝕜 (canon (m := m)) := fun R => by
  obtain ⟨s, h⟩ := (finiteUpToPowers_logForm R).exists_le
  refine (NefOn.finsetSup (s := s) fun γ _ => (isFn_logForm γ).nefOn).congr fun z r => ?_
  obtain ⟨γ, e⟩ := exists_logForm_eq z
  obtain ⟨δ, M, l⟩ := h γ z r
  rw [Finset.sup_apply]; exact (Finset.sup_le fun γ _ => logForm_le γ z).antisymm (Finset.le_sup_of_le M (e ▸ l))

end SteinbergForms.Lam
