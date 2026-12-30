import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.Haar
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.Coefficients

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Galois

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [SheetGroup Γ]
  {law : Cover.FrobeniusLaw Γ} {W : Cover.Places P law} {p n : ℕ} {ε e h u : ℝ} {δ : Λ}
  {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K} {q : Filter ℕ} {C U : Set K}

open Metric

variable {M : Γ → ℝ → G.Sub} {y : K → ℝ → G.Sub}

theorem le_of_finite_cover {F : Λ → ℝ} {ρ : ℝ} (add : ∀ δ η : Λ, δ ⊓ η = 0 → F (δ + η) = F δ + F η) {s : Finset K}
    (h : ∀ g ∈ s, ∀ d ∈ Icc 0 (V.above p (closedBall g ρ)), F d ≤ e) (m : MeasurableSet C) (sub : ∀ k ∈ C, ∃ g ∈ s, k ∈ closedBall g ρ)
    {d : Λ} (hd : d ∈ Icc 0 (V.above p C)) : F d ≤ s.card * e := by
  induction s using Finset.cons_induction generalizing C d with
  | empty =>
    obtain rfl : C = ∅ := eq_empty_of_forall_notMem (by simpa using sub)
    obtain rfl : d = 0 := by simpa using hd
    simpa using (add 0 0 (inf_idem _)).ge
  | cons g s out ih =>
    have mB : MeasurableSet (closedBall g ρ) := measurableSet_closedBall
    rw [Finset.forall_mem_cons] at h
    have a := le_inf hd.1 (V.above_nonneg p mB)
    have b := le_inf hd.1 (V.above_nonneg p mB.compl)
    rw [← V.inf_above_add_inf_compl ⟨hd.1, hd.2.trans (V.above_le p m)⟩ mB,
      add _ _ (Depth.inf_eq_zero_of_le (V.above_inf_eq_zero p mB mB.compl disjoint_compl_right) a b inf_le_right inf_le_right),
      Finset.card_cons, Nat.cast_succ]
    have := ih h.2 (m.inter mB.compl) (fun k hk => (sub k hk.1).imp fun j hj =>
      ⟨(Finset.mem_cons.1 hj.1).resolve_left fun (eq : j = g) => hk.2 (eq ▸ hj.2), hj.2⟩)
      ⟨b, (inf_le_inf_right _ hd.2).trans (V.above_inter p m mB.compl).ge⟩
    linarith [h.1 _ ⟨a, inf_le_right⟩]

theorem mul_joint_le {c : ℝ} {γ φ : Γ} {S S' : G.Sub} (marks : IsFiniteMarks W univ e n h M) (pos : 0 < e) (hy : V.Congruent q y)
    (near : ∀ u, dist (y 1 u) (M γ u) ≤ e) (range : ∀ᶠ p : ℕ in q, p ≤ n ∨ h ≤ p) (closed : IsClosed C)
    (apart : ∀ g ∈ C, ∀ η > (0 : ℝ), ∀ θ > (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ d ∈ Icc 0 (P p),
      c * (θ * size d) ≤ lengthMod (θ • d) (y g⁻¹ 0) (M (φ⁻¹ * γ) 0) + contact (θ • d) S S' + η * (θ * log p))
    (small : ∀ θ > (0 : ℝ), ∀ᶠ p : ℕ in q, law.Good p → contact (θ • P p) S S' ≤ e * (θ * log p)) :
    ∀ᶠ p : ℕ in q, law.Good p → c * joint W V p C φ ≤ 5 * e * log p := by
  obtain ⟨ρ, hρ, hy⟩ := hy e pos
  obtain ⟨s, mem, sub⟩ := closed.isCompact.elim_nhds_subcover (closedBall · ρ) fun g _ => closedBall_mem_nhds g hρ
  obtain ⟨η, hη, few⟩ := exists_pos_mul_lt pos (2 * s.card)
  obtain ⟨θ₀, pos₀, hy⟩ := hy η hη
  obtain ⟨θ, hθ, le₀, le_one⟩ : ∃ θ > 0, θ ≤ θ₀ ∧ θ ≤ 1 := ⟨min θ₀ 1, lt_min pos₀ one_pos, min_le_left .., min_le_right ..⟩
  filter_upwards [hy, range, small θ hθ, (eventually_all_finset s).2 fun g hg => apart g (mem g hg) η hη θ hθ]
    with p hy range small apart good
  have lp := log_prime_pos good.1
  have m := closed.measurableSet
  have nonneg := le_inf (V.above_nonneg p m) (place_nonneg W p φ)
  have le : V.above p C ⊓ W.above p {φ} ≤ P p := inf_le_left.trans (V.above_le p m)
  have key := le_of_finite_cover (V := V) (p := p) (e := 2 * η * (θ * log p)) (ρ := ρ) (s := s)
    (F := fun d => (c - e) * (θ * size d) - lengthMod (θ • d) (y 1 (log p)) (M (φ⁻¹ * γ) 0) - contact (θ • d) S S')
    (fun a b h => by
      have := Depth.smul_inf_smul_eq_zero h hθ.le hθ.le
      simp only [smul_add, lengthMod_add this, contact_add this, size_add]; ring)
    (fun g hg d hd => by
      have := hy 0 g g⁻¹ θ ⟨hθ.le, by simpa⟩ d hd
      simp only [smul_eq_mul, mul_inv_cancel, zero_add, dist_red] at this
      linarith [apart g hg d ⟨hd.1, hd.2.trans (V.above_le p measurableSet_closedBall)⟩, lengthMod_nonneg (θ • d) (y 1 (log p)) (y g⁻¹ 0),
        lengthMod_triangle (θ • d) (y g⁻¹ 0) (y 1 (log p)) (M (φ⁻¹ * γ) 0)])
    m (fun k hk => by simpa using sub hk) ⟨nonneg, inf_le_left⟩
  have frob := (Finset.single_le_sum (fun _ _ => gap_nonneg) (Finset.mem_univ φ)).trans (marks.gap_le p good range 0 trivial (φ⁻¹ * γ))
  simp only [exp_zero, one_smul, mul_inv_cancel_left, zero_add, one_mul, gap] at frob
  rw [joint]
  set d := V.above p C ⊓ W.above p {φ}
  have hδ := smul_nonneg hθ.le nonneg
  have a := (lengthMod_smul_le nonneg hθ.le le_one _ _).trans (mul_le_mul_of_nonneg_left
    ((lengthMod_mono inf_le_right le_rfl le_rfl).trans (le_of_add_le_of_nonneg_right frob (lengthMod_nonneg ..))) hθ.le)
  have b := (lengthMod_le hδ _ _).trans (mul_le_mul_of_nonneg_left ((relVal_le_dist ..).trans (near (log p))) (size_nonneg hδ))
  rw [size_smul] at b
  refine le_of_mul_le_mul_left ?_ hθ
  linarith [lengthMod_triangle (θ • d) (y 1 (log p)) (M γ (log p)) (M (φ⁻¹ * γ) 0), small good,
    contact_mono hδ (smul_le_smul_of_nonneg_left le hθ.le) S S', mul_le_mul_of_nonneg_right few.le (mul_pos hθ lp).le,
    mul_le_mul_of_nonneg_left ((size_mono le).trans_eq (P.size_eq good.1)) (mul_pos pos hθ).le]

theorem eventually_contact_small (P : PrimeDepths Λ) (S T : G.Sub) {θ : ℝ} (pos : 0 < e) (hθ : 0 < θ) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Icc 0 (P p), contact (θ • d) S T ≤ e * (θ * log p) := by
  obtain ⟨C, -, h⟩ := exists_contact_le S T (half_pos pos)
  filter_upwards [eventually_le_mul_log (mul_pos (half_pos pos) hθ) C] with p large d hd
  have := h _ (smul_nonneg hθ.le hd.1)
  rw [size_smul] at this
  linarith [mul_le_mul_of_nonneg_left ((size_mono hd.2).trans (size_prime_le_log P p)) (mul_pos pos hθ).le]

end Galois

end FontaineMazurTheory.Monodromy
