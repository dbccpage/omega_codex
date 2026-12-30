import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

namespace SteinbergRankThree.Entropy
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Finset

variable {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι] {k k' : SubField Ω} {f g : Ω.Sub ι → ℝ} {N A : Ω.Sub ι} {Λ : ℝ}

def IsConstantSystemSumCost (k : SubField Ω) (f : Ω.Sub ι → ℝ) : Prop := ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (B : J → Ω.Sub ι) (c t : ℝ),
  (∀ j, 0 ≤ w j ∧ k (B j)) ∧ ∀ X, f X = c + t * rk X - ∑ j, w j * rk (B j ⊓ X)

theorem cost_admissibleFunctional_zero : IsConstantSystemSumCost k (0 : Ω.Sub ι → ℝ) := ⟨Empty, inferInstance, 0, fun _ => ⊥, 0, 0, by simp, by simp⟩

theorem cost_admissibleFunctional_excess_add (n : k N) (a : k A) (p : 0 ≤ Λ) : IsConstantSystemSumCost k fun X => exc N X + Λ * exc X A :=
  ⟨Bool, inferInstance, (cond · 1 Λ), (cond · N A), rk N, Λ, by simp [*], fun X => by simp [excess_eq_rank_sub_rank_inf₂, inf_comm]; ring⟩

theorem IsConstantSystemSumCost.add (h : IsConstantSystemSumCost k f) (h' : IsConstantSystemSumCost k g) : IsConstantSystemSumCost k (f + g) := by
  obtain ⟨J, _, w, B, c, t, p, e⟩ := h
  obtain ⟨J', _, w', B', c', t', p', e'⟩ := h'
  exact ⟨J ⊕ J', inferInstance, Sum.elim w w', Sum.elim B B', c + c', t + t', Sum.forall.2 ⟨p, p'⟩, fun X => by simp [e, e']; ring⟩

theorem IsConstantSystemSumCost.submodular (h : IsConstantSystemSumCost k f) (X Y) : f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y := by
  obtain ⟨J, _, w, B, c, t, p, e⟩ := h
  have s (j) : rk (B j ⊓ X) + rk (B j ⊓ Y) ≤ rk (B j ⊓ (X ⊔ Y)) + rk (B j ⊓ (X ⊓ Y)) := by
    have := Hulls.excess_submodular₄ (B j) X (B j) Y
    simp only [sup_idem, inf_idem, excess_eq_rank_sub_rank_inf₂] at this; linarith
  have := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (s j) (p j).1
  simp only [mul_add, sum_add_distrib] at this
  simp only [e]; linear_combination this + t * rk_sup_add_inf X Y

theorem IsConstantSystemSumCost.growth (h : IsConstantSystemSumCost k f) {E : ℝ → Ω.Sub ι} {R : Set Site} (a : Antitone E) (o : ∀ t, On R (E t))
    (m : ∀ t X, On R X → f (E t) + t * rk (E t) ≤ f X + t * rk X) (p : 0 ≤ Λ) (t) {X} (x : On R X) :
    f (E t) + t * rk (E t) + Λ * dist X (E t) ≤ f X + t * rk X + Λ * (rk (E (t - 2 * Λ)) - rk (E (t + 2 * Λ))) := by
  have d : dist X (E t) ≤ exc X (E (t - 2 * Λ)) + exc (E (t + 2 * Λ)) X + (rk (E (t - 2 * Λ)) - rk (E (t + 2 * Λ))) := by
    grw [dist_eq_excess_add_excess, excess_triangle₄ X (E (t - 2 * Λ)) (E t), excess_triangle₄ (E t) (E (t + 2 * Λ)) X, excess_of_ge₂ (a (by linarith)),
      excess_of_ge₂ (a (by linarith))]
    linarith
  have lo := m (t - 2 * Λ)
  have hi := m (t + 2 * Λ)
  have u := o (t - 2 * Λ)
  have v := o (t + 2 * Λ)
  generalize E (t - 2 * Λ) = U, E (t + 2 * Λ) = V at *
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm V] at d
  linear_combination Λ * d + (h.submodular X U + lo _ (Class.sup _ x u) + m t _ (Class.inf _ x u) + (t - 2 * Λ) * rk_sup_add_inf X U +
    h.submodular X V + hi _ (Class.inf _ x v) + m t _ (Class.sup _ x v) + t * rk_sup_add_inf X V) / 2

variable [Complete Ω]

theorem IsConstantSystemSumCost.exists_min (h : IsConstantSystemSumCost k f) (R : Set Site) : ∃ E : ℝ → Ω.Sub ι, Antitone E ∧ (∀ t, k (E t) ∧ On R (E t)) ∧
    ∀ t X, On R X → f (E t) + t * rk (E t) ≤ f X + t * rk X := by
  obtain ⟨J, _, w, B, c, s, p, e⟩ := h
  choose C b using fun j => k.exists_incl (p j).2
  have i := Shadow.ofMix_img (T := R) (F := univ) k.incl ⟨fun j _ => (p j).1, fun j _ => Shadow.lawSupportedIn_ind (C j)⟩
  have h := (Shadow.ofMix_spec (T := R) (U := .univ) (F := univ) ⟨fun j _ => (p j).1, fun j _ => Shadow.lawSupportedIn_ind (B j)⟩ (by simp)).1
  rw [Set.compl_univ, Set.union_empty] at h
  refine ⟨fun t => Shadow.ofMix R univ w (fun j => Flag.ind (B j)) (s + t), fun _ _ l => Flag.antitone _ (by linarith),
    fun t => ⟨?_, h.mem _⟩, fun t X o => ?_⟩
  · convert k.incl_mem (Shadow.ofMix R univ w (fun j => Flag.ind (C j)) (s + t))
    simpa [b] using DFunLike.congr_fun i (s + t)
  · have := h.max (s + t) o
    simp only [Nullstellensatz.mix, Flag.meanOn_ind] at this
    rw [e, e]; linarith

theorem le_excess_add_mul_excess_of_imitations_for_cost {R : Set Site} {V : ℝ} {K : Ω.Sub ι} (l : k ≤ k') (p : 0 ≤ Λ) (h : ∀ s : Finset (Ω.Sub ι), (∀ X ∈ s, k' X) → ∀ ε > 0, ∃ N' A', k N' ∧ k A' ∧
    ∀ X ∈ s, dist (exc N' X + Λ * exc X A') (exc N X + Λ * exc X A) ≤ ε)
    (low : ∀ X, k X → On R X → V ≤ exc N X + Λ * exc X A) (m : k' K) (o : On R K) : V ≤ exc N K + Λ * exc K A := by
  classical
  refine le_of_forall_pos_le_add fun ε e => ?_
  set W := exc N K + Λ * exc K A
  set D := 2 * (1 + Λ) * rk (⊤ : Ω.Sub ι)
  obtain ⟨M, big⟩ := exists_nat_gt (D / (ε / 3))
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by have := rk_nonneg (⊤ : Ω.Sub ι); positivity) big
  rw [div_lt_iff₀ (by positivity)] at big
  let t (j : ℕ) : ℝ := 2 * (1 + Λ) * j
  have key (n : ℕ) : ∃ f, IsConstantSystemSumCost k f ∧ f K ≤ n * (W + ε / 3) ∧
      ∀ X : ℕ → Ω.Sub ι, (∀ j, On R (X j)) → n * (M * (V - ε / 3) - D) ≤ ∑ j ∈ range M, (f (X j) + t (j + 1) * rk (X j)) := by
    induction n with
    | zero => exact ⟨0, cost_admissibleFunctional_zero, by simp, fun X _ => by simpa using sum_nonneg fun j _ => mul_nonneg (by positivity) (rk_nonneg (X j))⟩
    | succ n ih =>
      obtain ⟨f, c, up, lo⟩ := ih
      obtain ⟨E, anti, mem, min⟩ := c.exists_min R
      obtain ⟨N', A', n', a', near⟩ := h (insert K ((range M).image fun j => E (t (j + 1))))
        (by simpa using ⟨m, fun _ _ => l (mem _).1⟩) (ε / 3) (by positivity)
      simp only [forall_mem_insert, forall_mem_image, Real.dist_eq, abs_le] at near
      refine ⟨_, c.add (cost_admissibleFunctional_excess_add n' a' p), by simp; linarith [near.1.2], fun X x => ?_⟩
      let r (j) := (1 + Λ) * (rk (E (t j)) + rk (E (t (j + 1))))
      have step (j) (i : j ∈ range M) : f (E (t (j + 1))) + t (j + 1) * rk (E (t (j + 1))) + (V - ε / 3) ≤
          f (X j) + (exc N' (X j) + Λ * exc (X j) A') + t (j + 1) * rk (X j) + (r j - r (j + 1)) := by
        have g := c.growth anti (fun t => (mem t).2) min (Λ := 1 + Λ) (by linarith) (t (j + 1)) (x j)
        rw [show t (j + 1) - 2 * (1 + Λ) = t j by simp [t]; ring, show t (j + 1) + 2 * (1 + Λ) = t (j + 1 + 1) by simp [t]; ring, dist_eq_excess_add_excess] at g
        have v := low _ (mem (t (j + 1))).1 (mem _).2
        linear_combination g + v + (near.2 i).1 + excess_triangle₄ N' (X j) (E (t (j + 1))) + Λ * excess_triangle₄ (E (t (j + 1))) (X j) A' +
          exc_nonneg (E (t (j + 1))) (X j) + Λ * exc_nonneg (X j) (E (t (j + 1)))
      have s := sum_le_sum step
      rw [sum_add_distrib, sum_add_distrib (g := fun j => r j - r (j + 1)), sum_range_sub', sum_const, card_range, nsmul_eq_mul] at s
      have top (j) := rk_mono (le_top (a := E (t j)))
      simp only [Pi.add_apply, Nat.cast_succ]
      linear_combination s + lo (fun j => E (t (j + 1))) (fun _ => (mem _).2) + (1 + Λ) * (top 0 + top (0 + 1) + rk_nonneg (E (t M)) + rk_nonneg (E (t (M + 1))))
  by_contra! bad
  have gap : 0 < M * (V - W - ε) := mul_pos M0 (by linarith)
  obtain ⟨n, large⟩ := exists_nat_gt ((∑ j ∈ range M, t (j + 1) * rk K) / (M * (V - W - ε)))
  obtain ⟨f, -, up, lo⟩ := key n
  have s := lo (fun _ => K) fun _ => o
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s
  exact ((div_lt_iff₀ gap).1 large).not_ge (by linear_combination s + (M : ℝ) * up + (n : ℝ) * big)

end SteinbergRankThree.Entropy
