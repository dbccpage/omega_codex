import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.BoundedExpressions
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.RandomSums
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace SteinbergRankThree.Separation.Formula
open GaussianFoundations Maass Finset Real
open scoped BigOperators

variable {L : Lin} {U V I : Type} {n m : ℕ} {S : Set Site} {A : U → V → L.Sub Unit} {P : U → L.Sub Unit} {q q' : U → ℝ} {e e' α : ℝ}

def lines (A : U → V → L.Sub Unit) : Set (U × V → L.Sub Unit) := .range (fun v x => A x.1 v) ∪ .range fun u x => A u x.2

variable [Tensor L] [Fintype U] [Fintype V]

def Reads (S : Set Site) (A : U → V → L.Sub Unit) (n : ℕ) (q : U → ℝ) (e : ℝ) : Prop := ∀ μ : U → ℝ, (∀ u, 0 ≤ μ u) →
  ∃ (F : U → L.Sub Unit) (G : _), Made (lines A) n G ∧ (∀ u, On Sᶜ (F u)) ∧
    𝔼 u, 𝔼 v, dist (G (u, v)) (F u ⊓ A u v) + 𝔼 u, μ u * (1 - rk (F u)) ≤ e + 𝔼 u, μ u * q u

namespace Reads

theorem mono (h : Reads S A n q e) (a : n ≤ m) (b : ∀ u, q u ≤ q' u) (c : e ≤ e') : Reads S A m q' e' := fun μ p =>
  have ⟨F, G, g, o, l⟩ := h μ p
  ⟨F, G, g.mono a, o, l.trans (add_le_add c (expect_le_expect fun u _ => mul_le_mul_of_nonneg_left (b u) (p u)))⟩

theorem expect {s : Finset I} (ne : s.Nonempty) {q : I → U → ℝ} {e : I → ℝ} (h : ∀ i ∈ s, Reads S A n (q i) (e i)) :
    Reads S A n (fun u => 𝔼 i ∈ s, q i u) (𝔼 i ∈ s, e i) := fun μ p => by
  obtain ⟨i, m, k⟩ := exists_le_of_expect_le (f := fun i => e i + 𝔼 u, μ u * q i u) ne le_rfl
  obtain ⟨F, G, g, o, l⟩ := h i m μ p
  exact ⟨F, G, g, o, l.trans (k.trans_eq (by simp only [expect_add_distrib, mul_expect, expect_comm s]))⟩

variable (c : S.Countable) (o : ∀ u v, On S (A u v))
include c o

theorem mul (h : Reads S A n q e) (k : Reads S A m q' e') (pos : ∀ u, 0 ≤ q' u) : Reads S A (n + m) (fun u => q u * q' u) (e + e') := fun μ p => by
  obtain ⟨F, G, g, f, l⟩ := h _ fun u => mul_nonneg (p u) (pos u)
  obtain ⟨F', G', g', f', l'⟩ := k _ fun u => mul_nonneg (p u) (sub_nonneg.2 (rk_le_one (F u)))
  obtain ⟨T, t, w⟩ := exists_on_family F
  obtain ⟨T', d, t', w'⟩ := On.exists_countable_family f'
  obtain ⟨σ, s, d⟩ := exists_copy c t' (c.union t) (Set.subset_compl_iff_disjoint_left.1 d)
  have x u := On.compl (On.image (w' u) σ) d
  refine ⟨fun u => F u ⊔ perm σ (F' u), _, g.sup (g'.move σ), fun u => (On _).sup (f u) (On.mono (x u) (by simp)), ?_⟩
  have a (u v) : dist (G (u, v) ⊔ perm σ (G' (u, v))) ((F u ⊔ perm σ (F' u)) ⊓ A u v) ≤ dist (G (u, v)) (F u ⊓ A u v) + dist (G' (u, v)) (F' u ⊓ A u v) := by
    rw [Indep.sup_inf (by sites [o u v, f u]) (by sites [o u v, x u]), ← (perm σ).dist_eq (G' _), Hom.map_inf, On.fixed (o u v) s]
    exact dist_sup_sup ..
  have b (u) : μ u * (1 - rk (F u ⊔ perm σ (F' u))) = μ u * (1 - rk (F u)) * (1 - rk (F' u)) := by
    rw [(On.indep_compl (On.inr (w u)) (x u)).rk_sup, Emb.rk_eq]; ring
  grw [expect_le_expect fun u _ => expect_le_expect fun v _ => a u v]
  simp only [b, expect_add_distrib, ← mul_assoc, mul_right_comm _ (q' _)] at l ⊢
  linarith

theorem sum (s : Finset I) {r : I → U → ℝ} {e : I → ℝ} (h : ∀ i ∈ s, Reads S A n (fun u => exp (r i u)) (e i)) :
    Reads S A (#s * n) (fun u => exp (∑ i ∈ s, r i u)) (∑ i ∈ s, e i) := by
  induction s using Finset.cons_induction with
  | empty => exact fun μ _ => ⟨fun _ => ⊥, _, .const _ ⊥, by simp, by simp [rk_bot]⟩
  | cons i s _ ih =>
    rw [forall_mem_cons] at h
    simpa only [card_cons, sum_cons, exp_add, add_one_mul, add_comm n] using h.1.mul c o (ih h.2) fun _ => (exp_pos _).le

end Reads

variable [Complete L] [IsRich L] [Nonempty U] (c : S.Countable) (o : ∀ u v, On S (A u v)) (p : ∀ u, On Sᶜ (P u)) (g : Made (lines A) m (P ·.1))
include c o p g

theorem reads_layer (a b) : Reads S A (m + b) (fun u => meanExcess P u (a + b) - meanExcess P u a + 1) (𝔼 v, layerError P (A · v) a b) := by
  suffices h : ∀ (s : Fin a → U) (t : Fin b → U), Reads S A (m + b) (fun u => exc (P u) (join P s ⊔ join P t) - exc (P u) (join P s) + 1) (𝔼 u, 𝔼 v,
      dist (join P s ⊔ P u ⊓ (join P s ⊔ join (P ⊓ (A · v)) t)) (join P s ⊔ P u ⊓ (join P s ⊔ join P t) ⊓ A u v)) from
    (Reads.expect univ_nonempty fun s _ => .expect univ_nonempty fun t _ => h s t).mono le_rfl
      (by simp [meanExcess, expect_append, expect_add_distrib, expect_sub_distrib]) (by simp only [layerError, expect_comm (univ : Finset V), le_rfl])
  intro s t μ _
  have j {b} (t : Fin b → U) : Made (lines A) b fun x => join (P ⊓ (A · x.2)) t := by
    induction t using Fin.consInduction with
    | elim0 => exact .const 0 ⊥
    | cons u t ih => simpa [sup_comm] using ih.sup ((Made.const 0 (P u)).inf (.base (.inr ⟨u, rfl⟩)))
  have z := on_join p s
  have y := on_join p t
  generalize join P s = Z at *
  obtain ⟨C, -, k, d⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top c z
  have r (X) : rk ((Z ⊔ X) ⊓ C) = exc X Z := by
    have h := rk_sup_eq (Z ⊔ X) C
    rw [sup_right_comm, d.sup_eq_top, top_sup_eq, ← d.sup_eq_top, rk_sup_eq, d.inf_eq_bot, rk_bot] at h
    rw [exc, sup_comm X]; linarith
  refine ⟨fun u => (Z ⊔ P u ⊓ (Z ⊔ join P t)) ⊓ C, _, (((Made.const 0 Z).sup (g.inf ((Made.const 0 Z).sup (j t)))).inf (.const 0 C)).mono (by simp),
    fun u => by sites [p u], add_le_add (expect_le_expect fun u _ => expect_le_expect fun v _ => ?_) (expect_congr rfl fun u _ => ?_).le⟩
  · have x : On Sᶜ (P u ⊓ (Z ⊔ join P t)) := by sites [p u]
    have := o u v
    dsimp only
    generalize P u ⊓ (Z ⊔ join P t) = X at *
    rw [← show (Z ⊔ X ⊓ A u v) ⊓ C = (Z ⊔ X) ⊓ C ⊓ A u v from .symm <| eq_of_le_of_rk_le ?_ ?_]
    · exact (dist_inf_inf ..).trans (by simp)
    · rw [inf_right_comm, Indep.sup_inf (by sites) (by sites)]; gcongr; exact inf_le_left
    · rw [r, Indep.rk_inf (by sites), r, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, Indep.rk_inf (by sites), Indep.rk_inf (by sites), sub_mul]
  · simp only [r, excess_eq_rank_sub_rank_inf₂]; rw [inf_assoc, inf_eq_right.2 (le_sup_left (a := Z))]; ring

theorem reads_scales [Nonempty V] (r : ∀ u v, rk (A u v) = α) (K : ℕ) : Reads S A (K * (m + 3 * 2 ^ K)) (fun u => exp (meanExcess P u (2 ^ K - 1) - rk (P u)))
    (∑ k ∈ range K, 3 * 𝔼 v, (spread (P ⊓ (A · v)) (4 * 2 ^ k) - α * spread P (4 * 2 ^ k)) / 2 ^ k) := by
  refine (Reads.sum c o (range K) (n := m + 3 * 2 ^ K) (r := fun k u => meanExcess P u (2 ^ (k + 1) - 1) - meanExcess P u (2 ^ k - 1)) fun k h => ?_).mono (by simp)
    (fun u => by rw [sum_range_sub fun k => meanExcess P u (2 ^ k - 1)]; simp) le_rfl
  have l := Nat.pow_le_pow_right two_pos (mem_range.1 h).le
  have ne : (range (2 ^ k) ×ˢ range (2 ^ k)).Nonempty := by simp
  refine (Reads.expect ne (q := fun _ u => exp (meanExcess P u (2 ^ (k + 1) - 1) - meanExcess P u (2 ^ k - 1))) fun i h =>
    (reads_layer c o p g i.1 (2 * 2 ^ k + i.2)).mono ?_ (fun u => ?_) le_rfl).mono le_rfl (fun _ => (expect_const ne _).le) ?_
  · simp at h; omega
  · simp only [mem_product, mem_range] at h
    grw [← add_one_le_exp]; gcongr <;> apply antitone_meanExcess <;> omega
  · rw [expect_comm, mul_expect]
    refine expect_le_expect fun v _ => ?_
    grw [expect_eq_sum_div_card, sum_product, sum_layerError p (o · v) (r · v)]
    apply le_of_eq; simp; field_simp

end SteinbergRankThree.Separation.Formula
