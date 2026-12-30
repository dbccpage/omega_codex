import Gln.GaussianModel.FormsAsCovers.RankModules.Galois.RiemannSums
import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Basic
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ApproximateIsomorphisms

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Finset Filter Topology

variable {L : Lin} {J : Type} {S : Set Site} {s : Finset J} {e a : J → Op L} {X Y : J → L.Sub Unit}

def mean (s : Finset J) (e : J → Op L) (X : J → L.Sub Unit) : L.Sub Unit := s.sup fun i => img (e i) (X i)

theorem mean_sup : mean s e (fun i => X i ⊔ Y i) = mean s e X ⊔ mean s e Y := by simp only [mean, img_sup]; exact sup_sup

theorem img_finsetSup (b : Op L) : img b (s.sup X) = s.sup fun i => img b (X i) := apply_sup_eq_sup_comp _ (fun _ _ => img_sup) img_bot

variable [Tensor L] [Complete L] [Products L]

theorem tendsto_img {α} {l : Filter α} {a : α → Op L} {X : α → L.Sub Unit} {b Y} (h : Tendsto a l (𝓝 b)) (k : Tendsto X l (𝓝 Y)) :
    Tendsto (fun n => img (a n) (X n)) l (𝓝 (img b Y)) ∧ Tendsto (fun n => pre (a n) (X n)) l (𝓝 (pre b Y)) := by
  constructor <;> exact ((continuous_map _).tendsto _).comp (((Op.continuous_graph.tendsto _).comp h).inf_nhds (((continuous_comap _).tendsto _).comp k))

namespace IsWeights
variable (w : IsWeights S s e)
include w

theorem img_mean (l : ∀ i, Lies S (a i)) : img (∑ i ∈ s, e i * a i) (mean s e X) = mean s e fun i => img (a i) (X i) := by
  refine (img_finsetSup _).trans (sup_congr rfl fun i m => ?_)
  simp only [← img_mul, sum_mul, fun g => (Apart.commute ⟨S, l g, w.lies i⟩).right_comm (e g)]
  rw [sum_eq_single_of_mem i m fun g _ n => by simp [w.orth.ortho n], (w.orth.idem i).eq]

theorem le_mean (o : ∀ i, On S (X i)) {Z} : Z ≤ mean s e X ↔ ∀ i ∈ s, img (e i) Z ≤ X i := by
  refine ⟨fun h i _ => (img_mono h).trans ((img_finsetSup _).trans_le (Finset.sup_le fun g _ => ?_)), fun h v m => ?_⟩
  · obtain rfl | n := eq_or_ne i g <;> rw [← img_mul]
    · rw [(w.orth.idem i).eq]; exact keeps_of_lies (o i) (w.lies i)
    · simp [w.orth.ortho n]
  have : img (∑ i ∈ s, e i) Z ≤ mean s e X := sum_induction _ (img · Z ≤ _) (fun _ _ a b => img_add_le.trans (sup_le a b)) (by simp) fun i k =>
    le_sup_of_le k (by grw [← h i k, ← img_mul, (w.orth.idem i).eq])
  exact this (by rwa [w.sum, img_one])

theorem mean_top : mean s e (fun _ => ⊤) = ⊤ := top_unique ((w.le_mean fun _ => Class.top _).2 (by simp))

theorem mean_inf (x : ∀ i, On S (X i)) (y : ∀ i, On S (Y i)) : mean s e (fun i => X i ⊓ Y i) = mean s e X ⊓ mean s e Y :=
  eq_of_forall_le_iff fun Z => by simp only [le_inf_iff, w.le_mean x, w.le_mean y, w.le_mean fun i => Class.inf _ (x i) (y i), forall₂_and]

theorem pre_mean (l : ∀ i, Lies S (a i)) (x : ∀ i, On S (X i)) : pre (∑ i ∈ s, e i * a i) (mean s e X) = mean s e fun i => pre (a i) (X i) := by
  refine eq_of_forall_le_iff fun Z => ?_
  rw [← img_le_iff, w.le_mean x, w.le_mean fun i => by have := Op.lies_iff.1 (l i); have := x i; unfold pre; in_class]
  refine forall₂_congr fun i m => ?_
  simp only [← img_le_iff, ← img_mul, mul_sum, ← mul_assoc]
  rw [sum_eq_single_of_mem i m fun g _ n => by simp [w.orth.ortho n.symm], (w.orth.idem i).eq, (Apart.commute ⟨S, l i, w.lies i⟩).eq]

theorem rk_mean (x : ∀ i, On S (X i)) {r : ℝ} (h : ∀ i, rk (X i) = r) : rk (mean s e X) = r := by
  have key {X : J → L.Sub Unit} (x : ∀ i, On S (X i)) (t : Finset J) : rk (mean t e X) = ∑ i ∈ t, rk (X i) * ‖e i‖ := by
    induction t using Finset.cons_induction with
    | empty => simp [mean]
    | cons i t n ih =>
      have d : img (e i) (X i) ⊓ mean t e X = ⊥ := bot_unique fun v ⟨a, b⟩ => by
        have k : mean t e X ≤ pre (e i) ⊥ := Finset.sup_le fun g m => img_le_iff.1 (by simp [← img_mul, w.orth.ortho (show i ≠ g by grind)])
        simpa [(Op.mem_range_idem (w.orth.idem i)).1 (img_le_range a), funext_iff, Unique.forall_iff] using k b
      have := rk_sup_add_inf (img (e i) (X i)) (mean t e X)
      have f := rk_img_mul (lying (Op L) S).one_mem (w.lies i) (x i)
      rw [one_mul, img_one] at f
      rwa [d, rk_bot, add_zero, ih, f, ← sum_cons (f := fun i => rk (X i) * ‖e i‖) n, mean, ← sup_cons (f := fun i => img (e i) (X i)) n] at this
  have one : 1 = ∑ i ∈ s, ‖e i‖ := by simpa [w.mean_top] using key (fun _ => Class.top _) s
  simp [key x, h, ← mul_sum, ← one]

theorem dist_mean (x : ∀ i, On S (X i)) (y : ∀ i, On S (Y i)) {A B : L.Sub Unit} (a : ∀ i, rk (X i) = rk A) (b : ∀ i, rk (Y i) = rk B)
    (c : ∀ i, rk (X i ⊔ Y i) = rk (A ⊔ B)) : dist (mean s e X) (mean s e Y) = dist A B := by
  simp only [dist_eq_two_mul_excess, exc, ← mean_sup, w.rk_mean x a, w.rk_mean y b, w.rk_mean (fun i => Class.sup _ (x i) (y i)) c]

end IsWeights
end FormsAsCovers.Labels
