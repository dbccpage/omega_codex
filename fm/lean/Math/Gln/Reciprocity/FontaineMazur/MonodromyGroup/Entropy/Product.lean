import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.LevelClosure
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.InfiniteFrequencyValue
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open CompleteMetricLattice

namespace Entropy

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {H : Ground Λ'} {k : ℕ} {a w c : ℝ} {δ : Λ}

def product : (k : ℕ) → (Fin k → G.Sub) → G.Sub
  | 0, _ => ⊤
  | k + 1, A => G.tensor.left (product k fun j => A j.succ) ⊓ G.tensor.right (A 0)

def most : (k : ℕ) → (Fin k → G.Sub) → ℕ → G.Sub
  | 0, _, m => if m = 0 then ⊥ else ⊤
  | k + 1, A, m => G.tensor.left (most k (fun j => A j.succ) (m - 1)) ⊔
      G.tensor.left (most k (fun j => A j.succ) m) ⊓ G.tensor.right (A 0)

theorem roomy_product (A : Fin k → G.Sub) : Roomy (product k A) := by
  induction k with
  | zero => exact .top
  | succ k ih => exact (ih _).mul _

theorem value_product (v : Value G H) (A : Fin k → ℝ → G.Sub) :
    v (fun u => product k (A · u)) = product k fun j => v (A j) := by
  induction k with
  | zero => exact v.map_top
  | succ k ih => simp only [product, v.map_inf, v.map_left, v.map_right, ih]

theorem le_val_product {A : Fin k → G.Sub} (ha : 0 ≤ a) (h : ∀ j, a ≤ val (A j)) : a ^ k ≤ val (product k A) := by
  induction k with
  | zero => rw [pow_zero]; exact G.dim_eq.ge
  | succ k ih => rw [product, Tensor.val_inf, pow_succ]; exact mul_le_mul (ih fun _ => h _) (h 0) ha (val_nonneg _)

@[simp] theorem most_zero (A : Fin k → G.Sub) : most k A 0 = ⊥ := by
  induction k with
  | zero => simp [most]
  | succ k ih => simp [most, ih]

theorem most_mono (A : Fin k → G.Sub) : Monotone (most k A) := by
  induction k with
  | zero => exact monotone_nat_of_le_succ fun m => by simp [most]
  | succ k ih =>
    exact fun m n le => sup_le_sup (G.tensor.left_mono (ih _ (by omega))) (inf_le_inf_right _ (G.tensor.left_mono (ih _ le)))

theorem val_most_le {A : Fin k → G.Sub} (ha : 0 ≤ a) (hw : 0 ≤ w) (le : a * w ≤ 1) (h : ∀ j, a ≤ val (A j)) (m : ℕ) :
    (a * w) ^ m * val (most k A m) ≤ (1 + w) ^ k * val (product k A) := by
  induction k generalizing m with
  | zero => exact mul_le_mul (by simpa using pow_le_one₀ (by positivity) le) (val_mono le_top) (val_nonneg _) (by simp)
  | succ k ih =>
    obtain _ | m := m
    · rw [most_zero, val_bot, mul_zero]; exact mul_nonneg (by positivity) (val_nonneg _)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (h 0) hw) (ih (fun j => h j.succ) m)
      (mul_nonneg (by positivity) (val_nonneg _)) (mul_nonneg (val_nonneg _) hw)
    have h2 := mul_le_mul_of_nonneg_left (ih (fun j => h j.succ) (m + 1)) (val_nonneg (A 0))
    refine (mul_le_mul_of_nonneg_left (val_sup_le _ _) (by positivity)).trans ?_
    simp only [product, Tensor.val_inf, Tensor.val_left, G.dim_eq, Nat.add_sub_cancel, pow_succ] at *
    linarith

theorem sum_lengthMod_le {A B : Fin k → G.Sub} (hδ : 0 ≤ δ) (h : ∀ j, lengthMod δ (B j) (A j) ≤ c * val (B j)) (M : ℕ) :
    ∑ m ∈ Finset.range M, lengthMod δ (product k B) (most k A (m + 1)) ≤ k * c * val (product k B) := by
  induction k with
  | zero => simp [most, product]
  | succ k ih =>
    let Y := (product (k + 1) B).red δ
    let N (m : ℕ) := (G.tensor.left (most k (fun j => A j.succ) m)).red δ
    let Z := (G.tensor.right (A 0)).red δ
    have key (M : ℕ) : ∑ m ∈ Finset.range M, lengthMod δ (product (k + 1) B) (most (k + 1) A (m + 1)) + relVal Y (N M) ≤
        ∑ m ∈ Finset.range M, relVal Y (N (m + 1)) + relVal Y (N M ⊓ Z) := by
      induction M with
      | zero => simpa using relVal_mono le_rfl inf_le_left
      | succ m ih =>
        have new : lengthMod δ (product (k + 1) B) (most (k + 1) A (m + 1)) ≤ relVal Y (N m ⊔ N (m + 1) ⊓ Z) :=
          relVal_mono le_rfl (by simp only [N, Z, ← G.tensor.red_inf hδ]; exact Bundle.Sub.red_sup_red_le ..)
        have sub := relVal_inf_add_relVal_sup_le Y (N m) Y (N (m + 1) ⊓ Z)
        have mono : relVal Y (N m ⊓ Z) ≤ relVal Y (N m ⊓ (N (m + 1) ⊓ Z)) := relVal_mono le_rfl (by order)
        rw [inf_idem, sup_idem] at sub
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    have left (m) : relVal Y (N m) = _ := G.tensor.lengthMod_inf_left hδ (product k fun j => B j.succ) _ (B 0)
    have right : relVal Y Z = _ := G.tensor.lengthMod_inf_right hδ (product k fun j => B j.succ) (B 0) _
    have total := (key M).trans (add_le_add le_rfl (relVal_inf_le Y (N M) Z))
    simp only [left, right, ← Finset.mul_sum] at total
    rw [show val (product (k + 1) B) = val (product k fun j => B j.succ) * val (B 0) from Tensor.val_inf ..]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (ih fun j => h j.succ) (val_nonneg (B 0)),
      mul_le_mul_of_nonneg_left (h 0) (val_nonneg (product k fun j => B j.succ))]

theorem lengthMod_most_le {A B : Fin k → G.Sub} (hδ : 0 ≤ δ) (h : ∀ j, lengthMod δ (B j) (A j) ≤ c * val (B j)) (m : ℕ) :
    m * lengthMod δ (product k B) (most k A m) ≤ k * c * val (product k B) := by
  refine le_trans ?_ (sum_lengthMod_le hδ h m)
  simpa using Finset.card_nsmul_le_sum (.range m) _ (lengthMod δ (product k B) (most k A m)) fun j hj =>
    lengthMod_mono le_rfl le_rfl (most_mono A (show j + 1 ≤ m from Finset.mem_range.1 hj))

variable {P : PrimeDepths Λ} {𝓠 : Filter ℕ} [IsThick 𝓠] {ι : Type*} {F : Filter ι}

theorem fine_product {X : Fin k → ι → ℝ → G.Sub} (h : ∀ j, Fine P atTop 𝓠 F (X j)) :
    Fine P atTop 𝓠 F fun i u => product k (X · i u) := by
  induction k with
  | zero => exact Algebraic.top.fine
  | succ k ih => exact (ih fun j => h j.succ).left.inf (h 0).right

theorem algebraic_product {X : Fin k → ℝ → G.Sub} (h : ∀ j, Algebraic P atTop 𝓠 (X j)) :
    Algebraic P atTop 𝓠 fun u => product k (X · u) := algebraic_iff_fine.2 (fine_product fun j => (h j).fine)

theorem fine_most {X : Fin k → ι → ℝ → G.Sub} (h : ∀ j, Fine P atTop 𝓠 F (X j)) (m : ℕ) :
    Fine P atTop 𝓠 F fun i u => most k (X · i u) m := by
  induction k generalizing m with
  | zero => exact (Algebraic.const_germ _).fine
  | succ k ih => exact (ih (fun j => h j.succ) _).left.sup ((ih (fun j => h j.succ) _).left.inf (h 0).right)

end Entropy

end FontaineMazurTheory.Monodromy
