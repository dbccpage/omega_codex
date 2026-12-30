import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ConstantSubspaces
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

open Bundle Overlap

variable {Λ : DepthSpace} {G : Ground Λ} {ι κ : Type*} [Countable κ] {δ : Λ}

theorem Ground.LatOn.supOver {a : Set κ} {N : G.Lat} {s : Finset ι} {Y : ι → G.Lat} (hN : G.LatOn a N)
    (h : ∀ i ∈ s, G.LatOn a (Y i)) : G.LatOn a (supOver N s Y) := fun f hf => by
  rw [map_supOver _ (map_sup _), hN f hf]
  exact supOver_congr fun i hi => h i hi f hf

theorem Ground.IsSupportedOnFactors.val_red_inf_sup {a : Set κ} {R C : G.Sub} {B : G.Lat} (hR : G.IsSupportedOnFactors a R) (hC : G.IsSupportedOnFactors aᶜ C)
    (hB : G.LatOn aᶜ B) (ge : -δ +ᵥ G.o ≤ B) (le : B ≤ G.o) :
    val ((R ⊓ C).red δ ⊔ B) = (1 - val R) * val B + val R * val (C.red δ ⊔ B) := by
  have h := Term.vol_inf (G.split a) C G.o B R
  have e := Sub.relVal_red_lat ge le
  simp only [hR.left, hC.right, hB.right, Lat.o_vol, relVal_eq_val_sup_sub] at h e
  linear_combination e (R ⊓ C) - val R * e C - h

theorem Ground.le_spanMod (a : ι → Set κ) {R C : ι → G.Sub} {w ε : ℝ} (hR : ∀ j, G.IsSupportedOnFactors (a j) (R j))
    (hR' : ∀ i j, i ≠ j → G.IsSupportedOnFactors (a j)ᶜ (R i)) (hC : ∀ i j, G.IsSupportedOnFactors (a j)ᶜ (C i)) (deg : ∀ i, (C i).DegGE 0)
    (generic : ∀ u : Finset ι, val (u.sup C) = min 1 (w * u.card)) (s : Finset ι) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (small : w ^ 2 * ∑ j ∈ s, val (R j) ≤ ε ^ 2) :
    size δ * (min 1 (w * ∑ j ∈ s, val (R j)) - ε) ≤ spanMod δ s fun j => R j ⊓ C j := by
  have pos := size_nonneg hδ
  have key (μ : ℝ) (s u : Finset ι) (disj : Disjoint s u) :
      size δ * (2 * ε * min 1 μ - ε ^ 2 - (w * u.card + w * ∑ j ∈ s, val (R j) - μ) ^ 2 - w ^ 2 * ∑ j ∈ s, val (R j)) ≤
        2 * ε * (val (supOver (redSum δ u C) s fun j => (R j ⊓ C j).red δ) + size δ) := by
    induction s using Finset.cons_induction generalizing u with
    | empty =>
      rw [supOver_empty, redSum_eq hδ fun i _ => deg i, Sub.val_red hδ, generic, G.dim_eq, Finset.sum_empty]
      generalize w * u.card = x
      have : 2 * ε * min 1 μ - ε ^ 2 - (x - μ) ^ 2 ≤ 2 * ε * min 1 x := by
        rcases min_choice 1 x with h | h <;> rw [h]
        · nlinarith [min_le_left 1 μ, sq_nonneg (x - μ)]
        · nlinarith [min_le_right 1 μ, sq_nonneg (x - μ + ε)]
      linarith [mul_le_mul_of_nonneg_left this pos]
    | cons j s hj ih =>
      classical
      obtain ⟨out, disj⟩ : j ∉ u ∧ Disjoint s u := by simpa using disj
      have h₀ := ih u disj
      have h₁ := ih (u.cons j out) (by simp [hj, disj])
      rw [redSum, supOver_cons, ← sup_supOver, ← redSum, Finset.card_cons, Nat.cast_succ] at h₁
      rw [supOver_cons, Finset.sum_cons, (hR j).val_red_inf_sup (hC j j)
        (.supOver (N := redSum δ u C) (.supOver (Ground.latOn_o.vadd _) fun i _ => (hC i j).red δ)
          fun i hi => ((hR' i j (ne_of_mem_of_not_mem hi hj)).inf (hC i j)).red δ)
        (le_trans (b := redSum δ u C) base_le_supOver base_le_supOver)
        (supOver_le_iff.2 ⟨(redSum_le ..).trans (Sub.red_le_o hδ _), fun _ _ => Sub.red_le_o hδ _⟩)]
      have le : val (R j) ≤ 1 := (val_mono le_top).trans G.dim_eq.le
      linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 le),
        mul_le_mul_of_nonneg_left h₁ (CompleteMetricLattice.val_nonneg (R j)),
        mul_nonneg pos (sq_nonneg (w * val (R j)))]
  have := key (w * ∑ j ∈ s, val (R j)) s ∅ (by simp)
  rw [redSum, supOver_empty, Finset.card_empty, Nat.cast_zero] at this
  refine le_of_mul_le_mul_left ?_ hε
  rw [spanMod, redSum, G.dim_eq]
  linarith [mul_le_mul_of_nonneg_left small pos]

structure Terms (E : Bundle Λ) (W ε : ℝ) where
  s : Finset ℕ
  tensor : ℕ → Tensor E E E
  line : ℕ → E.Sub
  degGE : ∀ j, (line j).DegGE 0
  weight : ∑ j ∈ s, val (line j) = W
  spans : ∀ S {δ : Λ}, 0 ≤ δ →
    size δ * (min 1 (W * val S) - ε) ≤ spanMod δ s fun j => (tensor j).left S ⊓ (tensor j).right (line j)

theorem Ground.exists_lines_weight (G : Ground Λ) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ (k : ℕ) (w : ℝ) (C : ℕ → G.Sub), w * k ≤ a ∧ a - ε ≤ w * k ∧ w ^ 2 * k ≤ ε ^ 2 ∧ (∀ i, (C i).DegGE 0) ∧
      (∀ i, val (C i) = w) ∧ ∀ u : Finset ℕ, val (u.sup C) = min 1 (w * u.card) := by
  have zero := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨m, pos, h₁, h₂⟩ := ((Filter.eventually_gt_atTop 0).and ((zero.eventually_le_const hε).and
    ((zero.mul_const a).eventually_le_const (u := ε ^ 2) (by rw [zero_mul]; positivity)))).exists
  obtain ⟨C, deg, hC⟩ := G.exists_lines pos
  have le : (m : ℝ)⁻¹ * ⌊m * a⌋₊ ≤ a := (inv_mul_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))
  have ge : a ≤ (m : ℝ)⁻¹ * (⌊m * a⌋₊ + 1) := (le_inv_mul_iff₀ (by positivity)).2 (Nat.lt_floor_add_one _).le
  refine ⟨⌊m * a⌋₊, (m : ℝ)⁻¹, C, le, by linarith, ?_, deg, fun i => by simpa [Nat.cast_inv_le_one] using hC {i}, hC⟩
  rw [sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left le (by positivity)).trans h₂

theorem Ground.exists_terms (G : Ground Λ) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ W, W ≤ a ∧ a - ε ≤ W ∧ Nonempty (Terms G.toBundle W ε) := by
  obtain ⟨k, w, C, le, ge, small, deg, one, hC⟩ := G.exists_lines_weight ha hε
  refine ⟨w * k, le, ge, ⟨.range k, fun j => G.tensor.map (G.copy₂ (Option.some_ne_none j)), C, deg,
    by simp [one, mul_comm], fun S δ hδ => ?_⟩⟩
  have := G.le_spanMod (fun j : ℕ => {some j}) (R := fun j => (G.copy (some j)).sub S)
    (C := (G.copy (none : Option ℕ)).sub ∘ C) (w := w) (fun j => G.on_copy_self S)
    (fun i j h => G.on_copy (by simpa) S) (fun i j => G.on_copy (by simp) _)
    (fun i => Embedding.degGE_sub _ (deg i)) (fun u => by rw [← map_finset_sup, Embedding.val_sub, hC])
    (.range k) hδ hε (by
      simp only [Embedding.val_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) ((val_mono le_top).trans G.dim_eq.le)).trans small)
  simpa [mul_assoc] using this

namespace Terms

variable {E : Bundle Λ} {W ε : ℝ} (Θ : Terms E W ε) (S T : E.Sub)

def term (j : ℕ) : E.Sub := (Θ.tensor j).left S ⊓ (Θ.tensor j).right (Θ.line j)

def sub : E.Sub := Θ.s.sup (Θ.term S)

include Θ in
theorem weight_nonneg : 0 ≤ W := Θ.weight ▸ Finset.sum_nonneg fun _ _ => CompleteMetricLattice.val_nonneg _

theorem term_mono {S T : E.Sub} (h : S ≤ T) (j : ℕ) : Θ.term S j ≤ Θ.term T j :=
  inf_le_inf_right _ (Tensor.left_mono _ h)

theorem sub_bot : Θ.sub ⊥ = ⊥ := by simp [sub, term]

theorem sub_sup : Θ.sub (S ⊔ T) = Θ.sub S ⊔ Θ.sub T :=
  (Finset.sup_congr rfl fun _ _ => Tensor.left_sup_inf_right ..).trans Finset.sup_sup

theorem sum_val : ∑ j ∈ Θ.s, val (Θ.term S j) = W * val S := by
  simp only [term, Tensor.val_inf, ← Finset.mul_sum, Θ.weight, mul_comm W]

theorem sum_lengthMod (h : 0 ≤ δ) : ∑ j ∈ Θ.s, lengthMod δ (Θ.term S j) (Θ.term T j) = W * lengthMod δ S T := by
  simp only [term, Term.lengthMod_sub _ _ h, ← Finset.sum_mul, Θ.weight]

theorem relVal_le : relVal (Θ.sub S) (Θ.sub T) ≤ W * relVal S T :=
  (Overlap.relVal_le ..).trans (by simp only [term, Term.relVal_sub, ← Finset.sum_mul, Θ.weight, le_rfl])

theorem val_le : val (Θ.sub S) ≤ W * val S := (Overlap.val_le ..).trans (Θ.sum_val S).le

theorem le_val : min 1 (W * val S) - ε ≤ val (Θ.sub S) := le_val_of_spanMod fun _ => Θ.spans S

theorem degGE_sub [E.IsNeutral] {S : E.Sub} {a : ℝ} (h : S.DegGE a) : (Θ.sub S).DegGE (W * a) := by
  have := Overlap.degGE (s := Θ.s) fun j _ => Term.degGE_sub (Θ.tensor j) (Θ.degGE j) h
  rwa [← Finset.sum_mul, Θ.weight] at this

theorem lengthMod_le (dim : E.dim = 1) (h : 0 ≤ δ) :
    lengthMod δ (Θ.sub S) (Θ.sub T) ≤ W * lengthMod δ S T + ε * size δ := by
  have h₁ := Overlap.lengthMod_le h Θ.s (Θ.term S) (Θ.term T)
  have h₂ : _ ≤ spanMod δ Θ.s (Θ.term S) := Θ.spans S h
  rw [Θ.sum_lengthMod S T h, ← sub, ← sub] at h₁
  linarith [mul_le_mul_of_nonneg_left (le_min ((val_mono le_top).trans dim.le) (Θ.val_le S)) (size_nonneg h)]

theorem le_lengthMod (h : 0 ≤ δ) :
    W * lengthMod δ S T - (ε + max 0 (W * val (S ⊔ T) - 1)) * size δ ≤ lengthMod δ (Θ.sub S) (Θ.sub T) := by
  have h₁ := Overlap.le_lengthMod (s := Θ.s) h (fun j _ => Θ.term_mono (le_sup_left (a := S) (b := T)) j)
    fun j _ => Θ.term_mono le_sup_right j
  have h₂ : _ ≤ spanMod δ Θ.s (Θ.term (S ⊔ T)) := Θ.spans (S ⊔ T) h
  rw [Θ.sum_lengthMod S T h, Θ.sum_val, ← sub, ← sub] at h₁
  rw [show max 0 (W * val (S ⊔ T) - 1) = W * val (S ⊔ T) - min 1 (W * val (S ⊔ T)) by
    rw [← max_sub_sub_left, sub_self, max_comm]]
  linarith

end Terms

end FontaineMazurTheory
