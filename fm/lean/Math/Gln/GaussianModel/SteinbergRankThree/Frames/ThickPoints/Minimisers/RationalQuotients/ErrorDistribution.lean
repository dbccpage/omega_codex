import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.MinimiserFlag
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Shadow
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Count
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass MeasureTheory

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {b n q : α}

theorem excess_inf_self₅ (a z : α) : exc a (a ⊓ z) = exc a z := by simp [excess_eq_rank_sub_rank_inf₂]

theorem excess_cut_le₂ [IsModularLattice α] (l : b ≤ n) (k : n ≤ q) (d z : α) : exc n (d ⊓ q ⊓ z ⊔ b) ≤ exc n (d ⊔ b) + exc (d ⊓ q) z := by
  grw [excess_triangle₄ n (d ⊓ q ⊔ b), excess_sup_right_le, excess_inf_self₅, inf_comm d q, inf_sup_assoc_of_le _ (l.trans k), excess_inf_le₂ n, excess_eq_zero₂.2 k, zero_add]

theorem excess_sup_le_add (b d z k : α) : exc b (z ⊔ k) ≤ exc b (d ⊔ k) + exc d z := by grw [excess_triangle₄ b (d ⊔ k), excess_sup_right_le]

theorem excess_sup_right_eq_sub₂ (l : b ≤ n) (z : α) : exc n (b ⊔ z) = exc n z - exc b z := by simp [exc, ← sup_assoc, l]

theorem excess_sub_mono (l : b ≤ n) {y z : α} (k : y ≤ z) : exc b y - exc b z ≤ exc n y - exc n z := by
  linarith [excess_sup_right_eq_sub₂ l y, excess_sup_right_eq_sub₂ l z, excess_mono₃ (le_refl n) (sup_le_sup_left k b)]

theorem abs_excess_sub_le_dist_of_le (l : b ≤ n) (y z : α) : |exc b y - exc b z| ≤ dist (n ⊓ y) (n ⊓ z) := by
  have e (y) : exc b y = exc b (n ⊓ y) := by simp [excess_eq_rank_sub_rank_inf₂, ← inf_assoc, l]
  rw [e y, e z, abs_le, dist_eq_excess_add_excess]
  constructor <;> linarith [excess_triangle₄ b (n ⊓ y) (n ⊓ z), excess_triangle₄ b (n ⊓ z) (n ⊓ y), exc_nonneg (n ⊓ y) (n ⊓ z), exc_nonneg (n ⊓ z) (n ⊓ y)]

end

variable {Ω : Lin} [Tensor Ω] {X Y X₁ Y₁ X₂ Y₂ D : ℝ → Ω.Sub Unit} {c : ℝ}

theorem rises_sup (x : Monotone X) (y : Monotone Y) : Monotone fun τ => X τ ⊔ Y τ := x.sup y
theorem rises_inf (x : Monotone X) (y : Monotone Y) : Monotone fun τ => X τ ⊓ Y τ := x.inf y

macro "rises" : tactic => `(tactic| repeat' with_reducible first | assumption | apply monotone_const | apply rises_sup | apply rises_inf)

variable [Complete Ω]

theorem integral_le (h : ∀ τ, exc (X τ) (Y τ) ≤ exc (X₁ τ) (Y₁ τ)) (x : Monotone X := by rises) (y : Monotone Y := by rises)
    (x₁ : Monotone X₁ := by rises) (y₁ : Monotone Y₁ := by rises) : ∫ τ in 0..1, exc (X τ) (Y τ) ≤ ∫ τ in 0..1, exc (X₁ τ) (Y₁ τ) :=
  intervalIntegral.integral_mono zero_le_one (Flags.integrable x y ..) (Flags.integrable x₁ y₁ ..) h

theorem integral_le_add (h : ∀ τ, exc (X τ) (Y τ) ≤ exc (X₁ τ) (Y₁ τ) + exc (X₂ τ) (Y₂ τ) * c) (x : Monotone X := by rises)
    (y : Monotone Y := by rises) (x₁ : Monotone X₁ := by rises) (y₁ : Monotone Y₁ := by rises) (x₂ : Monotone X₂ := by rises)
    (y₂ : Monotone Y₂ := by rises) :
    ∫ τ in 0..1, exc (X τ) (Y τ) ≤ (∫ τ in 0..1, exc (X₁ τ) (Y₁ τ)) + (∫ τ in 0..1, exc (X₂ τ) (Y₂ τ)) * c := by
  have a := Flags.integrable x₁ y₁ 0 1; have b := (Flags.integrable x₂ y₂ 0 1).mul_const c
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add a b]
  exact intervalIntegral.integral_mono zero_le_one (Flags.integrable x y ..) (a.add b) h

theorem integral_div_le (k : 1 ≤ c) (x : Monotone X) (y : Monotone Y) :
    ∫ τ in 0..1, exc (X (τ / c)) (Y (τ / c)) ≤ c * ∫ τ in 0..1, exc (X τ) (Y τ) := by
  rw [intervalIntegral.integral_comp_div (fun τ => exc (X τ) (Y τ)) (by positivity), zero_div, smul_eq_mul]
  gcongr 1
  exact intervalIntegral.integral_mono_interval le_rfl (by positivity) (div_le_self zero_le_one k) (.of_forall fun _ => exc_nonneg ..) (Flags.integrable x y ..)

open Nullstellensatz in
theorem exists_large {k : SubField Ω} (r : k.Rich) {N K : Ω.Sub Unit} {R U : Set Site} {u e η : ℝ} (c : R.Countable) (m : Monotone D)
    (d : ∀ τ, k (D τ)) (o : ∀ τ, On R (D τ)) (n : k N) (oN : On Uᶜ N) (oK : On Uᶜ K) (p : 0 < u) (z : 0 ≤ e) (t : 0 ≤ η)
    (h : ∀ B ≤ N, On Uᶜ B → ∫ τ in 0..1, exc N (D τ ⊔ B) ≤ u * (exc N B + e)) :
    ∃ B ≤ N, k B ∧ On Uᶜ B ∧ η * exc N B ≤ e ∧ ∫ τ in 0..1, exc B (D τ ⊔ K) ≤ (1 + η) * u * exc N K := by
  rcases le_or_gt 1 ((1 + η) * u) with l | l
  · refine ⟨N, le_rfl, n, oN, by simpa, (integral_le fun τ => excess_mono₃ (le_refl N) (le_sup_right (a := D τ) (b := K))).trans ?_⟩
    simpa using le_mul_of_one_le_left (exc_nonneg N K) l
  obtain ⟨R₁, c₁, o₁⟩ := exists_on N
  obtain ⟨R₂, c₂, o₂⟩ := exists_on K
  obtain ⟨w, L, uni, wk, -, dis, wo⟩ := r.packings.exists_isUniform (c.union (c₁.union c₂))
  have i := w.hasIntegral_of_monotone m fun τ => wo.off (On.mono (o τ) (by sites))
  have x := k.inf (i.mem k.closed wk d) n
  generalize w.integral D = X at *
  have int {A B : Ω.Sub Unit} (a : On (U ∪ L)ᶜ A) (b : On (U ∪ L)ᶜ B) : exc A (X ⊔ B) = ∫ τ in 0..1, exc A (D τ ⊔ B) :=
    uni.exc_eq_intervalIntegral (Label.hasIntegral_const (wo.off (by sites))) (i.sup (Label.hasIntegral_const (wo.off (by sites))))
  replace oN : On (U ∪ L)ᶜ N := by rw [Set.compl_union]; exact On.inter oN (by sites)
  replace oK : On (U ∪ L)ᶜ K := by rw [Set.compl_union]; exact On.inter oK (by sites)
  have s := isShadow_shadow (Shadow.lawSupportedIn_ind (X ⊓ N)) (U ∪ L)ᶜ
  have b : k (shadow (U ∪ L)ᶜ (Flag.ind (X ⊓ N)) (1 - (1 + η) * u)) := by simpa using Coordinates.CoordinateFunctions.shadow_mem x (U ∪ L)ᶜ 1 _
  have oB := s.mem (1 - (1 + η) * u)
  have max {Z} := s.max (1 - (1 + η) * u) (Z := Z)
  generalize shadow (U ∪ L)ᶜ (Flag.ind (X ⊓ N)) (1 - (1 + η) * u) = B at *
  simp only [Flag.meanOn_ind] at max
  have semi {Y} (y : On (U ∪ L)ᶜ Y) : (1 - (1 + η) * u) * exc B Y ≤ exc (X ⊓ N ⊓ B) Y := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc _ B]; linarith [max (Class.inf _ oB y)]
  have le : B ≤ N := excess_eq_zero₂.1 <| by
    have := semi oN
    rw [excess_eq_zero₂.2 (by order : X ⊓ N ⊓ B ≤ N)] at this
    nlinarith [exc_nonneg B N]
  refine ⟨B, le, b, by sites, le_of_mul_le_mul_left ?_ p, ?_⟩
  · have h := h B le (by sites)
    have g := max oN
    rw [← int oN oB, ← excess_inf_self₅, ← inf_sup_assoc_of_le _ le, excess_sup_right_eq_sub₂ inf_le_left, inf_comm, excess_eq_rank_sub_rank_inf₂ (X ⊓ N)] at h
    rw [inf_right_idem] at g
    rw [excess_of_ge₂ le] at h ⊢
    linarith
  grw [← int oB oK, ← excess_mono₃ le (le_refl K), excess_mono₃ le_rfl (sup_le_sup_right (by order : X ⊓ N ⊓ B ≤ X) K), excess_sup_right_eq_sub₂ inf_le_right]
  linarith [semi oK]

end SteinbergRankThree.Count
