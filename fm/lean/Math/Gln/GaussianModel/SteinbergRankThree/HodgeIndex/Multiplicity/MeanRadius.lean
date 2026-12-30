import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Defs

noncomputable section

namespace SteinbergRankThree.Hodge.Letters
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {L : Sys Ω → ℝ → Prop} {B : Sys Ω → ℝ} {Y : Sys Ω} {N A A' K X : Ω.Sub Unit}
  {x x' x₀ ρ u U c e g γ t : ℝ}

def Mean (k : SubField Ω) (L : Sys Ω → ℝ → Prop) (Y : Sys Ω) (x : ℝ) : Prop := ∀ (M : Sys Ω) (Λ α β : ℝ), k M.source → 0 ≤ Λ → 0 ≤ β →
  (∀ Z ρ, L Z ρ → Z.rank * (α + β * ρ) ≤ (Z * M).raw k Λ) → Y.rank * α + β * x ≤ (Y * M).raw k Λ

namespace Mean

theorem letter (h : L Y ρ) : Mean k L Y (Y.rank * ρ) := fun _ _ _ _ _ _ _ H => by linarith [H Y ρ h]

theorem zero (h : Y.rank = 0) : Mean k L Y 0 := fun _ _ _ _ _ l _ _ => by simpa [h] using Sys.unnormalised_nonneg l

theorem mono (h : Mean k L Y x) (le : x' ≤ x) : Mean k L Y x' := fun M Λ α β m l b H => le_trans (by gcongr) (h M Λ α β m l b H)

theorem chain (h : Mean k L (sys K A) x) (h' : Mean k L (sys N (A ⊔ K)) x') (c : k K) (le : K ≤ N) : Mean k L (sys N A) (x + x') := by
  intro M Λ α β m l b H
  have h₁ := h M Λ α β m l b H
  have h₂ := h' M Λ α β m l b H
  simp only [Sys.rank_sys, exc_sup_eq_sub_of_le le] at h₁ h₂ ⊢
  linarith [Sys.mul_add_quot c l le A M]

theorem congr (h : Mean k L (sys N A) x) (n : k N) (e : N ⊓ A = N ⊓ A') : Mean k L (sys N A') x := fun M Λ α β m l b H => by
  simpa only [Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, e, Sys.unnormalizedHull_mul_congr n m l e] using h M Λ α β m l b H

theorem limit (h : ∀ d > 0, Mean k L Y (x - d * c)) : Mean k L Y x := fun M Λ α β m l b H =>
  le_of_tendsto (x := 𝓝[>] 0) (f := fun d => Y.rank * α + β * (x - d * c))
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun d p => h d p M Λ α β m l b H)

end Mean

structure IsLetter (k F : SubField Ω) (B : Sys Ω → ℝ) (U : ℝ) (Y : Sys Ω) (ρ : ℝ) : Prop where
  «over» : Y.Over k F
  nonneg : 0 ≤ ρ
  full : ∃ u ≤ U, ρ ^ 2 * B Y ≤ u ∧ u * Y.rank ≤ Y.raw k u

structure Splits (k F : SubField Ω) (B : Sys Ω → ℝ) : Prop where
  nonneg (Y : Sys Ω) : 0 ≤ B Y
  const {Y : Sys Ω} {Q} : Y.Over k F → k Q → Q ≠ ⊥ → B (Y * sys Q ⊥) = B Y
  chain {N A C : Ω.Sub Unit} : k N → F A → k C → C ≤ N → exc C A * B (sys C A) + exc N (A ⊔ C) * B (sys N (A ⊔ C)) ≤ exc N A * B (sys N A)

namespace Splits
variable (w : Splits k F B) (le : k ≤ F) (u0 : 0 < u) (uU : u ≤ U) (r : 0 ≤ ρ)
include w u0 uU r

theorem mean_piece (n : k N) (a : F A) (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : t ^ 3 ≤ x) (full : x * u * exc N A ≤ rawHull k (x * u) N A) :
    Mean k (IsLetter k F B U) (sys N A) (exc N A * (ρ / 2 * (3 * t - ρ ^ 2 / u * B (sys N A)))) := by
  obtain z | p := (exc_nonneg N A).eq_or_lt
  · rw [← z, zero_mul]; exact .zero (by rw [Sys.rank_sys, z])
  have b0 := w.nonneg (sys N A)
  set z := ρ ^ 2 / u * B (sys N A) with hz
  have z0 : 0 ≤ z := by positivity
  have key : z * max (3 * t - z) 0 ^ 2 / 4 ≤ x := by
    obtain l | l := le_total (3 * t - z) 0
    · simpa [max_eq_right l] using x0
    · rw [max_eq_left l]; linarith [mul_nonneg (sq_nonneg (z - t)) (show 0 ≤ 4 * t - z by linarith)]
  have l : IsLetter k F B U (sys N A) (ρ / 2 * max (3 * t - z) 0) := ⟨Sys.over_sys.2 ⟨n, a, p⟩, by positivity, x * u, by nlinarith,
    le_trans (le_of_eq (by generalize max (3 * t - z) 0 = m; rw [hz]; field_simp; ring)) (mul_le_mul_of_nonneg_right key u0.le), by simpa using full⟩
  refine (Mean.letter l).mono ?_
  rw [Sys.rank_sys]; gcongr; exact le_max_left ..

variable [Complete Ω]
include le

theorem mean_layers (n : k N) (a : F A) (x0 : 0 ≤ x₀) (x1 : x₀ ≤ 1) (c0 : 0 ≤ c) (h : ∀ x, x₀ ≤ x → x ≤ 1 → (1 - c * (1 - x) / 3) ^ 3 ≤ x)
    (full : x₀ * u * exc N A ≤ rawHull k (x₀ * u) N A) : Mean k (IsLetter k F B U) (sys N A)
      (ρ / 2 * (3 * exc N A - c * (exc N A - rawHull k u N A / u) - ρ ^ 2 / u * (exc N A * B (sys N A)))) := by
  refine .limit (c := ρ / 2 * c * exc N A) fun d d0 => ?_
  let f (N A : Ω.Sub Unit) := ρ / 2 * ((3 - c * d) * exc N A - c * (exc N A - rawHull k u N A / u) - ρ ^ 2 / u * (exc N A * B (sys N A)))
  have piece {N A x} (n : k N) (a : F A) (lo : x₀ ≤ x) (hi : x ≤ 1) (full : x * u * exc N A ≤ rawHull k (x * u) N A)
      (thin : rawHull k u N A ≤ (x + d) * u * exc N A) : Mean k (IsLetter k F B U) (sys N A) (f N A) := by
    refine (w.mean_piece u0 uU r n a (x0.trans lo) hi (h x lo hi) full).mono ?_
    have : rawHull k u N A / u ≤ (x + d) * exc N A := by rw [div_le_iff₀ u0]; linarith
    dsimp only [f]
    linarith [mul_le_mul_of_nonneg_left this (mul_nonneg r c0)]
  have main (i : ℕ) : ∀ N x, k N → x₀ ≤ x → x ≤ 1 → 1 ≤ x + i * d → x * u * exc N A ≤ rawHull k (x * u) N A →
      Mean k (IsLetter k F B U) (sys N A) (f N A) := by
    have last {N x} (n : k N) (l : 1 ≤ x + d) : rawHull k u N A ≤ (x + d) * u * exc N A :=
      (unnormalisedHull_le_mul n u0.le).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left u0.le l) (exc_nonneg ..))
    induction i with
    | zero => exact fun N x n lo hi l full => piece n a lo hi full (last n (by push_cast at l; linarith))
    | succ i ih =>
      intro N x n lo hi l full
      obtain o | o := le_total 1 (x + d)
      · exact piece n a lo hi full (last n o)
      have x0 := x0.trans lo
      obtain ⟨K, m⟩ : ∃ K, IsMinimiser k ((x + d) * u) N A K := ⟨_, isMinimiser n (by positivity) A⟩
      have h₁ := ih K (x + d) m.mem (by linarith) o (by push_cast at l; linarith) (m.unnormalisedHull_self m.nonneg le_rfl le_rfl).ge
      have h₂ := piece (A := A ⊔ K) n (F.sup a (le m.mem)) lo hi
        (by linarith [mul_exc_sub_unnormalisedHull_anti n (show 0 ≤ x * u by positivity) (le_sup_left : A ≤ A ⊔ K)])
        (by rw [m.unnormalisedHull_quot n le_rfl (by nlinarith)]; exact m.exc_le_mul_exc_sup n le_rfl)
      refine (h₁.chain h₂ m.mem m.le).mono ?_
      have := mul_le_mul_of_nonneg_left (w.chain n a m.mem m.le) (show 0 ≤ ρ * (ρ ^ 2 / u) by positivity)
      simp only [f, m.split u0.le, exc_sup_eq_sub_of_le m.le, add_div] at this ⊢
      linarith
  obtain ⟨i, hi⟩ := exists_nat_ge (1 / d)
  exact (main i N x₀ n le_rfl x1 (by linarith [(div_le_iff₀ d0).1 hi]) full).mono (by dsimp only [f]; linarith)

theorem mean_minimiser (n : k N) (a : F A) (g0 : 0 ≤ g) (g1 : g ≤ 1 / 2) (b : ρ ^ 2 * B (sys N A) ≤ u) (sub : X ≤ N)
    (full : (1 - e) * u * exc N A ≤ rawHull k u N A) (cost : exc N X ≤ γ * u * exc N A) (m : IsMinimiser k ((1 - g) * u) X A K) :
    g * (exc N A - exc K A) ≤ (e + γ) * exc N A ∧ ∃ x x', Mean k (IsLetter k F B U) (sys K A) x ∧
      Mean k (IsLetter k F B U) (sys N (A ⊔ K)) x' ∧ exc N A * (ρ * (1 - ((1 + g) * (e + γ) + 3 * e) / 2)) ≤ x + x' := by
  have d₁ : exc K A + g * (exc N A - exc K A) - (e + γ) * exc N A ≤ rawHull k u K A / u := by
    rw [le_div_iff₀ u0]
    linarith [rawHull_le_add_excess (k := k) u0.le N X A, rawHull_le_add_excess (k := k) u0.le X K A, m.corank_le,
      mul_le_mul_of_nonneg_left (excess_mono₃ sub (le_refl A)) m.nonneg]
  have d₂ : exc N (A ⊔ K) - e * exc N A ≤ rawHull k u N (A ⊔ K) / u := by
    rw [le_div_iff₀ u0]; linarith [mul_exc_sub_unnormalisedHull_anti n u0.le (le_sup_left : A ≤ A ⊔ K)]
  have d₃ := mul_nonneg g0 (sub_nonneg.2 (excess_mono₃ (m.le.trans sub) (le_refl A)))
  refine ⟨by linarith [(div_le_iff₀' u0).2 (unnormalisedHull_le_mul (A := A) m.mem u0.le)], _, _,
    w.mean_layers le u0 uU r m.mem a (x₀ := 1 - g) (c := 1 + g) (by linarith) (by linarith) (by linarith) (fun x lo hi => ?_)
      (m.unnormalisedHull_self m.nonneg le_rfl le_rfl).ge,
    w.mean_layers le u0 uU r n (F.sup a (le m.mem)) (c := 3) le_rfl zero_le_one (by norm_num) (fun x lo hi => ?_) (by simp [unnormalisedHull_zero n]), ?_⟩
  · have t0 : 0 ≤ 1 - x := by linarith
    have : (1 + g) ^ 2 * (1 - x) ≤ 3 * g := mul_le_mul (by nlinarith) (by linarith) t0 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right this t0, show 0 ≤ ((1 + g) * (1 - x)) ^ 3 by positivity]
  · linarith [pow_le_of_le_one lo hi three_ne_zero]
  · have h₁ := mul_le_mul_of_nonneg_left (w.chain n a m.mem (m.le.trans sub)) (show 0 ≤ ρ ^ 2 / u by positivity)
    have h₂ : ρ ^ 2 / u * B (sys N A) * exc N A ≤ exc N A :=
      mul_le_of_le_one_left (exc_nonneg ..) (by rwa [div_mul_eq_mul_div, div_le_one u0])
    have h₃ := mul_le_mul_of_nonneg_left (show exc K A - (e + γ) * exc N A ≤ rawHull k u K A / u by linarith) (show 0 ≤ 1 + g by linarith)
    rw [← mul_add, show ∀ t, exc N A * (ρ * t) = ρ / 2 * (2 * exc N A * t) from fun _ => by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [exc_sup_eq_sub_of_le (m.le.trans sub) A]

end Splits
end SteinbergRankThree.Hodge.Letters
