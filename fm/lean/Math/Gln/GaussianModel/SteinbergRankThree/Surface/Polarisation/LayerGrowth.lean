import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
noncomputable section
namespace SteinbergRankThree.Stars
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y : Sys Ω} {N A K : Ω.Sub Unit} {θ Λ t : ℝ} {Z : Set Site}

structure Layer (k : SubField Ω) (θ : ℝ) where
  (bot top ker : Ω.Sub Unit)
  price : ℝ
  sites : Set Site
  countable : sites.Countable
  on_bot : On sites bot
  on_top : On sites top
  on_ker : On sites ker
  bot_mem : k bot
  top_mem : k top
  le_top : bot ≤ top
  le_ker : bot ≤ ker
  layerConstantPricePos : 0 < price
  pos : 0 < exc top ker
  full : rawHull k price top ker = price * exc top ker
  tight : exc top bot ≤ (1 + θ) * price * exc top ker

def gain (k : SubField Ω) (X : Sys Ω) (Λ : ℝ) (N A : Ω.Sub Unit) : ℝ := exc N A * (sys N A * X).hull k Λ - rawHull k Λ N A

variable [Complete Ω] (r : k.Rich) (x : X.Over k ⊤)
include r x

theorem gain_nonneg (l : 0 ≤ Λ) (n : k N) (A) : 0 ≤ gain k X Λ N A := by
  rw [gain, Sys.excess_mul_hull_mul n x l, sub_nonneg, le_div_iff₀ x.pos, ← Sys.raw_sys_eq_unnormalisedHull]
  exact Sys.unnormalizedHull_le_mul r (by simpa) x.1 l

theorem gain_le (l : 0 ≤ Λ) (m : IsMinimiser k t N A K) : gain k X Λ K A ≤ gain k X Λ N A ∧ gain k X Λ N (A ⊔ K) ≤ gain k X Λ N A := by
  have a := gain_nonneg r x l m.mem A
  have b := gain_nonneg r x l m.source (A ⊔ K)
  unfold gain at *
  constructor <;> linarith [Sys.hull_mul_add_quot m.mem m.source x l m.le A, m.split l]

theorem le_entropy (p : 0 < θ) (c : Z.Countable) (y : Y.Over k ⊤) (n : ℕ)
    (h : ∀ l : Layer k θ, Disjoint Z l.sites → (1 + 2 * θ) * l.price < (sys l.top l.ker * X).hull k (l.price / θ)) :
    θ * (1 - Y.hull k ((1 + θ) ^ n) / (1 + θ) ^ n) ≤
      ∑ j ∈ range n, ((Y * X).hull k ((1 + θ) ^ j / θ) - Y.hull k ((1 + θ) ^ j / θ)) / (1 + θ) ^ j := by
  obtain ⟨N, A, R, cr, d, on, oa, rfl⟩ := Y.exists_off c
  obtain ⟨kn, -, pos⟩ := Sys.over_sys.1 y
  have q (j : ℕ) : 0 < (1 + θ) ^ j := by positivity
  let K (j : ℕ) := minimiser k ((1 + θ) ^ j) N A
  have m j : IsMinimiser k _ N A (K j) := isMinimiser kn (q j).le A
  have o j : On R (K j) := on_minimiser (q j).le on oa
  have step j : θ * (exc (K j) A - exc (K (j + 1)) A) * (1 + θ) ^ j ≤ gain k X ((1 + θ) ^ j / θ) N A := by
    have l := (div_pos (q j) p).le
    have le : K (j + 1) ≤ K j := minimiser_mono kn kn (q j).le (pow_le_pow_right₀ (by linarith) j.le_succ) le_rfl le_rfl
    have m' := (m (j + 1)).restrict (m j).mem le (m j).le
    refine le_trans ?_ ((gain_le r x l m').2.trans (gain_le r x l (m j)).1)
    rw [← exc_sup_eq_sub_of_le le]
    obtain e | e := (exc_nonneg (K j) (A ⊔ K (j + 1))).eq_or_lt
    · simpa [← e] using gain_nonneg r x l (m j).mem _
    have t := (m (j + 1)).exc_le_mul_exc_sup (m j).mem (m j).le
    rw [pow_succ'] at t
    have b := mul_lt_mul_of_pos_left (h ⟨_, _, _, _, R, cr, o _, o _, Class.sup _ oa (o _), (m _).mem, (m _).mem, le, le_sup_right, q j, e,
      (m j).unnormalisedHull_self (q j).le le_rfl le_sup_left, t⟩ d) e
    have a := rawHull_le (N := K j) (A := A ⊔ K (j + 1)) l m'.mem
    rw [excess_eq_zero₂.2 le_sup_right] at a
    dsimp only [gain] at b ⊢
    linarith
  calc _ ≤ θ * (∑ j ∈ range n, (exc (K j) A - exc (K (j + 1)) A)) / exc N A := by
        rw [sum_range_sub' fun j => exc (K j) A, show K 0 = N from minimiser_of_le_one kn (q 0).le (pow_zero _).le, mul_div_assoc, sub_div,
          div_self pos.ne', Sys.hull_sys, div_right_comm]
        gcongr; exact (le_div_iff₀' (q n)).2 (m n).mul_share_le
    _ ≤ _ := by
        rw [mul_sum, sum_div]
        refine sum_le_sum fun j _ => ?_
        rw [div_le_div_iff₀ pos (q j), Sys.hull_sys, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm _ (exc N A)]
        exact step j

theorem exists_layer (p : 0 < θ) (c : Z.Countable) (few : ∀ q > (1 : ℝ), ∃ C, ∀ (m : ℕ), ∀ Λ ≥ 0, (X ^ m).hull k Λ ≤ C * q ^ m) :
    ∃ l : Layer k θ, Disjoint Z l.sites ∧ (sys l.top l.ker * X).hull k (l.price / θ) ≤ (1 + 2 * θ) * l.price := by
  by_contra! h
  have q (j : ℕ) : 0 < (1 + θ) ^ j := by positivity
  obtain ⟨b, big⟩ := exists_nat_gt (θ⁻¹ / (θ / 2))
  have t : Tendsto (fun s : ℝ => s ^ b) (𝓝[>] 1) (𝓝 1) := ((continuous_pow _).tendsto' 1 1 (one_pow _)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, lt, (s1 : 1 < s)⟩ := ((t.eventually (gt_mem_nhds (lt_add_of_pos_right _ p))).and self_mem_nhdsWithin).exists
  obtain ⟨C, few⟩ := few s s1
  have c0 : 0 ≤ C := by simpa using few 0 0 le_rfl
  obtain ⟨n, small, n0⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 lt)).const_mul C).eventually
    (ge_mem_nhds (show C * 0 < 1 / 2 by simp))).and (eventually_gt_atTop 0)).exists
  let E (m : ℕ) := ∑ j ∈ range n, (X ^ m).hull k ((1 + θ) ^ j / θ) / (1 + θ) ^ j
  have step m (l : m ∈ range (b * n)) : θ / 2 ≤ E (m + 1) - E m := by
    have a := le_entropy r x p c (x.pow m) n h
    have e : (X ^ m).hull k ((1 + θ) ^ n) / (1 + θ) ^ n ≤ 1 / 2 := by
      grw [← small, div_pow, ← pow_mul, few m _ (q n).le, mul_div_assoc, (mem_range.1 l).le]; exact s1.le
    simp only [sub_div, sum_sub_distrib, ← pow_succ] at a
    exact le_trans (by nlinarith) a
  have all := sum_le_sum step
  have lo : 0 ≤ E 0 := sum_nonneg fun j _ => div_nonneg (Sys.hull_nonneg (div_pos (q j) p).le) (q j).le
  have hi : E (b * n) ≤ ∑ _j ∈ range n, θ⁻¹ := sum_le_sum fun j _ => (div_le_iff₀' (q j)).2 ((x.pow _).hull_le (div_pos (q j) p).le)
  simp only [sum_range_sub, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul] at all hi
  linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ (half_pos p)).1 big) (Nat.cast_pos.2 n0)]

end SteinbergRankThree.Stars
