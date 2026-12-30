import Mathlib
import Gln.Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Finset

variable {R Λ R' Λ' : Type*} [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] [CompleteLattice Λ] [GaussianFoundations.RankLattice Λ] [CompleteSpace Λ] [CompleteLattice R'] [GaussianFoundations.RankLattice R'] [CompleteSpace R'] [CompleteLattice Λ'] [GaussianFoundations.RankLattice Λ'] [CompleteSpace Λ'] {ι : Type*}

theorem gap_inf_inf (s : Finset ι) (f g : ι → R) : GaussianFoundations.exc (s.inf f) (s.inf g) ≤ ∑ i ∈ s, GaussianFoundations.exc (f i) (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [inf_cons, inf_cons, sum_cons]; linarith [GaussianFoundations.excess_inf_inf (f i) (s.inf f) (g i) (s.inf g)]

theorem gap_le_sum (s : Finset ι) (x : R) (g : ι → R) : GaussianFoundations.exc x (s.inf g) ≤ ∑ i ∈ s, GaussianFoundations.exc x (g i) :=
  (FiniteCoverTheory.Flags.excess_mono_left (Finset.le_inf fun _ _ => le_rfl) _).trans (gap_inf_inf s (fun _ => x) g)

theorem gap_eq_sum {s : Finset ι} {T : R} {k c : ι → R} (le : ∀ i ∈ s, k i ≤ c i) (le' : ∀ i ∈ s, c i ≤ T)
    (h : GaussianFoundations.exc T (s.inf k) = ∑ i ∈ s, GaussianFoundations.exc T (k i)) : GaussianFoundations.exc T (s.inf c) = ∑ i ∈ s, GaussianFoundations.exc T (c i) := by
  refine (gap_le_sum ..).antisymm ?_
  have e : ∑ i ∈ s, GaussianFoundations.exc (c i) (k i) = ∑ i ∈ s, GaussianFoundations.exc T (k i) - ∑ i ∈ s, GaussianFoundations.exc T (c i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [GaussianFoundations.excess_of_ge₂ (le i hi), GaussianFoundations.excess_of_ge₂ (le' i hi), GaussianFoundations.excess_of_ge₂ ((le i hi).trans (le' i hi))]; ring
  linarith [GaussianFoundations.excess_triangle₄ T (s.inf c) (s.inf k), gap_inf_inf s c k]

variable (φ : BoundedLatticeHom Λ R)

def Indep (T : R) : Prop := ∀ X, GaussianFoundations.rk (T ⊓ φ X) = GaussianFoundations.rk T * GaussianFoundations.rk X

structure Slot (T k : R) : Prop where
  le : k ≤ T
  top : Indep φ T
  bot : Indep φ k

def cond (T k : R) (X : Λ) : R := k ⊔ T ⊓ φ X

variable {φ} {T k k' : R} {X Y : Λ}

theorem cond_mono (hk : k ≤ k') (h : X ≤ Y) : cond φ T k X ≤ cond φ T k' Y :=
  sup_le_sup hk (inf_le_inf_left _ (OrderHomClass.mono φ h))

theorem le_cond : k ≤ cond φ T k X := le_sup_left

namespace Slot
variable (h : Slot φ T k)
include h

theorem cond_le (X : Λ) : cond φ T k X ≤ T := sup_le h.le inf_le_left

theorem len_cond (X : Λ) : GaussianFoundations.rk (cond φ T k X) = GaussianFoundations.rk k + GaussianFoundations.exc T k * GaussianFoundations.rk X := by
  have := GaussianFoundations.rk_sup_add_inf k (T ⊓ φ X)
  rw [← inf_assoc, inf_of_le_left h.le, h.top, h.bot] at this
  rw [GaussianFoundations.excess_of_ge₂ h.le, cond]; linarith

theorem gap_top (X : Λ) : GaussianFoundations.exc T (cond φ T k X) = GaussianFoundations.exc T k * (1 - GaussianFoundations.rk X) := by
  rw [GaussianFoundations.excess_of_ge₂ (h.cond_le X), h.len_cond, GaussianFoundations.excess_of_ge₂ h.le]; ring

theorem cond_sup (X Y : Λ) : cond φ T k (X ⊔ Y) = cond φ T k X ⊔ cond φ T k Y := by
  have e : T ⊓ φ X ⊔ T ⊓ φ Y = T ⊓ φ (X ⊔ Y) := by
    refine GaussianFoundations.eq_of_le_of_rk_le (by rw [map_sup]; exact le_inf_sup) ?_
    have := GaussianFoundations.rk_sup_add_inf (T ⊓ φ X) (T ⊓ φ Y)
    rw [← inf_inf_distrib_left, ← map_inf, h.top, h.top, h.top] at this
    rw [h.top]; linear_combination GaussianFoundations.rk T * GaussianFoundations.rk_sup_add_inf X Y - this
  rw [cond, ← e, sup_sup_distrib_left]; rfl

theorem cond_inf (X Y : Λ) : cond φ T k (X ⊓ Y) = cond φ T k X ⊓ cond φ T k Y := by
  refine GaussianFoundations.eq_of_le_of_rk_le (le_inf (cond_mono le_rfl inf_le_left) (cond_mono le_rfl inf_le_right)) ?_
  have := GaussianFoundations.rk_sup_add_inf (cond φ T k X) (cond φ T k Y)
  rw [← h.cond_sup, h.len_cond, h.len_cond, h.len_cond] at this
  rw [h.len_cond]; linear_combination this - GaussianFoundations.exc T k * GaussianFoundations.rk_sup_add_inf X Y

theorem gap_cond (X Y : Λ) : GaussianFoundations.exc (cond φ T k X) (cond φ T k Y) = GaussianFoundations.exc T k * GaussianFoundations.exc X Y := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← h.cond_inf, h.len_cond, h.len_cond, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ X]; ring

theorem map_cond {φ' : BoundedLatticeHom Λ' R'} {f : GaussianFoundations.Flag.Map R R'} {g : GaussianFoundations.Flag.Map Λ Λ'} (hf : GaussianFoundations.Flag.Map.IsSpec f) (hg : GaussianFoundations.Flag.Map.IsSpec g)
    (e : ∀ X, f (φ X) = φ' (g X)) (h' : Slot φ' (f T) (f k)) (X : Λ) :
    f (cond φ T k X) = cond φ' (f T) (f k) (g X) := by
  refine (GaussianFoundations.eq_of_le_of_rk_le (sup_le (f.mono le_sup_left) ?_) ?_).symm
  · have : f (T ⊓ φ X) = f T ⊓ φ' (g X) :=
      GaussianFoundations.eq_of_le_of_rk_le (e X ▸ f.inf_le _ _) (by rw [h'.top, hf.rk_eq, hf.rk_eq, hg.rk_eq, h.top])
    exact this ▸ f.mono le_sup_right
  · change GaussianFoundations.rk (f (cond φ T k X)) ≤ GaussianFoundations.rk (cond φ' (f T) (f k) (g X))
    rw [hf.rk_eq, h.len_cond, h'.len_cond, GaussianFoundations.excess_of_ge₂ h.le, GaussianFoundations.excess_of_ge₂ h'.le]
    simp [hf.rk_eq, hg.rk_eq]

end Slot

def stair (φ : BoundedLatticeHom Λ R) (T : ℕ → R) (X : ℕ → Λ) (m : ℕ) : R :=
  (range m).inf fun t => cond φ ⊤ (T (t + 1)) (X t)

theorem gap_stair {T : ℕ → R} {X : ℕ → Λ} {μ : ℝ} (one : GaussianFoundations.rk (⊤ : Λ) = 1) (hT : ∀ t, Slot φ ⊤ (T t)) (anti : Antitone T)
    (mono : Monotone X) (hμ : ∀ t, GaussianFoundations.exc ⊤ (T t) ≤ μ * t) (m : ℕ) :
    GaussianFoundations.exc ⊤ (stair φ T X m) ≤ μ * ∑ t ∈ range m, (1 - GaussianFoundations.rk (X t)) := by
  suffices stair φ T X m ≤ cond φ ⊤ (T m) (X m) ∧
      GaussianFoundations.exc ⊤ (stair φ T X m) + (μ * m - GaussianFoundations.exc ⊤ (T m)) * (1 - GaussianFoundations.rk (X m)) ≤ μ * ∑ t ∈ range m, (1 - GaussianFoundations.rk (X t)) by
    nlinarith [this.2, hμ m, GaussianFoundations.Flag.rk_le_top (X m)]
  induction m with
  | zero =>
    have : T 0 = ⊤ := top_le_iff.1 (FiniteCoverTheory.Flags.le_of_exc_nonpos (by simpa using hμ 0))
    simp [stair, cond, this]
  | succ m ih =>
    have e : stair φ T X (m + 1) = stair φ T X m ⊓ cond φ ⊤ (T (m + 1)) (X m) := by
      rw [stair, range_add_one, inf_insert, inf_comm]; rfl
    refine ⟨e ▸ inf_le_right.trans (cond_mono le_rfl (mono m.le_succ)), ?_⟩
    have h1 := FiniteCoverTheory.Flags.excess_mono_left ih.1 (cond φ ⊤ (T (m + 1)) (X m))
    rw [GaussianFoundations.excess_of_ge₂ (cond_mono (anti m.le_succ) le_rfl), GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← e, (hT _).len_cond, (hT _).len_cond] at h1
    have h2 := ih.2
    rw [sum_range_succ]
    have h3 := mul_le_mul_of_nonneg_left (FiniteCoverTheory.Flags.rk_monotone (mono m.le_succ)) (sub_nonneg.2 (hμ (m + 1)))
    simp only [GaussianFoundations.excess_of_ge₂ le_top, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at *
    nlinarith

variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {Z : GaussianFoundations.Flag L} {x y : ℝ}

def tail (Z : GaussianFoundations.Flag L) (u : ℝ) : ℝ := 1 - GaussianFoundations.rk (Z (-u))

def prim (Z : GaussianFoundations.Flag L) (x : ℝ) : ℝ := ∫ u in 0..x, tail Z u

theorem tail_anti (Z : GaussianFoundations.Flag L) : Antitone (tail Z) := fun _ _ h =>
  sub_le_sub_left (FiniteCoverTheory.Flags.rk_monotone (GaussianFoundations.Flag.antitone Z (neg_le_neg h))) _

theorem tail_le_one (Z : GaussianFoundations.Flag L) (u : ℝ) : tail Z u ≤ 1 := sub_le_self _ (GaussianFoundations.rk_nonneg _)

theorem tail_nonneg (one : GaussianFoundations.rk (⊤ : L) = 1) (Z : GaussianFoundations.Flag L) (u : ℝ) : 0 ≤ tail Z u :=
  sub_nonneg.2 ((GaussianFoundations.Flag.rk_le_top (α := L) _).trans one.le)

theorem prim_sub (Z : GaussianFoundations.Flag L) (x y : ℝ) : prim Z y - prim Z x = ∫ u in x..y, tail Z u :=
  intervalIntegral.integral_interval_sub_left (tail_anti Z).intervalIntegrable (tail_anti Z).intervalIntegrable

theorem prim_sub_le (Z : GaussianFoundations.Flag L) (h : x ≤ y) : prim Z y - prim Z x ≤ (y - x) * tail Z x := by
  rw [prim_sub, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on h (tail_anti Z).intervalIntegrable (by simp) fun u hu => tail_anti Z hu.1

theorem le_prim_sub (Z : GaussianFoundations.Flag L) (h : x ≤ y) : (y - x) * tail Z y ≤ prim Z y - prim Z x := by
  rw [prim_sub, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on h (by simp) (tail_anti Z).intervalIntegrable fun u hu => tail_anti Z hu.2

theorem prim_lip (Z : GaussianFoundations.Flag L) (h : x ≤ y) : prim Z y - prim Z x ≤ y - x :=
  (prim_sub_le Z h).trans (mul_le_of_le_one_right (sub_nonneg.2 h) (tail_le_one ..))

theorem prim_mono (one : GaussianFoundations.rk (⊤ : L) = 1) (Z : GaussianFoundations.Flag L) : Monotone (prim Z) := fun _ _ h =>
  sub_nonneg.1 ((mul_nonneg (sub_nonneg.2 h) (tail_nonneg one ..)).trans (le_prim_sub Z h))

@[simp] theorem prim_zero (Z : GaussianFoundations.Flag L) : prim Z 0 = 0 := by simp [prim]

theorem prim_of_nonpos (hZ : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (h : x ≤ 0) : prim Z x = x := by
  have := prim_sub Z x 0
  rw [intervalIntegral.integral_of_le h, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun (g := fun _ => 1) measurableSet_Ioo
      fun u hu => by simp [tail, FiniteCoverTheory.Flags.InCap.cut_bot hZ (neg_pos.2 hu.2)]] at this
  simpa [h] using this

theorem prim_le_self (hZ : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (x : ℝ) : prim Z x ≤ x := by
  rcases le_total x 0 with h | h
  · exact (prim_of_nonpos hZ h).le
  · simpa using prim_lip Z h

open MeasureTheory in
theorem prim_of_one_le (one : GaussianFoundations.rk (⊤ : L) = 1) (hZ : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (h : 1 ≤ x) : prim Z x = -GaussianFoundations.Flag.mean Z := by
  have one' : GaussianFoundations.rk (⊤ : L) = 1 := one
  rw [len_eq_cut, ← integral_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-x) 0), prim]
  · unfold tail
    rw [intervalIntegral.integral_comp_neg fun t => 1 - GaussianFoundations.rk (Z t), neg_zero,
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [tailLen, ht.2, one']
  · intro t ht
    by_cases h0 : t ≤ 0
    · simp [tailLen, h0, FiniteCoverTheory.Flags.InCap.cut_top hZ (show t ≤ -1 by simp [h0] at ht; linarith)]
    · simp [tailLen, h0, FiniteCoverTheory.Flags.InCap.cut_bot hZ (not_le.1 h0)]

theorem prim_le (one : GaussianFoundations.rk (⊤ : L) = 1) (hZ : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (x : ℝ) : prim Z x ≤ -GaussianFoundations.Flag.mean Z :=
  (prim_mono one Z (le_max_left x 1)).trans (prim_of_one_le one hZ (le_max_right _ _)).le

theorem sum_tail_le (one : GaussianFoundations.rk (⊤ : L) = 1) (hZ : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) {a : ℝ} (ha : 0 ≤ a) {u : ℕ → ℝ}
    (hu : ∀ t : ℕ, (t + 1) * a ≤ u t) (m : ℕ) : a * ∑ t ∈ range m, tail Z (u t) ≤ -GaussianFoundations.Flag.mean Z := by
  refine le_trans ?_ (prim_le one hZ (m * a))
  induction m with
  | zero => simp
  | succ m ih =>
    have := le_prim_sub Z (show m * a ≤ (m + 1) * a by linarith)
    rw [sum_range_succ]; push_cast
    nlinarith [tail_anti Z (hu m)]

theorem telescope {Ψ col : ℝ → ℝ} {a e w₀ : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hw : 0 ≤ w₀) (hx : x ≤ y) (hy : y - x ≤ 1)
    (mono : Monotone Ψ) (lip : ∀ u v, u ≤ v → Ψ v - Ψ u ≤ v - u) (hc : ∀ u, x ≤ u → u ≤ y → col x ≤ col u)
    (step : ∀ i : ℕ, x + w₀ + a ≤ y - i * a →
      Ψ (y - i * a + a) - Ψ (y - i * a) ≤ col (y - i * a) - col (y - i * a - a) + a * e) :
    Ψ y - Ψ x ≤ col y - col x + e + w₀ + 2 * a := by
  rcases le_total (y - x - w₀) 0 with h | h
  · linarith [lip x y hx, hc y hx le_rfl]
  have key (n : ℕ) (hn : x + w₀ ≤ y - n * a) : Ψ (y + a) - Ψ (y - n * a + a) ≤ col y - col (y - n * a) + n * a * e := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at hn ⊢
      rw [show y - (n + 1) * a = y - n * a - a by ring, sub_add_cancel]
      linarith [ih (by linarith), step n (by linarith)]
  obtain ⟨n, l, r⟩ : ∃ n : ℕ, n * a ≤ y - x - w₀ ∧ y - x - w₀ < (n + 1) * a :=
    ⟨_, (le_div_iff₀ ha).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ ha).1 (Nat.lt_floor_add_one _)⟩
  have : 0 ≤ n * a := by positivity
  nlinarith [key n (by linarith), mono (show y ≤ y + a by linarith), lip x (y - n * a + a) (by linarith),
    hc (y - n * a) (by linarith) (by linarith)]

end ShtukaTheory.Scaling
