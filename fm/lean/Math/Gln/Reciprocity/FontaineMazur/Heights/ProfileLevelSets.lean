import Gln.Reciprocity.FontaineMazur.Heights.ExcessComparison
import Gln.Reciprocity.FontaineMazur.Heights.ProfileSlices

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

def IsLevel (B : ℕ) (α : DigitProfile) (t : ℕ) (b : ℝ → ℕ) : Prop :=
  ∀ j μ, (j < b μ → (t : ℝ) ≤ B * α j μ) ∧ (b μ ≤ j → (B * α j μ : ℝ) ≤ t + 1)

def levels (L : ℕ) : ℕ := ⌈Real.exp L⌉₊

theorem exp_le_levels (L : ℕ) : Real.exp L ≤ levels L := Nat.le_ceil _

theorem levels_pos (L : ℕ) : 0 < levels L := Nat.ceil_pos.2 (Real.exp_pos _)

instance (L : ℕ) : NeZero (levels L) := ⟨(levels_pos L).ne'⟩

theorem levels_le (L : ℕ) : levels L ≤ 2 * Real.exp L :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp L.cast_nonneg))

def halves {σ κ : Type} {B : ℕ} (e e' : σ ≃ κ × Fin B) : σ ⊕ σ ≃ κ × Fin (B + B) :=
  (e.sumCongr e').trans ((Equiv.prodSumDistrib ..).symm.trans ((Equiv.refl κ).prodCongr finSumFinEquiv))

@[simp] theorem halves_inl {σ κ : Type} {B : ℕ} (e e' : σ ≃ κ × Fin B) (s : σ) :
    halves e e' (.inl s) = ((e s).1, (e s).2.castAdd B) := rfl

@[simp] theorem halves_inr {σ κ : Type} {B : ℕ} (e e' : σ ≃ κ × Fin B) (s : σ) :
    halves e e' (.inr s) = ((e' s).1, (e' s).2.natAdd B) := rfl

private theorem sum_levels_le {M : ℕ} {x : ℝ} (hx : 0 ≤ x) (P : Fin M → Prop) [DecidablePred P]
    (h : ∀ t : Fin M, (P t → t ≤ x) ∧ (¬P t → x ≤ t + 1)) :
    ∑ t : Fin M, ((if P t then 1 else 0) - min (max (x - t) 0) 1) ^ 2 ≤ 2 := by
  refine (sum_le_sum (g := fun t : Fin M => if t.1 ∈ ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ) then 1 else 0)
    fun t _ => ?_).trans ?_
  · by_cases m : t.1 ∈ ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ)
    · rw [if_pos m, sq_le_one_iff_abs_le_one]; grind
    rw [if_neg m, sq_nonpos_iff]
    have := h t
    obtain lt | le : ⌊x⌋₊ < t.1 ∨ t.1 + 2 ≤ ⌊x⌋₊ := by simp at m; omega
    · rw [Nat.floor_lt hx] at lt; grind
    · rw [Nat.le_floor_iff hx] at le; push_cast at le; grind
  · rw [← sum_range fun t => if t ∈ ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ) then (1 : ℝ) else 0, sum_ite_mem, sum_const,
      nsmul_one]
    exact_mod_cast (card_le_card inter_subset_right).trans card_le_two

variable (X)

theorem cost_penalisedHeight_levelSets_le {B : ℕ} (hB : 0 < B) : ∃ c : ℝ, ∀ (κ σ : Type) [Fintype κ] [Fintype σ] (α : κ → DigitProfile)
    (n : κ → ℕ) (e : σ ≃ κ × Fin (B + B)) (b : σ → ℝ → ℕ) (D lo C Λ : ℝ), 0 ≤ D → 0 < lo → lo ≤ C → 0 ≤ Λ →
    (∀ k j μ, (α k j μ : ℝ) ≤ 2) → (∀ k, (α k).IsSupportedIn ⌊D⌋₊ lo C) →
    (∀ k (γ : DigitProfile), γ.IsSupportedIn ⌊D⌋₊ lo C → Fits (n k) γ) → (∀ s, IsCount D lo C (b s)) →
    (∀ s, IsLevel B (α (e s).1) (e s).2 (b s)) →
    cost Λ (boxPoint X (fun s => digits (b s)) fun s => n (e s).1) ≤
      B * cost (4 * B * Λ) (boxPoint X α n) + Λ * Fintype.card κ * (c + 4 * D * Real.log (C / lo)) := by
  obtain ⟨c, hc⟩ := cost_penalisedHeight_slices_le X (B + B) (B : ℝ≥0)⁻¹
  refine ⟨2 * B ^ 2 * c, fun κ σ _ _ α n e b D lo C Λ hD pos le hΛ two inside fits count level => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' ∘ e := ⟨b ∘ e.symm, by simp [Function.comp_def]⟩
  replace count : ∀ p, IsCount D lo C (b p) := e.surjective.forall.2 count
  replace level : ∀ p : κ × Fin (B + B), IsLevel B (α p.1) p.2 (b p) := e.surjective.forall.2 level
  refine (cost_penalisedHeight_box_equiv (X := X) (α := fun p => digits (b p)) (n := (n ·.1)) hΛ e).trans_le ?_
  have h1 := hc κ α n (fun k => fits k _ (inside k)) (fun k j μ => by
    rw [show ((B + B : ℕ) : ℝ≥0) * (B : ℝ≥0)⁻¹ = 2 by push_cast; field_simp; ring]
    exact (NNReal.coe_le_coe (r₂ := 2).1 (two k j μ)).trans (by simp)) (B * (2 * Λ)) (by positivity)
  set β := fun p : κ × Fin (B + B) => slice (B : ℝ≥0)⁻¹ p.2 (α p.1)
  have value (p j μ) : (((B : ℝ≥0) • β) p j μ : ℝ) = min (max (B * α p.1 j μ - p.2 : ℝ) 0) 1 := by
    show (B : ℝ) * min (max (α p.1 j μ - p.2.1 * (B : ℝ)⁻¹ * 1) 0) ((B : ℝ)⁻¹ * 1) = _
    rw [mul_min_of_nonneg _ _ B.cast_nonneg, mul_max_of_nonneg _ _ B.cast_nonneg, mul_zero]
    congr 2 <;> field_simp
  have zero {p j μ} (z : α p.1 j μ = 0) : ((B : ℝ≥0) • β) p j μ = 0 := by
    rw [← NNReal.coe_eq_zero, value, z]; simp
  have window : IsCount D lo C fun μ => if μ ∈ Set.Ioc lo C then ⌊D⌋₊ else 0 :=
    ⟨.ite measurableSet_Ioc measurable_const measurable_const,
      fun μ => by split_ifs; exacts [Nat.floor_le hD, by simpa], fun μ ne => (ite_ne_right_iff.1 ne).1⟩
  have h2 := dist_boxPoint_sq_le_deg X (β := (B : ℝ≥0) • β) (n := (n ·.1)) pos (fun p => (count p).isSupportedIn)
    (fun p j μ ne => inside p.1 (mt zero ne)) (fits ·.1) ((window.tame pos).mul (Fintype.card κ * 2)) fun μ => by
      split_ifs with m
      · rw [Fintype.sum_prod_type]
        refine (sum_le_sum fun k _ => sum_comm.trans_le (sum_le_sum (g := fun _ => 2) fun j _ => ?_)).trans_eq
          (by simp; ring)
        simp only [value, digits_apply (count _).measurable, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero]
        exact sum_levels_le (by positivity) _ fun t => by simpa only [not_lt] using level (k, t) j μ
      · refine (sum_eq_zero fun p _ => sum_eq_zero fun j _ => ?_).trans_le (by simp)
        rw [zero (not_not.1 fun ne => m (inside _ ne).2),
          not_not.1 fun ne : digits (b p) j μ ≠ 0 => m ((count p).isSupportedIn ne).2]
        simp
  have h3 := cost_penalisedHeight_le_of_dist hΛ (boxPoint X (fun p => digits (b p)) (n ·.1)) (boxPoint X ((B : ℝ≥0) • β) (n ·.1))
  have h4 : cost (2 * Λ) (boxPoint X ((B : ℝ≥0) • β) (n ·.1)) = B * cost (B * (2 * Λ)) (boxPoint X β (n ·.1)) := by
    rw [boxPoint, zeta_smul, cost_penalisedHeight_smul (by positivity)]; rfl
  rw [Tame.deg_mul] at h2
  rw [show 2 * (B * (2 * Λ)) = 4 * B * Λ by ring] at h1
  linear_combination h3 + h4 + (B : ℝ) * h1 + 2 * Λ * h2 + 4 * Λ * Fintype.card κ * (window.deg_mem pos le).2

theorem eventually_cut {C : ℝ} (hC : 1 ≤ C) : ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ (κ σ : Type) [Fintype κ] [Fintype σ] (α : κ → DigitProfile) (n : κ → ℕ)
    (e : σ ⊕ σ ≃ κ × Fin (levels L + levels L)) (a b : σ → ℝ → ℕ) (m : σ → ℕ),
    (∀ k j μ, (α k j μ : ℝ) ≤ 2) → (∀ k, (α k).IsSupportedIn ⌊C * N⌋₊ (Real.exp (-(10 * L : ℕ))) C) →
    (∀ k, L ^ 2 * N ≤ n k ∧ n k ≤ (10 * L) ^ 2 * N) → IsList C (10 * L) N a →
    (∀ s, Count C (10 * L) N (b s) ∧ Fits (m s) (digits (b s))) →
    (∀ s, IsLevel (levels L) (α (e s).1) (e s).2 (Sum.elim a b s)) →
    listExcess X L N (fun s => trunc L (a s)) + ∑ s, ((n (e (.inl s)).1 * Real.log 2 - deg (a s ·)) * wt (a s ·) +
      (n (e (.inr s)).1 * Real.log 2 - m s * Real.log 2) * wt (b s ·)) ≤
    levels L * (cost (Real.exp ((10 * L : ℕ) / 4) * N) (boxPoint X α n) + Fintype.card κ * N ^ 2 / L) := by
  filter_upwards [eventually_near X hC, eventually_lower X C, eventually_trunc C, eventually_le_cast (22 * C),
    eventually_mul_pow_le_exp 32 0 one_pos, eventually_mul_pow_le_exp (360 * C) 2 two_pos,
    eventually_gt_atTop 0] with L near lower cheap big big1 big2 Lpos
  obtain ⟨c, hc⟩ := cost_penalisedHeight_levelSets_le X (levels_pos L)
  filter_upwards [lower, eventually_le_cast (c / (C * L))] with N lower large κ σ _ _ α n e a b m two inside
    sizes ha hb level
  rw [div_le_iff₀ (by positivity)] at large
  have count : ∀ s, Count C (10 * L) N (Sum.elim a b s) := Sum.forall.2 ⟨ha.count, fun s => (hb s).1⟩
  let m' : σ ⊕ σ → ℕ := Sum.elim (fun _ => L ^ 2 * N) fun s => min (m s) (L ^ 2 * N)
  have fits : ∀ s, Fits (m' s) (digits (Sum.elim a b s)) := by
    have h (s) := fits_of_large hC big le_rfl _ (count s).isSupportedIn
    exact Sum.forall.2 ⟨fun s => h _, fun s => min_rec' (Fits · _) (hb s).2 (h (.inr s))⟩
  have h1 := near N σ a _ ha.count fun s => ((ha.count s).trunc L).deeper (by omega)
  have h2 := cheap _ N σ a ha
  have h3 : cost (2 * Real.exp (L / 2) * N) (boxPoint X (fun s => digits (a s)) fun _ => L ^ 2 * N) ≤
      cost (2 * Real.exp (L / 2) * N) (boxPoint X (fun s => digits (Sum.elim a b s)) m') :=
    cost_penalisedHeight_box_comp_le (by positivity) fits .inl
  have h4 := lower _ (Sum.elim a b) m' (fun s => n (e s).1) fun s =>
    ⟨count s, fits s, le_trans (by cases s <;> simp [m']) (sizes _).1, (sizes _).2⟩
  have h5 := hc κ _ α n e (Sum.elim a b) _ _ C (4 * Real.exp (L / 2) * N) (by positivity) (Real.exp_pos _)
    (exp_neg_le hC _) (by positivity) two inside (fun k => fits_of_large hC big (sizes k).1) count level
  have h6 : cost (4 * levels L * (4 * Real.exp (L / 2) * N)) (boxPoint X α n) ≤
      cost (Real.exp ((10 * L : ℕ) / 4) * N) (boxPoint X α n) := cost_penalisedHeight_mono (by positivity) (by
    rw [show ((10 * L : ℕ) / 4 : ℝ) = L / 1 + L + L / 2 by push_cast; ring, Real.exp_add, Real.exp_add]
    linear_combination Real.exp (L / 2) * N * (16 * levels_le L + Real.exp L * big1))
  have h7 : ∑ s, ((m' (.inr s) * Real.log 2 - deg (b s ·)) * wt (b s ·) +
      (n (e (.inr s)).1 * Real.log 2 - m s * Real.log 2) * wt (b s ·)) ≤
      ∑ s, (n (e (.inr s)).1 * Real.log 2 - deg (b s ·)) * wt (b s ·) := sum_le_sum fun s _ => by
    have w0 : 0 ≤ wt (b s ·) := Tame.wt_nonneg fun _ => Nat.cast_nonneg _
    have : (m' (.inr s) : ℝ) ≤ m s := Nat.cast_le.2 (min_le_left ..)
    linear_combination Real.log 2 * wt (b s ·) * this
  have h8 : 360 * C * L * Real.exp (L / 2) ≤ levels L / L := by
    rw [le_div_iff₀ (by positivity)]
    have := exp_le_levels L
    rw [← add_halves (L : ℝ), Real.exp_add] at this
    linear_combination this + Real.exp (L / 2) * big2
  have card : (Fintype.card σ : ℝ) = Fintype.card κ * levels L := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    exact_mod_cast (by linarith : Fintype.card σ = Fintype.card κ * levels L)
  have spare : (0 : ℝ) ≤ Fintype.card κ * levels L * N ^ 2 / L := by positivity
  have left (s) : m' (.inl s) = L ^ 2 * N := rfl
  simp only [excess, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, left, Fintype.card_sum, Nat.cast_add,
    card, sum_add_distrib] at h1 h2 h4 h7 ⊢
  linear_combination h1 + h2 + h3 + h4 + h5 + (levels L : ℝ) * h6 + h7 + (Fintype.card κ * N ^ 2 / 2 : ℝ) * h8 +
    4 * Real.exp (L / 2) * N * Fintype.card κ * (large + 4 * C * N * log_ratio_le hC big) + spare / 20

end FontaineMazurTheory.Heights
