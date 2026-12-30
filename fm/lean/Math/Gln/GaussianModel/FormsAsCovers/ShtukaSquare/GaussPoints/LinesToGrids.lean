import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.Schwarz

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Finset FormsAsCovers.Blur.Zero Matrix
open scoped BigOperators Classical

variable {K V V' P ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {ψ : V → ℝ} {M : ℕ} {e : ℝ}

local notation "q" => (Fintype.card K : ℝ)

variable (K) in
structure OnLines (M : ℕ) (e : ℝ) (ψ : V → ℝ) : Prop where
  mem (x) : ψ x ∈ Set.Icc 0 1
  sum_le (x d) (S : Finset K) : #S ≤ M → ∑ c ∈ S, ψ (x + c • d) ≤ M * (𝔼 c : K, ψ (x + c • d) + e)

omit [Fintype K] in
theorem affine_line (f : V →ᵃ[K] V') (x d) (c : K) : f (x + c • d) = f x + c • f.linear d := by
  rw [add_comm, ← vadd_eq_add, f.map_vadd]; simp [add_comm]

theorem OnLines.comp (h : OnLines K M e ψ) (f : V' →ᵃ[K] V) : OnLines K M e (ψ <| f ·) :=
  ⟨fun _ => h.mem _, fun x d => by simpa only [affine_line] using h.sum_le _ _⟩

variable [Fintype V]

theorem expect_line (F : V → ℝ) (d : V) : 𝔼 x, 𝔼 c : K, F (x + c • d) = 𝔼 x, F x := by
  rw [expect_comm, expect_congr rfl fun (c : K) _ => Fintype.expect_equiv (.addRight (c • d)) (fun x => F (x + c • d)) F fun _ => rfl, Fintype.expect_const]

def onto (f : V →ᵃ[K] K) (d : V) : V →ᵃ[K] V := .id K V + (LinearMap.toSpanSingleton K V d).toAffineMap.comp (-(f.linear d)⁻¹ • f)

omit [Fintype K] [Fintype V] in
theorem onto_apply (f : V →ᵃ[K] K) (d x) : onto f d x = x + (-(f.linear d)⁻¹ * f x) • d := rfl

theorem expect_onto {f : V →ᵃ[K] K} {d} (n : f.linear d ≠ 0) (F : V → ℝ) : (q * 𝔼 x, if f x = 0 then F x else 0) = 𝔼 x, F (onto f d x) := by
  rw [← expect_line (K := K) _ d, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  have (c : K) : f (x + c • d) = 0 ↔ c = -(f.linear d)⁻¹ * f x := by rw [affine_line, smul_eq_mul]; grind
  simp only [this, Fintype.card_mul_expect, sum_ite_eq', mem_univ, ite_true, onto_apply]

theorem expect_zero_le {f : V →ᵃ[K] K} {a} (n : f a ≠ 0) : (𝔼 x, if f x = 0 then 1 else 0) ≤ 1 / q := by
  by_cases! h : ∃ x, f x = 0
  · obtain ⟨x, z⟩ := h
    rw [le_div_iff₀' (by simp [Fintype.card_pos]), expect_onto (d := a -ᵥ x) (by rwa [f.linearMap_vsub, z, vsub_eq_sub, sub_zero]) fun _ => 1, Fintype.expect_const]
  · simp [h]

theorem exists_transversal {T : Finset (V →ᵃ[K] K)} (l : #T < Fintype.card K) (n : ∀ f ∈ T, ∃ d, f.linear d ≠ 0) : ∃ d, ∀ f ∈ T, f.linear d ≠ 0 := by
  have : (𝔼 d, ∑ f ∈ T, if f.linear d = 0 then (1 : ℝ) else 0) < 1 := by
    rw [expect_sum_comm]
    refine (sum_le_card_nsmul _ _ _ fun f m => (n f m).elim fun _ n => expect_zero_le (f := f.linear.toAffineMap) n).trans_lt ?_
    rw [nsmul_eq_mul, mul_one_div, div_lt_one (by simp [Fintype.card_pos])]; exact mod_cast l
  obtain ⟨d, -, h⟩ := exists_lt_of_expect_lt univ_nonempty this
  exact ⟨d, by simpa using h⟩

theorem sum_comp_le {α β : Type} (T : Finset α) (c : α → β) {F : β → ℝ} (h : ∀ b, F b ∈ Set.Icc 0 1) :
    ∑ a ∈ T, F (c a) ≤ ∑ b ∈ T.image c, F b + ∑ a ∈ T, ∑ b ∈ T.erase a, if c a = c b then 1 else 0 := by
  induction T using Finset.induction with
  | empty => simp
  | insert a T n ih =>
    have l : (∑ x ∈ T, ∑ b ∈ T.erase x, if c x = c b then (1 : ℝ) else 0) ≤ ∑ x ∈ T, ∑ b ∈ (insert a T).erase x, if c x = c b then 1 else 0 :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_insert ..)) fun _ _ _ => by positivity
    rw [sum_insert n, sum_insert n, erase_insert n, image_insert]
    by_cases m : c a ∈ T.image c
    · obtain ⟨b, k, e⟩ := mem_image.1 m
      have := single_le_sum (f := fun b => if c a = c b then (1 : ℝ) else 0) (fun _ _ => by positivity) k
      simp only [e, ite_true] at this
      rw [insert_eq_of_mem m]; linarith [(h (c a)).2]
    · rw [sum_insert m]; linarith [show (0 : ℝ) ≤ ∑ b ∈ T, if c a = c b then 1 else 0 by positivity]

theorem OnLines.sum_onto_le (h : OnLines K M e ψ) {T : Finset (V →ᵃ[K] K)} (l : #T ≤ M) {d} (n : ∀ f ∈ T, f.linear d ≠ 0)
    (sep : ∀ f ∈ T, ∀ g ∈ T, g ≠ f → ∃ x, f x = 0 ∧ g x ≠ 0) : ∑ f ∈ T, 𝔼 x, ψ (onto f d x) ≤ M * (𝔼 x, ψ x + (e + M / q)) := by
  let c (f : V →ᵃ[K] K) := -(f.linear d)⁻¹ • f
  have key x : ∑ f ∈ T, ψ (onto f d x) ≤ _ := (sum_comp_le T (c · x) fun b => h.mem (x + b • d)).trans (add_le_add_left (h.sum_le x d _ (card_image_le.trans l)) _)
  have few : (∑ f ∈ T, ∑ g ∈ T.erase f, 𝔼 x, if c f x = c g x then (1 : ℝ) else 0) ≤ #T • #T • (1 / q) := sum_le_card_nsmul _ _ _ fun f m =>
    (sum_le_card_nsmul _ _ (1 / q) fun g k => by
      obtain ⟨x, a, b⟩ := sep f m g (mem_of_mem_erase k) (ne_of_mem_erase k)
      simpa only [AffineMap.coe_sub, Pi.sub_apply, sub_eq_zero] using
        expect_zero_le (f := c f - c g) (a := x) (by simp [c, a, b, n g (mem_of_mem_erase k)])).trans (nsmul_le_nsmul_left (by positivity) card_erase_le)
  rw [← expect_sum_comm]
  refine (expect_le_expect fun x _ => key x).trans ?_
  simp only [expect_add_distrib, ← mul_expect, expect_line, expect_sum_comm, Fintype.expect_const]
  refine (add_le_add_right (le_of_eq_of_le (by congr!) few) _).trans ?_
  simp only [nsmul_eq_mul]
  linear_combination (by gcongr : (#T * (#T * (1 / q)) : ℝ) ≤ M * (M * (1 / q)))

theorem OnLines.sum_flats_le (h : OnLines K M e ψ) (z : 0 ≤ e) (l : M < Fintype.card K) (J : Finset ι) {s : Finset P} {t : P → ι → V →ᵃ[K] K} {a : P → V}
    (inj : ∀ p ∈ s, ∀ r ∈ s, (∀ i ∈ J, t p i = t r i) → p = r) (few : ∀ i ∈ J, #(s.image (t · i)) ≤ M)
    (sep : ∀ p ∈ s, ∀ r ∈ s, ∀ i ∈ J, t r i (a p) = 0 ↔ t r i = t p i) (sur : ∀ p ∈ s, ∀ c : ι → K, ∃ x, ∀ i ∈ J, t p i x = c i) :
    (∑ p ∈ s, q ^ #J * 𝔼 x, if ∀ i ∈ J, t p i x = 0 then ψ x else 0) ≤ M ^ #J * (𝔼 x, ψ x + #J * (e + M / q)) := by
  induction J using Finset.induction generalizing ψ s t with
  | empty =>
    simpa using mul_le_of_le_one_left (expect_nonneg fun x _ => (h.mem x).1) (Nat.cast_le_one.2 (card_le_one.2 fun p m r k => inj p m r k (by simp)))
  | insert j J n ih =>
    simp only [forall_mem_insert] at inj few sep sur
    obtain ⟨d, tr⟩ := exists_transversal (few.1.trans_lt l) <| forall_mem_image.2 fun p m => by
      obtain ⟨x, a, -⟩ := sur p m 1
      obtain ⟨y, b, -⟩ := sur p m 0
      exact ⟨x -ᵥ y, by rw [AffineMap.linearMap_vsub, a, b]; simp⟩
    have one := h.sum_onto_le few.1 tr <| forall_mem_image.2 fun p m => forall_mem_image.2 fun r k n => ⟨a p, (sep p m p m).1.2 rfl, mt (sep p m r k).1.1 n⟩
    rw [← sum_fiberwise_of_maps_to fun p m => mem_image_of_mem (t · j) m, card_insert_of_notMem n]
    refine (sum_le_sum (g := fun f => M ^ #J * (𝔼 x, ψ (onto f d x) + #J * (e + M / q))) fun f m => ?_).trans ?_
    · have fix {x} (z : f x = 0) : onto f d x = x := by simp [onto_apply, z]
      have sep' : ∀ p ∈ s.filter (t · j = f), ∀ r ∈ s.filter (t · j = f), ∀ i ∈ J, (t r i).comp (onto f d) (a p) = 0 ↔ t r i = t p i := fun p m r k i u => by
        rw [mem_filter] at m k
        rw [AffineMap.comp_apply, fix (m.2 ▸ (sep p m.1 p m.1).1.2 rfl), (sep p m.1 r k.1).2 i u]
      refine le_of_eq_of_le (sum_congr rfl fun p k => ?_) (ih (h.comp (onto f d)) (s := s.filter (t · j = f)) (t := fun p i => (t p i).comp (onto f d))
        (fun p m r k e => inj p (mem_filter.1 m).1 r (mem_filter.1 k).1 ⟨(mem_filter.1 m).2.trans (mem_filter.1 k).2.symm,
          fun i u => (sep' r k p m i u).1 (e i u ▸ (sep' r k r k i u).2 rfl)⟩)
        (fun i u => ((card_le_card (image_subset_iff.2 fun p m => mem_image_of_mem _ (mem_image_of_mem (t · i) (mem_filter.1 m).1))).trans (card_image_le (f := (·.comp (onto f d))))).trans (few.2 i u))
        (fun p m r k i u => ⟨fun e => by rw [(sep' p m r k i u).1 e], fun e => e ▸ (sep' p m p m i u).2 rfl⟩) fun p m c => ?_)
      · refine Eq.trans ?_ (congrArg _ (expect_onto (tr f m) fun x => if ∀ i ∈ J, t p i x = 0 then ψ x else 0))
        simp only [forall_mem_insert, (mem_filter.1 k).2, ite_and, pow_succ, mul_assoc]
      · obtain ⟨x, u, w⟩ := sur p (mem_filter.1 m).1 (Function.update c j 0)
        exact ⟨x, fun i k => by rw [AffineMap.comp_apply, fix (by simpa [(mem_filter.1 m).2] using u), w i k, Function.update_of_ne (ne_of_mem_of_not_mem k n)]⟩
    · rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      grw [one, few.1]; exact le_of_eq (by push_cast; ring)

theorem OnLines.sum_simple_le [Fintype ι] [DecidableEq ι] [Fintype P] {ψ : (ι → K) → ℝ} (h : OnLines K M e ψ) (z : 0 ≤ e) (l : M < Fintype.card K) {a : P → ι → K}
    (simple : IsSimple M a) : ∑ p, ψ (a p) ≤ M ^ Fintype.card ι * (𝔼 x, ψ x + Fintype.card ι * (e + M / q)) := by
  obtain ⟨t, inj, few, H⟩ := simple
  let f (u : (ι → K) × K) : (ι → K) →ᵃ[K] K := (dotProductBilin K K u.1).toAffineMap + .const _ _ u.2
  have sep p r i : f (t r i) (a p) = 0 ↔ t r i = t p i := ⟨fun e => by_contra fun n => (((H p).2 i).2 r n).ne_zero e, fun e => e ▸ ((H p).2 i).1⟩
  refine le_of_eq_of_le (sum_congr rfl fun p _ => ?_) (h.sum_flats_le z l (univ : Finset ι) (s := univ) (t := fun p i => f (t p i)) (a := a)
    (fun p _ r _ e => inj (funext fun i => (sep r p i).1 (e i (mem_univ _) ▸ (sep r r i).2 rfl)))
    (fun i _ => le_trans ?_ (few i)) (fun p _ r _ i _ => ⟨fun e => by rw [(sep p r i).1 e], fun e => e ▸ (sep p p i).2 rfl⟩) fun p _ c => ?_)
  · have this (x) : (∀ i ∈ univ, f (t p i) x = 0) ↔ x = a p := ⟨fun e => mulVec_injective_iff_isUnit.2 (H p).1 (funext fun i =>
      add_right_cancel ((e i (mem_univ _)).trans ((H p).2 i).1.symm)), fun e i _ => e ▸ (sep p p i).2 rfl⟩
    simp only [this, Fintype.expect_eq_sum_div_card]; simp; field_simp
  · rw [Set.ncard_eq_toFinset_card']; exact (card_le_card (image_subset_iff.2 fun p _ => mem_image_of_mem f (Set.mem_toFinset.2 (Set.mem_range_self (f := (t · i)) p)))).trans (card_image_le (f := f))
  · obtain ⟨x, e⟩ := mulVec_surjective_iff_isUnit.2 (H p).1 fun i => c i - (t p i).2
    exact ⟨x, fun i _ => eq_sub_iff_add_eq.1 (congrFun e i)⟩

end FormsAsCovers.Blur.Gauss
