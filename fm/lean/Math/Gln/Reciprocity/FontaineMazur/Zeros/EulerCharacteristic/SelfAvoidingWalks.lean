import Mathlib

noncomputable section

open Finset

namespace FontaineMazurTheory.Zeros

variable {ι σ : Type*} [DecidableEq ι]

theorem sum_sum_erase_comm {V : Type*} [AddCommMonoid V] (s : Finset ι) (f : Finset ι → ι → ι → V) :
    ∑ i ∈ s, ∑ l ∈ s.erase i, f ((s.erase i).erase l) i l = ∑ l ∈ s, ∑ i ∈ s.erase l, f ((s.erase l).erase i) i l := by
  rw [sum_comm' (t' := s) (s' := fun l => s.erase l) (by simp only [mem_erase]; tauto)]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by rw [erase_right_comm]

def walks (next : σ → ι → σ) (F : Finset ι → σ → ℝ) (s : Finset ι) (a : σ) : ℝ :=
  F s a - ∑ i ∈ s.attach, walks next F (s.erase i) (next a i)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem i.2

variable (next : σ → ι → σ) (F F' : Finset ι → σ → ℝ) (s : Finset ι) (a : σ)

theorem walks_eq : walks next F s a = F s a - ∑ i ∈ s, walks next F (s.erase i) (next a i) := by
  rw [walks, sum_attach s fun i => walks next F (s.erase i) (next a i)]

variable {next F F' s} in
theorem walks_congr (h : ∀ t ⊆ s, ∀ a, F t a = F' t a) : walks next F s a = walks next F' s a := by
  induction s using eraseInduction generalizing a with | _ s ih => ?_
  rw [walks_eq next F, walks_eq next F', h s subset_rfl,
    sum_congr rfl fun i hi => ih i hi _ fun t ht => h t (ht.trans (erase_subset ..))]

variable {next F} in
theorem walks_unique (W : Finset ι → σ → ℝ) (h : ∀ s a, W s a = F s a - ∑ i ∈ s, W (s.erase i) (next a i)) :
    walks next F s a = W s a := by
  induction s using eraseInduction generalizing a with | _ s ih => ?_
  rw [walks_eq, h s, sum_congr rfl fun i hi => ih i hi _]

theorem walks_add : walks next (fun t a => F t a + F' t a) s a = walks next F s a + walks next F' s a :=
  walks_unique s a (fun s a => walks next F s a + walks next F' s a) fun s a => by
    rw [walks_eq next F s, walks_eq next F' s, sum_add_distrib]; ring

theorem walks_sub : walks next (fun t a => F t a - F' t a) s a = walks next F s a - walks next F' s a :=
  walks_unique s a (fun s a => walks next F s a - walks next F' s a) fun s a => by
    rw [walks_eq next F s, walks_eq next F' s, sum_sub_distrib]; ring

theorem walks_mul (c : ℝ) : walks next (fun t a => c * F t a) s a = c * walks next F s a :=
  walks_unique s a (fun s a => c * walks next F s a) fun s a => by rw [walks_eq next F s, mul_sub, mul_sum]

theorem walks_map (g : σ → σ) (h : ∀ a i, g (next a i) = next (g a) i) :
    walks next (fun t a => F t (g a)) s a = walks next F s (g a) :=
  walks_unique s a (fun s a => walks next F s (g a)) fun s a => by rw [walks_eq next F s]; simp only [h]

theorem walks_sum_erase (G : ι → Finset ι → σ → ℝ) :
    walks next (fun t a => ∑ i ∈ t, G i (t.erase i) a) s a = ∑ i ∈ s, walks next (G i) (s.erase i) a :=
  walks_unique s a (fun s a => ∑ i ∈ s, walks next (G i) (s.erase i) a) fun s a => by
    rw [sum_sum_erase_comm s fun t i l => walks next (G l) t (next a i), ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => walks_eq ..

theorem walks_comm (H : Finset ι → σ → σ → ℝ) (b : σ) :
    walks next (fun t a => walks next (fun t b => H t a b) t b) s a =
      walks next (fun t b => walks next (fun t a => H t a b) t a) s b :=
  walks_unique s a (fun s a => walks next (fun t b => walks next (fun t a => H t a b) t a) s b) fun s a => by
    rw [← walks_sum_erase next s b fun i t b => walks next (fun t a => H t a b) t (next a i), ← walks_sub]
    exact walks_congr _ fun t _ b => walks_eq ..

theorem walks_insert {l : ι} (h : l ∉ s) :
    walks next F (insert l s) a = walks next (fun t a => F (insert l t) a - walks next F t (next a l)) s a := by
  induction s using eraseInduction generalizing a with | _ s ih => ?_
  rw [walks_eq next F (insert l s), walks_eq next _ s a, sum_insert h, erase_insert h, sub_sub]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi h).symm, ih i hi _ fun m => h (mem_of_mem_erase m)]

end FontaineMazurTheory.Zeros
