import Gln.GaussianModel.Foundations.Sites.SortedChain

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations Finset
variable {Λ G I : Type*} [Lattice Λ] [BoundedOrder Λ] [CommGroup G] (ρ : G →* Λ ≃o Λ) (T : ℕ)

theorem iso_sorted (g : Λ ≃o Λ) (F j r) : g (sorted F j r) = sorted (fun t => g (F t)) j r :=
  map_sorted g g.map_top g.map_bot g.map_sup g.map_inf ..

theorem sorted_shift {F F' : ℕ → Λ} (h : ∀ t, F' (t + 1) ≤ F t) : ∀ j r, sorted F' (j + 1) (r + 1) ≤ sorted F j r
  | _, 0 => by simp
  | 0, r + 1 => by simp [sorted_succ]
  | j + 1, r + 1 => by
    rw [sorted_succ, sorted_succ F]; exact sup_le_sup (sorted_shift h j _) (inf_le_inf (sorted_shift h j r) (h j))

variable [RankLattice Λ]

def total (F F' : ℕ → Λ) : ℝ := ∑ t ∈ range T, dist (F t) (F' t)

def energy (F : ℕ → Λ) : ℝ := ∑ t ∈ range T, t * rk (F t)

@[simp] theorem total_self (F : ℕ → Λ) : total T F F = 0 := by simp [total]
theorem total_comm (F F' : ℕ → Λ) : total T F F' = total T F' F := by simp only [total, dist_comm]

theorem total_triangle (F F' F'' : ℕ → Λ) : total T F F'' ≤ total T F F' + total T F' F'' := by
  simp only [total, ← sum_add_distrib]; exact sum_le_sum fun _ _ => dist_triangle ..

theorem total_sorted_le (F : ℕ → Λ) :
    total T F (fun t => sorted F T (t + 1)) ≤ 2 * (energy T F - energy T fun t => sorted F T (t + 1)) := by
  induction T with
  | zero => simp [total, energy]
  | succ T ih =>
    have m t : sorted F T (t + 1) ≤ sorted F (T + 1) (t + 1) := sorted_monotone F _ T.le_succ
    have l : sorted F (T + 1) (T + 1) ≤ F T := by simp [sorted_succ, sorted_eq_bot]
    have a := total_triangle T F (fun t => sorted F T (t + 1)) fun t => sorted F (T + 1) (t + 1)
    have b : 0 ≤ ∑ t ∈ range T, (T - (t + 1) : ℝ) * (rk (sorted F (T + 1) (t + 1)) - rk (sorted F T (t + 1))) :=
      sum_nonneg fun t h => mul_nonneg (sub_nonneg.2 (mod_cast mem_range.1 h)) (sub_nonneg.2 (rk_mono (m t)))
    have c := sum_rk_sorted F (T + 1)
    simp only [total, energy, sum_range_succ, dist_of_le (m _), sub_mul, mul_sub, add_mul, one_mul, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, sum_rk_sorted] at *
    rw [dist_comm (F T), dist_of_le l]; nlinarith

def Steps (g : G) (F : ℕ → Λ) : Prop := ∀ t, ρ g (F (t + 1)) ≤ F t

structure ControlsAutomorphisms (H : Set G) (O : (ℕ → Λ) → ℕ → Λ) : Prop where
  steps (F) : ∀ g ∈ H, Steps ρ g (O F)
  keeps {g F} : Steps ρ g F → Steps ρ g (O F)
  closed (p : Λ → Prop) : p ⊤ → p ⊥ → (∀ {a b}, p a → p b → p (a ⊔ b)) → (∀ {a b}, p a → p b → p (a ⊓ b)) →
    (∀ g {a}, p a → p (ρ g a)) → ∀ {F}, (∀ t, p (F t)) → ∀ t, p (O F t)
  contract (F F') : total T (O F) (O F') ≤ total T F F'
  cost (F) : total T F (O F) ≤ 2 * (energy T F - energy T (O F))
  idle (F) {B} : (∀ g ∈ H, ρ g B = B) → total T (O F) (fun _ => B) ≤ total T F fun _ => B

theorem controlsAutomorphisms_id : ControlsAutomorphisms ρ T ∅ id :=
  ⟨by simp, id, fun _ _ _ _ _ _ _ h => h, fun _ _ => le_rfl, by simp, fun _ _ _ => le_rfl⟩

variable {ρ T} in
theorem ControlsAutomorphisms.comp {H H' O O'} (h : ControlsAutomorphisms ρ T H O) (k : ControlsAutomorphisms ρ T H' O') : ControlsAutomorphisms ρ T (H ∪ H') fun F => O (O' F) where
  steps F g m := m.elim (h.steps _ g) fun m => h.keeps (k.steps F g m)
  keeps m := h.keeps (k.keeps m)
  closed p a b c d e _ m := h.closed p a b c d e (k.closed p a b c d e m)
  contract _ _ := (h.contract ..).trans (k.contract ..)
  cost F := by linarith [h.cost (O' F), k.cost F, total_triangle T F (O' F) (O (O' F))]
  idle F _ m := (h.idle _ fun g n => m g (.inl n)).trans (k.idle F fun g n => m g (.inr n))

variable (hρ : ∀ g X, rk (ρ g X) = rk X)
include hρ

theorem exists_controlsAutomorphisms_single (g : G) : ∃ O, ControlsAutomorphisms ρ T {g} O := by
  have d (q X Y) : dist (ρ q X) (ρ q Y) = dist X Y := by simp only [dist_eq_rk, ← OrderIso.map_sup, ← OrderIso.map_inf, hρ]
  have m (p q X) : ρ p (ρ q X) = ρ (p * q) X := by rw [map_mul]; rfl
  have d' (q X Y) : dist X (ρ q⁻¹ Y) = dist (ρ q X) Y := by rw [← d q, m, mul_inv_cancel, map_one]; rfl
  refine ⟨fun F t => ρ (g ^ t)⁻¹ (sorted (fun s => ρ (g ^ s) (F s)) T (t + 1)), ?_, ?_, ?_, fun F F' => ?_, fun F => ?_, fun F B h => ?_⟩
  · rintro F g rfl t
    rw [m, pow_succ, mul_inv_rev, mul_inv_cancel_left]; exact (ρ _).monotone (sorted_antitone _ _ (Nat.le_succ _))
  · intro q F h t
    rw [m, show q * (g ^ (t + 1))⁻¹ = (g ^ t)⁻¹ * (q * g⁻¹) by rw [pow_succ, mul_inv, mul_left_comm], ← m, iso_sorted (ρ (q * _))]
    refine (ρ _).monotone ((sorted_monotone _ _ T.le_succ).trans (sorted_shift (fun s => ?_) ..))
    rw [m, pow_succ', mul_assoc, inv_mul_cancel_left, mul_comm, ← m]; exact (ρ _).monotone (h s)
  · exact fun p a b c d e F h t => e _ (sorted_induction p a b c d (fun s _ => e _ (h s)) _)
  · simp only [total, d]; exact (sum_dist_sorted_le ..).trans (by simp only [d, le_rfl])
  · simpa only [total, energy, hρ, d'] using total_sorted_le T fun s => ρ (g ^ s) (F s)
  · have e (t : ℕ) : ρ (g ^ t) B = B := by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ← m, h g rfl, ih]
    simp only [total_comm T _ fun _ => B]
    convert sum_dist_sorted_le (fun _ => B) (fun s => ρ (g ^ s) (F s)) T using 1 <;> refine sum_congr rfl fun t k => ?_
    · rw [d', e, (sorted_le (X := fun _ => B) (fun _ _ => le_rfl) t.succ_pos).antisymm (le_sorted (fun _ _ => le_rfl) (mem_range.1 k))]
    · rw [← d (g ^ t), e]

theorem exists_smooths {H : Set G} (h : H.Finite) : ∃ O, ControlsAutomorphisms ρ T H O := by
  induction H, h using Set.Finite.induction_on with
  | empty => exact ⟨_, controlsAutomorphisms_id ρ T⟩
  | @insert g H _ _ ih => exact ⟨_, (exists_controlsAutomorphisms_single ρ T hρ g).choose_spec.comp ih.choose_spec⟩

theorem exists_controlsAutomorphisms_family [DecidableEq I] {H : I → Set G} (h : ∀ i, (H i).Finite) (s : Finset I) :
    ∃ O : Finset I → (ℕ → Λ) → ℕ → Λ, ∀ S ⊆ s, ControlsAutomorphisms ρ T (⋃ i ∈ S, H i) (O S) ∧
      ∀ F, ∑ i ∈ S, total T (O S F) (O (S.erase i) F) ≤ 2 * (energy T F - energy T (O S F)) := by
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => id, by simpa using controlsAutomorphisms_id ρ T⟩
  | insert j s _ ih =>
    obtain ⟨O, o⟩ := ih
    obtain ⟨P, p⟩ := exists_smooths ρ T hρ (h j)
    refine ⟨fun S => if j ∈ S then fun F => P (O (S.erase j) F) else O S, fun S l => ?_⟩
    obtain ⟨a, b⟩ := o _ (subset_insert_iff.1 l)
    by_cases m : j ∈ S
    · simp only [ite_eq_left m]
      refine ⟨by simpa only [← set_biUnion_insert, insert_erase m] using p.comp a, fun F => ?_⟩
      rw [← add_sum_erase _ _ m, ite_eq_right (notMem_erase j S), total_comm]
      refine (add_le_add (p.cost _) ((sum_le_sum fun i k => ?_).trans (b F))).trans (by linarith)
      rw [ite_eq_left (mem_erase.2 ⟨(mem_erase.1 k).1.symm, m⟩), erase_right_comm]; exact p.contract ..
    · rw [erase_eq_of_notMem m] at a b
      simpa only [mem_erase, m, and_false, ite_false] using ⟨a, b⟩

end Maass.HardSubspace₂.Permutations
