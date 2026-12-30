import Gln.GaussianModel.SteinbergForms.Definite.Cells.StandardLatticeChain
import Mathlib.RingTheory.Nakayama

noncomputable section

namespace SteinbergForms.Definite.Cells

open SteinbergForms.Hs (stab)
open scoped MatrixGroups Matrix

variable [Base] {a : Vec} {x y : SL(n, ℚ_[ℓ])} {A B N W : Lat} {j k : ℤ} {σ : Set Lat} {S T : Finset (Fin n)}

def IsFull (A : Lat) : Prop := ∃ k x, move x (std k) = A

def deg (A : Lat) : ℤ := Classical.epsilon fun k => ∃ x, move x (std k) = A

theorem move_le : move x A ≤ B ↔ A ≤ move x⁻¹ B := by rw [← (move x⁻¹).le_iff_le, move_move, inv_mul_cancel, move_one]

theorem le_of_move_le (h : move x (std j) ≤ move y (std k)) : j ≤ k := le_of_le_move ((move_le.1 h).trans_eq (move_move ..))

@[simp] theorem deg_move (x A) : deg (move x A) = deg A := congrArg Classical.epsilon <| funext fun _ => propext
  ⟨fun ⟨y, h⟩ => ⟨x⁻¹ * y, by simpa using congrArg (move x⁻¹) h⟩, fun ⟨y, h⟩ => ⟨x * y, by simp [← h]⟩⟩

@[simp] theorem deg_std (k) : deg (std k) = k := by
  obtain ⟨x, h⟩ := Classical.epsilon_spec (p := fun j => ∃ x, move x (std j) = std k) ⟨k, 1, move_one _⟩
  exact (le_of_le_move (move_le.1 h.le)).antisymm (le_of_le_move h.ge)

theorem isFull_move (x k) : IsFull (move x (std k)) := ⟨k, x, rfl⟩
theorem isFull_std (k) : IsFull (std k) := ⟨k, 1, move_one _⟩

theorem exists_succ (h : move x (std k) < N) : ∃ y, move y (std (k + 1)) ≤ N := by
  obtain ⟨N, rfl⟩ := (move x).surjective N
  rw [OrderIso.lt_iff_lt] at h
  obtain ⟨a, p, q⟩ := SetLike.exists_of_lt h
  have z : a ≠ 0 := fun e => q (by simp [e])
  obtain ⟨j, u, v⟩ := exists_window (height a + 1 - n) k
  have := n_pos
  rw [mem_std z] at q
  obtain ⟨y, s, -⟩ := exists_step (N := N ⊓ std (k + n)) (le_refl k) (SetLike.lt_iff_le_and_exists.2 ⟨le_inf h.le (std_mono (by omega)), (ℓ : ℚ_[ℓ]) ^ j • a,
    Submodule.mem_inf.2 ⟨mem_shift.1 (le_shift (j := j) (by by_contra!; nlinarith) N p), mem_shift.1 (by rw [shift_std, mem_std z]; omega)⟩,
    by rw [← mem_shift, shift_std, mem_std z]; omega⟩) inf_le_right
  exact ⟨x * y, move_move x y _ ▸ (move x).monotone (s.trans inf_le_left)⟩

namespace IsFull

theorem deg_le (p : IsFull A) (q : IsFull B) (h : A ≤ B) : deg A ≤ deg B := by
  obtain ⟨⟨j, x, rfl⟩, k, y, rfl⟩ := And.intro p q
  simpa using le_of_move_le h

theorem deg_lt (p : IsFull A) (q : IsFull B) (h : A < B) : deg A < deg B := by
  obtain ⟨j, x, rfl⟩ := p
  obtain ⟨y, h⟩ := exists_succ h
  simpa [Int.add_one_le_iff] using (isFull_move ..).deg_le q h

theorem between (p : IsFull A) (q : IsFull B) (l : A ≤ N) (r : N ≤ B) : IsFull N := by
  obtain ⟨⟨i, x, rfl⟩, j, y, rfl⟩ := And.intro p q
  obtain ⟨k, ⟨z, h⟩, top⟩ := Int.exists_greatest_of_bdd (P := fun k => ∃ x, move x (std k) ≤ N) ⟨j, fun _ ⟨_, h⟩ => le_of_move_le (h.trans r)⟩ ⟨i, x, l⟩
  exact ⟨k, z, h.eq_of_not_lt fun lt => (top _ (exists_succ lt)).not_gt (lt_add_one k)⟩

protected theorem shift (p : IsFull A) (j) : IsFull (shift j A) := by
  obtain ⟨k, x, rfl⟩ := p
  rw [shift_move, shift_std]; exact isFull_move ..

theorem deg_shift (p : IsFull A) (j) : deg (shift j A) = deg A + n * j := by
  obtain ⟨k, x, rfl⟩ := p
  simp [shift_move, shift_std]

theorem exists_le (p : IsFull A) (q : IsFull B) : ∃ j, A ≤ shift j B := by
  obtain ⟨⟨i, x, rfl⟩, k, y, rfl⟩ := And.intro p q
  obtain ⟨c, h⟩ := exists_subset_std ((isCompact_std i).image (continuous_id.matrix_vecMul (continuous_const (y := (x⁻¹ * y).1))))
  obtain ⟨j, le, -⟩ := exists_window c k
  use j
  rw [shift_move, shift_std, move_le, move_move]
  exact fun a p => mem_move.2 (std_mono le (h ⟨a, p, rfl⟩))

theorem exists_primitive (p : IsFull A) (z : a ≠ 0) : ∃ c : ℚ_[ℓ], c • a ∈ A ∧ c • a ∉ shift (-1) A := by
  obtain ⟨k, x, rfl⟩ := p
  obtain ⟨j, u, v⟩ := exists_window (height (a ᵥ* x.1) + 1) k
  use ℓ ^ j
  rw [← mem_shift, ← mem_shift]
  simp only [shift_move, shift_std, mem_move, mem_std (vecMul_ne z x)]; omega

theorem fg (p : IsFull A) : A.FG := by
  obtain ⟨j, h⟩ := p.exists_le (isFull_std 0)
  rw [shift_std] at h
  generalize 0 + n * j = k at h
  refine (Submodule.fg_span (Set.finite_range fun i : Fin n => (Pi.single i ((ℓ : ℚ_[ℓ]) ^ (-radius k i)) : Vec))).of_le fun a q => ?_
  rw [← Finset.univ_sum_single a]
  refine sum_mem fun i _ => ?_
  rw [← div_mul_cancel₀ (a i) (zpow_ne_zero (-radius k i) ell_ne), ← smul_eq_mul, Pi.single_smul']
  exact smul_mem (by rw [norm_div, Padic.norm_p_zpow, neg_neg]; exact div_le_one_of_le₀ (h q i) (by positivity)) (Submodule.subset_span ⟨i, rfl⟩)

theorem nakayama (p : IsFull A) (h : shift 1 A ≤ A ⊔ W) : shift 1 A ≤ W := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (p.shift 1).fg (IsLocalRing.maximalIdeal_le_jacobson _) (h.trans (sup_le (fun a q => ?_) le_sup_left))
  have e : (ℓ : ℤ_[ℓ]) • (ℓ : ℚ_[ℓ])⁻¹ • a = a := smul_inv_smul₀ ell_ne a
  refine Submodule.mem_sup_right (e ▸ Submodule.smul_mem_smul ?_ ?_)
  · rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  · rwa [mem_shift, zpow_one, smul_inv_smul₀ ell_ne]

end IsFull

structure IsCell (σ : Set Lat) : Prop where
  nonempty : σ.Nonempty
  full {A : Lat} : A ∈ σ → IsFull A
  total {A B : Lat} : A ∈ σ → B ∈ σ → A ≤ B ∨ B ≤ A
  shift_mem {A : Lat} : A ∈ σ → ∀ j, shift j A ∈ σ

open Classical in
def types (σ : Set Lat) : Finset (Fin n) := {i | ∃ A ∈ σ, res (deg A) = i}

theorem mem_types {i} : i ∈ types σ ↔ ∃ A ∈ σ, res (deg A) = i := by simp [types]

def chain (S : Finset (Fin n)) (x : SL(n, ℚ_[ℓ])) : Set Lat := (fun k => move x (std k)) '' {k | res k ∈ S}

@[simp] theorem types_chain (S x) : types (chain S x) = S := Finset.ext fun i => mem_types.trans
  ⟨by rintro ⟨_, ⟨k, h, rfl⟩, rfl⟩; simpa, fun h => ⟨_, ⟨i.1, by simpa, rfl⟩, by simp⟩⟩

theorem chain_mul (S x y) : chain S (x * y) = move x '' chain S y := by simp [chain, Set.image_image]

theorem isCell_chain (h : S.Nonempty) (x) : IsCell (chain S x) where
  nonempty := h.elim fun i h => ⟨_, i.1, by simpa, rfl⟩
  full := fun ⟨k, _, e⟩ => ⟨k, x, e⟩
  total := by rintro _ _ ⟨j, -, rfl⟩ ⟨k, -, rfl⟩; simpa using (le_total j k).imp (std_mono ·) (std_mono ·)
  shift_mem := by rintro _ ⟨k, h, rfl⟩ j; exact ⟨k + n * j, show _ ∈ S by rwa [res_add], by rw [shift_move, shift_std]⟩

theorem chain_eq : chain S x = chain S y ↔ ∀ k, res k ∈ S → move x (std k) = move y (std k) := by
  refine ⟨fun e k h => ?_, fun h => Set.image_congr h⟩
  obtain ⟨j, -, e⟩ := e.ge ⟨k, h, rfl⟩
  obtain rfl : j = k := by simpa using congrArg deg e
  exact e

theorem chain_eq_iff : chain S x = chain S y ↔ ∀ i ∈ S, x⁻¹ * y ∈ stab i := by
  have e (k) : move x (std k) = move y (std k) ↔ x⁻¹ * y ∈ stab (res k) := by
    rw [← move_std, ← (move x⁻¹).injective.eq_iff, move_move, move_move, inv_mul_cancel, move_one, eq_comm]
  simp only [chain_eq, e]
  exact ⟨fun h i => by simpa using h i.1, fun h _ => h _⟩

namespace IsCell

variable (h : IsCell σ)
include h

theorem le_of_deg (p : A ∈ σ) (q : B ∈ σ) (le : deg A ≤ deg B) : A ≤ B := by_contra fun z =>
  le.not_gt ((h.full q).deg_lt (h.full p) (lt_of_le_not_ge ((h.total p q).resolve_left z) z))

theorem eq_shift (p : A ∈ σ) (q : B ∈ σ) (e : res (deg A) = res (deg B)) : ∃ j, shift j A = B := (res_eq.1 e).imp fun j e => by
  rw [← (h.full p).deg_shift] at e
  exact (h.le_of_deg (h.shift_mem p j) q e.ge).antisymm (h.le_of_deg q (h.shift_mem p j) e.le)

theorem exists_least {P : Lat → Prop} (p : A ∈ σ) (q : P A) (le : ∀ A ∈ σ, P A → k ≤ deg A) : ∃ B, IsLeast {A ∈ σ | P A} B := by
  obtain ⟨_, ⟨B, r, rfl⟩, s⟩ := Int.exists_least_of_bdd (P := (· ∈ deg '' {A ∈ σ | P A})) ⟨k, fun _ ⟨A, p, e⟩ => e ▸ le A p.1 p.2⟩ ⟨_, A, ⟨p, q⟩, rfl⟩
  exact ⟨B, r, fun A p => h.le_of_deg r.1 p.1 (s _ ⟨A, p, rfl⟩)⟩

theorem exists_last (p : A ∈ σ) (z : ¬W ≤ A) (q : B ∈ σ) (le : W ≤ B) : ∃ N, IsGreatest {A ∈ σ | ¬W ≤ A} N := by
  obtain ⟨_, ⟨N, r, rfl⟩, s⟩ := Int.exists_greatest_of_bdd (P := (· ∈ deg '' {A ∈ σ | ¬W ≤ A}))
    ⟨deg B, fun _ ⟨A, p, e⟩ => e ▸ (h.full p.1).deg_le (h.full q) ((h.total p.1 q).resolve_right fun c => p.2 (le.trans c))⟩ ⟨_, A, ⟨p, z⟩, rfl⟩
  exact ⟨N, r, fun A p => h.le_of_deg p.1 r.1 (s _ ⟨A, p, rfl⟩)⟩

theorem exists_partial (p : A ∈ σ) (le : deg A ≤ k) (top : k ≤ deg A + n) :
    ∃ x, ∀ B ∈ σ, deg A ≤ deg B → move x (std (min (deg B) k)) ≤ B := by
  induction k, le using Int.leInduction with
  | base =>
    obtain ⟨k, x, rfl⟩ := h.full p
    exact ⟨x, fun B q le => by rw [min_eq_right le]; simpa using h.le_of_deg p q le⟩
  | succ k le ind =>
    obtain ⟨x, i⟩ := ind (by omega)
    have e : move x (std (deg A)) = A := (min_eq_left le ▸ i A p le_rfl).eq_of_not_lt fun c => by simpa using (isFull_move ..).deg_lt (h.full p) c
    have t : k < deg (shift 1 A) := by rw [(h.full p).deg_shift]; omega
    obtain ⟨N, ⟨q, lt⟩, least⟩ := h.exists_least (P := (k < deg ·)) (h.shift_mem p 1) t fun _ _ => le_of_lt
    have u := min_eq_right lt.le ▸ i N q (by omega)
    have v := least ⟨h.shift_mem p 1, t⟩
    obtain ⟨N, rfl⟩ := (move x).surjective N
    rw [← e, shift_move, shift_std, mul_one] at v
    rw [OrderIso.le_iff_le] at u v
    obtain ⟨y, r, s⟩ := exists_step le (u.lt_of_ne fun c => by simp [← c] at lt) v
    refine ⟨x * y, fun B q l => ?_⟩
    obtain c | c := le_or_gt (deg B) k
    · rw [min_eq_left (by omega), ← move_move, s _ l c]; simpa only [min_eq_left c] using i B q l
    · rw [min_eq_right c, ← move_move]; exact ((move x).monotone r).trans (least ⟨q, c⟩)

theorem exists_chain : ∃ x, chain (types σ) x = σ := by
  obtain ⟨A, p⟩ := h.nonempty
  obtain ⟨x, i⟩ := h.exists_partial p (le_add_of_nonneg_right n_pos.le) le_rfl
  have e {B} (q : B ∈ σ) : move x (std (deg B)) = B := by
    obtain ⟨j, u, v⟩ := exists_window (deg A) (deg B)
    have l := i _ (h.shift_mem q j)
    rw [(h.full q).deg_shift, min_eq_left v.le, ← shift_std, ← shift_move, OrderIso.le_iff_le] at l
    exact (l u).eq_of_not_lt fun c => by simpa using (isFull_move ..).deg_lt (h.full q) c
  refine ⟨x, Set.ext fun B => ⟨?_, fun q => ⟨_, mem_types.2 ⟨B, q, rfl⟩, e q⟩⟩⟩
  rintro ⟨k, t, rfl⟩
  obtain ⟨B, q, t⟩ := mem_types.1 t
  obtain ⟨j, rfl⟩ := res_eq.1 t
  simpa only [← shift_std, ← shift_move, e q] using h.shift_mem q j

theorem types_nonempty : (types σ).Nonempty := h.nonempty.elim fun A p => ⟨_, mem_types.2 ⟨A, p, rfl⟩⟩

end IsCell

end SteinbergForms.Definite.Cells
