import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Field.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Count

open Function

variable {T A : Type} {P Q : Set T} {z : List T → ℝ}

def coboundAt : List T → Module.Dual ℝ (List T → ℝ)
  | [] => 0
  | t :: l => .proj l - (coboundAt l).comp (.funLeft ℝ ℝ (t :: ·))

def cobound : Module.End ℝ (List T → ℝ) := .pi coboundAt

theorem cobound_cons (z : List T → ℝ) (t l) : cobound z (t :: l) = z l - cobound (fun l => z (t :: l)) l := rfl

@[simp] theorem cobound_cobound (z : List T → ℝ) : cobound (cobound z) = 0 := by
  ext l
  induction l generalizing z with
  | nil => rfl
  | cons t l ih =>
    rw [cobound_cons, show (fun l => cobound z (t :: l)) = z - cobound fun l => z (t :: l) from rfl]
    simp [ih]

theorem cobound_ofFn {n} (z : List T → ℝ) (v : Fin (n + 1) → T) :
    cobound z (.ofFn v) = ∑ j : Fin (n + 1), (-1) ^ j.1 * z (.ofFn (v ∘ j.succAbove)) := by
  induction n generalizing z with
  | zero => simp [cobound, coboundAt]
  | succ n ih =>
    rw [List.ofFn_succ, cobound_cons, ih, Fin.sum_univ_succ (n := n + 1), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [pow_succ, comp_def]

def vanish (P : Set T) : Submodule ℝ (List T → ℝ) := .pi {l | ∀ t ∈ l, t ∈ P} ⊥

theorem mem_vanish : z ∈ vanish P ↔ ∀ l, (∀ t ∈ l, t ∈ P) → z l = 0 := .rfl

theorem vanish_mono (h : z ∈ vanish P) (s : Q ⊆ P) : z ∈ vanish Q := fun l m => h l fun t k => s (m t k)

theorem cobound_mem (h : z ∈ vanish P) : cobound z ∈ vanish P := by
  rw [mem_vanish] at *
  intro l m
  induction l generalizing z with
  | nil => rfl
  | cons t l ih => rw [cobound_cons, h l (by grind), ih (by grind) (by grind), sub_self]

open Classical in
def cut (P : Set T) : Module.End ℝ (List T → ℝ) := .pi fun l => if ∀ t ∈ l, t ∈ P then .proj l else 0

open Classical in
theorem cut_apply (l) : cut P z l = if ∀ t ∈ l, t ∈ P then z l else 0 := by
  rw [cut, LinearMap.pi_apply]; split <;> rfl

theorem cut_mem (h : z ∈ vanish (P ∩ Q)) : cut P z ∈ vanish Q := by
  simp only [mem_vanish, cut_apply] at *; grind

theorem sub_cut_mem (P : Set T) (z) : z - cut P z ∈ vanish P := by
  simp only [mem_vanish, Pi.sub_apply, cut_apply]; grind

theorem exists_homotopy_list (U : A → Set T) (F : Finset A) (P : Set T) :
    ∃ (Φ : Finset (Module.Dual ℝ (List T → ℝ))) (H : Module.End ℝ (List T → ℝ)), Φ.card ≤ 3 ^ F.card ∧
      (∀ (B : Set A) (Q : Set T), (∀ t, t ∈ Q ↔ t ∈ P ∧ ∀ a ∈ F, a ∈ B → t ∈ U a) → ∀ z ∈ vanish Q, H z ∈ vanish Q) ∧
      ∀ z, cobound z ∈ vanish P → (∀ φ ∈ Φ, φ z = 0) → z - cobound (H z) ∈ vanish P := by
  classical
  induction F using Finset.induction generalizing P with
  | empty =>
    obtain rfl | ⟨t, m⟩ := P.eq_empty_or_nonempty
    · refine ⟨{.proj []}, 0, by simp, by simp, fun z _ h => mem_vanish.2 fun l m => ?_⟩
      simpa [List.eq_nil_iff_forall_not_mem.2 m] using h
    · exact ⟨∅, .funLeft ℝ ℝ (t :: ·), by simp, fun B Q q z h => mem_vanish.2 fun l k => mem_vanish.1 h (t :: l) (by grind),
        fun z h _ => mem_vanish.2 fun l k => mem_vanish.1 h (t :: l) (by grind)⟩
  | insert a F new ih =>
    obtain ⟨Φ, H, card, keep, exact⟩ := ih P
    obtain ⟨Ψ, K, card', keep', exact'⟩ := ih (P ∩ U a)
    let e := cut (P ∩ U a)
    let R := 1 - cobound * e * K
    have closed (z) : cobound (R z) = cobound z := by simp [R]
    have clears (z) (h : cobound z ∈ vanish (P ∩ U a)) (k : ∀ φ ∈ Ψ, φ z = 0) : R z ∈ vanish (P ∩ U a) := by
      simpa [R] using add_mem (exact' z h k) (cobound_mem (sub_cut_mem _ (K z)))
    refine ⟨Ψ ∪ Φ.image (·.comp R) ∪ Ψ.image (·.comp (H * R)), e * K + (1 - e) * R * H * R, ?_, fun B Q q z h => ?_, fun z h k => ?_⟩
    · grw [Finset.card_union_le, Finset.card_union_le, Finset.card_image_le, Finset.card_image_le, Finset.card_insert_of_notMem new]
      omega
    · have cuts {z} (h : z ∈ vanish Q) : e z ∈ vanish Q := cut_mem (vanish_mono h Set.inter_subset_right)
      have first {z} (h : z ∈ vanish Q) : e (K z) ∈ vanish Q := cut_mem (keep' B _ (by clear * - q; grind) z (vanish_mono h Set.inter_subset_right))
      refine add_mem (first h) ?_
      by_cases m : a ∈ B
      · exact vanish_mono (sub_cut_mem _ (R (H (R z)))) (by clear * - q m; grind)
      · have r {z} (h : z ∈ vanish Q) : R z ∈ vanish Q := sub_mem h (cobound_mem (first h))
        have := r (keep B Q (by clear * - q m; grind) _ (r h))
        exact sub_mem this (cuts this)
    · simp only [Finset.forall_mem_union, Finset.forall_mem_image] at k
      have p := clears z (vanish_mono h Set.inter_subset_left) k.1.1
      have q := exact (R z) (by rwa [closed]) k.1.2
      have r := clears (H (R z)) (by simpa using sub_mem p (vanish_mono q Set.inter_subset_left)) k.2
      have s : e (R (H (R z))) ∈ vanish P := cut_mem (vanish_mono r Set.inter_subset_left)
      convert add_mem q (cobound_mem s) using 1
      change z - cobound (e (K z) + (R (H (R z)) - e (R (H (R z))))) = z - cobound (e (K z)) - _ + _
      rw [map_add, map_sub, closed]
      abel

theorem exists_homotopy [Fintype T] [Fintype A] (U : A → Set T) (n) :
    ∃ (Φ : Finset ((Fin (n + 1) → T) → ℝ)) (h : (Fin n → T) → (Fin (n + 1) → T) → ℝ), Φ.card ≤ 3 ^ Fintype.card A ∧
      (∀ s t, h s t ≠ 0 → ∀ a, (∀ j, s j ∈ U a) → ∀ j, t j ∈ U a) ∧
      ∀ z : (Fin (n + 1) → T) → ℝ, (∀ v : Fin (n + 2) → T, ∑ j : Fin (n + 2), (-1) ^ j.1 * z (v ∘ j.succAbove) = 0) →
        (∀ φ ∈ Φ, ∑ t, φ t * z t = 0) → ∀ v, z v = ∑ j : Fin (n + 1), (-1) ^ j.1 * ∑ t, h (v ∘ j.succAbove) t * z t := by
  classical
  obtain ⟨Φ, H, card, keep, exact⟩ := exists_homotopy_list U .univ .univ
  let b (t : Fin (n + 1) → T) : List T → ℝ := Pi.single (.ofFn t) 1
  refine ⟨Φ.image fun φ t => φ (b t), fun s t => H (b t) (.ofFn s), Finset.card_image_le.trans card, fun s t h a m j => ?_, fun z h k v => ?_⟩
  · contrapose! h
    refine mem_vanish.1 (keep {a} (U a) (by simp) _ (mem_vanish.2 fun l k => Pi.single_eq_of_ne ?_ _)) _ (by simpa)
    rintro rfl
    exact h (k _ (List.mem_ofFn.2 ⟨j, rfl⟩))
  · let y := ∑ t, z t • b t
    have val (v) : y (.ofFn v) = z v := by simp [y, b, Pi.single_apply, -List.ofFn_succ]
    have other {m} (v : Fin m → T) (h : m ≠ n + 1) : y (.ofFn v) = 0 := by
      have (t : Fin (n + 1) → T) : List.ofFn v ≠ .ofFn t := fun e => h (by simpa using congrArg List.length e)
      simp [y, b, this, -List.ofFn_succ]
    have closed : ∀ {m} (v : Fin m → T), cobound y (.ofFn v) = 0
      | 0, _ => by rw [List.ofFn_zero]; rfl
      | m + 1, v => by
        obtain rfl | e := eq_or_ne m (n + 1)
        · simpa only [cobound_ofFn, val] using h v
        · simp only [cobound_ofFn, other _ e, mul_zero, Finset.sum_const_zero]
    have := mem_vanish.1 (exact y (mem_vanish.2 fun l _ => by simpa using closed l.get) (by simpa [y, mul_comm] using k)) (.ofFn v) (by simp)
    rw [Pi.sub_apply, sub_eq_zero, val, cobound_ofFn] at this
    simpa [y, mul_comm, -List.ofFn_succ] using this

end SteinbergRankThree.Picard.Minors.Count
