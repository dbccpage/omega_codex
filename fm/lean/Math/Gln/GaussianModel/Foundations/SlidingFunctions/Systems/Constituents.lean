import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.CharacterOperations
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Spans

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix
open scoped Classical
variable {G X : Type} [Group G] {H H' : Subgroup G} {f f' u v : G → ℂ} {σ g : G}

theorem isIrr_of_mem (h : u ∈ pieces H f) : IsIrr H u := by
  unfold pieces at h; split_ifs at h with k
  exacts [k.choose_spec.1 u h, by simp at h]

@[simp] theorem mem_parts : u ∈ parts H f ↔ u ∈ pieces H f := Multiset.mem_toFinset
theorem mult_pos : 0 < mult H f u ↔ u ∈ pieces H f := Multiset.count_pos
theorem mult_eq_zero : mult H f u = 0 ↔ u ∉ pieces H f := Multiset.count_eq_zero

theorem IsChar.kernel_le {K : Type} [Field K] {f : G → K} (h : IsChar H f) (n : f 1 ≠ 0) : kernel f ≤ H :=
  fun g m => by_contra fun o => n (by rw [← m 1, one_mul, h.eq_zero o])

theorem IsIrr.kernel_le (h : IsIrr H u) : kernel u ≤ H := h.isChar.kernel_le h.one_ne_zero

theorem IsChar.eq_zero_of_dim (h : IsChar H f) (e : dim f = 0) : f = 0 := by
  obtain ⟨d, ρ, rfl⟩ := h
  obtain rfl : d = 0 := by simpa using e
  exact char_eq (by simp) (by simp)

theorem conj_mem_kernel {K : Type} [Field K] {f : G → K} (h : f ∈ classes K H) (m : σ ∈ kernel f) (g) (i : g ∈ H) : g⁻¹ * σ * g ∈ kernel f := fun a => by
  rw [← mul_assoc, ← h.2 g i, ← mul_assoc, ← mul_assoc, m, mul_assoc, h.2 g i, inv_mul_cancel_right]

section
variable [Characters G]

theorem IsIrr.pieces_eq (h : IsIrr H u) : pieces H u = {u} := by simpa using Characters.pieces_sum (H := H) (s := {u}) (by simpa)
theorem IsIrr.mult_eq (h : IsIrr H u) : mult H u v = if v = u then 1 else 0 := by rw [mult, h.pieces_eq, Multiset.count_singleton]
@[simp] theorem pieces_zero : pieces H (0 : G → ℂ) = 0 := Characters.pieces_sum (s := 0) (by simp)

theorem mem_kernel_char {K : Type} [Field K] [CharZero K] {r} {ρ : H →* Matrix (Fin r) (Fin r) K} (s : IsSemisimple ρ) {g : H} :
    g.1 ∈ kernel (char ρ) ↔ ρ g = 1 := by
  refine ⟨fun m => ext_iff_trace_mul_right.2 fun A => ?_, fun e σ => ?_⟩
  · have := mem_kernel_of_mem_translates ((Characters.mem_translates_char s).2 ⟨A, rfl⟩) (conj_mem_kernel (isChar_char ρ).mem_classes m) 1
    rwa [one_mul, ← H.coe_one, char_coe, char_coe, map_one] at this
  by_cases k : σ ∈ H
  · lift σ to H using k; rw [← H.coe_mul, char_coe]; simp [e]
  · simp [char, H.mul_mem_cancel_right g.2, k]

namespace IsChar

theorem sum_pieces (h : IsChar H f) : (pieces H f).sum = f := Characters.sum_pieces h

theorem sum_parts (h : IsChar H f) : ∑ u ∈ parts H f, mult H f u • u = f := (Finset.sum_multiset_count _).symm.trans h.sum_pieces

theorem pieces_add (h : IsChar H f) (k : IsChar H f') : pieces H (f + f') = pieces H f + pieces H f' := by
  conv_lhs => rw [← h.sum_pieces, ← k.sum_pieces, ← Multiset.sum_add]
  exact Characters.pieces_sum fun u m => (Multiset.mem_add.1 m).elim isIrr_of_mem isIrr_of_mem

theorem mult_add (h : IsChar H f) (k : IsChar H f') : mult H (f + f') u = mult H f u + mult H f' u := by simp [mult, h.pieces_add k]

theorem map_eq {M : Type} [AddCancelCommMonoid M] (h : IsChar H f) (Φ : (G → ℂ) → M) (a : ∀ x y, IsChar H x → IsChar H y → Φ (x + y) = Φ x + Φ y) :
    Φ f = ((pieces H f).map Φ).sum := by
  suffices ∀ s : Multiset _, (∀ u ∈ s, IsChar H u) → Φ s.sum = (s.map Φ).sum by
    simpa only [h.sum_pieces] using this (pieces H f) fun _ m => (isIrr_of_mem m).isChar
  intro s k
  induction s using Multiset.induction with
  | empty => simpa using a 0 0 .zero .zero
  | cons u s i => rw [Multiset.forall_mem_cons] at k; simp [a _ _ k.1 (.multiset_sum k.2), i k.2]

theorem pieces_bind (h : IsChar H f) (Φ : (G → ℂ) → G → ℂ) (a : ∀ x y, Φ (x + y) = Φ x + Φ y) (c : ∀ x, IsChar H x → IsChar H' (Φ x)) :
    pieces H' (Φ f) = (pieces H f).bind fun u => pieces H' (Φ u) :=
  h.map_eq (fun u => pieces H' (Φ u)) fun x y i j => by rw [a, (c x i).pieces_add (c y j)]

theorem pieces_map (h : IsChar H f) (Φ : (G → ℂ) → G → ℂ) (a : ∀ x y, Φ (x + y) = Φ x + Φ y) (c : ∀ x, IsIrr H x → IsIrr H' (Φ x)) :
    pieces H' (Φ f) = (pieces H f).map Φ := by
  rw [h.map_eq Φ fun x y _ _ => a x y]; exact Characters.pieces_sum (Multiset.forall_mem_map_iff.2 fun u m => c u (isIrr_of_mem m))

theorem pieces_twist (h : IsChar H f) (χ : G →* ℂ) : pieces H (⇑χ * f) = (pieces H f).map (⇑χ * ·) := h.pieces_map _ (mul_add _) fun _ i => i.twist χ
theorem pieces_dual (h : IsChar H f) : pieces H (dual f) = (pieces H f).map dual := h.pieces_map _ (fun _ _ => rfl) fun _ => .dual

theorem pieces_conjugate (h : IsChar H f) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : pieces H' (conjugate g f) = (pieces H f).map (conjugate g) :=
  h.pieces_map _ (fun _ _ => rfl) fun _ i => i.conjugate e

theorem mult_dual (h : IsChar H f) : mult H (dual f) (dual u) = mult H f u := by
  rw [mult, h.pieces_dual, Multiset.count_map_eq_count' _ _ (Function.Involutive.injective dual_dual), mult]

theorem mult_twist (h : IsChar H f) (χ : G →* ℂ) : mult H (⇑χ * f) (⇑χ * u) = mult H f u := by
  rw [mult, h.pieces_twist, Multiset.count_map_eq_count' _ _ (Pi.isUnit_iff.2 fun g => (Group.isUnit g).map χ).mul_right_injective, mult]

theorem pieces_mul (h : IsChar H f) (k : IsChar H f') : pieces H (f * f') = (pieces H f).bind fun u => (pieces H f').bind fun v => pieces H (u * v) :=
  (h.pieces_bind (· * f') (add_mul · · _) fun _ i => i.mul k).trans
    (Multiset.bind_congr fun u m => k.pieces_bind (u * ·) (mul_add u) fun _ => (isIrr_of_mem m).isChar.mul)

theorem pieces_restrict (h : IsChar H' f) (l : H ≤ H') : pieces H (unit H * f) = (pieces H' f).bind fun u => pieces H (unit H * u) :=
  h.pieces_bind _ (mul_add _) fun _ i => i.restrict l

theorem pieces_induce [H.FiniteIndex] (h : IsChar H f) (l : H ≤ H') : pieces H' (induce H H' f) = (pieces H f).bind fun u => pieces H' (induce H H' u) :=
  h.pieces_bind _ (fun _ _ => Finset.sum_add_distrib) fun _ i => i.induce l

theorem eigen_eq_bind (h : IsChar H f) (i : σ ∈ H) : eigen f σ = (pieces H f).bind (eigen · σ) := h.map_eq (eigen · σ) fun _ _ a => a.eigen_add i

theorem mem_translates (h : IsChar H f) (m : u ∈ pieces H f) : u ∈ translates H f := ((Characters.mem_pieces_iff h le_rfl).1 m).2

theorem kernel_le_of_mem (h : IsChar H f) (m : u ∈ pieces H f) : kernel f ≤ kernel u :=
  fun _ k => mem_kernel_of_mem_translates (h.mem_translates m) (conj_mem_kernel h.mem_classes k)

end IsChar

theorem pieces_sum {s : Finset X} {f : X → G → ℂ} (h : ∀ i ∈ s, IsChar H (f i)) : pieces H (∑ i ∈ s, f i) = ∑ i ∈ s, pieces H (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ i => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.sum_cons, h.1.pieces_add (.sum h.2), i h.2]

theorem IsChar.pieces_nsmul (h : IsChar H f) (j : ℕ) : pieces H (j • f) = j • pieces H f := by
  simpa only [Finset.sum_const, Finset.card_range] using pieces_sum (s := .range j) fun _ _ => h

theorem pieces_part (P : Finset (G → ℂ)) : pieces H (∑ u ∈ P, mult H f u • u) = (pieces H f).filter (· ∈ P) := by
  convert Characters.pieces_sum (H := H) (s := (pieces H f).filter (· ∈ P)) fun _ m => isIrr_of_mem (Multiset.mem_of_mem_filter m)
  rw [Finset.sum_multiset_count_of_subset _ P fun _ => by simp]
  exact Finset.sum_congr rfl fun u m => by rw [Multiset.count_filter_of_pos m, mult]

variable [Products G]

theorem IsIrr.mult_mul_dual (h : IsIrr H u) (k : IsIrr H v) : mult H (u * dual v) (unit H) = if v = u then 1 else 0 := by
  rw [Products.mult_mul_dual h.isChar k, h.mult_eq]

theorem IsIrr.mult_induce [H.FiniteIndex] (h : IsIrr H u) (k : IsIrr H' v) (l : H ≤ H') : mult H' (induce H H' u) v = mult H (unit H * v) u := by
  have r := k.isChar.restrict l
  rw [Products.mult_induce h.isChar l k, ← Products.mult_mul_dual r h, ← (r.mul h.isChar.dual).mult_dual, dual_unit, mul_right_comm, h.isChar.dual.unit_mul]
  congr 1; ext; simp [dual]

theorem IsIrr.mem_induce [H.FiniteIndex] (h : IsIrr H u) (k : IsIrr H' v) (l : H ≤ H') : v ∈ pieces H' (induce H H' u) ↔ u ∈ pieces H (unit H * v) := by
  rw [← mult_pos, h.mult_induce k l, mult_pos]

omit [Products G] in
theorem IsChar.exists_mem (h : IsChar H f) (n : f 1 ≠ 0) : ∃ u, u ∈ pieces H f :=
  Multiset.exists_mem_of_ne_zero fun e => n (by rw [← h.sum_pieces, e]; rfl)

theorem IsIrr.mem_induce_restrict [H.FiniteIndex] (k : IsIrr H' v) (l : H ≤ H') : v ∈ pieces H' (induce H H' (unit H * v)) := by
  obtain ⟨u, m⟩ := (k.isChar.restrict l).exists_mem (by simpa using k.one_ne_zero)
  rw [(k.isChar.restrict l).pieces_induce l]
  exact Multiset.mem_bind.2 ⟨u, m, ((isIrr_of_mem m).mem_induce k l).2 m⟩

theorem IsIrr.mem_restrict_induce [H.FiniteIndex] (h : IsIrr H u) (l : H ≤ H') : u ∈ pieces H (unit H * induce H H' u) := by
  have i := relIndex_ne_zero H H'
  obtain ⟨v, m⟩ := (h.isChar.induce l).exists_mem (by simpa [induce_apply, card_reps i, i] using h.one_ne_zero)
  rw [(h.isChar.induce l).pieces_restrict l]
  exact Multiset.mem_bind.2 ⟨v, m, (h.mem_induce (isIrr_of_mem m) l).1 m⟩

end
end GaussianFoundations.SlidingFunctions.Systems
