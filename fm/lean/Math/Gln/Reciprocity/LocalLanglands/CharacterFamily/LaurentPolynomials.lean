import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions

open Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace LocalLanglandsTheory.CharacterFamily

def ev (L : Multiset (ℂ × ℤ)) (t : ℂ) : ℂ := (L.map fun a => a.1 * t ^ a.2).sum

theorem ev_fs (L : Multiset (ℂ × ℤ)) : ∃ f : ℤ →₀ ℂ, ∀ g : ℤ → ℂ, (L.map fun a => a.1 * g a.2).sum = f.sum fun m a => a * g m := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, fun g => by simp⟩
  | cons a L ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨Finsupp.single a.2 a.1 + f, fun g => ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finsupp.sum_single_index (zero_mul _),
      Multiset.map_cons, Multiset.sum_cons, hf]
theorem fs_ev (f : ℤ →₀ ℂ) : ∃ L : Multiset (ℂ × ℤ), ∀ g : ℤ → ℂ, (L.map fun a => a.1 * g a.2).sum = f.sum fun m a => a * g m :=
  ⟨f.support.val.map fun m => (f m, m), fun g => by rw [Multiset.map_map]; rfl⟩

theorem ev_add (L L' : Multiset (ℂ × ℤ)) (t : ℂ) : ev (L + L') t = ev L t + ev L' t := by simp [ev]
theorem ev_mul (L L' : Multiset (ℂ × ℤ)) : ∃ N, ∀ t, t ≠ 0 → ev N t = ev L t * ev L' t := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, fun t _ => by simp [ev]⟩
  | cons a L ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨(L'.map fun b => (a.1 * b.1, a.2 + b.2)) + N, fun t ht => ?_⟩
    rw [ev_add, hN t ht]
    simp only [ev, Multiset.map_cons, Multiset.sum_cons, add_mul, Multiset.map_map, Function.comp_def]
    refine congrArg (· + _) ?_
    rw [← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => ?_)
    rw [zpow_add₀ ht]; ring
theorem ev_inv (L : Multiset (ℂ × ℤ)) (t : ℂ) : ev (L.map fun a => (a.1, -a.2)) t = ev L t⁻¹ := by
  simp only [ev, Multiset.map_map, Function.comp_def, _root_.zpow_neg, _root_.inv_zpow]

def LaurentEvaluation (r : ℂ) (F : SU2 → ℂ) (y : ℂ) : Prop := ∃ L, (∀ c t, Diag c t → F c = ev L t) ∧ y = ev L r

variable {r y y' : ℂ} {F F' : SU2 → ℂ}
theorem LaurentEvaluation.uniq (C : St_circle) (h : LaurentEvaluation r F y) (h' : LaurentEvaluation r F y') : y = y' := by
  obtain ⟨L, h1, rfl⟩ := h
  obtain ⟨L', h2, rfl⟩ := h'
  obtain ⟨f, hf⟩ := ev_fs L
  obtain ⟨f', hf'⟩ := ev_fs L'
  have e : f - f' = 0 := by
    have := C.2.2.1 (f - f').support (f - f') fun t ht => by
      obtain ⟨c, hc⟩ := (C.1 t).1 ht
      have e : ((f - f').sum fun m a => a * t ^ m) = 0 := by
        rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), ← hf fun m => t ^ m, ← hf' fun m => t ^ m]
        exact sub_eq_zero.2 ((h1 c t hc).symm.trans (h2 c t hc))
      exact e
    ext m
    by_contra q
    exact q (this m (Finsupp.mem_support_iff.2 q))
  rw [sub_eq_zero] at e
  exact (hf fun m => r ^ m).trans (e ▸ (hf' fun m => r ^ m).symm)
theorem LaurentEvaluation.congr (h : LaurentEvaluation r F y) (e : ∀ c, F' c = F c) : LaurentEvaluation r F' y := by
  rw [funext e]; exact h
theorem LaurentEvaluation.const (r y : ℂ) : LaurentEvaluation r (fun _ => y) y := ⟨{(y, 0)}, fun _ _ _ => by simp [ev], by simp [ev]⟩
theorem LaurentEvaluation.add (h : LaurentEvaluation r F y) (h' : LaurentEvaluation r F' y') : LaurentEvaluation r (fun c => F c + F' c) (y + y') := by
  obtain ⟨L, h1, rfl⟩ := h
  obtain ⟨L', h2, rfl⟩ := h'
  exact ⟨L + L', fun c t hc => by rw [ev_add, ← h1 c t hc, ← h2 c t hc], (ev_add _ _ _).symm⟩
theorem LaurentEvaluation.sum {ι : Type} (s : Finset ι) {G : ι → SU2 → ℂ} {z : ι → ℂ} (h : ∀ i ∈ s, LaurentEvaluation r (G i) (z i)) :
    LaurentEvaluation r (fun c => ∑ i ∈ s, G i c) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using LaurentEvaluation.const r 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem LaurentEvaluation.mul (C : St_circle) (hr : r ≠ 0) (h : LaurentEvaluation r F y) (h' : LaurentEvaluation r F' y') : LaurentEvaluation r (fun c => F c * F' c) (y * y') := by
  obtain ⟨L, h1, rfl⟩ := h
  obtain ⟨L', h2, rfl⟩ := h'
  obtain ⟨N, hN⟩ := ev_mul L L'
  refine ⟨N, fun c t hc => ?_, (hN r hr).symm⟩
  have : ‖t‖ = 1 := (C.1 t).2 ⟨c, hc⟩
  rw [hN t (by rintro rfl; simp at this), ← h1 c t hc, ← h2 c t hc]
theorem diag_inv (C : St_circle) {c : SU2} {t : ℂ} (h : Diag c t) : Diag c⁻¹ t⁻¹ := by
  have n : ‖t‖ = 1 := (C.1 t).2 ⟨c, h⟩
  have t0 : t ≠ 0 := by rintro rfl; simp at n
  obtain ⟨d, hd⟩ := (C.1 t⁻¹).1 (by rw [norm_inv, n, inv_one])
  have e : d * c = 1 := by
    refine Subtype.ext ?_
    show d.val * c.val = 1
    rw [show d.val = _ from hd, show c.val = _ from h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, t0]
  rw [← eq_inv_of_mul_eq_one_left e]; exact hd
theorem LaurentEvaluation.inv (C : St_circle) (h : LaurentEvaluation r F y) : LaurentEvaluation r⁻¹ (fun c => F c⁻¹) y := by
  obtain ⟨L, h1, rfl⟩ := h
  exact ⟨L.map fun a => (a.1, -a.2), fun c t hc => by rw [ev_inv]; exact h1 _ _ (diag_inv C hc), by rw [ev_inv, _root_.inv_inv]⟩

end LocalLanglandsTheory.CharacterFamily
