import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.ValuesAndJets
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open FilledFibreForms
open scoped NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

theorem Divisor.mono_add (l : Fin 2 → Fin n → Wall n) (e f) : mono l (e + f) = mono l e + mono l f := by
  simp only [mono, Pi.add_apply, NNReal.coe_add, Finsupp.single_add, Finset.sum_add_distrib]
@[simp] theorem Divisor.mono_single (l : Fin 2 → Fin n → Wall n) (k i r) : mono l (Pi.single k (Pi.single i r)) = .single (l k i) r := by
  rw [mono, Fintype.sum_eq_single k fun _ h => by simp [h], Fintype.sum_eq_single i fun _ h => by simp [h]]; simp

namespace Frames
variable {Y : Frames n K} {D D' E F : Divisor n} {a : Y.Pt → Bop K}

theorem Acts.acts_power_mul (h : Y.Acts D E a) (t) : Y.Acts D E (pw t * a) := (Acts.const (Bop.on_power ..)).mul h
theorem Acts.act_power_mul (h : Y.Acts D E a) (t) : Y.act D E (pw t * a) = (scalarMap t).comp (Y.act D E a) := by
  rw [(Acts.const (Bop.on_power ..)).act_mul h, Y.act_const _ (Bop.on_power ..), Lin.Map.comp_assoc, h.one_comp, Bop.val_power, diag_scalarMap]

theorem part_eq (e : D' + E = D) : Y.part D E = (Y.act D' D 1).range := by rw [eq_sub_of_add_eq e]; rfl
theorem image_part (h : 0 ≤ E) (k : 0 ≤ F) : (Y.act (D - E) D 1).image (Y.part (D - E) F) = Y.part D (F + E) := by
  rw [part, ← Lin.Map.image_comp, ← (Acts.one (sub_le_self D h)).act_mul (.one (sub_le_self _ k)), one_mul, part_eq (D' := D - E - F) (by abel)]
theorem part_anti (h : 0 ≤ E) (l : E ≤ F) : Y.part D F ≤ Y.part D E := by
  rw [← sub_add_cancel F E, ← image_part h (sub_nonneg.2 l)]; exact Lin.Map.image_mono _ le_top

namespace Vertex
variable (v : Y.Vertex)

include v in
theorem rk_image_one (h : D ≤ E) {X} (l : X ≤ Y.frame D) : rk ((Y.act D E 1).image X) = rk X :=
  (Lin.Map.rk_image_le ..).antisymm (by rw [← v.rk_jet l, ← v.jet_one h, Lin.Map.image_comp]; exact Lin.Map.rk_image_le ..)

theorem lattice_inf_part (h : 0 ≤ E) (e : D' + E = D) : v.lattice D ⊓ sub (Y.part D E) = twist (-v.height E) ((Y.act D' D 1).act (v.lattice D')) := by
  have l : D' ≤ D := e ▸ le_add_of_nonneg_right h
  rw [part_eq e, ← (Acts.one l).image_frame, ← act_sub, inf_comm, ← act_inf_preact, v.preact_one l, act_twist]
  congr 3; simp [← e]

variable {v} {l : Fin 2 → Fin n → Wall n} {k : Fin 2} {e : Fin n → ℝ}

theorem Graded.sup_inf (g : v.Graded l) (p : ∀ i, 0 ≤ e i) {s : Finset (Fin n)} {i} (h : i ∉ s) :
    (s.sup fun j => Y.part D (.single (l k j) (e j))) ⊓ Y.part D (.single (l k i) (e i)) =
      s.sup fun j => Y.part D (.single (l k j) (e j) + .single (l k i) (e i)) := by
  lift e to Fin n → ℝ≥0 using p
  have := g.distrib D (s.image fun j => Pi.single k (Pi.single j (e j))) (Pi.single k (Pi.single i (e i)))
  simp only [Finset.sup_image, Function.comp_def, Divisor.mono_single] at this
  refine this.trans (Finset.sup_congr rfl fun j m => ?_)
  rw [← Divisor.mono_single, ← Divisor.mono_single, ← Divisor.mono_add]
  congr 2; funext x y
  have := ne_of_mem_of_not_mem m h
  by_cases a : x = k <;> by_cases b : y = j <;> simp [a, b, this]

theorem Graded.lattice_inf (g : v.Graded l) (p : ∀ i, 0 ≤ e i) (s : Finset (Fin n)) :
    v.lattice D ⊓ sub (s.sup fun j => Y.part D (.single (l k j) (e j))) = s.sup fun j => v.lattice D ⊓ sub (Y.part D (.single (l k j) (e j))) := by
  lift e to Fin n → ℝ≥0 using p
  simpa only [Finset.sup_image, Function.comp_def, Divisor.mono_single] using g.saturated D (s.image fun j => Pi.single k (Pi.single j (e j)))

open Polynomial in
theorem Graded.frame_eq (g : v.Graded l) (h : ∀ i, (l k i).side = k) (p : ∀ i, 0 ≤ e i) (le : ∑ i, e i ≤ Divisor.deg D k) :
    Y.frame D = Finset.univ.sup fun i => Y.part D (.single (l k i) (e i)) := by
  have := v.neZero
  have q (i) : (0 : Divisor n) ≤ .single (l k i) (e i) := Finsupp.single_nonneg.2 (p i)
  have sup (s : Finset (Fin n)) (D) := Finset.sup_le (s := s) fun i _ => Y.part_le D (q i)
  have key (s : Finset (Fin n)) : ∃ P : ℝ[X], (P ≠ 0 → P.natDegree + s.card < n) ∧ ∀ D, ∑ i ∈ s, e i ≤ Divisor.deg D k →
      rk (Y.frame D) - rk (s.sup fun i => Y.part D (.single (l k i) (e i))) = P.eval (Divisor.deg D k) * max (Divisor.deg D (k + 1)) 0 ^ (n - 1) := by
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨C Y.unit * X ^ (n - 1), fun _ => (natDegree_C_mul_X_pow_le ..).trans_lt (Nat.sub_one_lt this.1), fun D l => ?_⟩
      fin_cases k <;> simp at l <;> simp [Y.rk_frame, Divisor.volume, l] <;> ring
    | cons i s m ih =>
      obtain ⟨P, d, r⟩ := ih
      refine ⟨P - taylor (-e i) P, fun z => ?_, fun D le => ?_⟩
      · have o : P ≠ 0 := by rintro rfl; simp at z
        have := natDegree_lt_natDegree z (degree_sub_lt_left (degree_taylor ..).symm o (leadingCoeff_taylor ..).symm)
        have := d o; rw [Finset.card_cons]; omega
      · rw [Finset.sum_cons] at le
        have a := r D (by linarith [p i])
        have b := r (D - .single (l k i) (e i)) (by simp [h]; linarith)
        have c := rk_sup_add_inf (s.sup fun j => Y.part D (.single (l k j) (e j))) (Y.part D (.single (l k i) (e i)))
        rw [← v.rk_image_one (sub_le_self D (q i)) le_rfl, ← v.rk_image_one (sub_le_self D (q i)) (sup ..), (Acts.one (sub_le_self D (q i))).image_frame,
          Finset.apply_sup_eq_sup_comp _ (Lin.Map.image_sup _) (Lin.Map.image_bot _), ← part] at b
        simp only [Function.comp_def, image_part (q _) (q _)] at b
        rw [g.sup_inf p m] at c
        simp [h] at b
        rw [Finset.sup_cons, sup_comm, eval_sub, taylor_eval, ← sub_eq_add_neg]; linarith
  obtain ⟨P, d, r⟩ := key .univ
  obtain rfl : P = 0 := by simpa using d
  exact (eq_of_le_of_rk_le (sup ..) (by simpa using (r D le).le)).symm

theorem Graded.lattice_eq (g : v.Graded l) (h : ∀ i, (l k i).side = k) (p : ∀ i, 0 ≤ e i) (le : ∑ i, e i ≤ Divisor.deg D k) :
    v.lattice D = Finset.univ.sup fun i => v.lattice D ⊓ sub (Y.part D (.single (l k i) (e i))) := by
  rw [← g.lattice_inf p, ← g.frame_eq h p le, inf_eq_left.2 (v.lattice_le_sub D)]
end Vertex
end Frames

end SteinbergForms.Filling
