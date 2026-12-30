import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.SiteProjections

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Function
open scoped symmDiff
variable {L : Lin} [Ranked L] {ι S : Type} [DecidableEq S] [Fintype ι] [Fintype S]

def exchanges (A : Finset S) : Equiv.Perm ((S → ι) × (S → ι)) :=
  Involutive.toPerm (fun p => (A.piecewise p.2 p.1, A.piecewise p.1 p.2)) fun _ => by simp [Finset.piecewise_same]

def turn (A : Finset S) (Y : GaussianFoundations.Flag (L.Sub ((S → ι) × (S → ι)))) := Y.map (relabel (exchanges A))

variable (A B : Finset S) (Y Z : GaussianFoundations.Flag (L.Sub ((S → ι) × (S → ι))))

theorem mem_turn {t x} : x ∈ turn A Y t ↔ (fun p => x (A.piecewise p.2 p.1, A.piecewise p.1 p.2)) ∈ Y t := mem_reindex

@[simp] theorem turn_empty : turn ∅ Y = Y := by ext; simp [mem_turn]

theorem turn_turn : turn A (turn B Y) = turn (A ∆ B) Y := by
  ext t x; simp only [mem_turn]; congr! 4 <;> ext <;> grind [Finset.piecewise, Finset.mem_symmDiff]

theorem d2_turn : d2 (turn A Y) (turn A Z) = d2 Y Z := (isEmb_relabel _).d2 ..

theorem d2_turn_le : d2 Y (turn A Y) ≤ 2 * d2 Y Z + d2 Z (turn A Z) := by
  linarith [d2_triangle Y Z (turn A Y), d2_triangle Z (turn A Z) (turn A Y), d2_turn A Z Y, d2_comm Y Z]

theorem d2_turn_le_sum : d2 Y (turn A Y) ^ 2 ≤ ∑ s ∈ A, d2 Y (turn {s} Y) ^ 2 := by
  induction A using Finset.induction with
  | empty => simp
  | insert s A n ih =>
    have e A B : d2 (turn A Y) (turn B Y) = d2 Y (turn (A ∆ B) Y) := by rw [← d2_turn A]; simp [turn_turn]
    have := quadrilateral Y (turn {s} Y) (turn ({s} ∆ A) Y) (turn A Y)
    simp only [e, symmDiff_symmDiff_cancel_left, symmDiff_symmDiff_cancel_right, d2_comm _ Y] at this
    rw [Finset.sum_insert n, show insert s A = {s} ∆ A by grind [Finset.mem_symmDiff]]; linarith

variable [Nonempty ι]

theorem Plain.turn_eq {s : S} {y : GaussianFoundations.Flag (L.Sub (S → ι))} (h : Plain s y) : turn {s} (y.map (repeats _)) = y.map (repeats _) := by
  refine (eq_of_le_of_mean_le (le_def.2 fun t x m => (mem_turn ..).2 (mem_right.2 fun u => ?_)) ((isEmb_relabel _).mean _).le).symm
  have : (fun p => x (update u s p.1, p.2)) ∈ expose s y t := by rw [h.expose_eq]; exact mem_right.2 fun j => mem_right.1 m (update u s j)
  simpa [Finset.piecewise_singleton] using (mem_expose ..).1 this (u s)

theorem displacement_le [Complete L] (y z : GaussianFoundations.Flag (L.Sub (S → ι))) :
    Nat.card (S → ι) * displacement y unimodular_swap ^ 2 ≤ 8 * d2 y z ^ 2 + 8 * ∑ s, defect s z := by
  have p : (0 : ℝ) < Nat.card (S → ι) := mod_cast Nat.card_pos
  have e : (y.map (repeats _)).map unimodular_swap.map = turn .univ (y.map (repeats _)) := by
    ext1 t; refine (reindex_eq_map (.prodComm _ _) _).symm.trans ?_; ext; simp [mem_turn]
  have a := pow_le_pow_left₀ (d2_nonneg ..) (d2_turn_le .univ (y.map (repeats _)) (z.map (repeats _))) 2 |>.trans add_sq_le
  have b := (d2_turn_le_sum .univ (z.map (repeats _))).trans (Finset.sum_le_sum fun s _ =>
    pow_le_pow_left₀ (d2_nonneg ..) (d2_turn_le _ _ ((project s z).map (repeats _))) 2)
  simp only [(plain_project _ _).turn_eq, d2_self, add_zero, mul_pow, d2_repeats, ← Finset.mul_sum] at a b
  rw [displacement, e, Nat.card_prod, Nat.cast_mul, Real.sqrt_mul_self p.le]
  unfold defect; field_simp; linarith

end Maass.HardSubspace₂.Copies
