import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.Newton
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.Smooth
import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.Grading
import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius

noncomputable section
namespace RamanujanBound.Chern
open Function Variety Variety.Test Polynomial
variable {k : Type} [Field k] {p : ℕ} [CharP k p] [hp : Fact p.Prime] {X Y : Variety k} [X.Projective] [Y.Projective]

theorem line_nsmul (n : ℕ) (g : X.G) : line (n • g) = line g ^ n := by
  induction n with
  | zero => rw [zero_smul, line_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, line_add, ih, pow_succ]

theorem exists_powers (g : X.G) : ∃ P, Powers (line g) P := by
  have (n : ℕ) : toTest ((1 - line g) ^ n) = ((1 - twist g : Module.End ℂ (KGroup X)) ^ n) (toTest 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', sub_mul, one_mul, map_sub, toTest_line_mul, ih]; rfl
  obtain ⟨P, h, -⟩ := exists_pow_polynomial (u := 1 - line g) (d := X.dim + 1) (toTest_injective (by simp [this, one_sub_twist_pow]))
  exact ⟨P, fun n => by simpa using h n⟩

def root (g : X.G) : BundleGrothendieckRing X := (exists_powers g).choose.coeff 1

theorem Powers.root {g : X.G} {P} (h : Powers (line g) P) : P.coeff 1 = root g := by
  rw [Chern.root, eq_of_eval injective_id fun n => (h n).trans ((exists_powers g).choose_spec n).symm]

theorem root_add (g h : X.G) : root (g + h) = root g + root h := by
  obtain ⟨P, a⟩ := exists_powers g
  obtain ⟨Q, b⟩ := exists_powers h
  have c : Powers (line (g + h)) (P * Q) := fun n => by rw [eval_mul, a, b, line_add, mul_pow]
  rw [← c.root, mul_coeff_one, a.root, b.root, a.coeff_zero, b.coeff_zero]; ring

theorem root_zsmul (n : ℤ) (g : X.G) : root (n • g) = n * root g := by
  simpa only [AddMonoidHom.mk'_apply, zsmul_eq_mul] using (AddMonoidHom.mk' (root (X := X)) (root_add (X := X))).map_zsmul n g

variable [(plain X).Smooth]

def Character (a : BundleGrothendieckRing X) (Q : (BundleGrothendieckRing X)[X]) : Prop := ∀ n : ℕ, Q.eval ((p ^ n : ℕ) : BundleGrothendieckRing X) = pull (X.frobenius p n) a

def total (a : BundleGrothendieckRing X) : PowerSeries (BundleGrothendieckRing X) := newton (Classical.epsilon (Character a))

theorem Character.total_eq {a : BundleGrothendieckRing X} {Q} (h : Character a Q) : total a = newton Q :=
  congrArg newton (eq_of_eval (Nat.pow_right_injective hp.out.two_le) fun n => (Classical.epsilon_spec (p := Character a) ⟨Q, h⟩ n).trans (h n).symm)

theorem Character.add {a b : BundleGrothendieckRing X} {P Q} (h : Character a P) (h' : Character b Q) : Character (a + b) (P + Q) := fun n => by
  rw [eval_add, h, h', map_add]

theorem Character.map_eq {a : BundleGrothendieckRing X} {Q P} (h : Character a Q) (f : Map Y X)
    (e : ∀ n, pull (f.comp (Y.frobenius p n)) a = Polynomial.eval ((p ^ n : ℕ) : BundleGrothendieckRing Y) P) : Q.map (pull f).toRingHom = P :=
  eq_of_eval (Nat.pow_right_injective hp.out.two_le) fun n => by rw [← e, eval_natCast_map, h, ← f.frobenius_comm p n, ← pull_comp]; rfl

variable [IsAlgClosed k] [X.Integral]

theorem exists_character (a : BundleGrothendieckRing X) : ∃ Q, Character a Q ∧ Q.natDegree ≤ X.dim := by
  have m : toTest a ∈ ⨆ j, (plain X).codim (1 : Representation ℂ Unit ℂ) j :=
    iSup₂_le_iSup (fun j => X.dim < X.dim + 1 + j) ((plain X).codim (1 : Representation ℂ Unit ℂ) ·)
      (by rw [← Covering.below_eq_iSup, Covering.below_eq_top (lt_add_one _)]; trivial)
  refine Submodule.iSup_induction _ (motive := fun t => ∀ a : BundleGrothendieckRing X, toTest a = t → ∃ Q, Character a Q ∧ Q.natDegree ≤ X.dim) m ?_ ?_ ?_ a rfl
  · rintro j _ m a rfl
    have one : pull (X.frobenius p 1) a = (p ^ j : ℂ) • a := toTest_injective <| by
      rw [toTest_pull, map_smul, ← Module.End.mem_eigenspace_iff.1 m]
      congr 2 <;> ext x <;> first | exact congrArg (x ^ ·) (pow_one p) | exact congrArg (· • x) (pow_one p) | simp [hom, Covering.frobenius]
    refine ⟨monomial j a, fun n => ?_, ?_⟩
    · induction n with
      | zero => exact toTest_injective (by simpa [toTest_pull] using! (Covering.Hom.pull_id (toTest a)).symm)
      | succ n ih =>
        rw [add_comm, frobenius_add, ← pull_comp, one, map_smul, ← ih]
        simp only [eval_monomial, Algebra.smul_def, map_pow, map_natCast, Nat.cast_pow]; ring
    · obtain l | l := le_or_gt j X.dim
      · exact (natDegree_monomial_le a).trans l
      · obtain rfl : a = 0 := toTest_injective ((Covering.codim_le (H := ⊥) (fun _ _ _ => by omega) m).trans (map_zero _).symm)
        simp
  · intro a e
    obtain rfl := toTest_injective (e.trans (map_zero _).symm)
    exact ⟨0, fun _ => by simp, by simp⟩
  · refine toTest_surjective.forall₂.2 fun a b ha hb c e => ?_
    obtain rfl := toTest_injective (e.trans (map_add ..).symm)
    obtain ⟨P, h, d⟩ := ha a rfl
    obtain ⟨Q, h', d'⟩ := hb b rfl
    exact ⟨_, h.add h', natDegree_add_le_of_degree_le d d'⟩

theorem map_total {ι : Type} [Fintype ι] {a : BundleGrothendieckRing X} (f : Map Y X) (g : ι → Y.G)
    (h : ∀ n, pull (f.comp (Y.frobenius p n)) a = ∑ i, line (p ^ n • g i)) : (total a).map (pull f).toRingHom = ofRoots fun i => root (g i) := by
  obtain ⟨Q, c, -⟩ := exists_character a
  choose P hP using fun i => exists_powers (g i)
  rw [c.total_eq, ← newton_map, c.map_eq (P := ∑ i, P i) f fun n => by simp only [h, eval_finsetSum, hP _ _, line_nsmul], newton_sum]
  simp only [(hP _).newton, (hP _).root, ofRoots]

end RamanujanBound.Chern
