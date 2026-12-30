import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic

namespace RamanujanBound.Hilbert
open Filter Finset Function
noncomputable section

variable {G : Type} [AddCommGroup G] {P Q f : G → ℝ} {g h : G} {m n : ℕ}

variable (G) in
def shifts : AddMonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ (G → ℝ) := AddMonoidAlgebra.lift _ _ _
  { toFun g := LinearMap.funLeft ℝ ℝ (· + g.toAdd)
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp [add_assoc] }

def diff (g : G) : AddMonoidAlgebra ℝ G := .single g 1 - 1

@[simp] theorem shifts_single (g : G) : shifts G (.single g 1) P = fun a => P (a + g) := by ext; simp [shifts]
@[simp] theorem shifts_diff : shifts G (diff g) P = fwdDiff g P := by ext; simp [diff, fwdDiff]
theorem foldr_eq (l : List G) : l.foldr fwdDiff P = shifts G (l.map diff).prod P := by induction l <;> simp [*]
theorem iterate_eq : (fwdDiff g)^[n] P = shifts G (diff g ^ n) P := by induction n <;> simp [-iterate_succ, iterate_succ_apply', pow_succ', *]

theorem shifts_comm (a b) : shifts G a (shifts G b P) = shifts G b (shifts G a P) := by
  simpa using congr(shifts G $(mul_comm a b) P)

theorem iterate_of_le (z : (fwdDiff h)^[m] P = 0) (l : m ≤ n) : (fwdDiff h)^[n] P = 0 := by
  rw [← Nat.sub_add_cancel l, iterate_add_apply, z, iterate_eq, map_zero]

theorem eq_of_ray (p : (fwdDiff h)^[m] P = 0) (q : (fwdDiff h)^[n] Q = 0) (e : ∀ᶠ j : ℕ in atTop, P (g + j • h) = Q (g + j • h)) : P g = Q g := by
  have k n (P : G → ℝ) (z : (fwdDiff h)^[n] P = 0) (N : ℕ) (e : ∀ j ≥ N, P (g + j • h) = 0) (j : ℕ) : P (g + j • h) = 0 := by
    induction n generalizing P j with
    | zero => exact congrFun z _
    | succ n ih =>
      have d (j : ℕ) : fwdDiff h P (g + j • h) = P (g + (j + 1) • h) - P (g + j • h) := by rw [succ_nsmul, ← add_assoc]; rfl
      have c (i : ℕ) : P (g + (j + i) • h) = P (g + j • h) := by
        induction i with
        | zero => rfl
        | succ i c => rw [← c, ← sub_eq_zero, ← add_assoc, ← d, ih _ z fun j l => by rw [d, e _ l, e _ (Nat.le_succ_of_le l), sub_self]]
      rw [← c N, e _ (Nat.le_add_left ..)]
  obtain ⟨N, e⟩ := eventually_atTop.1 e
  simpa [sub_eq_zero] using k (m + n) (P - Q) (by
    rw [iterate_eq, map_sub, ← iterate_eq, ← iterate_eq, iterate_of_le p (by omega), iterate_of_le q (by omega), sub_self]) N (by simpa [sub_eq_zero]) 0

def OnRays (h : G) (P f : G → ℝ) : Prop := ∀ g, ∀ᶠ n : ℕ in atTop, P (g + n • h) = f (g + n • h)

theorem OnRays.iterate (e : OnRays h P f) (d : G) (n : ℕ) : OnRays h ((fwdDiff d)^[n] P) ((fwdDiff d)^[n] f) := by
  induction n generalizing P f with
  | zero => exact e
  | succ n ih => exact ih fun g => by filter_upwards [e g, e (g + d)] with j a b; simp only [fwdDiff, add_right_comm _ _ d, a, b]

theorem exists_onRays (e : OnRays h ((fwdDiff h)^[n] f) 0) : ∃ P, (fwdDiff h)^[n] P = 0 ∧ OnRays h P f := by
  induction n generalizing f with
  | zero => exact ⟨0, rfl, fun g => (e g).mono fun _ => .symm⟩
  | succ n ih =>
    obtain ⟨Q, z, q⟩ := ih e
    have c g : ∃ c, ∀ᶠ j : ℕ in atTop, c + ∑ i ∈ range j, Q (g + i • h) = f (g + j • h) := by
      obtain ⟨N, q⟩ := eventually_atTop.1 (q g)
      refine ⟨_, eventually_atTop.2 ⟨N, Nat.le_induction (sub_add_cancel ..) fun j l e => ?_⟩⟩
      rw [sum_range_succ, ← add_assoc, e, q j l]; simp [fwdDiff, succ_nsmul, add_assoc]
    choose P c using c
    obtain rfl : fwdDiff h P = Q := funext fun g => by
      obtain ⟨j, a, b⟩ := (((tendsto_add_atTop_nat 1).eventually (c g)).and (c (g + h))).exists
      simp only [sum_range_succ', succ_nsmul', ← add_assoc, zero_smul, add_zero] at a
      unfold fwdDiff; linarith
    refine ⟨P, z, fun g => (c g).mono fun j e => ?_⟩
    simp only [← e, fwdDiff, add_assoc, ← succ_nsmul, sum_range_sub fun i => P (g + i • h)]; simp

theorem polynomial_of_directions [AddGroup.FG G] (H : ∀ g : G, ∃ a b n, g = a - b ∧ (fwdDiff a)^[n] P = 0 ∧ (fwdDiff b)^[n] P = 0) :
    ∃ r, ∀ l : List G, r ≤ l.length → l.foldr fwdDiff P = 0 := by
  classical
  let I : Ideal (AddMonoidAlgebra ℝ G) :=
    { carrier := {a | shifts G a P = 0}, zero_mem' := by simp, add_mem' := by simp +contextual, smul_mem' := by simp +contextual }
  let S (J : Ideal (AddMonoidAlgebra ℝ G)) : AddSubgroup G := .ofSub {g | diff g ∈ J} ⟨0, by simp [diff, AddMonoidAlgebra.one_def]⟩ fun a x b y => by
    convert! J.sub_mem x (J.mul_mem_left (.single (a + -b) 1) y) using 1
    simp [diff, mul_sub]
  obtain ⟨t, top⟩ := ‹AddGroup.FG G›.out
  obtain ⟨r, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := .span (t.image diff)) (J := I) (Ideal.span_le.2 fun _ m => by
    obtain ⟨g, _, rfl⟩ := mem_image.1 m
    obtain ⟨a, b, n, rfl, x, y⟩ := H g
    exact (S I.radical).sub_mem ⟨n, iterate_eq.symm.trans x⟩ ⟨n, iterate_eq.symm.trans y⟩) ⟨_, rfl⟩
  have m g : g ∈ S (.span (t.image diff)) := (AddSubgroup.closure_le _).2 (fun _ m => Ideal.subset_span (mem_image_of_mem diff m)) (top.ge trivial)
  refine ⟨r, fun l c => (foldr_eq l).trans (le (Ideal.pow_le_pow_right c ?_))⟩
  clear c
  induction l with
  | nil => simp
  | cons g l ih => rw [List.length_cons, pow_succ']; exact Ideal.mul_mem_mul (m g) ih

theorem abs_le_of_iterate {c : ℝ} (z : (fwdDiff h)^[n] P g = 0) (hc : 0 ≤ c) (b : ∀ j < n, |P (g + (j + 1) • h)| ≤ c) : |P g| ≤ 2 ^ n * c := by
  rw [fwdDiff_iter_eq_sum_shift, sum_range_succ'] at z
  have e := congrArg abs (eq_neg_of_add_eq_zero_right z)
  rw [abs_neg] at e
  refine le_trans (by simp) (e.trans_le ((abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun j => n.choose (j + 1) * c) fun j m => ?_).trans ?_)))
  · simpa using mul_le_mul_of_nonneg_left (b j (mem_range.1 m)) (n.choose (j + 1)).cast_nonneg
  · rw [← sum_mul]; gcongr; norm_cast; rw [← Nat.sum_range_choose, sum_range_succ']; omega

end
end RamanujanBound.Hilbert
