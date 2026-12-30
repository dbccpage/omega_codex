import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.AmpleDivisors

namespace RamanujanBound.Variety

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {M : X.Mod}

private theorem exists_le_of_step {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℕ) → ℕ) {N : ℕ} (hN : 0 < N) {B : ℕ → ℕ} (hB : Monotone B)
    (H : ∀ j n, f (n + Pi.single j N) ≤ B (∑ j, n j) + f n) : ∃ C, ∀ n, f n ≤ C + (∑ j, n j) * B (∑ j, n j) := by
  refine ⟨(Finset.Iic fun _ : ι => N).sup f, fun n => ?_⟩
  induction e : ∑ j, n j using Nat.strong_induction_on generalizing n with | _ r ih
  by_cases! l : ∀ j, n j ≤ N
  · exact le_add_right (Finset.le_sup (Finset.mem_Iic.2 l))
  obtain ⟨j, l⟩ := l
  obtain ⟨m, rfl⟩ : ∃ m, n = m + Pi.single j N := ⟨n - Pi.single j N, funext fun i => by
    obtain rfl | ne := eq_or_ne i j
    · simp [l.le]
    · simp [ne]⟩
  have lt : ∑ j, m j < r := by simpa [← e, Finset.sum_add_distrib]
  nlinarith [H j m, ih _ lt m rfl, hB lt.le, Nat.mul_le_mul (Nat.succ_le_of_lt lt) (hB lt.le)]

theorem Coherent.exists_h_sub_sum_le (hM : X.Coherent M) {ι : Type} [Fintype ι] {h : ι → X.G} (hh : ∀ j, X.Ample (h j)) (i : ℕ) (g : X.G) :
    ∃ C : ℕ, ∀ n : ι → ℕ, M.h i (g - ∑ j, n j • h j) ≤ C * (∑ j, n j + 1) ^ i := by
  classical
  induction i using Nat.strong_induction_on generalizing M g with | _ i ih
  obtain ⟨N, hN, H⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j => hM.eventually_shortExact_mul (hh j))).exists
  choose t ht E using H
  have e (j) (n : ι → ℕ) : g - ∑ l, (n + Pi.single j N : ι → ℕ) l • h l = g - (t j).deg - ∑ l, n l • h l := by
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ht]; abel
  have e' (a b : X.G) : g - a - b + a = g - b := by abel
  obtain _ | i := i
  · simpa using exists_le_of_step (fun n => M.h 0 (g - ∑ j, n j • h j)) hN (monotone_const (c := 0)) fun j n => by
      simpa only [e, e', Mod.h_twist, zero_add] using (E j).h_le₀ hM (g - (t j).deg - ∑ l, n l • h l)
  choose C hC using fun j => ih i i.lt_succ_self (M := Mod.coker (M.mul (t j))) (hM.quot _) (g - (t j).deg)
  obtain ⟨B, hB⟩ := Finite.exists_le C
  obtain ⟨A, hA⟩ := exists_le_of_step (fun n => M.h (i + 1) (g - ∑ j, n j • h j)) hN (B := fun r => B * (r + 1) ^ i)
    (fun _ _ _ => by dsimp only; gcongr) fun j n => by
      simp only [e]
      grw [(E j).h_le₁ hM, hC, hB j, Mod.h_twist, e']
  refine ⟨A + B, fun n => (hA n).trans ?_⟩
  rw [add_mul]
  exact add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (by rw [pow_succ]; nlinarith [Nat.zero_le (B * (∑ j, n j + 1) ^ i)])

theorem Coherent.exists_h_sub_le (hM : X.Coherent M) {h : X.G} (hh : X.Ample h) (i : ℕ) (g : X.G) :
    ∃ C : ℕ, ∀ n : ℕ, M.h i (g - n • h) ≤ C * (n + 1) ^ i :=
  (hM.exists_h_sub_sum_le (fun _ : Unit => hh) i g).imp fun _ H n => by simpa using H fun _ => n

end RamanujanBound.Variety
