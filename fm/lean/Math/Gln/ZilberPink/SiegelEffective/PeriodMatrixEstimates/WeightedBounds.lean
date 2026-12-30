import Gln.ZilberPink.SiegelEffective.PeriodMatrixEstimates.SymmetricMatrices

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g M : ℕ} {w w' : SymmetricCoordinateSpace g → ℝ} {f f' : SymmetricCoordinateSpace g → ℂ} {n n' a b c : ℤ} {F F' : SymmetricCoordinateSpace g → Pt g} {v : SymmetricCoordinateSpace g}

namespace SymmetricMatrixEstimates

def Mx (n a b : ℤ) (F : SymmetricCoordinateSpace g → Pt g) : Prop :=
  ∀ i j, Tm (fun v => (nn g : ℝ) ^ n * ((yy v i i ^ 2) ^ a * (yy v j j ^ 2) ^ b)) fun v => F v i j

theorem Mx.T (h : Mx n a b F) : Mx n b a fun v => (F v)ᵀ := fun i j => by
  simpa only [transpose_apply, mul_comm (_ ^ a)] using h j i

variable (tm : TM)
include tm

theorem mono (h : Tm w f) (l : ∀ v ∈ SiegelReducedSet g, w v ≤ w' v) : Tm w' f := ((tm g w w' f f).2.2.1 h).1 l
theorem congr (h : Tm w f) (e : ∀ v ∈ SiegelReducedSet g, f v = f' v) : Tm w f' := ((tm g w w f f').2.2.1 h).2.1 e
theorem add (h : Tm w f) (h' : Tm w' f') : Tm (fun v => w v + w' v) fun v => f v + f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').1
theorem mul (h : Tm w f) (h' : Tm w' f') : Tm (fun v => 2 * (w v * w' v)) fun v => f v * f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').2
theorem const (z : ℂ) : Tm (fun _ : SymmetricCoordinateSpace g => ‖z‖) fun _ => z := (tm g 0 0 0 0).1 z
omit tm in
theorem neg (h : Tm w f) : Tm w fun v => -f v := fun v hv =>
  ⟨(h v hv).1.neg, (norm_neg _).trans_le (h v hv).2.1, fun Δ => by simpa [fderiv_fun_neg] using (h v hv).2.2 Δ⟩
theorem sum {ι : Type} (s : Finset ι) {G : ι → SymmetricCoordinateSpace g → ℂ} (h : ∀ i, Tm w (G i)) :
    Tm (fun v => s.card * w v) fun v => ∑ i ∈ s, G i v := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using const (g := g) tm 0
  | cons i s hi ih => exact congr tm (mono tm (add tm (h i) ih) fun v _ => by
      rw [Finset.card_cons]; push_cast; linarith) fun v _ => by rw [Finset.sum_cons]

theorem Mx.step {κ : ℝ} (hκ : κ ≤ nn g) (h : ∀ i j, Tm (fun v => κ * ((nn g : ℝ) ^ n * ((yy v i i ^ 2) ^ a *
    (yy v j j ^ 2) ^ b))) fun v => F v i j) (l : n + 1 ≤ n' := by norm_num) : Mx n' a b F := fun i j =>
  mono tm (h i j) fun v _ => by
    have := (nn_real g).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (zpow_le_zpow_right₀ (by linarith) l)) (by positivity)
    rw [zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
theorem Mx.le (h : Mx n a b F) (l : n + 1 ≤ n' := by norm_num) : Mx n' a b F :=
  .step tm (κ := 1) (by linarith [(nn_real g).2]) (fun i j => by simpa only [one_mul] using h i j) l
theorem Mx.add (h : Mx n a b F) (h' : Mx n a b F') (l : n + 1 ≤ n' := by norm_num) : Mx n' a b fun v => F v + F' v :=
  .step tm (κ := 2) (by linarith [(nn_real g).2]) (fun i j => mono tm (SymmetricMatrixEstimates.add tm (h i j) (h' i j)) fun _ _ =>
    (two_mul _).ge) l
theorem Mx.sub (h : Mx n a b F) (h' : Mx n a b F') (l : n + 1 ≤ n' := by norm_num) : Mx n' a b fun v => F v - F' v := by
  simpa only [sub_eq_add_neg] using h.add tm (F' := fun v => -F' v) (fun i j => neg (h' i j)) l
theorem Mx.mul {b' m : ℤ} (h : Mx n a b F) (h' : Mx n' b' c F') (l : n + n' + 1 ≤ m := by norm_num)
    (e : b + b' = 0 := by norm_num) : Mx m a c fun v => F v * F' v :=
  .step tm (nn_real g).1 (fun i j => mono tm (sum tm Finset.univ fun k => mono tm (SymmetricMatrixEstimates.mul tm (h i k) (h' k j))
    (w' := fun v => 2 * ((nn g : ℝ) ^ (n + n') * ((yy v i i ^ 2) ^ a * (yy v j j ^ 2) ^ c))) fun v hv => by
      have := (nn_real g).2
      rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity), mul_assoc, ← mul_assoc (_ ^ b),
        ← zpow_add₀ (pow_pos (yy_diag_pos_and_lower_bound hv k).1 2).ne', e, zpow_zero, one_mul]) fun v _ => by
      rw [Finset.card_fin, ← mul_assoc, mul_comm _ (2 : ℝ)]) l
theorem Mx.up (h : Mx n a b F) : Mx (n + 2) a (b + 1) F := fun i j => mono tm (h i j) fun v hv => by
  have := (nn_real g).2
  rw [zpow_add₀ (by positivity), zpow_add_one₀ (pow_pos (yy_diag_pos_and_lower_bound hv j).1 2).ne', ← mul_assoc (_ ^ a), mul_mul_mul_comm]
  exact le_mul_of_one_le_right (by positivity) (yy_diag_pos_and_lower_bound hv j).2
theorem Mx.up' (h : Mx n a b F) : Mx (n + 2) (a + 1) b F := (h.T.up tm).T

end SymmetricMatrixEstimates
end SiegelEffective.P
