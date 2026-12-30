import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.ClosedMonomialIdeals

namespace SteinbergForms.Lifting.Scheme

open Exp (order)
open Filling Canonical.Limit
open scoped NNReal NNRat

variable {n m : ℕ} (Y : Scheme n) (P : Fin (m + 1) → Exp n) {d : Weight} (hP : ∀ j, (P j).deg = d) (pos : ∀ k, 0 < d k) {V : Submodule ℚ Y.B}

theorem _root_.SteinbergForms.Lifting.Exp.deg_nnqsmul (t : ℚ≥0) (e : Exp n) : (t • e).deg = t • e.deg := by ext; simp [Exp.deg, Finset.mul_sum]

include hP pos

theorem form_le_powers (j : ℕ) (h : ∀ e : Exp n, e.deg = j • d → j • order P ≤ order (fun _ : Unit => e) → ∀ r ∈ Y.sec ((m + 2) • d), Y.mono e * r ∈ V) :
    Y.form ((j + m + 2) • d) ((j + m + 1) • order P) ≤ V := by
  induction j generalizing V with
  | zero => exact fun s k => by simpa [Y.mono_zero] using h 0 (by ext; simp [Exp.deg]) (by simp) s (Y.form_le _ _ (by rwa [zero_add] at k))
  | succ j ih =>
    intro s k
    have o : order ((j : ℚ≥0) • P ·) = j • order P := by rw [order_smul]; ext; simp
    obtain ⟨t, m, rfl⟩ := Y.generates P ((j : ℚ≥0) • P ·) (w := (j + 1) • d) hP (fun i k => by simpa [Exp.deg_nnqsmul, hP, add_mul] using pos k) s
      (by convert k using 2; exacts [by module, by rw [o]; module])
    refine sum_mem fun i _ => ih (V := V.comap (.mulLeft ℚ (Y.mono (P i)))) (fun e z l r m => ?_) (by convert m i using 2; exacts [by module, by rw [o]; module])
    simpa [Y.mono_add, mul_assoc] using h (P i + e) (by rw [succ_nsmul', ← z, ← hP i]; ext; simp [Exp.deg, Finset.sum_add_distrib])
      (by rw [succ_nsmul', Cox.order_add]; exact add_le_add (fun v => (ciInf_le' _ i).trans ciInf_const.ge) l) r m

theorem form_le_multiples (t : ℚ≥0) (κ : Cox.Loss) (h : ∀ (e : Exp n) w, e.deg + w = t • d → (κ.1 : ℝ≥0) • order (t • P ·) ≤ order (fun _ : Unit => e) →
    ∀ r ∈ Y.sec w, Y.mono e * r ∈ V) : Y.form (t • d) (order (t • P ·)) ≤ V := by
  obtain rfl | p := eq_zero_or_pos t
  · exact fun s k => by simpa [Y.mono_zero] using h 0 _ (by ext; simp [Exp.deg]) (by rw [order_smul]; simp) s (Y.form_le _ _ k)
  obtain ⟨j, l⟩ : ∃ j : ℕ, κ.1 * (j + m + 2 : ℕ) ≤ j := by
    have lt : (κ.1 : ℚ) < 1 := mod_cast Set.mem_Iio.1 κ.2
    exact (exists_nat_ge (κ.1 * (m + 2) / (1 - κ.1) : ℚ)).imp fun j l => by rw [div_le_iff₀ (by linarith)] at l; qify; linarith
  obtain ⟨ε, rfl⟩ : ∃ ε, (j + m + 2 : ℕ) * ε = t := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have p := pos_of_mul_pos_right p zero_le
  refine le_trans ?_ (Y.form_le_powers (ε • P ·) (d := ε • d) (by simp [Exp.deg_nnqsmul, hP]) (fun k => mul_pos p (pos k)) j fun e z o =>
    h e _ (by rw [z]; push_cast; module) (le_trans (fun v => ?_) o))
  · rw [mul_smul _ _ d, Nat.cast_smul_eq_nsmul]
    exact Y.form_anti _ fun v => by simp only [order_smul, Pi.smul_apply]; simp only [smul_eq_mul, nsmul_eq_mul, ← mul_assoc]; push_cast; gcongr; simp
  · simp only [order_smul, Pi.smul_apply]; simp only [smul_eq_mul, nsmul_eq_mul, NNRat.cast_mul, ← mul_assoc]; gcongr; exact_mod_cast l

end SteinbergForms.Lifting.Scheme

namespace SteinbergForms.Filling.Cutting

open GaussianFoundations Maass RankTwoForms Lifting Cox Poles
open Exp (order term)
open scoped NNReal NNRat

variable [SteinbergRankThree.Datum] {n q : ℕ} [NeZero n] [NeZero q] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site}

theorem incidence (C : Cutting q Y Z S) (c : S.Countable) : ∃ N, ∀ ε > 0, ∃ δ : ℚ≥0, 0 < δ ∧ δ < ε ∧ ∀ i (κ : Loss),
    Incidence (Y.cox c).sec (fun D φ => above (Y.cox c).sec D ((κ.1 : ℝ≥0) • φ)) (fun p t a => Y.Low (if Z · = p then t * C.δ else 0) a.1) q N δ i := by
  refine C.cut.incidence.imp fun N h ε p => (h ε p).imp fun δ h => ⟨h.1, h.2.1, fun i κ => ?_⟩
  obtain ⟨x, mem, sum⟩ := h.2.2 i
  obtain ⟨σ, low, sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 sum
  rw [Finsupp.sum_fintype _ _ (by simp), eq_sub_iff_add_eq'] at sum
  obtain ⟨u, eq, -, inv⟩ := C.unit (((N + 1) * δ) • term q i)
  let f : C.scheme.B →+ Y.germs S := (AddMonoidHom.mulRight ⟨_, Y.mem_germs inv⟩).comp (C.φ.codRestrict _ C.germ).toAddMonoidHom
  have sec (e : Exp n) {w r} (d : e.deg + w = ((N + 1) * δ) • (term q i).deg) (m : r ∈ C.scheme.sec w) :
      f (C.scheme.mono e * r) ∈ (Y.cox c).sec (ofExp (((N + 1) * δ) • term q i) - ofExp e) := by
    obtain ⟨v, z, k, -⟩ := C.unit e
    refine Y.mul_mem_sec (a := C.φ _) ((map_mul C.φ ..).symm ▸ Y.mul_mem_sec (z ▸ k) (C.mem_sec m) rfl) inv ?_
    have : Divisor.deg (ofExp (((N + 1) * δ) • term q i)).div = Divisor.deg (ofExp e).div + (w · : _ → ℝ) := by
      ext k; simp only [Pi.add_apply, deg_div, deg_ofExp, Exp.deg_nnqsmul, ← d]; simp
    rw [gap_apply, gap_apply, this, map_add, map_sub]; abel
  have deg (j : Fin n) : (term q j).deg = ![(q : ℚ≥0), 1] := by simpa only [one_smul] using deg_term (q := q) 1 j
  refine ⟨fun k => f (C.scheme.mono (δ • term q k) * x k), (f <| σ ·), fun k => ?_, fun p => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
    refine C.scheme.form_le_multiples (term q) (fun j => (deg j).trans (deg i).symm) (by simp [deg, NeZero.pos])
      (V := (above (Y.cox c).sec _ _).comap (f.toRatLinearMap ∘ₗ .mulLeft ℚ (C.scheme.mono (δ • term q k)))) _ κ (fun e w d o r m => ?_) (mem k)
    have z : (δ • term q k + e).deg + w = ((N + 1) * δ) • (term q i).deg := by
      rw [add_comm (N : ℚ≥0), add_mul, add_smul, ← d, ← add_assoc, one_mul, deg, ← deg_term δ k]; ext; simp [Exp.deg, Finset.sum_add_distrib]
    refine le_above (e := e) ⟨fun l => ?_, o⟩ ?_ <;> rw [sub_sub, ← map_add]
    · simp only [map_sub, Pi.sub_apply, deg_ofExp, Exp.deg_nnqsmul, ← z]; simp
    · simpa only [C.scheme.mono_add, mul_assoc] using! sec _ z m
  · simpa only [C.scheme.mono_zero, one_mul, map_zero, sub_zero] using sec 0 (by ext; simp [Exp.deg]) ((C.cut.isIdeal ..).le _ (low p))
  · simpa only [add_zero] using! (C.mem (low p)).2.mul (Y.low_of_mem (a := 0) (D := ofExp (((N + 1) * δ) • term q i)) (by simpa using inv))
  · rw [← map_sum, ← map_sum, ← map_add, sum]; exact Subtype.ext (u.mul_inv_of_eq eq)

end SteinbergForms.Filling.Cutting
