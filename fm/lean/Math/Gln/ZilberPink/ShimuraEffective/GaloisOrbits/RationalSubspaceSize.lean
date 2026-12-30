import Gln.ZilberPink.ShimuraEffective.Defs
import Gln.ZilberPink.ShimuraEffective.SizeBounds.SizeCalculus
import Gln.ZilberPink.Shimura.GaloisOrbits.RationalSubspaceSize
import Gln.ZilberPink.SiegelEffective.EffectiveComplexity.RationalMatrixSpaces

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize
open Matrix ShimuraZilberPink.L ShimuraZilberPink.LieLatticeDatum
open MumfordTateComplexity (zq)
open ShimuraEffective (A Big)
variable {n R c : ℕ}

theorem E_A (x : ℕ) : SiegelEffective.E 1 x ≤ A 1 x := by
  have t : ∀ k, SiegelEffective.powerTower k x ≤ ack 4 (x + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 x).le
    | succ k ih =>
      have : 2 ^ SiegelEffective.powerTower k x ≤ 2 ^ ack 4 (x + k) := Nat.pow_le_pow_right two_pos ih
      have := Nat.two_pow_pos (ack 4 (x + k))
      rw [← add_assoc, ack_succ_succ, ack_three, pow_add]
      change 2 ^ SiegelEffective.powerTower k x ≤ 2 ^ ack 4 (x + k) * 8 - 3
      omega
  exact (t x).trans ((ack_mono_right 4 (by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 x).le)
theorem big1 (b : Big R) : Big (A 1 R) := le_trans b (lt_ack_right 6 R).le
theorem lv_ninetyNine_le_A_nine (b : Big R) : (ShimuraEffective.K.sk 0 (big1 b)).lv 99 ≤ A 9 R := by
  have t : ∀ x j, (ack 4)^[j] x ≤ ack 5 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 5 x).le
    | succ j ih => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 4 ih
  have u : ∀ x, Big x → ack 5 (x + 99) ≤ ack 6 (ack 6 x) := fun x h => ack_le_ack (by omega)
    (le_trans (by rw [ack_two]; unfold Big at h; omega) (ack_le_ack (by omega : 2 ≤ 6) (le_refl x)))
  exact ((t _ 99).trans (u _ (big1 b))).trans
    (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) (by omega : 3 ≤ 9) R)
theorem pb2 (p : Polynomial ℕ) (x : ℕ) : p.eval x + 1 ≤ (x + 2) ^ p.eval 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add, pow_add]
    exact le_trans (by nlinarith [Nat.zero_le (p.eval x * q.eval x)]) (Nat.mul_le_mul hp hq)
  | monomial k a =>
    have h : 1 + x ^ k ≤ (x + 2) ^ 2 ^ k := by
      have := Nat.pow_le_pow_left (Nat.le_add_right x 2) k
      have := Nat.pow_pos (n := k) (by omega : 0 < x + 2)
      refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := k)))
      rw [pow_succ, mul_add]
      omega
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, pow_mul', add_comm]
    exact le_trans (by exact_mod_cast one_add_mul_le_pow (a := ((x ^ k : ℕ) : ℤ)) (by omega) a) (Nat.pow_le_pow_left h a)
def CutToSpanSizeExponent (n c : ℕ) : Prop := ∀ (W : RationalSubspace₃ n) X, Cut W X → Spn W ((X + 2) ^ c)
theorem ker_g (g : Big R) (l : n ≤ R) : ∃ c ≤ A 1 R, CutToSpanSizeExponent n c := by
  obtain ⟨c, lc, H⟩ := MumfordTateComplexity.Z.z1n (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc.trans (E_A R), fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : SquareMatrix₁₁ n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (cz s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MumfordTateComplexity.perp _ from fun _ => MumfordTateComplexity.Z.span_tr (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (zq z) (cz s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem CutToSpanSizeExponent.cut (H : CutToSpanSizeExponent n c) (V : RationalSubspace₃ n) (X : ℕ) (h : Spn V X) : Cut V ((X + 2) ^ c) := by
  have m : ∀ w, w ∈ ⨅ x ∈ V, dot x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | cz a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (ind (W := dot w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (cz a ∈ ⨅ x ∈ V, dot x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (ind (W := dot x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : LieLatticeDatum} (s : ShimuraEffective.Small D.L R)
include s
theorem ad_g (a : CoordVector D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * R) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact bd b fun l => s.2 l i j
theorem abs_killingMatrix_entry_le (i j) : |killingFormMatrix D.L ℤ i j| ≤ (D.n * (D.n * (R * R) * 1) : ℕ) := by
  have := bd (f := fun k => ∑ l, D.L.c i k l * D.L.c j l k) (g := fun _ => 1) (b := 1) (fun k => bd (s.2 i k) fun l => s.2 j l k) fun _ => le_rfl
  simp only [mul_one] at this ⊢
  exact this

end ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize
