import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace FormsAsCovers.Tests.Global
open scoped Matrix.Norms.Operator
variable {n : ℕ} {a b : Matrix (Fin n) (Fin n) ℝ} {g h : GL (Fin n) ℝ} {r : ℝ}

theorem entry_le (a : Matrix (Fin n) (Fin n) ℝ) (i j) : |a i j| ≤ ‖a‖ := by
  rw [Matrix.linfty_opNorm_def]
  exact (Finset.single_le_sum (f := fun j => ‖a i j‖₊) (by simp) (Finset.mem_univ j)).trans (Finset.le_sup (f := fun i => ∑ j, ‖a i j‖₊) (Finset.mem_univ i))

theorem norm_le (p : 0 ≤ r) (h : ∀ i j, |a i j| ≤ r) : ‖a‖ ≤ n * r := by
  lift r to NNReal using p
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun i _ => by simpa using Finset.sum_le_card_nsmul .univ (fun j => ‖a i j‖₊) r fun j _ => h i j

def size (g : GL (Fin n) ℝ) : ℝ := max ‖g.1‖ ‖g⁻¹.1‖

def intCastGL (R : Type*) [CommRing R] : GL (Fin n) ℤ →* GL (Fin n) R := Matrix.GeneralLinearGroup.map (Int.castRingHom R)

theorem norm_mul_sub : ‖a * b - 1‖ ≤ ‖a - 1‖ * ‖b - 1‖ + ‖a - 1‖ + ‖b - 1‖ := by
  grw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by noncomm_ring, norm_add₃_le, norm_mul_le]

variable [NeZero n]

theorem one_le_size (g : GL (Fin n) ℝ) : 1 ≤ size g := by
  have := norm_mul_le g.1 g⁻¹.1
  rw [g.mul_inv, norm_one] at this
  by_contra! h
  obtain ⟨a, b⟩ := max_lt_iff.1 h
  nlinarith [norm_nonneg g.1]

theorem size_pos (g : GL (Fin n) ℝ) : 0 < size g := one_pos.trans_le (one_le_size g)

theorem size_mul : size (g * h) ≤ size g * size h :=
  max_le (norm_mul_le_of_le (le_max_left ..) (le_max_left ..)) (mul_comm (size h) _ ▸ norm_mul_le_of_le (le_max_right ..) (le_max_right ..))

theorem size_le (l : ‖g.1 - 1‖ ≤ 2⁻¹) : size g ≤ 2 := by
  have a := norm_sub_norm_le g.1 1
  have b := norm_sub_norm_le g⁻¹.1 1
  have c := norm_mul_le_of_le (le_refl ‖g⁻¹.1‖) l
  rw [mul_sub, g.inv_mul, mul_one, norm_sub_rev] at c
  rw [norm_one] at a b
  exact max_le (by linarith) (by linarith)

theorem eq_of_near {γ γ' : GL (Fin n) ℤ} (a : ‖(g * intCastGL ℝ γ).1 - 1‖ ≤ 5⁻¹) (b : ‖(g * intCastGL ℝ γ').1 - 1‖ ≤ 5⁻¹) : γ = γ' := by
  have := norm_mul_le_of_le ((le_max_right ..).trans (size_le (a.trans (by norm_num)))) (norm_sub_le_of_le b a)
  rw [sub_sub_sub_cancel_right, mul_sub, Units.inv_mul, ← Units.val_mul, show (g * intCastGL ℝ γ)⁻¹ * (g * intCastGL ℝ γ') = intCastGL ℝ (γ⁻¹ * γ') by simp [mul_assoc],
    ← Units.val_one, ← map_one (intCastGL ℝ)] at this
  refine inv_mul_eq_one.1 (Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 ?_))))
  rw [Int.cast_abs, Int.cast_sub]
  exact ((entry_le _ i j).trans this).trans_lt (by norm_num)

theorem exists_net {G C : Type} [Finite C] (m : G → GL (Fin n) ℝ) (c : G → C) {o : G} (one : m o = 1) {δ : ℝ} (pos : 0 < δ) :
    ∃ (h : ℕ → G) (M : ℕ), (∀ l : ℕ, size (m (h l)) ≤ l + 1) ∧
      ∀ x, ∃ l : ℕ, l + 1 ≤ (2 * size (m x)) ^ M ∧ c (h l) = c x ∧ ‖((m (h l))⁻¹ * m x).1 - 1‖ ≤ δ := by
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (n / δ) one_lt_two
  let M := Nat.card C + (q + 4) * n * n + 1
  have level (j : ℕ) : ∃ e : ℕ → {x // size (m x) ≤ 2 ^ j}, ∀ x : {x // size (m x) ≤ 2 ^ j}, j ≠ 0 →
      ∃ i < (2 ^ M) ^ j, c (e i) = c x ∧ ‖((m (e i))⁻¹ * m x).1 - 1‖ ≤ δ := by
    have : Nonempty {x // size (m x) ≤ 2 ^ j} := ⟨o, by simpa [one, size] using one_le_pow₀ one_le_two⟩
    have bd (x : {x // size (m x) ≤ 2 ^ j}) (a b) := abs_le.1 (((entry_le (m x).1 a b).trans (le_max_left ..)).trans x.2)
    have nn (x : {x // size (m x) ≤ 2 ^ j}) (a b) : 0 ≤ ((m x).1 a b + 2 ^ j) * 2 ^ (j + q) := mul_nonneg (by linarith [(bd x a b).1]) (by positivity)
    let code (x : {x // size (m x) ≤ 2 ^ j}) : C × (Fin n → Fin n → Fin (2 ^ (j + 2 + (j + q)))) :=
      (c x, fun a b => ⟨⌊((m x).1 a b + 2 ^ j) * 2 ^ (j + q)⌋₊, (Nat.floor_lt (nn x a b)).2 (by
        push_cast; rw [pow_add _ (j + 2), pow_add _ j 2]; gcongr; linarith [(bd x a b).2, pow_pos (two_pos (α := ℝ)) j])⟩)
    refine ⟨Function.invFun fun x => (Finite.equivFin _ (code x)).1, fun x z => ⟨_, (Finite.equivFin _ (code x)).2.trans_le ?_, ?_⟩⟩
    · simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
      grw [(Nat.lt_two_pow_self (n := Nat.card C)).le, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero z
      exact Nat.pow_le_pow_right two_pos (Nat.le.intro (k := (Nat.card C + (q + 2) * n * n + 1) * j + 1) (by simp only [M]; ring))
    have e := Function.invFun_eq (f := fun x => (Finite.equivFin _ (code x)).1) ⟨x, rfl⟩
    generalize Function.invFun (fun x => (Finite.equivFin _ (code x)).1) _ = y at e ⊢
    replace e := (Finite.equivFin _).injective (Fin.ext e)
    refine ⟨congrArg Prod.fst e, ?_⟩
    rw [Units.val_mul, ← (m y).inv_mul, ← mul_sub]
    refine (norm_mul_le_of_le ((le_max_right ..).trans y.2) (norm_le (r := 1 / 2 ^ (j + q)) (by positivity) fun a b => ?_)).trans ?_
    · have e : ⌊((m y).1 a b + 2 ^ j) * 2 ^ (j + q)⌋₊ = ⌊((m x).1 a b + 2 ^ j) * 2 ^ (j + q)⌋₊ := congrArg (fun z => (z.2 a b).1) e
      obtain ⟨⟨_, _⟩, _, _⟩ := And.intro ((Nat.floor_eq_iff (nn y a b)).1 e) ((Nat.floor_eq_iff (nn x a b)).1 rfl)
      rw [Matrix.sub_apply, abs_sub_le_iff, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      constructor <;> linarith
    · rw [div_lt_iff₀ pos] at hq; rw [pow_add]; field_simp; linarith
  choose e he using level
  have two : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  refine ⟨fun l => e (Nat.log (2 ^ M) l) (l - (2 ^ M) ^ Nat.log (2 ^ M) l), M + 1, fun l => (e ..).2.trans ?_, fun x => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_left two _).trans (Nat.pow_log_le_add_one ..)
  obtain ⟨j, a, b⟩ := exists_nat_pow_near (one_le_size (m x)) one_lt_two
  obtain ⟨i, l, h⟩ := he (j + 1) ⟨x, b.le⟩ j.succ_ne_zero
  refine ⟨(2 ^ M) ^ (j + 1) + i, ?_, ?_⟩
  · grw [← a, ← pow_succ', pow_succ _ M, pow_right_comm _ _ M]
    have := Nat.le_self_pow j.add_one_ne_zero 2
    norm_cast; nlinarith
  · beta_reduce
    rwa [Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right ..) (by rw [pow_succ _ (j + 1)]; nlinarith), Nat.add_sub_cancel_left]

end FormsAsCovers.Tests.Global
