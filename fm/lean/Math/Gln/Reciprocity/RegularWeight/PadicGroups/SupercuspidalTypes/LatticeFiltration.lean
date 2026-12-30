import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.IrreducibleMatrix
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.HighestWeightFunctions
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.InterleavedLatticeChain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
variable {F : Type} [Field F] [NumberField F] (w : Pl F) (n : ℕ)

def pos (a : Fin (2 * n)) : ℕ := if a.val < n then 2 * a.val else 2 * (a.val - n) + 1
def nxt (a : Fin (2 * n)) : Fin (2 * n) :=
  if h : a.val < n then ⟨n + a.val, by omega⟩
  else if h' : a.val - n + 1 < n then ⟨a.val - n + 1, by omega⟩ else ⟨0, by omega⟩
def InP (r : ℤ) (x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : Prop :=
  ∀ a b, ∀ m : ℤ, 2 * (n : ℤ) * (m - 1) < r + pos n a - pos n b → Valued.v (x a b) ≤ WithZero.exp (-m)
def URs (x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : Prop :=
  ∀ a b : Fin (2 * n), ¬ (a.val < n ∧ n ≤ b.val) → x a b = 0
def IsSiegelBlockTriangular (x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : Prop :=
  ∀ a b : Fin (2 * n), b.val < n → n ≤ a.val → x a b = 0
def IsSiegelBlockDiagonal (x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : Prop :=
  ∀ a b : Fin (2 * n), ¬ (a.val < n ↔ b.val < n) → x a b = 0
def PrincipalUnitFiltration (r : ℤ) : Subgroup (GLv (Fin (2 * n)) w) := Subgroup.closure {g | InP w n r (g.val - 1)}
def UpperBlockRadicalPower (r : ℤ) : AddSubgroup (Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) :=
  AddSubgroup.closure {x | InP w n r x ∧ URs w n x}
def phi (D : ℕ) (x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : Fv F w :=
  ∑ a : Fin (2 * n), (SymplecticTransfer.unif w : Fv F w)⁻¹ ^ (D + if a.val + 1 = 2 * n then 1 else 0) * x a (nxt n a)
def IsAdditiveRetraction (p k : ℕ) (s : Fv F w → ZMod (p ^ k)) : Prop :=
  (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → s (x + y) = s x + s y) ∧ (∀ x, ‖x‖ ≤ ‖(p : Fv F w)‖ ^ k → s x = 0) ∧ s 1 = 1
def sF (p k : ℕ) : Fv F w → ZMod (p ^ k) := Classical.epsilon (IsAdditiveRetraction w p k)
def UniformizerDepth (p k r₀ : ℕ) : ℕ :=
  r₀ + 1 + Classical.epsilon (fun K : ℕ => ‖(SymplecticTransfer.unif w : Fv F w)‖ ^ K ≤ ‖(p : Fv F w)‖ ^ k)
def rr (p k r₀ : ℕ) : ℤ := 2 * n * UniformizerDepth w p k r₀ + 1
def typeCharacterExponent (p k D : ℕ) (g : GLv (Fin (2 * n)) w) : ZMod (p ^ k) := sF w p k (phi w n D (g.val - 1))

end AutomorphicCohomology.InterleavedLatticeChain
end
end
section
open NumberField Matrix WithZero
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.RadicalPowerMonotonicity
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}

theorem pos_lt (a : Fin (2 * n)) : pos n a < 2 * n := by
  have := a.isLt; unfold pos; split_ifs <;> omega

theorem memLattice_mono {r r' : ℤ} (h : r' ≤ r) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) :
    InP w n r' x := fun a b m hm => hx a b m (by linarith)

theorem memLattice_zero (r : ℤ) : InP w n r (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) := fun a b m _ => by
  simp

theorem memLattice_add {r : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) (hy : InP w n r y) :
    InP w n r (x + y) := fun a b m hm => by
  rw [Matrix.add_apply]; exact Valuation.map_add_le _ (hx a b m hm) (hy a b m hm)

theorem memLattice_neg {r : ℤ} {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) :
    InP w n r (-x) := fun a b m hm => by
  rw [Matrix.neg_apply, Valuation.map_neg]; exact hx a b m hm

theorem memLattice_sub {r : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) (hy : InP w n r y) :
    InP w n r (x - y) := by
  rw [sub_eq_add_neg]; exact memLattice_add hx (memLattice_neg hy)

theorem memLattice_of_entries {r : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x)
    (h : ∀ a b, y a b = x a b ∨ y a b = 0) : InP w n r y := fun a b m hm => by
  rcases h a b with e | e
  · rw [e]; exact hx a b m hm
  · rw [e]; simp

theorem ceil_aux (N X : ℤ) (hN : 0 < N) : N * ((X + N - 1) / N - 1) < X ∧ X ≤ N * ((X + N - 1) / N) := by
  have e1 := Int.ediv_mul_le (X + N - 1) hN.ne'
  have e2 := Int.lt_ediv_add_one_mul_self (X + N - 1) hN
  set q := (X + N - 1) / N
  constructor <;> nlinarith

theorem memLattice_mul {r s : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) (hy : InP w n s y) :
    InP w n (r + s) (x * y) := fun a b m hm => by
  have hN : (0 : ℤ) < 2 * (n : ℤ) := by have := a.pos; omega
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun c _ => ?_
  obtain ⟨h1, h1'⟩ := ceil_aux (2 * (n : ℤ)) (r + pos n a - pos n c) hN
  obtain ⟨h2, h2'⟩ := ceil_aux (2 * (n : ℤ)) (s + pos n c - pos n b) hN
  set m1 := (r + (pos n a : ℤ) - pos n c + 2 * n - 1) / (2 * n)
  set m2 := (s + (pos n c : ℤ) - pos n b + 2 * n - 1) / (2 * n)
  have hm12 : m ≤ m1 + m2 := by
    by_contra hc
    have : 2 * (n : ℤ) * (m1 + m2) ≤ 2 * n * (m - 1) := mul_le_mul_of_nonneg_left (by omega) hN.le
    linarith
  rw [Valuation.map_mul]
  calc Valued.v (x a c) * Valued.v (y c b) ≤ exp (-m1) * exp (-m2) :=
        mul_le_mul' (hx a c m1 h1) (hy c b m2 h2)
    _ = exp (-(m1 + m2)) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-m) := exp_le_exp.2 (by omega)

theorem exists_memLattice (x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : ∃ t : ℤ, InP w n t x := by
  have hB : ∀ a b, ∃ B : ℤ, Valued.v (x a b) ≤ exp B := fun a b => by
    by_cases h : x a b = 0
    · exact ⟨0, by simp [h]⟩
    · exact ⟨log (Valued.v (x a b)), (exp_log ((Valuation.ne_zero_iff _).2 h)).ge⟩
  choose f hf using hB
  obtain ⟨B, hB⟩ := (Set.finite_range (fun q : Fin (2 * n) × Fin (2 * n) => f q.1 q.2)).bddAbove
  refine ⟨-2 * n * B - 2 * n, fun a b m hm => ?_⟩
  have hfB : f a b ≤ B := hB ⟨(a, b), rfl⟩
  have hN : (0 : ℤ) < 2 * (n : ℤ) := by have := a.pos; omega
  have ha : (pos n a : ℤ) < 2 * n := by exact_mod_cast pos_lt a
  have hmB : m ≤ -B := by
    by_contra hc
    have : 0 ≤ 2 * (n : ℤ) * (m - 1 + B) := mul_nonneg hN.le (by omega)
    nlinarith
  exact (hf a b).trans (exp_le_exp.2 (by omega))

theorem memLattice_of_one_add_inv {r : ℤ} (hr : 1 ≤ r) {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x)
    (hyx : (1 + y) * (1 + x) = 1) : InP w n r y := by
  have ey : y = -x - y * x := by
    calc y = (1 + y) * (1 + x) - 1 - x - y * x := by noncomm_ring
      _ = -x - y * x := by rw [hyx]; abel
  obtain ⟨t, ht⟩ := exists_memLattice y
  have key : ∀ j : ℕ, InP w n (min r (t + j * r)) y := by
    intro j
    induction j with
    | zero => exact memLattice_mono (by simp) ht
    | succ j ih =>
      rw [ey]
      refine memLattice_sub (memLattice_mono (min_le_left _ _) (memLattice_neg hx)) (memLattice_mono ?_ (memLattice_mul ih hx))
      rcases min_cases r (t + j * r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (le_of_eq (by push_cast; ring))
  have hj : r ≤ t + ((r - t).toNat : ℕ) * r := by
    have h1 : (r - t) ≤ ((r - t).toNat : ℤ) := Int.self_le_toNat _
    have h2 : (0 : ℤ) ≤ ((r - t).toNat : ℤ) := by positivity
    nlinarith
  exact memLattice_mono (le_min le_rfl hj) (key _)

theorem v_le_iff (x : Fv F w) (m : ℕ) : Valued.v x ≤ exp (-(m : ℤ)) ↔ ‖x‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := by
  by_cases h : x = 0
  · simp only [h, map_zero, zero_le, norm_zero, true_iff]
    exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) m
  set L := log (Valued.v x)
  have e : Valued.v x = exp L := (exp_log ((Valuation.ne_zero_iff _).2 h)).symm
  have hn : ‖x‖ = SymplecticTransfer.qv w ^ L := SymplecticTransfer.norm_of_val w e
  rw [e, hn, exp_le_exp, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w)]

end AutomorphicCohomology.RadicalPowerMonotonicity
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.InterleavedPositionInequalities
open AutomorphicCohomology.InterleavedLatticeChain
variable {n : ℕ}

theorem pos_lt (a : Fin (2 * n)) : pos n a < 2 * n := by
  have := a.isLt; unfold pos; split <;> omega
theorem pos_inj {a b : Fin (2 * n)} (h : pos n a = pos n b) : a = b := by
  unfold pos at h; apply Fin.ext; split_ifs at h <;> omega
theorem val_succ_eq_iff_pos_succ_eq (a : Fin (2 * n)) : a.val + 1 = 2 * n ↔ pos n a + 1 = 2 * n := by
  have := a.isLt; unfold pos; split <;> omega
theorem pos_nxt_eq_ite (a : Fin (2 * n)) :
    pos n (nxt n a) = if pos n a + 1 = 2 * n then 0 else pos n a + 1 := by
  have := a.isLt
  unfold nxt
  unfold pos
  split_ifs <;> (try dsimp only at *) <;> omega
theorem next_ne_self (hn : 0 < n) (a : Fin (2 * n)) : nxt n a ≠ a := by
  intro e
  have h := pos_nxt_eq_ite a
  rw [e] at h
  have := pos_lt a
  split_ifs at h <;> omega
theorem pos_iter (a : Fin (2 * n)) (k : ℕ) : pos n ((nxt n)^[k] a) = (pos n a + k) % (2 * n) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (pos_lt a)]
  | succ k ih =>
    have := pos_lt a
    have h2 : 0 < 2 * n := by omega
    have key : (pos n a + (k + 1)) % (2 * n) = ((pos n a + k) % (2 * n) + 1) % (2 * n) := by
      rw [← Nat.add_assoc, Nat.add_mod (pos n a + k) 1, Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
    rw [Function.iterate_succ_apply', pos_nxt_eq_ite, ih, key]
    have hl := Nat.mod_lt (pos n a + k) h2
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (show (pos n a + k) % (2 * n) + 1 < 2 * n by omega)).symm
theorem cyc (s : Fin (2 * n) → Prop) (h1 : ∃ a, s a) (h2 : ∃ b, ¬ s b) : ∃ a, s a ∧ ¬ s (nxt n a) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  by_contra hc
  push Not at hc
  have all : ∀ k, s ((nxt n)^[k] a) := fun k => by
    induction k with
    | zero => exact ha
    | succ k ih => rw [Function.iterate_succ_apply']; exact hc _ ih
  have := pos_lt a
  have := pos_lt b
  have e : (nxt n)^[pos n b + 2 * n - pos n a] a = b := by
    apply pos_inj
    rw [pos_iter, show pos n a + (pos n b + 2 * n - pos n a) = pos n b + 2 * n * 1 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pos_lt b)]
  exact hb (e ▸ all _)

theorem key_C (a α : Fin (2 * n)) (ha : a ≠ α) :
    ((if a.val + 1 = 2 * n then 1 else 0 : ℕ) : ℤ) - (if pos n α < pos n a then 1 else 0) -
      (if pos n (nxt n a) < pos n (nxt n α) then 1 else 0) < ((if α.val + 1 = 2 * n then 1 else 0 : ℕ) : ℤ) := by
  have h1 := pos_nxt_eq_ite a
  have h2 := pos_nxt_eq_ite α
  have h3 := val_succ_eq_iff_pos_succ_eq a
  have h4 := val_succ_eq_iff_pos_succ_eq α
  have h5 := pos_lt a
  have h6 := pos_lt α
  have h7 : pos n a ≠ pos n α := fun e => ha (pos_inj e)
  split_ifs at h1 h2 ⊢ <;> push_cast <;> omega
theorem key_P (a b α : Fin (2 * n)) (m D : ℤ)
    (h : 2 * (n : ℤ) * (m - 1) < 2 * (n : ℤ) * D + 1 + (pos n a : ℤ) - (pos n b : ℤ)) :
    m ≤ D + ((if α.val + 1 = 2 * n then 1 else 0 : ℕ) : ℤ) + (if pos n α < pos n a then 1 else 0) +
      (if pos n b < pos n (nxt n α) then 1 else 0) := by
  have h1 := pos_nxt_eq_ite α
  have h4 := val_succ_eq_iff_pos_succ_eq α
  have h5 := pos_lt a
  have h6 := pos_lt b
  have h7 := pos_lt α
  have hk : m - 1 - D ≤ 0 := by
    by_contra hc
    have : 2 * (n : ℤ) * (m - 1) ≥ 2 * (n : ℤ) * (D + 1) := by
      have : (0 : ℤ) ≤ 2 * n := by positivity
      nlinarith
    have : 2 * (n : ℤ) * (D + 1) = 2 * n * D + 2 * n := by ring
    omega
  rcases lt_or_eq_of_le hk with hk | hk
  · split_ifs <;> push_cast <;> omega
  · have e : m - 1 = D := by omega
    rw [e] at h
    split_ifs at h1 ⊢ <;> push_cast <;> omega

end AutomorphicCohomology.InterleavedPositionInequalities
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ResidueRetraction
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain
variable {F : Type} [Field F] [NumberField F] (w : Pl F)

theorem sRet_ex (p k : ℕ) (hp : p.Prime) (h : ‖(p : Fv F w)‖ < 1) : ∃ s, IsAdditiveRetraction w p k s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ => 0, fun _ _ _ _ => (add_zero 0).symm, fun _ _ => rfl, by rw [pow_zero]; exact Subsingleton.elim _ _⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact UnitaryTraceFormula.IrreducibleMatrixFiniteField.ex_s w p k hk h

theorem isAdditiveRetraction_retraction (p k : ℕ) (hp : p.Prime) (h : ‖(p : Fv F w)‖ < 1) : IsAdditiveRetraction w p k (sF w p k) :=
  Classical.epsilon_spec (sRet_ex w p k hp h)

end AutomorphicCohomology.ResidueRetraction
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.RadicalPowerMultiplication
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain
variable {F : Type} [Field F] [NumberField F] (w : Pl F) {n : ℕ}

theorem pos_lt (a : Fin (2 * n)) : pos n a < 2 * n := by
  have := a.2; unfold pos; split_ifs <;> omega

theorem v_le_iff (x : Fv F w) (m : ℤ) : Valued.v x ≤ WithZero.exp (-m) ↔ ‖x‖ ≤ SymplecticTransfer.qv w ^ (-m) := by
  by_cases hx : x = 0
  · simp [hx, zpow_nonneg (SymplecticTransfer.residueCard_pos₃ w).le]
  have h0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  obtain ⟨L, h⟩ : ∃ L : ℤ, Valued.v x = WithZero.exp L := ⟨_, (WithZero.exp_log h0).symm⟩
  rw [SymplecticTransfer.norm_of_val w h, h, WithZero.exp_le_exp, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w)]

theorem memLattice_iff_norm_le {r : ℤ} {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} : InP w n r x ↔
    ∀ a b, ∀ m : ℤ, 2 * (n : ℤ) * (m - 1) < r + pos n a - pos n b → ‖x a b‖ ≤ SymplecticTransfer.qv w ^ (-m) := by
  simp only [InP, v_le_iff]

theorem add_memLattice {r : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x)
    (hy : InP w n r y) : InP w n r (x + y) := fun a b m h => by
  rw [Matrix.add_apply]; exact Valuation.map_add_le _ (hx a b m h) (hy a b m h)

theorem neg_memLattice {r : ℤ} {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) :
    InP w n r (-x) := fun a b m h => by rw [Matrix.neg_apply, Valuation.map_neg]; exact hx a b m h

theorem sub_memLattice {r : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x)
    (hy : InP w n r y) : InP w n r (x - y) := by
  rw [sub_eq_add_neg]; exact add_memLattice w hx (neg_memLattice w hy)

theorem memLattice_of_le {r s : ℤ} {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) (h : s ≤ r) :
    InP w n s x := fun a b m hm => hx a b m (by linarith)

theorem zero_memLattice {r : ℤ} : InP w n r (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) := fun a b m _ => by simp

theorem ex_q (N A : ℤ) (hN : 0 < N) : ∃ q1 : ℤ, N * q1 < A ∧ A ≤ N * (q1 + 1) := by
  refine ⟨(A - 1) / N, ?_, ?_⟩
  · have e := Int.mul_ediv_add_emod (A - 1) N
    have := Int.emod_nonneg (A - 1) hN.ne'
    linarith
  · have e := Int.mul_ediv_add_emod (A - 1) N
    have := Int.emod_lt_of_pos (A - 1) hN
    linarith

theorem memLattice_mul_of_pos (hn : 0 < n) {r s : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x)
    (hy : InP w n s y) : InP w n (r + s) (x * y) := by
  rw [memLattice_iff_norm_le] at hx hy ⊢
  intro a b m hm
  have q1 : 1 ≤ SymplecticTransfer.qv w := (SymplecticTransfer.one_lt_residueCard₇ w).le
  have hN : (0 : ℤ) < 2 * n := by omega
  rw [Matrix.mul_apply]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ w).le _) fun c _ => ?_
  obtain ⟨u, hu1, hu2⟩ := ex_q (2 * n) (r + pos n a - pos n c) hN
  obtain ⟨t, ht1, ht2⟩ := ex_q (2 * n) (s + pos n c - pos n b) hN
  have hxa := hx a c (u + 1) (by linarith)
  have hyb := hy c b (t + 1) (by linarith)
  have hle : m - 1 < u + t + 2 := by
    have : 2 * (n : ℤ) * (m - 1) < 2 * n * (u + t + 2) := by linarith
    exact lt_of_mul_lt_mul_left this hN.le
  rw [norm_mul]
  calc ‖x a c‖ * ‖y c b‖ ≤ SymplecticTransfer.qv w ^ (-(u + 1)) * SymplecticTransfer.qv w ^ (-(t + 1)) :=
        mul_le_mul hxa hyb (norm_nonneg _) (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ w).le _)
    _ = SymplecticTransfer.qv w ^ (-(u + t + 2)) := by rw [← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ w)]; ring_nf
    _ ≤ SymplecticTransfer.qv w ^ (-m) := zpow_le_zpow_right₀ q1 (by linarith)

end AutomorphicCohomology.RadicalPowerMultiplication
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.RadicalCongruenceSubgroup
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMultiplication
variable {F : Type} [Field F] [NumberField F] (w : Pl F) {n : ℕ}

theorem zpow_eq (E : ℕ) : SymplecticTransfer.qv w ^ (-(E : ℤ)) = (SymplecticTransfer.qv w)⁻¹ ^ E := by
  rw [_root_.zpow_neg, zpow_natCast, inv_pow]

theorem norm_entry_le_of_memLattice (E : ℕ) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)}
    (h : InP w n (2 * n * E + 1) x) (i j : Fin (2 * n)) : ‖x i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ E := by
  rw [← zpow_eq]
  refine (memLattice_iff_norm_le w).1 h i j E ?_
  have := pos_lt j
  have : (pos n j : ℤ) < 2 * n := by exact_mod_cast this
  have : (0 : ℤ) ≤ pos n i := by positivity
  linarith

theorem memLattice_of_norm_entry_le (hn : 0 < n) (E : ℕ) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)}
    (h : ∀ i j, ‖x i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (E + 1)) : InP w n (2 * n * E + 1) x := by
  rw [memLattice_iff_norm_le]
  intro a b m hm
  have := pos_lt a
  have : (pos n a : ℤ) < 2 * n := by exact_mod_cast this
  have : (0 : ℤ) ≤ pos n b := by positivity
  have hN : (0 : ℤ) < 2 * n := by omega
  have hle : m - 1 < (E : ℤ) + 1 := by
    have : 2 * (n : ℤ) * (m - 1) < 2 * n * ((E : ℤ) + 1) := by linarith
    exact lt_of_mul_lt_mul_left this hN.le
  refine (h a b).trans ?_
  rw [← zpow_eq w (E + 1)]
  exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ w).le (by push_cast; linarith)

theorem memLattice_of_integral (hn : 0 < n) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (h : SymplecticTransfer.IsIntegralMatrix₃ w x) :
    InP w n (1 - 2 * n) x := by
  rw [memLattice_iff_norm_le]
  intro a b m hm
  have := pos_lt a
  have : (pos n a : ℤ) < 2 * n := by exact_mod_cast this
  have : (0 : ℤ) ≤ pos n b := by positivity
  have hN : (0 : ℤ) < 2 * n := by omega
  have hm0 : m ≤ 0 := by
    by_contra c
    have : 0 ≤ 2 * (n : ℤ) * (m - 1) := mul_nonneg hN.le (by omega)
    linarith
  exact (h a b).trans (one_le_zpow₀ (SymplecticTransfer.one_lt_residueCard₇ w).le (by omega))

variable (n) in
def DeepPrincipalUnitSubgroup (hn : 0 < n) (E : ℕ) (hE : 1 ≤ E) : Subgroup (AutomorphicComparison.GLv (Fin (2 * n)) w) where
  carrier := {g | InP w n (2 * n * E + 1) (g.val - 1)}
  mul_mem' := fun {a b} ha hb => by
    have ha' : InP w n (2 * n * E + 1) (a.val - 1) := ha
    have hb' : InP w n (2 * n * E + 1) (b.val - 1) := hb
    have e : (a * b).val - 1 = (a.val - 1) + (b.val - 1) + (a.val - 1) * (b.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    show InP w n _ _
    rw [e]
    have : (0 : ℤ) ≤ 2 * n * E := by positivity
    exact add_memLattice w (add_memLattice w ha' hb') (memLattice_of_le w (memLattice_mul_of_pos w hn ha' hb') (by linarith))
  one_mem' := by
    show InP w n _ _
    simp only [Units.val_one, sub_self]; exact zero_memLattice w
  inv_mem' := fun {a} ha => by
    have ha' : InP w n (2 * n * E + 1) (a.val - 1) := ha
    have hc : SymplecticTransfer.Cong w E a.val := fun i j => norm_entry_le_of_memLattice w E ha' i j
    have hk : a ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * n)) E := (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (by omega)).2 hc
    have hi : SymplecticTransfer.IsIntegralMatrix₃ w (a⁻¹).val := hk.2.integralMatrix_of_congruent
    have hB := memLattice_of_integral w hn hi
    have hAB : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e : (a⁻¹).val - 1 = -(a.val - 1) + (a.val - 1) * (a.val - 1) * (a⁻¹).val := by
      have : (a.val - 1) * (a.val - 1) * (a⁻¹).val =
          a.val * (a.val * (a⁻¹).val) - a.val * (a⁻¹).val - a.val * (a⁻¹).val + (a⁻¹).val := by noncomm_ring
      rw [this, hAB]; noncomm_ring
    show InP w n _ _
    rw [e]
    have : (n : ℤ) ≤ n * E := by exact_mod_cast Nat.le_mul_of_pos_right n hE
    exact add_memLattice w (neg_memLattice w ha') (memLattice_of_le w (memLattice_mul_of_pos w hn (memLattice_mul_of_pos w hn ha' ha') hB) (by linarith))

theorem mem_principalUnits_iff_of_pos (hn : 0 < n) (E : ℕ) (hE : 1 ≤ E) {g : AutomorphicComparison.GLv (Fin (2 * n)) w} :
    g ∈ PrincipalUnitFiltration w n (2 * n * E + 1) ↔ InP w n (2 * n * E + 1) (g.val - 1) := by
  constructor
  · intro h
    have : g ∈ DeepPrincipalUnitSubgroup w n hn E hE := (Subgroup.closure_le (K := DeepPrincipalUnitSubgroup w n hn E hE)).2 (fun x hx => hx) h
    exact this
  · intro h; exact Subgroup.subset_closure h

end AutomorphicCohomology.RadicalCongruenceSubgroup
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.RadicalLinearFunctional
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMultiplication AutomorphicCohomology.RadicalCongruenceSubgroup
variable {F : Type} [Field F] [NumberField F] (w : Pl F) {n : ℕ}

theorem phi_add (D : ℕ) (x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) :
    phi w n D (x + y) = phi w n D x + phi w n D y := by
  simp only [phi, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem phi_zero (D : ℕ) : phi w n D (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) = 0 := by
  simp [phi]

theorem pos_nxt_le_of_last (hn : 0 < n) (a : Fin (2 * n)) (h : a.val + 1 = 2 * n) : pos n (nxt n a) ≤ pos n a := by
  have e : nxt n a = ⟨0, by omega⟩ := by
    unfold nxt
    rw [dif_neg (by omega), dif_neg (by omega)]
  rw [e]; simp [pos, hn]

theorem norm_uniformizer_inv : ‖((SymplecticTransfer.unif w : Fv F w))⁻¹‖ = SymplecticTransfer.qv w := by
  rw [norm_inv, SymplecticTransfer.norm_unif, inv_inv]

theorem term_le (D E δ : ℕ) {t : Fv F w} (ht : ‖t‖ ≤ SymplecticTransfer.qv w ^ (-((E : ℤ) + δ))) :
    ‖((SymplecticTransfer.unif w : Fv F w))⁻¹ ^ (D + δ) * t‖ ≤ SymplecticTransfer.qv w ^ ((D : ℤ) - E) := by
  rw [norm_mul, norm_pow, norm_uniformizer_inv]
  calc SymplecticTransfer.qv w ^ (D + δ) * ‖t‖ ≤ SymplecticTransfer.qv w ^ (D + δ) * SymplecticTransfer.qv w ^ (-((E : ℤ) + δ)) :=
        mul_le_mul_of_nonneg_left ht (by have := SymplecticTransfer.residueCard_pos₃ w; positivity)
    _ = SymplecticTransfer.qv w ^ ((D : ℤ) - E) := by
        rw [← zpow_natCast, ← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ w)]; congr 1; push_cast; ring

theorem phi_le (hn : 0 < n) (D E : ℕ) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)}
    (h : InP w n (2 * n * E + 1) x) : ‖phi w n D x‖ ≤ SymplecticTransfer.qv w ^ ((D : ℤ) - E) := by
  unfold phi
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ w).le _) fun a _ => ?_
  have h1 := pos_lt (nxt n a)
  have h1' : (pos n (nxt n a) : ℤ) < 2 * n := by exact_mod_cast h1
  have h2 : (0 : ℤ) ≤ pos n a := by positivity
  by_cases hw : a.val + 1 = 2 * n
  · rw [if_pos hw]
    have h3 : (pos n (nxt n a) : ℤ) ≤ pos n a := by exact_mod_cast pos_nxt_le_of_last hn a hw
    refine term_le w D E 1 ((memLattice_iff_norm_le w).1 h a (nxt n a) _ ?_)
    push_cast; linarith
  · rw [if_neg hw]
    refine term_le w D E 0 ((memLattice_iff_norm_le w).1 h a (nxt n a) _ ?_)
    push_cast; linarith

end AutomorphicCohomology.RadicalLinearFunctional
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.AffineCharacterAdditivity
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMultiplication AutomorphicCohomology.RadicalCongruenceSubgroup AutomorphicCohomology.RadicalLinearFunctional
variable {F : Type} [Field F] [NumberField F] (w : Pl F) {n : ℕ}

theorem one_le_depth₂ (p k r₀ : ℕ) : 1 ≤ UniformizerDepth w p k r₀ := by unfold UniformizerDepth; omega

theorem zpow_neg_depth_le_norm_pow {p : ℕ} (k r₀ : ℕ) (hp : p.Prime) :
    SymplecticTransfer.qv w ^ (-(UniformizerDepth w p k r₀ : ℤ)) ≤ ‖(p : Fv F w)‖ ^ k := by
  have p0 : (p : Fv F w) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hex : ∃ K : ℕ, ‖(SymplecticTransfer.unif w : Fv F w)‖ ^ K ≤ ‖(p : Fv F w)‖ ^ k := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 p0) k) (SymplecticTransfer.inv_residueCard_lt_one₂ w)
    exact ⟨K, by rw [SymplecticTransfer.norm_unif]; exact hK.le⟩
  obtain ⟨K, hK, hs⟩ : ∃ K, K = Classical.epsilon (fun K : ℕ => ‖(SymplecticTransfer.unif w : Fv F w)‖ ^ K ≤ ‖(p : Fv F w)‖ ^ k) ∧
      ‖(SymplecticTransfer.unif w : Fv F w)‖ ^ K ≤ ‖(p : Fv F w)‖ ^ k := ⟨_, rfl, Classical.epsilon_spec hex⟩
  rw [SymplecticTransfer.norm_unif] at hs
  rw [zpow_eq]
  refine le_trans (pow_le_pow_of_le_one (SymplecticTransfer.inv_residueCard_pos₂ w).le (SymplecticTransfer.inv_residueCard_lt_one₂ w).le ?_) hs
  unfold UniformizerDepth; rw [← hK]; omega

theorem s_nat {p k : ℕ} {s : Fv F w → ZMod (p ^ k)} (hs : IsAdditiveRetraction w p k s) (m : ℕ) : s (m : Fv F w) = m := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    exact hs.2.1 0 (by rw [norm_zero]; positivity)
  | succ j ih =>
    rw [Nat.cast_succ, hs.1 _ _ (IsUltrametricDist.norm_natCast_le_one _ j) (by rw [norm_one]), ih, hs.2.2]
    push_cast; rfl

theorem lam_add (hn : 0 < n) {p k : ℕ} {s : Fv F w → ZMod (p ^ k)} (hs : IsAdditiveRetraction w p k s)
    (hp1 : ‖(p : Fv F w)‖ < 1) (D : ℕ) (hb : SymplecticTransfer.qv w ^ (-(D : ℤ)) ≤ ‖(p : Fv F w)‖ ^ k)
    {g h : AutomorphicComparison.GLv (Fin (2 * n)) w} (hg : InP w n (2 * n * D + 1) (g.val - 1))
    (hh : InP w n (2 * n * D + 1) (h.val - 1)) :
    s (phi w n D ((g * h).val - 1)) = s (phi w n D (g.val - 1)) + s (phi w n D (h.val - 1)) := by
  have e : (g * h).val - 1 = (g.val - 1) + (h.val - 1) + (g.val - 1) * (h.val - 1) := by
    rw [Units.val_mul]; noncomm_ring
  have hgh : InP w n (2 * n * ((2 * D : ℕ) : ℤ) + 1) ((g.val - 1) * (h.val - 1)) :=
    memLattice_of_le w (memLattice_mul_of_pos w hn hg hh) (by push_cast; linarith)
  have b1 := phi_le w hn D D hg
  have b2 := phi_le w hn D D hh
  have b3 := phi_le w hn D (2 * D) hgh
  rw [sub_self, zpow_zero] at b1 b2
  rw [show ((D : ℤ) - ((2 * D : ℕ) : ℤ)) = -(D : ℤ) by push_cast; ring] at b3
  have b3' := b3.trans hb
  have b4 : ‖phi w n D ((g.val - 1) * (h.val - 1))‖ ≤ 1 :=
    b3'.trans (pow_le_one₀ (norm_nonneg _) hp1.le)
  rw [e, phi_add, phi_add, hs.1 _ _ (SymplecticTransfer.norm_add_le_of_le_local b1 b2) b4, hs.1 _ _ b1 b2, hs.2.1 _ b3', add_zero]

end AutomorphicCohomology.AffineCharacterAdditivity
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.AffineCharacterSurjectivity
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMultiplication AutomorphicCohomology.RadicalCongruenceSubgroup AutomorphicCohomology.RadicalLinearFunctional AutomorphicCohomology.AffineCharacterAdditivity
variable {F : Type} [Field F] [NumberField F] (w : Pl F) {n : ℕ}

theorem onto (hn : 0 < n) {p k : ℕ} [NeZero (p ^ k)] {s : Fv F w → ZMod (p ^ k)} (hs : IsAdditiveRetraction w p k s)
    (D : ℕ) (hD : 1 ≤ D) (y : ZMod (p ^ k)) :
    ∃ u : AutomorphicComparison.GLv (Fin (2 * n)) w, InP w n (2 * n * D + 1) (u.val - 1) ∧ URs w n (u.val - 1) ∧
      s (phi w n D (u.val - 1)) = y := by
  let a0 : Fin (2 * n) := ⟨0, by omega⟩
  let b0 : Fin (2 * n) := ⟨n, by omega⟩
  have hnx : nxt n a0 = b0 := by
    unfold nxt; rw [dif_pos (show (a0 : ℕ) < n from hn)]; rfl
  have pa : pos n a0 = 0 := by simp [pos, a0, hn]
  have pb : pos n b0 = 1 := by simp [pos, b0]
  set t : Fv F w := (y.val : Fv F w) * (SymplecticTransfer.unif w : Fv F w) ^ D with htd
  have ht : ‖t‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ D := by
    rw [norm_mul, norm_pow, SymplecticTransfer.norm_unif]
    exact mul_le_of_le_one_left (by have := SymplecticTransfer.inv_residueCard_pos₂ w; positivity)
      (IsUltrametricDist.norm_natCast_le_one _ _)
  have hX : ∀ i j, ‖(Matrix.single a0 b0 t) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ D := fun i j => by
    rw [Matrix.single_apply]; split_ifs
    · exact ht
    · rw [norm_zero]; have := SymplecticTransfer.inv_residueCard_pos₂ w; positivity
  have hc : SymplecticTransfer.Cong w D (1 + Matrix.single a0 b0 t) := fun i j => by
    rw [add_sub_cancel_left]; exact hX i j
  obtain ⟨u, -, hu⟩ := SymplecticTransfer.Cong.exists_gl (by omega) hc
  have e : u.val - 1 = Matrix.single a0 b0 t := by rw [hu, add_sub_cancel_left]
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [e, memLattice_iff_norm_le]
    intro a b m hm
    rw [Matrix.single_apply]; split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab
      rw [pa, pb] at hm
      have hN : (0 : ℤ) < 2 * n := by omega
      have hle : m - 1 < (D : ℤ) := by
        have : 2 * (n : ℤ) * (m - 1) < 2 * n * D := by push_cast at hm; linarith
        exact lt_of_mul_lt_mul_left this hN.le
      refine ht.trans ?_
      rw [← zpow_eq]
      exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ w).le (by linarith)
    · rw [norm_zero]; exact zpow_nonneg (SymplecticTransfer.residueCard_pos₃ w).le _
  · rw [e]
    intro a b hab
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hab ⟨hn, le_rfl⟩
  · rw [e]
    have hp : phi w n D (Matrix.single a0 b0 t) = (y.val : Fv F w) := by
      unfold phi
      rw [Finset.sum_eq_single a0]
      · rw [hnx, Matrix.single_apply_same, if_neg (show ¬ ((a0 : ℕ) + 1 = 2 * n) by simp [a0]; omega),
          add_zero, htd, inv_pow, ← mul_assoc, mul_comm _ (y.val : Fv F w), mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ (SymplecticTransfer.unif w).ne_zero), mul_one]
      · intro a _ ha
        rw [Matrix.single_apply, if_neg (show ¬ (a0 = a ∧ b0 = nxt n a) from fun h => ha h.1.symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hp, s_nat w hs, ZMod.natCast_zmod_val]

theorem deep (hn : 0 < n) {p k : ℕ} {s : Fv F w → ZMod (p ^ k)} (hs : IsAdditiveRetraction w p k s) (D : ℕ)
    (hb : SymplecticTransfer.qv w ^ (-(D : ℤ)) ≤ ‖(p : Fv F w)‖ ^ k) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)}
    (h : ∀ i j, ‖x i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (2 * D + 1)) :
    InP w n (2 * n * D + 1) x ∧ s (phi w n D x) = 0 := by
  refine ⟨memLattice_of_norm_entry_le w hn D fun i j => (h i j).trans
    (pow_le_pow_of_le_one (SymplecticTransfer.inv_residueCard_pos₂ w).le (SymplecticTransfer.inv_residueCard_lt_one₂ w).le (by omega)), ?_⟩
  have b := phi_le w hn D (2 * D) (memLattice_of_norm_entry_le w hn (2 * D) h)
  rw [show ((D : ℤ) - ((2 * D : ℕ) : ℤ)) = -(D : ℤ) by push_cast; ring] at b
  exact hs.2.1 _ (b.trans hb)

end AutomorphicCohomology.AffineCharacterSurjectivity
end
end
section
open scoped Matrix
noncomputable section
namespace AutomorphicCohomology
def HighestWeightUniqueness : Prop := ∀ (N d d' : ℕ) (a : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ),
  DefiniteUnitaryGroup.IsHighestWeightRep a ξ → DefiniteUnitaryGroup.IsHighestWeightRep a ξ' → ∃ (P : Matrix (Fin d') (Fin d) ℂ) (P' : Matrix (Fin d) (Fin d') ℂ), P * P' = 1 ∧ P' * P = 1 ∧
    ∀ g, P * ξ g = ξ' g * P
def tens {R : Type} [CommRing R] {N : ℕ} (m : ℕ) (g : Matrix (Fin N) (Fin N) R) : Matrix (Fin m → Fin N) (Fin m → Fin N) R :=
  fun p q => ∏ t, g (p t) (q t)
def HighestWeightTensorSummand : Prop := ∀ (N d m : ℕ) (a : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ → Antitone a → (∀ i, 0 ≤ a i) →
  ∑ i, a i = m → ∃ (I : Matrix (Fin m → Fin N) (Fin d) ℂ) (P : Matrix (Fin d) (Fin m → Fin N) ℂ), P * I = 1 ∧
    ∀ g : GL (Fin N) ℂ, tens m g.val * I = I * ξ g ∧ P * tens m g.val = ξ g * P
end AutomorphicCohomology
end
end
section
open scoped Matrix
noncomputable section
namespace AutomorphicCohomology
namespace HighestWeightDeterminantTwist
variable {n d : ℕ}

theorem ev_mem (P : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun g : GL (Fin n) ℂ => MvPolynomial.eval (fun p => g.val p.1 p.2) P) ∈ DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n := by
  induction P using MvPolynomial.induction_on with
  | C c => convert (DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n).algebraMap_mem c using 1; funext g; simp
  | add p q hp hq => convert add_mem hp hq using 1; funext g; simp
  | mul_X p i hp => convert mul_mem hp (DefiniteUnitaryGroup.HighestWeightExistence₂.co_mem i.1 i.2) using 1; funext g; simp

theorem poly_of (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (h : ∀ i k, (fun g => ξ g i k) ∈ DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n) :
    ∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ), ∀ g i k,
      ξ g i k * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i k) := by
  choose N0 hN0 using fun i k => DefiniteUnitaryGroup.HighestWeightExistence₂.exists_isRegularWithDetPower_of_mem (h i k)
  have le : ∀ i k, N0 i k ≤ ∑ i, ∑ k, N0 i k := fun i k =>
    (Finset.single_le_sum (f := fun k => N0 i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, N0 i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  choose P hP using fun i k => (hN0 i k).mono (le i k)
  exact ⟨_, P, fun g i k => hP i k g⟩

theorem mem_of {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (i k : Fin d) :
    (fun g => ξ g i k) ∈ DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n := by
  obtain ⟨⟨N, P, hP⟩, -⟩ := h
  convert mul_mem (ev_mem (P i k)) (pow_mem DefiniteUnitaryGroup.HighestWeightExistence₂.det_inv_mem_regularFunctions N) using 1
  funext g
  have := DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne g
  simp only [Pi.mul_apply, Pi.pow_apply, ← hP g i k]
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ this, one_pow, mul_one]

theorem irr_of {d : ℕ} {ξ ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : WeilDeligneTheory.Irred ξ)
    (hs : ∀ h, ∃ g, ∃ c : ℂ, ξ h = c • ξ' g) : WeilDeligneTheory.Irred ξ' :=
  ⟨h.1, fun V hV => h.2 V fun hh v hv => by
    obtain ⟨g, c, e⟩ := hs hh
    rw [e, Matrix.smul_mulVec]
    exact V.smul_mem c (hV g v hv)⟩

def tw (j : ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ where
  toFun g := (g.val.det ^ j) • ξ g
  map_one' := by simp
  map_mul' g h := by
    simp only [Units.val_mul, Matrix.det_mul, map_mul]
    rw [mul_zpow, smul_mul_smul_comm]

theorem tw_apply (j : ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (g : GL (Fin n) ℂ) : tw j ξ g = (g.val.det ^ j) • ξ g := rfl

theorem det_zpow_mem (j : ℤ) : (fun g : GL (Fin n) ℂ => g.val.det ^ j) ∈ DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n := by
  obtain ⟨D, hD⟩ := DefiniteUnitaryGroup.HighestWeightExistence₂.det_poly (n := n)
  have hd : (fun g : GL (Fin n) ℂ => g.val.det) ∈ DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n := by
    convert ev_mem D using 1; funext g; rw [hD]
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · convert pow_mem hd k using 1; funext g; simp
  · convert pow_mem DefiniteUnitaryGroup.HighestWeightExistence₂.det_inv_mem_regularFunctions k using 1; funext g; simp [zpow_neg, inv_pow]

theorem isHighestWeight_twist {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (j : ℤ) :
    DefiniteUnitaryGroup.IsHighestWeightRep (fun t => a t + j) (tw j ξ) := by
  refine ⟨poly_of _ fun i k => ?_, irr_of h.2.1 fun g => ⟨g, (g.val.det ^ j)⁻¹, ?_⟩, ?_⟩
  · convert mul_mem (det_zpow_mem j) (mem_of h i k) using 1
    funext g
    simp [tw_apply]
  · rw [tw_apply, inv_smul_smul₀ (zpow_ne_zero _ (DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne g))]
  · obtain ⟨v, hv, hb⟩ := h.2.2
    refine ⟨v, hv, fun b hb' => ?_⟩
    have hdet := Matrix.det_of_isUpperTriangular hb'
    have hne : ∀ i, b.val i i ≠ 0 := fun i hi =>
      DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne b (by rw [hdet]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
    rw [tw_apply, Matrix.smul_mulVec, hb b hb', smul_smul, hdet, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    congr 2
    funext i
    rw [zpow_add₀ (hne i), mul_comm]
end HighestWeightDeterminantTwist
end AutomorphicCohomology
end
end
section
open scoped Matrix
noncomputable section
namespace AutomorphicCohomology
namespace HighestWeightInvolution
variable {n d : ℕ}

theorem sub_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.submatrix Fin.rev Fin.rev * B.submatrix Fin.rev Fin.rev = (A * B).submatrix Fin.rev Fin.rev := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun x => by simp

theorem sub_one : (1 : Matrix (Fin n) (Fin n) ℂ).submatrix Fin.rev Fin.rev = 1 := by
  ext i k
  simp [Matrix.one_apply, Fin.rev_inj]

def th : GL (Fin n) ℂ →* GL (Fin n) ℂ where
  toFun g := ⟨((g⁻¹).val)ᵀ.submatrix Fin.rev Fin.rev, (g.val)ᵀ.submatrix Fin.rev Fin.rev,
    by rw [sub_mul, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, sub_one],
    by rw [sub_mul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, sub_one]⟩
  map_one' := by ext1; simp [sub_one]
  map_mul' g h := by
    ext1
    show ((g * h)⁻¹.val)ᵀ.submatrix Fin.rev Fin.rev = ((g⁻¹).val)ᵀ.submatrix Fin.rev Fin.rev * ((h⁻¹).val)ᵀ.submatrix Fin.rev Fin.rev
    rw [sub_mul, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_rev]

theorem th_val (g : GL (Fin n) ℂ) : (th g).val = ((g⁻¹).val)ᵀ.submatrix Fin.rev Fin.rev := rfl

theorem th_th (g : GL (Fin n) ℂ) : th (th g) = g := by
  ext i k
  show ((g.val)ᵀ.submatrix Fin.rev Fin.rev)ᵀ.submatrix Fin.rev Fin.rev i k = g.val i k
  simp [Fin.rev_rev]

theorem det_th (g : GL (Fin n) ℂ) : (th g).val.det = (g.val.det)⁻¹ := by
  have h1 : (th g).val.det = ((g⁻¹).val).det := by
    rw [th_val, ← Matrix.det_transpose ((g⁻¹).val)]
    exact Matrix.det_submatrix_equiv_self Fin.revPerm _
  have h2 : ((g⁻¹).val).det * g.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  rw [h1, eq_inv_of_mul_eq_one_left h2]

theorem inv_mem (r s : Fin n) : (fun g : GL (Fin n) ℂ => (g⁻¹).val r s) ∈ DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n := by
  let X : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  convert mul_mem DefiniteUnitaryGroup.HighestWeightExistence₂.det_inv_mem_regularFunctions (HighestWeightDeterminantTwist.ev_mem (X.adjugate r s)) using 1
  funext g
  have hX : (MvPolynomial.eval fun p => g.val p.1 p.2).mapMatrix X = g.val := by ext i j; simp [X]
  have ha := RingHom.map_adjugate (MvPolynomial.eval fun p => g.val p.1 p.2) X
  rw [hX] at ha
  have hb := congrFun (congrFun ha r) s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hb
  simp only [Pi.mul_apply, Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hb]

theorem comp_mem {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n) : (fun g => f (th g)) ∈ DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨p, rfl⟩
    · obtain ⟨D, hD⟩ := DefiniteUnitaryGroup.HighestWeightExistence₂.det_poly (n := n)
      convert HighestWeightDeterminantTwist.ev_mem D using 1
      funext g
      show ((th g).val.det)⁻¹ = _
      rw [hD, det_th, inv_inv]
    · convert inv_mem p.2.rev p.1.rev using 1
      funext g
      rfl
  | algebraMap r => exact (DefiniteUnitaryGroup.HighestWeightExistence₂.RegularFunctionsGL₂ n).algebraMap_mem r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem tri_th {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) :
    (th b).val.BlockTriangular id ∧ ∀ i, (th b).val i i = (b.val i.rev i.rev)⁻¹ := by
  haveI := b.invertible
  have hi : ((b⁻¹).val).BlockTriangular id := by
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb
  refine ⟨fun i k hik => ?_, fun i => ?_⟩
  · show (b⁻¹).val k.rev i.rev = 0
    exact hi (by simpa [Fin.rev_lt_rev] using hik)
  · show (b⁻¹).val i.rev i.rev = _
    have h1 : ((b⁻¹).val * b.val) i.rev i.rev = 1 := by rw [← Units.val_mul, inv_mul_cancel]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev] at h1
    · exact eq_inv_of_mul_eq_one_left h1
    · intro x _ hx
      rcases lt_or_gt_of_ne hx with h | h
      · have e : (b⁻¹).val i.rev x = 0 := hi h
        rw [e, zero_mul]
      · have e : b.val x i.rev = 0 := hb h
        rw [e, mul_zero]
    · simp

theorem isHighestWeight_comp_involution {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    DefiniteUnitaryGroup.IsHighestWeightRep (fun t => -a t.rev) (ξ.comp th) := by
  refine ⟨HighestWeightDeterminantTwist.poly_of _ fun i k => comp_mem (HighestWeightDeterminantTwist.mem_of h i k),
    HighestWeightDeterminantTwist.irr_of h.2.1 fun g => ⟨th g, 1, by simp [th_th]⟩, ?_⟩
  obtain ⟨v, hv, hb⟩ := h.2.2
  refine ⟨v, hv, fun b hb' => ?_⟩
  obtain ⟨ht, hd⟩ := tri_th hb'
  rw [MonoidHom.comp_apply, hb _ ht]
  congr 1
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  simp [hd, inv_zpow', Fin.rev_rev]
end HighestWeightInvolution
end AutomorphicCohomology
end
end
