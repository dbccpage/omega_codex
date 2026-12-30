import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Shifts
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Translates

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window HoldsForMostPlaces most)
variable {ℓ N n m : ℕ} [Fact ℓ.Prime] {Z : Flow} {Φ : Z → ℝ} {β K : ℝ}

variable (ℓ) in
structure Cube (E : Chart Φ) (β K : ℝ) (m N : ℕ) where
  side : ℕ
  reg : Register ℕ (Fin ℓ) (Fin E.d → ZMod side)
  grid : ℝ
  pos : 0 < grid
  fine {ζ} : |Z.pos ζ| ≤ 2 → (m + 1) * grid * ∑ j, |E.φ j ζ| ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2
  edge : Set (Controls ℓ)
  rare : unif.real edge ≤ (N : ℝ)⁻¹
  add {u z a j} {k : ℤ} : u ∉ edge → |a| * exp (β * Z.pos z) ≤ K → |grid * k + a * Φ (E.pt j * z)| ≤ (m + 1) * grid →
    ((reg.read u j + k).val : ℝ) = (reg.read u j).val + k

variable (ℓ) in
theorem exists_wide (d A : ℕ) {ε : ℝ} (p : 0 < ε) : ∃ (q : ℕ) (K : Register ℕ (Fin ℓ) (Fin d → ZMod q)) (E : Set (Controls ℓ)), unif.real E ≤ ε ∧
    ∀ u ∉ E, ∀ j (k : ℤ), |k| ≤ A → ((K.read u j + k).val : ℤ) = (K.read u j).val + k := by
  have t : Tendsto (fun q : ℕ => 1 - (1 - 2 * A / q : ℝ) ^ d) atTop (𝓝 0) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat (2 * A : ℝ)).const_sub 1).pow d).const_sub 1
  obtain ⟨S, small, big⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (Fact.out : ℓ.Prime).one_lt).eventually
    ((t.eventually_le_const p).and (eventually_gt_atTop (2 * A)))).exists
  obtain ⟨K, -⟩ := exists_register (I := ℕ) (ℓ := ℓ) (m := S * d) (Fin d → ZMod (ℓ ^ S)) (by simp [pow_mul]) ∅
  generalize ℓ ^ S = q at *
  have : NeZero q := ⟨by omega⟩
  let G : Finset (ZMod q) := (Finset.Ico A (q - A)).image (↑)
  have card : G.card = q - 2 * A := by
    rw [Finset.card_image_of_injOn ((CharP.natCast_injOn_Iio _ q).mono (by grind)), Nat.card_Ico]; omega
  refine ⟨q, K, {u | K.read u ∈ (Fintype.piFinset fun _ : Fin d => G : Set _)}ᶜ, ?_, fun u h j k l => ?_⟩
  · rw [probReal_compl_eq_one_sub (K.finitary.map (· ∈ _)).measurableSet, K.unif_mem, ncard_coe_finset]
    simpa [card, big.le, ← div_pow, sub_div, this.out] using small
  · obtain ⟨a, m, e⟩ := Finset.mem_image.1 (Fintype.mem_piFinset.1 (not_not.1 h) j)
    rw [Finset.mem_Ico] at m
    rw [abs_le] at l
    rw [← e, ZMod.val_cast_of_lt (by omega), ← Int.cast_natCast a, ← Int.cast_add, ZMod.val_intCast, Int.emod_eq_of_lt] <;> omega

theorem nonempty_cube (E : Chart Φ) (g : Grows β Φ) (K m) (p : 0 < N) : Nonempty (Cube ℓ E β K m N) := by
  obtain ⟨C, C0, hΦ, hφ⟩ := ((eventually_gt_atTop 0).and (g.eventually.and (eventually_all.2 fun j => (g.of_mem (E.mem j)).eventually))).exists
  obtain ⟨grid, pos, fine⟩ := exists_pos_mul_lt (half_pos (inv_pos.2 (pow_pos' ℓ N))) ((m + 1) * (E.d * (C * exp (|β| * 2))))
  obtain ⟨A, hA⟩ := Finite.exists_le fun j => ⌈((m + 1) * grid + C * exp (β * Z.pos (E.pt j)) * K) / grid⌉₊
  obtain ⟨q, reg, edge, rare, add⟩ := exists_wide ℓ E.d A (ε := (N : ℝ)⁻¹) (by positivity)
  refine ⟨q, reg, grid, pos, fun {ζ} l => ?_, edge, rare, fun {u z a j k} h l near => ?_⟩
  · have le (j) : |E.φ j ζ| ≤ C * exp (|β| * 2) := by grw [hφ, le_abs_self (β * _), abs_mul, l]
    grw [← fine, Finset.sum_le_sum fun j _ => le j]; simp [mul_right_comm]
  · refine mod_cast add u h j k (Int.cast_le (R := ℝ) |>.1 (le_trans ?_ ((Nat.ceil_le.1 (hA j)).trans_eq (Int.cast_natCast _).symm)))
    have : |a * Φ (E.pt j * z)| ≤ C * exp (β * Z.pos (E.pt j)) * K := by
      grw [abs_mul, hΦ, ← l, Z.pos_mul, mul_add, exp_add]; linarith
    have k' := abs_sub (grid * k + a * Φ (E.pt j * z)) (a * Φ (E.pt j * z))
    rw [add_sub_cancel_right, abs_mul grid, abs_of_pos pos] at k'
    rw [le_div_iff₀ pos]; push_cast; linarith

variable {L : Lin} [World L] {R : Digits L ℓ} (c : Lead R) {E : Chart Φ} (C : Cube ℓ E β K m N) {s : ℕ}

abbrev Change (ℓ s d : ℕ) [Fact ℓ.Prime] := (Fin s → ℤ_[ℓ]) × (Fin d → ℤ)

variable {g g' : Controls ℓ → Change ℓ s E.d}

namespace Cube

def shift (ζ : Z) (u : Controls ℓ) : ℝ := ∑ j, C.grid * (C.reg.read u j).val * E.φ j ζ

theorem dependsOn_shift (ζ) : DependsOn (C.shift ζ) C.reg.digits := fun _ _ h => by simp only [shift, C.reg.dependsOn h]

theorem shift_mem (u) : (C.shift · u) ∈ translates Φ := by
  convert Submodule.sum_mem _ (t := .univ) fun j _ => Submodule.smul_mem _ (C.grid * (C.reg.read u j).val) (E.mem j)
  simp only [shift, Finset.sum_apply]; rfl

def gate (n : ℕ) (g : Controls ℓ → Change ℓ s E.d) : Gate Digit (Fin ℓ) := push 0 n (fun u => (g u).1) * control (C.reg.move fun u j => (g u).2 j)

theorem gate_eq_push_zero (e : Controls ℓ → Fin s → ℤ_[ℓ]) : C.gate n (fun u => (e u, 0)) = push 0 n e := by
  rw [gate, mul_eq_left, ← map_one control, ← C.reg.move_zero]; congr 2; ext; simp

variable {C}

theorem gate_add_eq_mul (h : C.reg.Off g) (h' : C.reg.Off g') : C.gate n (fun u => g u + g' u) = C.gate n g * C.gate n g' := by
  have a := push_add (r := 0) (n := n) (h.comp (·.1)).finitary (h'.comp (·.1)).finitary
  have b := Motives.Boxes.Register.move_add (h.comp fun g j => (g.2 j : ZMod C.side)) (h'.comp fun g j => (g.2 j : ZMod C.side))
  rw [gate, gate, gate, mul_assoc, ← mul_assoc (control _), control_mul_push (h'.comp (·.1)).finitary]
  simp only [h'.move]
  rw [mul_assoc, ← map_mul, ← b, ← mul_assoc, ← a]
  congr 3; ext; simp

variable (C) [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) {M : Coefs ℓ} (x : Fin M.s → ℤ_[ℓ])

structure Rounds (z : Z) (a : ℝ) (b : ℤ) (g : Change ℓ M.s E.d) : Prop where
  le : |a| * exp (β * Z.pos z) ≤ K
  fst : g.1 = b • vec T x z
  snd (j) : |C.grid * g.2 j + a * Φ (E.pt j * z)| ≤ (m + 1) * C.grid

variable {C T x}

theorem l2Dist_gate_le {g : Controls ℓ → Change ℓ M.s E.d} {σ : Controls ℓ → ℝ} {ζ z} {F : ℤ} (p : 0 < N) (l : N + M.slack ≤ n) (off : C.reg.Off g) (fσ : Finitary σ)
    (near : |Z.pos ζ| ≤ 2) (h : M.form 0 (T.galois (ζ * z)) ⬝ᵥ x = F)
    (e : ∀ u, ∃ a b, C.Rounds T x z a b (g u) ∧ |b / ℓ ^ n * F - a * Φ (ζ * z) - σ u| ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2) :
    d2 (R.gate (C.gate n g) • T.natural c M N n C.shift 0 ζ) (c.mark N n (M.form 0 (T.galois ζ)) fun u => ↑(C.shift ζ u + σ u)) ≤ err c N := by
  have fδ : Finitary (C.shift ζ) := ⟨_, C.dependsOn_shift ζ⟩
  rw [gate, map_mul, mul_smul, Tower.natural, c.control_mark, c.push_mark (off.comp (·.1)).finitary]
  refine d2_mark_le_err c (M.ample p l _ _) (((fδ.gate _).pair off.finitary).map fun y => ↑y.1 + fracPow n (_ ⬝ᵥ y.2.1))
    ((fδ.pair fσ).map fun y => y.1 + y.2) C.rare fun u k => ?_
  obtain ⟨a, b, r, e⟩ := e u
  rw [r.fst, fracPow_vec h]
  refine ⟨_, (AddCircle.coe_add ..).symm, ?_⟩
  have : |∑ j, (C.grid * (g u).2 j + a * Φ (E.pt j * z)) * E.φ j ζ| ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2 := by
    grw [← C.fine near, Finset.abs_sum_le_sum_abs, Finset.mul_sum]
    gcongr with j; grw [abs_mul, r.snd]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_add_le _ _).trans ((add_le_add e this).trans (add_halves _).le))
  simp only [shift, Motives.Boxes.Register.read_move (off.comp fun g j => (g.2 j : ZMod C.side)), Pi.add_apply, C.add k r.le (r.snd _), E.expand z ζ,
    mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

end Cube

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) {M : Coefs ℓ} (B : Frame M) (x : Fin M.s → ℤ_[ℓ])

variable (Φ β) in
structure Agrees : Prop where
  integral : M.IsIntegral x
  grows : Grows β Φ
  most : ∀ ε > 0, HoldsForMostPlaces D fun ω => |M.int x 0 (T.galois (T.θ ω)) - Φ (T.θ ω)| ≤ ε * (ω.1 : ℝ) ^ β

structure Still (η ξ : ℝ) (n : ℕ) : Prop where
  box {z g} : ξ ≤ Z.pos z → C.reg.Off g → (∀ u, ∃ a b, C.Rounds T x z a b (g u) ∧ |b / ℓ ^ n - a| * exp (β * Z.pos z) ≤ η) →
    d2 (R.gate (C.gate n g) • T.box c B N n C.shift 0 z) (T.box c B N n C.shift 0 z) ≤ 8 * B.top * err c N
  plain {z} {b : Controls ℓ → ℤ} : ξ ≤ Z.pos z → Finitary b → (∀ u, |(b u : ℝ) / ℓ ^ n| * exp (β * Z.pos z) ≤ η) →
    d2 (R.gate (push 0 n (b · • vec T x z)) • T.box c B N n 0 0 z) (T.box c B N n 0 0 z) ≤ 8 * B.top * err c N

variable {T x}

theorem Agrees.most_small (h : Agrees Φ β T x) (K : ℝ) {κ : ℝ} (p : 0 < κ) : ∃ η > 0, HoldsForMostPlaces D fun ω => ∃ F : ℤ, M.form 0 (T.galois (T.θ ω)) ⬝ᵥ x = F ∧
    ∀ {z a b}, Z.pos (T.θ ω * z⁻¹) ∈ Ioo 0 (1 / 2) → |a| * exp (β * Z.pos z) ≤ K → |b - a| * exp (β * Z.pos z) ≤ η → |b * F - a * Φ (T.θ ω)| ≤ κ := by
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and h.grows.eventually).exists
  obtain ⟨η, η0, small⟩ := ((Continuous.tendsto (f := fun η => exp |β| * (K * η + η * (η + C))) (by fun_prop) 0).eventually_le_const (u := κ) (by simpa)).exists_gt
  refine ⟨η, η0, Integers.most_iff.2 ?_⟩
  filter_upwards [most_int T h.integral, Integers.most_iff.1 (h.most η η0)] with ω int near
  refine ⟨_, int, fun {z a b} m la lb => ?_⟩
  generalize (M.int x 0 (T.galois (T.θ ω)) : ℝ) = F at near ⊢
  rw [rpow_def_of_pos (Integers.prime_pos _), mul_comm _ β, ← T.pos_θ] at near
  have : exp (β * Z.pos (T.θ ω)) ≤ exp |β| * exp (β * Z.pos z) := by
    rw [Z.pos_mul, Z.pos_inv] at m
    rw [← exp_add]; gcongr; nlinarith [m.1, m.2, le_abs_self β, abs_nonneg β]
  calc _ = |a * (F - Φ (T.θ ω)) + (b - a) * (F - Φ (T.θ ω) + Φ (T.θ ω))| := by ring_nf
    _ ≤ exp |β| * (|a| * exp (β * Z.pos z) * η + |b - a| * exp (β * Z.pos z) * (η + C)) := by
      grw [abs_add_le, abs_mul, abs_mul, abs_add_le, near, hC, this]; linarith
    _ ≤ _ := by grw [la, lb, small]

theorem Agrees.still [Averaging L] (h : Agrees Φ β T x) (p : 0 < N) (K0 : 0 ≤ K) (r : RealShift C.shift) :
    ∃ η > 0, ∃ ξ, ∀ n, N + M.slack ≤ n → Still c C T B x η ξ n := by
  have q := inv_pos.2 (pow_pos' ℓ N)
  obtain ⟨η, η0, most⟩ := h.most_small K (half_pos q)
  obtain ⟨ξ, few⟩ := eventually_atTop.1 ((most 1).eventually_le_const (ENNReal.ofReal_pos.2 (err_pos c p)))
  refine ⟨η, η0, ξ, fun n l => ⟨fun {z g} far off e => ?_, fun {z b} far fb e => ?_⟩⟩
  · refine d2_box_le (T.marked_main c B p l r) (err_pos c p).le (few _ far) fun ω ⟨F, int, small⟩ m => ?_
    simpa only [add_zero, Tower.natural] using Cube.l2Dist_gate_le c (σ := fun _ => 0) (ζ := T.θ ω * z⁻¹) (z := z) p l off (.const 0) (by grind)
      (by rwa [inv_mul_cancel_right]) fun u => (e u).imp fun a => .imp fun b k => ⟨k.1, by simpa using small m k.1.le k.2⟩
  · refine d2_box_le (T.marked_main c B p l .zero) (err_pos c p).le (few _ far) fun ω ⟨F, int, small⟩ m => ?_
    exact d2_push_le c (σ := 0) p l (by rwa [inv_mul_cancel_right]) fb (.const 0) fun u => by
      simpa using (small (a := 0) (b := b u / ℓ ^ n) m (by simpa) (by simpa using e u)).trans (half_le_self q.le)

end GaussianFoundations.SlidingFunctions.Max
