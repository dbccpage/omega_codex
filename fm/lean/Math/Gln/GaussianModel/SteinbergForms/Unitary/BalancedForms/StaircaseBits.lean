import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.Defs
import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.PeriodicFunctions
import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.Fock

namespace SteinbergForms.Unitary.Flow
open Minors Finset

variable {n : ℕ} {P : Shape n} {γ δ : Stair P} {c : Bool} {j : ℤ} {k : ZMod n} {S : ZMod n → Bool}

def Stair.bits (γ : Stair P) (i : ZMod n) : Bool := γ (i.cast + 1) true = γ i.cast true + 1

theorem bits_eq : γ.bits j = c ↔ γ (j + 1) c = γ j c + 1 := by
  have := γ.step_eq (ZMod.intCast_zmod_cast (j : ZMod n)) true; have := γ.step j true; have := γ.sum j true; have := γ.sum (j + 1) true
  cases c <;> simp only [Stair.bits, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true] at * <;> omega

theorem bits_pred : γ.bits (j - 1) = c ↔ γ j c = γ (j - 1) c + 1 := by simpa using bits_eq (γ := γ) (j := j - 1) (c := c)

theorem Stair.succ_eq (γ : Stair P) (j : ℤ) : γ (j + 1) true = γ j true + (γ.bits j).toNat := by
  have := γ.step j true; have := bits_eq (γ := γ) (j := j) (c := true)
  revert this; cases γ.bits j <;> simp; omega

theorem straight_iff : γ.Straight c j ↔ γ.bits (j - 1) = c ∧ γ.bits j = c := by
  have := γ.step j c; have := γ.back j c; rw [bits_eq, bits_pred, Stair.Straight]; omega

theorem flip_iff : (∃ δ, Flip c k γ δ) ↔ ¬ γ.bits (k - 1) = c ∧ γ.bits k = c := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
  have := γ.back j c; rw [bits_eq, bits_pred]
  exact ⟨fun ⟨_, f⟩ => by have := f.corner; omega, fun h => exists_flip (by omega) h.2⟩

theorem Flip.bits (f : Flip c k γ δ) : δ.bits = FockOperators.toggle k γ.bits := by
  have a := flip_iff.1 ⟨_, f⟩; have b := flip_iff.1 ⟨_, f.symm⟩
  ext j; unfold FockOperators.toggle; split
  · grind
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
  rw [bits_eq, f.same (by push_cast; grind), f.same (by grind), ← bits_eq]

theorem exists_shift (h : δ.bits = γ.bits) : ∃ a, δ = γ.shift a := by
  have p : Function.Periodic (fun j => δ j true - γ j true) 1 := by simp [Stair.succ_eq, h]
  exact ⟨δ 0 true - γ 0 true, Stair.ext true fun j => by simp [Stair.shift, ← p.int_mul_eq j]⟩

variable [NeZero n]

theorem add_turns {f : ℤ → ℤ} (h : ∀ k, f (k + 1) = f k + (S k).toNat) (k j : ℤ) : f (k + j * n) = f k + j * ∑ i, ((S i).toNat : ℤ) := by
  have a (k : ℤ) (a : ℕ) : f (k + a) = f k + ∑ i ∈ range a, ((S (k + i)).toNat : ℤ) := by induction a <;> simp [← add_assoc, sum_range_succ, *]
  have b (k : ZMod n) : ∑ i ∈ range n, ((S (k + i)).toNat : ℤ) = ∑ i, ((S i).toNat : ℤ) :=
    sum_nbij' (fun i : ℕ => k + i) (fun i => (i - k).val) (by simp) (by simp [ZMod.val_lt]) (by simp +contextual [Nat.mod_eq_of_lt]) (by simp) (by simp)
  have p : Function.Periodic (fun j : ℤ => f (k + j * n) - j * ∑ i, ((S i).toNat : ℤ)) 1 := fun j => by simp only [add_one_mul, ← add_assoc, a, b]; ring
  simpa [sub_eq_iff_eq_add] using p.int_mul_eq j

theorem exists_bits : (∃ γ : Stair P, γ.bits = S) ↔ ∑ i, ((S i).toNat : ℤ) = P true := by
  refine ⟨fun ⟨γ, e⟩ => by simpa [e] using (add_turns (f := (γ · true)) γ.succ_eq 0 1).symm.trans (γ.period ..), fun e => ?_⟩
  obtain ⟨f, h⟩ : ∃ f : ℤ → ℤ, ∀ k, f (k + 1) = f k + (S k).toNat := by
    refine ⟨fun k => ∑ i ∈ range k.toNat, ((S (i : ℤ)).toNat : ℤ) - ∑ i ∈ range (-k).toNat, ((S (-i - 1 : ℤ)).toNat : ℤ), fun k => ?_⟩
    beta_reduce; by_cases 0 ≤ k
    · rw [show (k + 1).toNat = k.toNat + 1 by omega, show (-(k + 1)).toNat = (-k).toNat by omega, sum_range_succ, Int.toNat_of_nonneg ‹_›]; ring
    · rw [show (k + 1).toNat = k.toNat by omega, show (-k).toNat = (-(k + 1)).toNat + 1 by omega, sum_range_succ, show (-(-(k + 1)).toNat - 1 : ℤ) = k by omega]; ring
  obtain ⟨γ, d⟩ := Stair.exists_eq (P := P) true f (fun k => by have := h k; have := (S k).toNat_le; omega) (e ▸ add_turns h)
  refine ⟨γ, funext (ZMod.intCast_surjective.forall.2 fun j => ?_)⟩
  have := γ.succ_eq j; rw [d, d, h] at this; revert this; cases S j <;> cases γ.bits j <;> simp

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem FockOperators.acyclic (F : FockOperators n E) (P : Shape n) :
    Acyclic fun T : Set (ZMod n) => (⨅ k ∉ T, LinearMap.ker (F.wall k)) ⊓ (∑ k, F.N k).eqLocus ((P true : ℝ) • .id) := fun z m closed => by
  have := P.nontrivial
  have degree (x) : x ∈ (∑ k, F.N k).eqLocus ((P true : ℝ) • .id) ↔ ∀ S, (∃ γ : Stair P, γ.bits = S) ∨ F.part S x = 0 :=
    F.part_ext.trans <| forall_congr' fun S => by
      simp only [LinearMap.sum_apply, map_sum, F.part_N, ← sum_smul, LinearMap.smul_apply, map_smul, LinearMap.id_apply]
      rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, exists_bits, ← Int.cast_inj (α := ℝ)]; simp
  simp only [IsChain, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, F.wall_eq_zero, degree] at m ⊢
  obtain ⟨w, c, zero, eq⟩ := F.hops.exact (P := P) (z := fun l γ => F.part γ.bits (z l))
    ⟨fun {l k} ne => ⟨fun {c γ δ} f => by simpa [flip_iff.1 ⟨_, f⟩, f.bits] using (m.2 l).1 k ne γ.bits,
      fun {c γ j} e s => by simpa [← e, straight_iff.1 s] using (m.2 l).1 k ne γ.bits⟩,
      fun l γ a => by congr 2; ext; simp [Stair.bits, Stair.shift, add_right_comm _ a]⟩ (by simp [← map_delta, closed])
  obtain ⟨v, on, off⟩ : ∃ v : List (ZMod n) → (ZMod n → Bool) → E, (∀ l (γ : Stair P), v l γ.bits = w l γ) ∧ ∀ l S, (¬ ∃ γ : Stair P, γ.bits = S) → v l S = 0 :=
    ⟨fun l => Function.extend Stair.bits (w l) 0, fun l => Function.FactorsThrough.extend_apply (fun γ δ e => by obtain ⟨a, rfl⟩ := exists_shift e; exact c.shift ..) _,
      fun l => Function.extend_apply' _ _⟩
  have part (l S) : F.part S (∑ T, F.part T (v l T)) = F.part S (v l S) := by simp [F.part_part]
  refine ⟨fun l => ∑ S, F.part S (v l S), ⟨sum_eq_zero fun S _ => ?_, fun l => ?_⟩, funext fun l => F.part_ext.2 fun S => ?_⟩
  · obtain ⟨γ, rfl⟩ | h := em (∃ γ : Stair P, γ.bits = S)
    exacts [by simp [on, zero], by simp [off _ _ h]]
  · simp only [part]
    refine ⟨fun k ne => FockOperators.Meets.part fun S => ?_, fun S => or_iff_not_imp_left.2 fun h => by simp [off _ _ h]⟩
    obtain ⟨γ, rfl⟩ | h := em (∃ γ : Stair P, γ.bits = S) <;> split_ifs with e
    · obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
      rw [on]; exact (c.mem ne).straight rfl (straight_iff.2 ⟨e, rfl⟩)
    · obtain ⟨δ, f⟩ := flip_iff.2 ⟨e, rfl⟩
      rw [← f.bits, on, on, (c.mem ne).flip f]
    · simp [off _ _ h]
    rw [off _ _ h, off, map_zero]
    rintro ⟨γ, d⟩
    obtain ⟨δ, f⟩ := (flip_iff (γ := γ) (k := k)).2 ⟨by simpa [d, FockOperators.toggle] using e, rfl⟩
    exact h ⟨δ, by rw [f.bits, d, FockOperators.toggle_toggle]⟩
  rw [map_delta]; simp only [part]; rw [← map_delta]
  obtain ⟨γ, rfl⟩ | h := em (∃ γ : Stair P, γ.bits = S)
  · simp [on, eq, F.part_part]
  · simp [off _ _ h, ((m.2 l).2 S).resolve_left h, ← Pi.zero_def]

end SteinbergForms.Unitary.Flow
