import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.JordanChevalley
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.PrimitiveVectors

open Matrix
open IsNilpotent (exp)

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {k n m : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure IsDegree {G : Type} [Group G] (deg : ℕ → G → Prop) : Prop where
  one : deg 0 1
  mul : ∀ {i j φ ψ}, deg i φ → deg j ψ → deg (i + j) (φ * ψ)
  inv_mul : ∀ {i j φ ψ}, deg i φ → deg (i + j) ψ → deg j (φ⁻¹ * ψ)
  conj : ∀ {j φ} (ψ), deg j φ → deg j (ψ⁻¹ * φ * ψ)

theorem commute_exp_smul {x N : Matrix n n k} (h : Commute x N) (c : k) : Commute x (exp (c • N)) := by
  unfold IsNilpotent.exp
  exact Commute.sum_right _ _ _ fun i _ => ((h.smul_right c).pow_right i).smul_right _

omit [CharZero k] in
theorem mul_pow_eq_smul {N T : Matrix n n k} {c : k} (h : N * T = c • (T * N)) (j : ℕ) : N * T ^ j = c ^ j • (T ^ j * N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul, ← mul_assoc, pow_succ]

omit [CharZero k] in
theorem exists_average {H : Type} [Group H] (ρ : H →* Matrix n n k) (P : Subgroup H) [P.FiniteIndex] {z : Matrix n n k}
    (hz : ∀ τ ∈ P, Commute z (ρ τ)) : ∃ S : Finset (Matrix n n k), S.Nonempty ∧ (∀ x ∈ S, ∃ τ, ρ τ * z * ρ τ⁻¹ = x) ∧
      ∀ σ, Commute (∑ x ∈ S, x) (ρ σ) := by
  have cancel : ∀ σ : H, ρ σ * ρ σ⁻¹ = 1 := fun σ => by rw [← map_mul, mul_inv_cancel, map_one]
  have cancel' : ∀ σ : H, ρ σ⁻¹ * ρ σ = 1 := fun σ => by rw [← map_mul, inv_mul_cancel, map_one]
  have comp : ∀ (σ τ : H) (x : Matrix n n k), ρ σ * (ρ τ * x * ρ τ⁻¹) * ρ σ⁻¹ = ρ (σ * τ) * x * ρ (σ * τ)⁻¹ := fun σ τ x => by
    rw [_root_.mul_inv_rev, map_mul, map_mul]
    simp only [mul_assoc]
  have fin : (Set.range fun τ : H => ρ τ * z * ρ τ⁻¹).Finite := by
    refine (Set.finite_range fun q : H ⧸ P => ρ q.out * z * ρ q.out⁻¹).subset ?_
    rintro _ ⟨τ, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul P τ
    refine ⟨QuotientGroup.mk τ, ?_⟩
    have fix : ρ h * z * ρ (h : H)⁻¹ = z := by rw [← (hz h h.2).eq, mul_assoc, cancel, mul_one]
    show ρ (QuotientGroup.mk τ : H ⧸ P).out * z * ρ (QuotientGroup.mk τ : H ⧸ P).out⁻¹ = ρ τ * z * ρ τ⁻¹
    rw [hh, ← comp, fix]
  have mem : ∀ x, x ∈ fin.toFinset ↔ ∃ τ, ρ τ * z * ρ τ⁻¹ = x := fun x => by
    rw [Set.Finite.mem_toFinset]; exact Set.mem_range
  have maps : ∀ σ : H, ∀ x ∈ fin.toFinset, ρ σ * x * ρ σ⁻¹ ∈ fin.toFinset := fun σ x hx => by
    obtain ⟨τ, rfl⟩ := (mem x).1 hx
    exact (mem _).2 ⟨σ * τ, (comp σ τ z).symm⟩
  refine ⟨fin.toFinset, ⟨_, (mem _).2 ⟨1, rfl⟩⟩, fun x hx => (mem x).1 hx, fun σ => ?_⟩
  have key : ∑ x ∈ fin.toFinset, ρ σ * x * ρ σ⁻¹ = ∑ x ∈ fin.toFinset, x := by
    refine Finset.sum_nbij' (fun x => ρ σ * x * ρ σ⁻¹) (fun x => ρ σ⁻¹ * x * ρ σ⁻¹⁻¹) (maps σ) (maps σ⁻¹) ?_ ?_ fun _ _ => rfl
    · intro x _
      show ρ σ⁻¹ * (ρ σ * x * ρ σ⁻¹) * ρ σ⁻¹⁻¹ = x
      rw [comp, inv_mul_cancel, _root_.inv_one, map_one, one_mul, mul_one]
    · intro x _
      show ρ σ * (ρ σ⁻¹ * x * ρ σ⁻¹⁻¹) * ρ σ⁻¹ = x
      rw [comp, mul_inv_cancel, _root_.inv_one, map_one, one_mul, mul_one]
  rw [← Finset.sum_mul, ← Finset.mul_sum] at key
  generalize ∑ x ∈ fin.toFinset, x = s at key ⊢
  have := congrArg (· * ρ σ) key
  simp only [mul_assoc, cancel', mul_one] at this
  exact this.symm

def IsDegree.inertia {G : Type} [Group G] {deg : ℕ → G → Prop} (hd : IsDegree deg) : Subgroup G where
  carrier := {τ | deg 0 τ}
  one_mem' := hd.one
  mul_mem' := fun h h' => hd.mul (i := 0) (j := 0) h h'
  inv_mem' := fun {τ} h => by
    have := hd.inv_mul (i := 0) (j := 0) h hd.one
    rwa [mul_one] at this

theorem IsDegree.pow {G : Type} [Group G] {deg : ℕ → G → Prop} (hd : IsDegree deg) {j : ℕ} {χ : G} (h : deg j χ) (r : ℕ) :
    deg (j * r) (χ ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact hd.one
  | succ r ih => rw [pow_succ, Nat.mul_succ]; exact hd.mul ih h

theorem criterion [IsAlgClosed k] (e : k →+* ℂ) {G : Type} [Group G] {deg : ℕ → G → Prop} (hd : IsDegree deg) {act : ℕ → G → Matrix n n k}
    {N : Matrix n n k} {Q : ℕ} {w : ℤ} (two : 2 ≤ Q) (act_mul : ∀ {i j φ ψ}, deg i φ → deg j ψ → act (i + j) (φ * ψ) = act i φ * act j ψ)
    (shifts : ∀ {j φ}, 0 < j → deg j φ → N * act j φ = (Q : k) ^ j • (act j φ * N))
    (unit : ∀ {j φ}, deg j φ → IsUnit (act j φ)) (nil : IsNilpotent N) (O : Subgroup G) [O.Normal] [O.FiniteIndex]
    (near : ∀ τ ∈ O, deg 0 τ → ∃ c : k, act 0 τ = exp (c • N)) {φ : G} (one : deg 1 φ) (pure : ReciprocityAllWeights.WeightMonodromy₂.IsPure (act 1 φ) N Q w)
    (once : ∀ x : Matrix n n k, Commute x N → (∀ τ, deg 0 τ → Commute x (act 0 τ)) →
      act 1 φ * (act 1 φ * x * (act 1 φ)⁻¹ - x) * (act 1 φ)⁻¹ - (act 1 φ * x * (act 1 φ)⁻¹ - x) = 0 → act 1 φ * x * (act 1 φ)⁻¹ - x = 0)
    {j : ℕ} {χ : G} (pos : 0 < j) (hχ : deg j χ) : IsSemisimple (act j χ) := by
  have act_one : act 0 1 = 1 := by
    have h := act_mul hd.one hd.one
    rw [mul_one, Nat.add_zero] at h
    exact (unit hd.one).mul_left_cancel (by rw [← h, mul_one])
  have act_pow : ∀ {i ψ}, deg i ψ → ∀ r : ℕ, act (i * r) (ψ ^ r) = act i ψ ^ r := by
    intro i ψ h r
    induction r with
    | zero => rw [pow_zero, pow_zero]; exact act_one
    | succ r ih => rw [pow_succ, pow_succ, Nat.mul_succ, act_mul (hd.pow h r) h, ih]
  have Q0 : (Q : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have Q1 : ∀ r : ℕ, 0 < r → (Q : k) ^ r ≠ 1 := fun r hr h => by
    have h' : Q ^ r = 1 := by exact_mod_cast h
    have := Nat.one_lt_pow hr.ne' (show 1 < Q by omega)
    omega
  have rel : N * act 1 φ = (Q : k) • (act 1 φ * N) := by simpa only [pow_one] using shifts Nat.one_pos one
  have uΦ := unit one
  have dΦ : IsUnit (act 1 φ).det := (Matrix.isUnit_iff_isUnit_det _).1 uΦ
  have idx : 0 < O.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have degφ : ∀ r : ℕ, deg r (φ ^ r) := fun r => by simpa only [one_mul] using hd.pow one r
  have actφ : ∀ r : ℕ, act r (φ ^ r) = act 1 φ ^ r := fun r => by simpa only [one_mul] using act_pow one r
  have across : ∀ {i ψ τ}, deg i ψ → deg 0 τ → act 0 τ * act i ψ = act i ψ * act 0 (ψ⁻¹ * τ * ψ) := by
    intro i ψ τ h hτ
    have h1 := act_mul hτ h
    have h2 := act_mul h (hd.conj ψ hτ)
    rw [Nat.zero_add] at h1
    rw [Nat.add_zero, show ψ * (ψ⁻¹ * τ * ψ) = τ * ψ by group] at h2
    rw [← h1, h2]
  have inN : ∀ τ, deg 0 τ → Commute (act 0 τ) N := fun τ hτ => by
    have h := shifts Nat.one_pos (show deg 1 (φ * τ) from hd.mul one hτ)
    have h2 : act 1 (φ * τ) = act 1 φ * act 0 τ := act_mul one hτ
    rw [h2, pow_one, ← mul_assoc, rel, smul_mul_assoc] at h
    have h3 := smul_right_injective _ Q0 h
    rw [mul_assoc, mul_assoc] at h3
    exact (uΦ.mul_left_cancel h3).symm
  obtain ⟨ν, νnil, ss, comm⟩ := exists_nilpotent_part uΦ
  have commΦ : ∀ X, Commute X (act 1 φ) → Commute ν X := fun X h =>
    comm X 1 1 Nat.one_pos one_ne_zero (by rw [pow_one, one_smul]; exact h.eq)
  have νN : Commute ν N := comm N 1 Q Nat.one_pos Q0 (by rw [pow_one]; exact rel)
  have νI : ∀ τ, deg 0 τ → Commute ν (act 0 τ) := fun τ hτ => by
    have hO : φ ^ O.index ∈ O := O.pow_index_mem φ
    have hmem : (φ ^ O.index)⁻¹ * τ * φ ^ O.index * τ⁻¹ ∈ O := by
      have := O.mul_mem (O.inv_mem hO) (Subgroup.Normal.conj_mem inferInstance _ hO τ)
      simpa only [mul_assoc] using this
    have hτ' : deg 0 τ⁻¹ := hd.inertia.inv_mem (show τ ∈ hd.inertia from hτ)
    have hdeg : deg 0 ((φ ^ O.index)⁻¹ * τ * φ ^ O.index * τ⁻¹) := hd.mul (i := 0) (j := 0) (hd.conj _ hτ) hτ'
    obtain ⟨c, hc⟩ := near _ hmem hdeg
    have h1 := act_mul hdeg hτ
    rw [inv_mul_cancel_right, Nat.add_zero, hc] at h1
    have h2 := across (degφ O.index) hτ
    rw [h1, actφ, ← mul_assoc, mul_exp_eq_conj nil (mul_pow_eq_smul rel _) (Q1 _ idx)] at h2
    generalize c / ((Q : k) ^ O.index - 1) = d at h2
    have e1 := exp_mul_exp_neg nil d
    have e2 := exp_mul_exp_neg nil (-d)
    rw [neg_neg] at e2
    have h3 : Commute ν (exp (-d • N) * act 0 τ) := comm _ O.index 1 idx one_ne_zero (by
      rw [one_smul, mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc])
    have h4 := (commute_exp_smul νN d).mul_right h3
    rwa [← mul_assoc, e1, one_mul] at h4
  have ssΦ : IsSemisimple (act 1 φ) := by
    refine ss (by_contra fun ne => ?_)
    obtain ⟨z, zN, tr⟩ := exists_commute_trace_ne_zero e pure two rel ne (commΦ _ (Commute.refl _)) νN
    let ρ : hd.inertia →* Matrix n n k :=
      { toFun := fun τ => act 0 τ
        map_one' := act_one
        map_mul' := fun σ τ => act_mul (i := 0) (j := 0) σ.2 τ.2 }
    have ρN : ∀ τ, Commute (ρ τ) N := fun τ => inN τ τ.2
    have ρν : ∀ τ, Commute ν (ρ τ) := fun τ => νI τ τ.2
    obtain ⟨S, hS, conj, avg⟩ := exists_average ρ (O.subgroupOf hd.inertia) (z := z) (fun τ hτ => by
      obtain ⟨c, hc⟩ := near τ (Subgroup.mem_subgroupOf.1 hτ) τ.2
      show Commute z (act 0 τ)
      rw [hc]
      exact commute_exp_smul zN c)
    let Z : Submodule k (Matrix n n k) :=
      { carrier := {x | Commute x N ∧ ∀ τ, deg 0 τ → Commute x (act 0 τ)}
        add_mem' := fun ha hb => ⟨ha.1.add_left hb.1, fun τ hτ => (ha.2 τ hτ).add_left (hb.2 τ hτ)⟩
        zero_mem' := ⟨Commute.zero_left _, fun _ _ => Commute.zero_left _⟩
        smul_mem' := fun c _ ha => ⟨ha.1.smul_left c, fun τ hτ => (ha.2 τ hτ).smul_left c⟩ }
    have step : ∀ x A B : Matrix n n k, A * act 1 φ = act 1 φ * B → Commute x B → Commute (act 1 φ * x * (act 1 φ)⁻¹) A := by
      intro x A B h hx
      refine uΦ.mul_right_cancel ?_
      calc act 1 φ * x * (act 1 φ)⁻¹ * A * act 1 φ = act 1 φ * x * ((act 1 φ)⁻¹ * act 1 φ) * B := by
            rw [mul_assoc _ A, h]; simp only [mul_assoc]
        _ = act 1 φ * B * x := by rw [Matrix.nonsing_inv_mul _ dΦ, mul_one, mul_assoc, hx.eq, mul_assoc]
        _ = A * act 1 φ * x * ((act 1 φ)⁻¹ * act 1 φ) := by rw [Matrix.nonsing_inv_mul _ dΦ, mul_one, h]
        _ = A * (act 1 φ * x * (act 1 φ)⁻¹) * act 1 φ := by simp only [mul_assoc]
    have keeps : ∀ x ∈ Z, act 1 φ * x * (act 1 φ)⁻¹ ∈ Z := fun x hx =>
      ⟨step x N ((Q : k) • N) (by rw [rel, mul_smul_comm]) (hx.1.smul_right _),
        fun τ hτ => step x _ _ (across one hτ) (hx.2 _ (hd.conj φ hτ))⟩
    have memZ : ∑ x ∈ S, x ∈ Z := by
      refine ⟨Commute.sum_left _ _ _ fun x hx => ?_, fun τ hτ => avg ⟨τ, hτ⟩⟩
      obtain ⟨τ, rfl⟩ := conj x hx
      exact ((ρN τ).mul_left zN).mul_left (ρN _)
    have zero := trace_mul_eq_zero uΦ νnil commΦ Z keeps (fun x hx => once x hx.1 hx.2) _ memZ
    have each : ∀ x ∈ S, (ν * x).trace = (ν * z).trace := fun x hx => by
      obtain ⟨τ, rfl⟩ := conj x hx
      rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← (ρν τ⁻¹).eq, mul_assoc, ← mul_assoc (ρ τ⁻¹), ← map_mul,
        inv_mul_cancel, map_one, one_mul]
    rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul] at zero
    exact mul_ne_zero (Nat.cast_ne_zero.2 hS.card_pos.ne') tr zero
  have hpos : 0 < j * O.index := Nat.mul_pos pos idx
  have hmem : (φ ^ (j * O.index))⁻¹ * χ ^ O.index ∈ O :=
    O.mul_mem (O.inv_mem (by rw [pow_mul]; exact O.pow_index_mem _)) (O.pow_index_mem χ)
  have hdeg : deg 0 ((φ ^ (j * O.index))⁻¹ * χ ^ O.index) := hd.inv_mul (j := 0) (degφ _) (hd.pow hχ _)
  obtain ⟨c, hc⟩ := near _ hmem hdeg
  have h := act_mul (degφ (j * O.index)) hdeg
  rw [mul_inv_cancel_left, Nat.add_zero, hc, actφ, act_pow hχ] at h
  refine IsSemisimple.of_pow (unit hχ) idx ?_
  rw [h, isSemisimple_mul_exp_iff nil (mul_pow_eq_smul rel _) (Q1 _ hpos)]
  exact IsSemisimple.pow ssΦ _

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
