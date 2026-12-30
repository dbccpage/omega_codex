import Gln.GaussianModel.QuaternionForms.Statement.WeilGroup

noncomputable section
namespace QuaternionForms.Local.Fields
open Polynomial

set_option hygiene false in scoped notation "𝕂" => PadicAlgCl p
set_option hygiene false in scoped notation "𝕎" => WeilGroup p
set_option hygiene false in scoped notation "𝕀" => WeilGroup.inertia p

variable {p : ℕ} [hp : Fact p.Prime] {x y z s t : PadicAlgCl p} {c r : ℝ} {f n : ℕ}

theorem add_le (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x + y‖ ≤ c := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem add_lt (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x + y‖ < c := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
theorem sub_le (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := by rw [sub_eq_add_neg]; exact add_le a (by rwa [norm_neg])
theorem sub_lt (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x - y‖ < c := by rw [sub_eq_add_neg]; exact add_lt a (by rwa [norm_neg])
theorem near_le (a : ‖x - y‖ ≤ c) (b : ‖y - z‖ ≤ c) : ‖x - z‖ ≤ c := by simpa using add_le a b
theorem near_lt (a : ‖x - y‖ < c) (b : ‖y - z‖ < c) : ‖x - z‖ < c := by simpa using add_lt a b
theorem rev_le (a : ‖x - y‖ ≤ c) : ‖y - x‖ ≤ c := by rwa [norm_sub_rev]
theorem rev_lt (a : ‖x - y‖ < c) : ‖y - x‖ < c := by rwa [norm_sub_rev]
theorem le_of_near (a : ‖x - y‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x‖ ≤ c := by simpa using add_le a b
theorem mul_le (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ c) : ‖x * y‖ ≤ c := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) a).trans b
theorem mul_le' (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ 1) : ‖x * y‖ ≤ c := mul_comm y x ▸ mul_le b a
theorem pow_le (a : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a

theorem norm_eq_of_near (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne

theorem mul_near (a : ‖x‖ ≤ 1) (b : ‖t‖ ≤ 1) (h : ‖x - s‖ ≤ c) (k : ‖y - t‖ ≤ c) : ‖x * y - s * t‖ ≤ c := by
  convert add_le (mul_le a k) (mul_le b h) using 2; ring

theorem one_lt_p : 1 < (p : ℝ) := mod_cast hp.1.one_lt
theorem p_pos : 0 < (p : ℝ) := mod_cast hp.1.pos
theorem one_lt_q (h : 0 < f) : 1 < p ^ f := Nat.one_lt_pow h.ne' hp.1.one_lt
theorem norm_cast_eq : ‖(n : 𝕂)‖ = ‖(n : ℚ_[p])‖ := by simpa using PadicAlgCl.norm_extends p n
theorem norm_p : ‖(p : 𝕂)‖ = (p : ℝ)⁻¹ := by rw [norm_cast_eq, Padic.norm_p]
theorem norm_p_lt : ‖(p : 𝕂)‖ < 1 := by rw [norm_p]; exact inv_lt_one_of_one_lt₀ one_lt_p
theorem norm_p_pos : 0 < ‖(p : 𝕂)‖ := by rw [norm_p]; exact inv_pos.2 p_pos
theorem norm_nat (h : ¬p ∣ n) : ‖(n : 𝕂)‖ = 1 := by rwa [norm_cast_eq, Padic.norm_natCast_eq_one_iff, hp.1.coprime_iff_not_dvd]

theorem not_dvd_pred (h : 0 < f) : ¬p ∣ p ^ f - 1 := fun d => hp.1.not_dvd_one <| by
  simpa [Nat.sub_sub_self (one_lt_q (p := p) h).le] using Nat.dvd_sub (dvd_pow_self p h.ne') d

variable (p) in
def integers : Subring 𝕂 where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := add_le
  mul_mem' := mul_le
  neg_mem' := by simp

theorem add_pow_near (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) (f : ℕ) :
    ‖(x + y) ^ p ^ f - x ^ p ^ f - y ^ p ^ f‖ ≤ ‖(p : 𝕂)‖ * ‖y‖ * r ^ (p ^ f - 1) := by
  have pos := (norm_nonneg _).trans a
  rw [add_pow_prime_pow_eq' hp.1, sub_sub, add_sub_cancel_left, norm_mul, mul_assoc]
  gcongr
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => mul_le' ?_ (IsUltrametricDist.norm_natCast_le_one _ _)
  rw [Finset.mem_Ioo] at m
  rw [show p ^ f - k = p ^ f - k - 1 + 1 by omega, show p ^ f - 1 = k + (p ^ f - k - 1) by omega, pow_succ, ← mul_assoc, mul_comm, pow_add]
  simp only [norm_mul, norm_pow]; gcongr

theorem add_pow_le (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (f : ℕ) : ‖(x + y) ^ p ^ f - (x ^ p ^ f + y ^ p ^ f)‖ ≤ ‖(p : 𝕂)‖ := by
  rw [← sub_sub]; exact (add_pow_near a b f).trans (by simpa using mul_le_of_le_one_right (norm_nonneg (p : 𝕂)) b)

theorem near_of_pow (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (h : ‖x ^ p ^ f - y ^ p ^ f‖ < 1) : ‖x - y‖ < 1 := by
  have := sub_lt h ((add_pow_le b (sub_le a b) f).trans_lt norm_p_lt)
  rwa [add_sub_cancel, ← sub_sub, sub_sub_cancel, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.1.ne_zero)] at this

theorem norm_pow_sub_one (h : ‖x - 1‖ < 1) (cop : ¬p ∣ n) : ‖x ^ n - 1‖ = ‖x - 1‖ := by
  rw [← geom_sum_mul, norm_mul, norm_eq_of_near (y := n), norm_nat cop, one_mul]
  rw [norm_nat cop]
  simpa using (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .range n) (norm_nonneg _)
    fun i _ => PadicAbsoluteGaloisGroup.norm_pow_sub_le (le_of_near h.le norm_one.le) norm_one.le i).trans_lt h

theorem exists_root_near {P : Polynomial 𝕂} (m : P.Monic) (pos : 0 ≤ r) (h : ‖P.eval x‖ < r ^ P.natDegree) : ∃ y, P.eval y = 0 ∧ ‖x - y‖ < r := by
  contrapose! h
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic m, (IsAlgClosed.splits P).natDegree_eq_card_roots]
  refine le_of_le_of_eq ?_ (map_multiset_prod (normHom (α := 𝕂)) _).symm
  simpa using Multiset.prod_map_le_prod_map₀ (s := P.roots) (fun _ => r) (‖x - ·‖) (fun _ _ => pos) fun y k => h y (isRoot_of_mem_roots k)

theorem exists_nat_near {a : ℚ_[p]} (h : ‖a‖ ≤ 1) : ∃ n : ℕ, ‖algebraMap ℚ_[p] 𝕂 a - n‖ < 1 := by
  obtain ⟨n, -, k⟩ := PadicInt.exists_mem_range (p := p) ⟨a, h⟩
  exact ⟨n, by rw [← map_natCast (algebraMap ℚ_[p] 𝕂), ← map_sub, norm_algebraMap']; exact PadicInt.mem_nonunits.1 k⟩

theorem fermat (n : ℕ) : ‖(n : 𝕂) ^ p - n‖ < 1 := by
  induction n with
  | zero => simp [hp.1.ne_zero]
  | succ n h =>
    have := (add_pow_le (IsUltrametricDist.norm_natCast_le_one 𝕂 n) norm_one.le 1).trans_lt norm_p_lt
    exact near_lt (y := n ^ p + 1) (by simpa using this) (by simpa)

def Teich (t : 𝕂) : Prop := ∃ f > 0, t ^ p ^ f = t

theorem pow_pow_mul (h : t ^ p ^ f = t) (n : ℕ) : t ^ p ^ (f * n) = t := by
  induction n with
  | zero => simp
  | succ n k => rw [Nat.mul_succ, pow_add, pow_mul, k, h]

theorem pow_pred (h : t ^ p ^ f = t) (z : t ≠ 0) : t ^ (p ^ f - 1) = 1 := by
  rw [pow_sub₀ _ z (pow_pos hp.1.pos _), h]; simp [z]

theorem teich_iff : Teich t ↔ t = 0 ∨ ∃ n, ¬p ∣ n ∧ t ^ n = 1 := by
  refine ⟨fun ⟨f, pos, h⟩ => or_iff_not_imp_left.2 fun z => ⟨_, not_dvd_pred pos, pow_pred h z⟩, ?_⟩
  rintro (rfl | ⟨n, cop, h⟩)
  · exact ⟨1, one_pos, by simp [hp.1.ne_zero]⟩
  refine ⟨n.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at cop)), ?_⟩
  rw [pow_eq_pow_of_modEq (Nat.ModEq.pow_totient (hp.1.coprime_iff_not_dvd.2 cop)) h, pow_one]

theorem Teich.norm_eq (h : Teich t) (z : t ≠ 0) : ‖t‖ = 1 := by
  obtain ⟨n, cop, h⟩ := (teich_iff.1 h).resolve_left z
  exact (pow_eq_one_iff_of_nonneg (n := n) (norm_nonneg _) (by rintro rfl; simp at cop)).1 (by rw [← norm_pow, h, norm_one])

theorem Teich.le (h : Teich t) : ‖t‖ ≤ 1 := by
  by_cases z : t = 0
  exacts [by simp [z], (h.norm_eq z).le]

theorem Teich.pow (h : Teich t) (n : ℕ) : Teich (t ^ n) := h.imp fun f h => ⟨h.1, by rw [pow_right_comm, h.2]⟩
theorem Teich.map (h : Teich t) (σ : PadicAbsoluteGaloisGroup p) : Teich (σ t) := h.imp fun f h => ⟨h.1, by rw [← map_pow, h.2]⟩

theorem Teich.eq (h : Teich s) (k : Teich t) (l : ‖s - t‖ < 1) : s = t := by
  by_cases z : t = 0
  · subst z; by_contra z; simp [h.norm_eq z] at l
  obtain rfl | ⟨m, a, b⟩ := teich_iff.1 h
  · simp [k.norm_eq z] at l
  obtain ⟨n, c, d⟩ := (teich_iff.1 k).resolve_left z
  have e : ‖s / t - 1‖ = ‖s - t‖ := by rw [div_sub_one z, norm_div, k.norm_eq z, div_one]
  have := norm_pow_sub_one (e.trans_lt l) (hp.1.not_dvd_mul a c)
  rw [e, div_pow, pow_mul, pow_mul', b, d] at this
  simpa [sub_eq_zero] using this.symm

theorem exists_teich_of_near (pos : 0 < f) (h : ‖x ^ p ^ f - x‖ < 1) : ∃ t, t ^ p ^ f = t ∧ ‖x - t‖ < 1 := by
  simpa [sub_eq_zero] using exists_root_near (x := x) (P := X ^ p ^ f - X)
    (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast one_lt_q pos)) zero_le_one (by simpa)

instance finite_adjoin (x : 𝕂) : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {x}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)

theorem exists_teich (h : ‖x‖ ≤ 1) : ∃ t, Teich t ∧ ‖x - t‖ < 1 := by
  have := FiniteDimensional.proper ℚ_[p] (IntermediateField.adjoin ℚ_[p] {x})
  obtain ⟨y, -, g, mono, lim⟩ := (isCompact_closedBall 0 1).tendsto_subseq
    (x := fun n => IntermediateField.AdjoinSimple.gen ℚ_[p] x ^ p ^ n) fun n => mem_closedBall_zero_iff.2 (pow_le h _)
  obtain ⟨n, k⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq 1 one_pos
  obtain ⟨f, e⟩ := Nat.exists_eq_add_of_lt (mono n.lt_add_one)
  have k : ‖x ^ p ^ g (n + 1) - x ^ p ^ g n‖ < 1 := by have := k (n + 1) n.le_succ; rwa [dist_eq_norm] at this
  rw [e, add_assoc, pow_add, pow_mul'] at k
  exact (exists_teich_of_near f.succ_pos (near_of_pow (pow_le h _) h k)).imp fun t k => ⟨⟨_, f.succ_pos, k.1⟩, k.2⟩

theorem Teich.fixed (h : Teich t) (l : ‖x - t‖ < 1) {σ : PadicAbsoluteGaloisGroup p} (k : ‖σ x - x‖ < 1) : σ t = t :=
  (h.map σ).eq h (near_lt (by rw [← map_sub, PadicAbsoluteGaloisGroup.norm_apply]; exact rev_lt l) (near_lt k l))

variable {F : IntermediateField ℚ_[p] (PadicAlgCl p)} {π : PadicAlgCl p}

theorem Teich.mem (h : Teich t) (l : ‖x - t‖ < 1) (m : x ∈ F) : t ∈ F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
  exact fun σ k => h.fixed l (by simp [(F.mem_fixingSubgroup_iff σ).1 k x m])

structure Uniformiser (F : IntermediateField ℚ_[p] 𝕂) (π : 𝕂) : Prop where
  mem : π ∈ F
  lt : ‖π‖ < 1
  max : ∀ x ∈ F, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖

namespace Uniformiser
variable (h : Uniformiser F π)
include h

theorem p_le : ‖(p : 𝕂)‖ ≤ ‖π‖ := h.max _ (natCast_mem _ _) norm_p_lt
theorem pos : 0 < ‖π‖ := norm_p_pos.trans_le h.p_le
theorem ne : π ≠ 0 := norm_pos_iff.1 h.pos
theorem norm_eq (k : Uniformiser F x) : ‖x‖ = ‖π‖ := (h.max _ k.mem k.lt).antisymm (k.max _ h.mem h.lt)
theorem of_norm (m : x ∈ F) (e : ‖x‖ = ‖π‖) : Uniformiser F x := ⟨m, e ▸ h.lt, e ▸ h.max⟩

theorem primeNorm : PadicAbsoluteGaloisGroup.primeNorm F = ‖π‖ :=
  IsGreatest.csSup_eq ⟨⟨π, ⟨h.mem, h.lt⟩, rfl⟩, Set.forall_mem_image.2 fun _ k => h.max _ k.1 k.2⟩

theorem le_mul (a : x ∈ F) (b : y ∈ F) (l : ‖x‖ < ‖y‖) : ‖x‖ ≤ ‖π‖ * ‖y‖ := by
  have pos := (norm_nonneg _).trans_lt l
  simpa [div_le_iff₀ pos] using h.max _ (div_mem a b) (by rwa [norm_div, div_lt_one pos])

theorem exists_pow (m : x ∈ F) (l : ‖x‖ ≤ 1) (z : x ≠ 0) : ∃ n : ℕ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨n, a, b⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 z) l h.pos h.lt
  exact ⟨n, b.eq_of_not_lt fun k => a.not_ge (by simpa [pow_succ'] using h.le_mul m (pow_mem h.mem n) (by simpa))⟩

theorem move_le {σ : PadicAbsoluteGaloisGroup p} (k : ∀ t ∈ F, Teich t → σ t = t) (m : x ∈ F) (l : ‖x‖ ≤ 1) : ‖σ x - x‖ ≤ ‖σ π - π‖ := by
  suffices ∀ n : ℕ, ‖σ x - x‖ ≤ ‖σ π - π‖ ⊔ ‖π‖ ^ n from le_of_forall_gt_imp_ge_of_dense fun c l =>
    let ⟨n, a⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt l) h.lt; (this n).trans (max_le l.le a.le)
  intro n
  induction n generalizing x with
  | zero => exact le_max_of_le_right (sub_le (by simpa) (by simpa))
  | succ n ih =>
    obtain ⟨t, a, b⟩ := exists_teich l
    have d := sub_mem m (a.mem b m)
    have e : ‖(x - t) / π‖ ≤ 1 := by rw [norm_div, div_le_one h.pos]; exact h.max _ d b
    rw [show σ x - x = σ π * (σ ((x - t) / π) - (x - t) / π) + (x - t) / π * (σ π - π) by
      have := h.ne; have : σ π ≠ 0 := by simpa
      rw [map_div₀, map_sub, k t (a.mem b m) a]; field_simp; ring]
    refine add_le ?_ (mul_le e le_sup_left)
    obtain i | i := le_max_iff.1 (ih (div_mem d h.mem) e)
    · exact le_max_of_le_left (mul_le (by simpa using h.lt.le) i)
    · exact le_max_of_le_right (by rw [norm_mul, PadicAbsoluteGaloisGroup.norm_apply, pow_succ']; gcongr)

end Uniformiser
end QuaternionForms.Local.Fields
