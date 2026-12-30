import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Gluing

noncomputable section

namespace DeRhamLocal.IdentityAux

open Matrix Finset WittVector

local notation "ad" => Finset.HasAntidiagonal.antidiagonal

section Algebra

variable {A : Type} [CommRing A] {d : Type} [Fintype d] [DecidableEq d]

def conv (h : ℕ → d → A) (C : ℕ → Matrix d d A) (k : ℕ) : d → A := ∑ x ∈ ad k, h x.1 ᵥ* C x.2

omit [DecidableEq d] in
theorem conv_eq (h : ℕ → d → A) (C : ℕ → Matrix d d A) (k : ℕ) :
    conv h C k = ∑ x ∈ range k, h x ᵥ* C (k - x) + h k ᵥ* C 0 := by
  rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => h a ᵥ* C b), sum_range_succ, Nat.sub_self]

def solve (C : ℕ → Matrix d d A) (Q : Matrix d d A) (Z : ℕ → d → A) (k : ℕ) : d → A :=
  (Z k - ∑ x : Fin k, solve C Q Z x ᵥ* C (k - x)) ᵥ* Q
termination_by k
decreasing_by exact x.2

theorem exists_conv (C : ℕ → Matrix d d A) {Q : Matrix d d A} (inv : Q * C 0 = 1) (Z : ℕ → d → A) :
    ∃ h, ∀ k, conv h C k = Z k := by
  refine ⟨solve C Q Z, fun k => ?_⟩
  rw [conv_eq, solve.eq_1 C Q Z k, vecMul_vecMul, inv, vecMul_one,
    Finset.sum_range (fun x => solve C Q Z x ᵥ* C (k - x))]
  abel

omit [DecidableEq d] in
theorem vecMul_mem (I : AddSubgroup A) {M : Matrix d d A} (hM : ∀ a ∈ I, ∀ e e', a * M e e' ∈ I) {v : d → A}
    (hv : ∀ e, v e ∈ I) (e : d) : (v ᵥ* M) e ∈ I :=
  I.sum_mem fun e' _ => hM _ (hv e') e' e

theorem mem_of_conv (I : AddSubgroup A) {C : ℕ → Matrix d d A} {Q : Matrix d d A} (inv : Q * C 0 = 1)
    (hC : ∀ k, ∀ a ∈ I, ∀ e e', a * C k e e' ∈ I) (hQ : ∀ a ∈ I, ∀ e e', a * Q e e' ∈ I)
    {h : ℕ → d → A} {P : ℕ} (hZ : ∀ k ≤ P, ∀ e, conv h C k e ∈ I) : ∀ k ≤ P, ∀ e, h k e ∈ I := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have e1 : h k = (conv h C k - ∑ x ∈ range k, h x ᵥ* C (k - x)) ᵥ* Q := by
      rw [conv_eq, add_sub_cancel_left, vecMul_vecMul, mul_eq_one_comm.1 inv, vecMul_one]
    rw [e1]
    refine vecMul_mem I hQ fun e => I.sub_mem (hZ k hk e) ?_
    rw [Finset.sum_apply]
    exact I.sum_mem fun x hx => vecMul_mem I (hC _) (ih x (mem_range.1 hx) ((mem_range.1 hx).le.trans hk)) e

theorem sum_ad_assoc {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → ℕ → M) (k : ℕ) :
    ∑ x ∈ ad k, ∑ y ∈ ad x.2, f x.1 y.1 y.2 = ∑ x ∈ ad k, ∑ y ∈ ad x.1, f y.1 y.2 x.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun z => ⟨(z.1.1 + z.2.1, z.2.2), (z.1.1, z.2.1)⟩)
    (fun z => ⟨(z.2.1, z.2.2 + z.1.2), (z.2.2, z.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ hz
    simp only [mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hz ⊢
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · obtain ⟨-, rfl⟩ := hz; rfl
  · obtain ⟨-, rfl⟩ := hz; rfl

theorem pow_dvd_of_conv {C c E : ℕ → Matrix d d A} {Q : Matrix d d A} (inv : Q * C 0 = 1) {t α : A}
    (change : ∀ k, c k = ∑ x ∈ ad k, t ^ x.1 • (E x.1 * C x.2)) {S u : ℕ → d → A}
    (hS : ∀ k, S k = ∑ x ∈ ad k, t ^ x.1 • (u x.1 ᵥ* c x.2)) {h : ℕ → d → A} {P : ℕ}
    (hZ : ∀ k ≤ P, ∀ e, t ^ P ∣ conv h C k e - α * S k e) : ∀ k ≤ P, ∀ e, t ^ k ∣ h k e := by
  have e1 : ∀ k, S k = conv (fun s => t ^ s • conv u E s) C k := by
    intro k
    simp only [hS, change, conv, vecMul_sum, smul_sum, sum_vecMul]
    rw [sum_ad_assoc (fun a b c => t ^ a • u a ᵥ* (t ^ b • (E b * C c)))]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, vecMul_smul, smul_vecMul, vecMul_vecMul, smul_smul,
      pow_add]
  have := mem_of_conv (Ideal.span {t ^ P}).toAddSubgroup inv (h := fun s => h s - α • t ^ s • conv u E s)
    (P := P) (fun k a ha e e' => Ideal.mul_mem_right _ _ ha) (fun a ha e e' => Ideal.mul_mem_right _ _ ha)
    (fun k hk e => by
      have := Ideal.mem_span_singleton.2 (hZ k hk e)
      rw [e1] at this
      convert this using 1
      simp only [conv, sub_vecMul, smul_vecMul, sum_sub_distrib, ← smul_sum, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rfl)
  intro k hk e
  have h1 : t ^ P ∣ h k e - α * (t ^ k * conv u E k e) := Ideal.mem_span_singleton.1 (this k hk e)
  have h2 := dvd_add ((pow_dvd_pow t hk).trans h1) ((dvd_mul_right (t ^ k) (conv u E k e)).mul_left α)
  rwa [sub_add_cancel] at h2

omit [DecidableEq d] in
theorem sum_conv (x : A) (h : ℕ → d → A) (C : ℕ → Matrix d d A) (n : ℕ) :
    ∑ k ∈ range n, x ^ k • conv h C k = ∑ k ∈ range n, x ^ k • h k ᵥ* ∑ j ∈ range (n - k), x ^ j • C j := by
  simp only [vecMul_sum, smul_sum]
  rw [← sum_range_diag_flip n (fun k j => x ^ k • h k ᵥ* (x ^ j • C j))]
  refine sum_congr rfl fun k _ => ?_
  rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => h a ᵥ* C b), smul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [vecMul_smul, smul_smul, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))]

def shift (t : A) (N : ℕ) (h : ℕ → A) (a : ℕ) : A := ∑ k ∈ range N, (-t) ^ (k - a) * k.choose a * h k

theorem shift_eq_zero (t : A) {N a : ℕ} (h : ℕ → A) (le : N ≤ a) : shift t N h a = 0 :=
  sum_eq_zero fun k hk => by simp [Nat.choose_eq_zero_of_lt ((mem_range.1 hk).trans_le le)]

theorem sum_shift (s t : A) {N n : ℕ} (le : N ≤ n) (h : ℕ → A) :
    ∑ a ∈ range n, s ^ a * shift t N h a = ∑ k ∈ range N, (s - t) ^ k * h k := by
  simp only [shift, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sub_eq_add_neg, add_pow, sum_mul]
  symm
  have : range (k + 1) ⊆ range n := range_subset_range.2 ((mem_range.1 hk).trans_le le)
  refine (sum_subset this fun a _ ha => ?_).trans (sum_congr rfl fun a _ => by ring)
  simp [Nat.choose_eq_zero_of_lt (show k < a by simpa using ha)]

end Algebra

variable {p : ℕ} [Fact p.Prime]

theorem norm_tail_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [IsUltrametricDist W]
    {x : ℚ_[p]} {c : ℕ → W} {s : W} (h : HasSum (fun k => x ^ k • c k) s) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (bound : ∀ k, ‖c k‖ ≤ A * B ^ k) (le : ‖x‖ * B ≤ 1) (n : ℕ) :
    ‖s - ∑ k ∈ range n, x ^ k • c k‖ ≤ ‖x‖ ^ n * (A * B ^ n) := by
  have h' := (hasSum_nat_add_iff' n).2 h
  rw [← h'.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
  rw [norm_smul, norm_pow]
  calc ‖x‖ ^ (k + n) * ‖c (k + n)‖ ≤ ‖x‖ ^ (k + n) * (A * B ^ (k + n)) := by gcongr; exact bound _
    _ = (‖x‖ * B) ^ k * (‖x‖ ^ n * (A * B ^ n)) := by ring
    _ ≤ 1 * (‖x‖ ^ n * (A * B ^ n)) := by gcongr; exact pow_le_one₀ (by positivity) le
    _ = _ := one_mul _

end DeRhamLocal.IdentityAux
