import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.FieldDivision

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open Polynomial
variable {K : Type} [Field K] {r m b r' m' b' : K} {f : K[X][X]} {d i j : ℕ} {Γ Γ' : ℕ → ℕ → Prop} {Y : Submodule K K[X][X]}

def term (r m b : K) (f : K[X][X]) (i j : ℕ) : K := (taylor b ((taylor (C r * X + C m) f).coeff i)).coeff j

def mon (r m b : K) (i j : ℕ) : K[X][X] := C ((X - C b) ^ j) * (X - C (C r * X + C m)) ^ i

def terms (r m b : K) (Γ : ℕ → ℕ → Prop) : Submodule K K[X][X] where
  carrier := {f | ∀ i j, ¬Γ i j → term r m b f i j = 0}
  zero_mem' := by simp [term]
  add_mem' := by simp +contextual [term]
  smul_mem' := by simp +contextual [term]

theorem mem_terms : f ∈ terms r m b Γ ↔ ∀ i j, term r m b f i j ≠ 0 → Γ i j := forall₂_congr fun _ _ => not_imp_comm

theorem mon_mem (h : Γ i j) : mon r m b i j ∈ terms r m b Γ := fun k l n => by
  simp only [term, mon, taylor_mul, taylor_C, taylor_pow, map_sub (taylor (C r * X + C m)), taylor_X, add_sub_cancel_right, coeff_C_mul_X_pow]
  split_ifs <;> simp [coeff_X_pow]
  grind

theorem terms_le (h : ∀ i j, Γ i j → mon r m b i j ∈ Y) : terms r m b Γ ≤ Y := fun f k => by
  rw [← sum_taylor_eq f (C r * X + C m)]
  refine Y.sum_mem fun i _ => ?_
  beta_reduce
  rw [← sum_taylor_eq (coeff _ i) b, Polynomial.sum, map_sum, Finset.sum_mul]
  refine Y.sum_mem fun j n => ?_
  convert Y.smul_mem (term r m b f i j) (h i j (mem_terms.1 k i j (mem_support_iff.1 n))) using 1
  simp [mon, term, Algebra.smul_def, mul_assoc]

theorem mul_mem_terms (x y z : K) (h : f ∈ terms r m b Γ) (k : ∀ i j, Γ i j → (x = 0 ∨ Γ' (i + 1) j) ∧ (y = 0 ∨ Γ' i (j + 1)) ∧ (z = 0 ∨ Γ' i j)) :
    f * (x • mon r m b 1 0 + y • mon r m b 0 1 + z • 1) ∈ terms r m b Γ' := by
  have t (Y : Submodule K K[X][X]) (f g) : f ∈ Y.comap (LinearMap.mulRight K g) ↔ f * g ∈ Y := Submodule.mem_comap
  refine (t ..).1 (terms_le (fun i j g => (t ..).2 ?_) h)
  have s {x : K} {i j} (h : x = 0 ∨ Γ' i j) : x • mon r m b i j ∈ terms r m b Γ' := h.elim (by simp +contextual) fun h => Submodule.smul_mem _ _ (mon_mem h)
  obtain ⟨p, q, t⟩ := k i j g
  refine (congrArg (· ∈ terms r m b Γ') ?_).mp (add_mem (add_mem (s p) (s q)) (s t))
  simp only [mon, Algebra.smul_def, C_pow]; ring

theorem mon_mem_terms (i j) : mon r m b i j ∈ terms r' m' b' fun k l => k ≤ i ∧ k + l ≤ i + j ∧ (r = r' → l ≤ j ∧ (m = m' → i ≤ k)) ∧
    (b = b' → j ≤ l ∧ (r * b + m = r' * b + m' → i + j ≤ k + l)) := by
  induction i with
  | zero => induction j with
    | zero => convert mon_mem (r := r') (i := 0) (j := 0) _ using 1 <;> simp [mon]
    | succ j h =>
      convert mul_mem_terms 0 1 (b' - b) h _ using 1
      · simp [mon, Algebra.smul_def]; ring
      · grind
  | succ i h =>
    convert mul_mem_terms 1 (r' - r) ((r' - r) * b' + m' - m) h _ using 1
    · simp [mon, Algebra.smul_def]; ring
    · refine fun k l g => ⟨?_, ?_, ?_⟩ <;> grind

theorem exists_terms (n : b ≠ b') (h : term r m b f i j ≠ 0) : ∃ k l t, term r m b f i k ≠ 0 ∧ term r m b' f i l ≠ 0 ∧ term r m b f i t ≠ 0 ∧ k + l ≤ t := by
  unfold term at *
  generalize (taylor _ f).coeff i = g at *
  have z : g ≠ 0 := by rintro rfl; simp at h
  have o (c) : (taylor c g).coeff (g.rootMultiplicity c) ≠ 0 := by
    rw [rootMultiplicity_eq_natTrailingDegree]; exact coeff_natTrailingDegree_ne_zero.2 (by simpa [← taylor_apply])
  refine ⟨_, _, g.natDegree, o b, o b', by simpa, ?_⟩
  simpa [natDegree_mul, X_sub_C_ne_zero] using natDegree_le_of_dvd
    ((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 n).isUnit).pow.mul_dvd (g.pow_rootMultiplicity_dvd b) (g.pow_rootMultiplicity_dvd b')) z

def blocks (d : ℕ) (r m b : K) (Γ : ℕ → ℕ → Prop) : Submodule K K[X][X] := terms r m b fun i j => Γ (i / d) (j / d)

theorem blocks_inf : blocks d r m b Γ ⊓ blocks d r m b Γ' = blocks d r m b fun i j => Γ i j ∧ Γ' i j := by
  ext; simp [blocks, mem_terms, forall_and]

theorem blocks_cover (h : ∀ i j, Γ i j → blocks d r m b (· = i ∧ · = j) ≤ Y) : blocks d r m b Γ ≤ Y := terms_le fun _ _ g => h _ _ g (mon_mem ⟨rfl, rfl⟩)

theorem blocks_le (h : ∀ i j k l, Γ i j → k ≤ i → k + l ≤ i + j + 1 → (r = r' → l ≤ j ∧ (m = m' → i ≤ k)) →
    (b = b' → j ≤ l ∧ (r * b + m = r' * b + m' → i + j ≤ k + l + 1)) → Γ' k l) : blocks d r m b Γ ≤ blocks d r' m' b' Γ' := by
  have s {i j k l : ℕ} (h : k + l ≤ i + j) : k / d + l / d ≤ i / d + j / d + 1 := (Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right h)).trans (by
    obtain rfl | p := d.eq_zero_or_pos
    · simp
    · rw [Nat.add_div p]; split_ifs <;> omega)
  refine terms_le fun i j g => mem_terms.2 fun k l n => ?_
  obtain ⟨p, q, u, v⟩ := mem_terms.1 (mon_mem_terms i j) k l n
  exact h _ _ _ _ g (Nat.div_le_div_right p) (s q) (fun e => ⟨Nat.div_le_div_right (u e).1, fun e' => Nat.div_le_div_right ((u e).2 e')⟩)
    fun e => ⟨Nat.div_le_div_right (v e).1, fun e' => s ((v e).2 e')⟩

theorem blocks_two (n : b ≠ b') (w : ℕ) : blocks d r m b (· + · < w + 4) ⊓ blocks d r m b (w ≤ · + · + 1) ⊓ blocks d r m b' (w ≤ · + · + 1) ≤
    blocks d r m b fun _ j => j ≤ 8 := fun f ⟨⟨p, q⟩, s⟩ => mem_terms.2 fun i j h => by
  obtain ⟨k, l, t, x, y, z, e⟩ := exists_terms n h
  have := Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (c := d) e)
  have := mem_terms.1 p _ _ h
  have := mem_terms.1 p _ _ z
  have := mem_terms.1 q _ _ x
  have := mem_terms.1 s _ _ y
  beta_reduce at *
  omega

end RankTwoForms.Integers.Pascal.Intrinsic
