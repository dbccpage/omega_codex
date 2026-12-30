import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

namespace ShtukaTheory.Theta
open Filter Matrix

variable {I : Index} {m n k : Type} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]

def ModerateMatrix (A : I → Matrix m n ℤ) : Prop := ∀ a b, I.Moderate fun i => A i a b

namespace ModerateMatrix
variable {A A' : I → Matrix m n ℤ}

omit [Fintype m] [Fintype k] [DecidableEq m] in
theorem mul {B : I → Matrix n k ℤ} (h : ModerateMatrix A) (h' : ModerateMatrix B) : ModerateMatrix fun i => A i * B i := fun a b => by
  simp only [mul_apply, Int.cast_sum, Int.cast_mul]
  exact .sum fun c _ => (h a c).mul (h' c b)

omit [Fintype m] [Fintype n] [DecidableEq m] in
theorem transpose (h : ModerateMatrix A) : ModerateMatrix fun i => (A i)ᵀ := fun a b => h b a

theorem det {A : I → Matrix m m ℤ} (h : ModerateMatrix A) : I.Moderate fun i => ((A i).det : ℤ) := by
  simp only [det_apply', Int.cast_sum, Int.cast_mul, Int.cast_prod]
  exact .sum fun σ _ => (Index.Moderate.const _).mul (.prod fun a _ => h _ _)

theorem adjugate {A : I → Matrix m m ℤ} (h : ModerateMatrix A) : ModerateMatrix fun i => (A i).adjugate := fun a b => by
  simp only [adjugate_apply]
  refine det fun c d => ?_
  by_cases e : c = b <;> simp only [updateRow_apply, e, ite_true, ite_false]
  exacts [.const _, h _ _]

omit [DecidableEq m] in
theorem exists_size (h : ModerateMatrix A) : ∃ c ≥ 0, ∀ a b, I.SizeLE (fun i => A i a b) c := by
  have (a : m) (b : n) : ∀ᶠ c in atTop, I.SizeLE (fun i => A i a b) c :=
    (h a b).elim fun c hc => (eventually_ge_atTop c).mono fun _ => hc.mono
  exact ((eventually_ge_atTop 0).and (eventually_all.2 fun a => eventually_all.2 (this a))).exists

theorem exists_right (h : ModerateMatrix A) (e : ∀ᶠ i in I.𝒰, ∃ B : Matrix n m ℤ, A i * B = 1) :
    ∃ B : I → Matrix n m ℤ, ModerateMatrix B ∧ ∀ᶠ i in I.𝒰, A i * B i = 1 := by
  obtain ⟨B, e⟩ := I.skolem e
  let d i := (A i * (A i)ᵀ).det
  have md : I.Moderate fun i => d i := (h.mul h.transpose).det
  have ne : ∀ᶠ i in I.𝒰, d i ≠ 0 := e.mono fun i e z => by
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 z
    have : v ᵥ* A i = 0 := dotProduct_self_eq_zero.1 <| by
      rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hv, dotProduct_zero]
    exact v0 (by rw [← vecMul_one v, ← e, ← vecMul_vecMul, this, zero_vecMul])
  let r i : Matrix n m ℤ := .of fun a b => B i a b % d i
  let q i : Matrix n m ℤ := .of fun a b => B i a b / d i
  have mr : ModerateMatrix r := fun a b => md.abs.of_le <| ne.mono fun i z => by
    have : |r i a b| ≤ |d i| := (abs_of_nonneg (Int.emod_nonneg _ z)).trans_le (Int.emod_lt_abs _ z).le
    exact_mod_cast this
  have key : ∀ᶠ i in I.𝒰, A i * r i + d i • (A i * q i) = 1 := e.mono fun i e => by
    rw [← Matrix.mul_smul, ← Matrix.mul_add, ← e]
    congr 1; ext a b; exact Int.emod_add_mul_ediv _ _
  have mq : ModerateMatrix fun i => A i * q i := fun a b =>
    ((Index.Moderate.const (((1 : Matrix m m ℤ) a b : ℤ) : ℝ)).sub (h.mul mr a b)).abs.of_le <| by
      filter_upwards [key, ne] with i key z
      have : |(A i * q i) a b| ≤ |(1 : Matrix m m ℤ) a b - (A i * r i) a b| := by
        rw [← key, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs z)
      exact_mod_cast this
  refine ⟨fun i => r i + (A i)ᵀ * (A i * (A i)ᵀ).adjugate * (A i * q i), fun a b => ?_, key.mono fun i key => ?_⟩
  · simp only [Matrix.add_apply, Int.cast_add]
    exact (mr a b).add ((h.transpose.mul (h.mul h.transpose).adjugate).mul mq a b)
  · rw [Matrix.mul_add, ← Matrix.mul_assoc (A i) _ (A i * q i), ← Matrix.mul_assoc (A i), mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, key]

theorem exists_left {A : I → Matrix n m ℤ} (h : ModerateMatrix A) (e : ∀ᶠ i in I.𝒰, ∃ B : Matrix m n ℤ, B * A i = 1) :
    ∃ B : I → Matrix m n ℤ, ModerateMatrix B ∧ ∀ᶠ i in I.𝒰, B i * A i = 1 := by
  obtain ⟨B, mB, e⟩ := h.transpose.exists_right (e.mono fun i ⟨B, e⟩ => ⟨Bᵀ, by rw [← transpose_mul, e, transpose_one]⟩)
  exact ⟨_, mB.transpose, e.mono fun i e => by simpa using congrArg Matrix.transpose e⟩

end ModerateMatrix
end ShtukaTheory.Theta
