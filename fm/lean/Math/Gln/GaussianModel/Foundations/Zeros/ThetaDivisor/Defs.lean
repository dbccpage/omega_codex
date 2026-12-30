import Gln.GaussianModel.Foundations.Zeros.AnalyticHypotheses

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology
variable {Z : Flow} (τ : (Z → ℝ) → ℝ)

def traceSq (A : Z → ℝ) : ℝ := τ (conv (transpose A) A)

structure IsTrace : Prop where
  add {A B} : A ∈ flowTestFunctions Z → B ∈ flowTestFunctions Z → τ (A + B) = τ A + τ B
  smul {A} (t : ℝ) : A ∈ flowTestFunctions Z → τ (t • A) = t * τ A
  comm {A B} : A ∈ flowTestFunctions Z → B ∈ flowTestFunctions Z → τ (conv A B) = τ (conv B A)
  transpose {A} : A ∈ flowTestFunctions Z → τ (Zeros.transpose A) = τ A
  nonneg {A} : A ∈ flowTestFunctions Z → 0 ≤ traceSq τ A
  bounded {B} : B ∈ flowTestFunctions Z → ∃ C, ∀ A ∈ flowTestFunctions Z, traceSq τ (conv B A) ≤ C * traceSq τ A
  continuous {A} : A ∈ flowTestFunctions Z → Continuous fun z => τ (shift z A)
  integral {A B} : A ∈ flowTestFunctions Z → B ∈ flowTestFunctions Z → ∫ z, τ (shift z A) * B z = τ (conv A B)

structure DegreesLe (M : Z → ℝ) (α α' : ℝ) : Prop where
  integrable : Integrable M
  integrable' : Integrable fun z => Z.exp z * M z
  mass : mass M ≤ α
  comass : comass M ≤ α'

def Margin (f : Z → ℝ) (α α' : ℝ) : Prop :=
  ∀ η > 0, ∃ (ι : Type) (_ : Finite ι), ∀ ε > 0, ∃ (u : ι → Z → ℝ) (M m : Z → ℝ), DegreesLe M α α' ∧ DegreesLe m η η ∧
    (∀ j, u j ∈ flowTestFunctions Z ∧ 0 ≤ u j ∧ u j ≤ M ∧ traceSq τ (f + u j) ≤ ε) ∧ ∀ z, ∃ j, u j z ≤ m z

def HasMargins : Prop := ∀ f ∈ flowTestFunctions Z, ∀ α > 0, ∃ α', Margin τ f α α'

def theta (t : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, l => t l
  | k + 1, l => t l * theta t k 0 - (k + 1) * theta t k (l + 1)

def moment (f : Z → ℝ) (l : ℕ) : ℝ := τ ((conv (conv (transpose f) f))^[l] (conv (transpose f) f))

def ThetaNonneg : Prop := ∀ f ∈ flowTestFunctions Z, 0 ≤ f → ∀ k, 0 ≤ theta (moment τ f) k 0

theorem tendsto_theta {α : Type*} {F : Filter α} {t : α → ℕ → ℝ} {g : ℝ} (h : ∀ l, Tendsto (t · l) F (𝓝 g)) (k l : ℕ) :
    Tendsto (fun n => theta (t n) k l) F (𝓝 (∏ m ∈ Finset.range (k + 1), (g - m))) := by
  induction k generalizing l with
  | zero => simpa [theta] using h l
  | succ k ih =>
    convert ((h l).mul (ih 0)).sub ((ih (l + 1)).const_mul (k + 1 : ℝ)) using 2
    · rfl
    · rw [Finset.prod_range_succ]; push_cast; ring

theorem ThetaNonneg.exists_nat {τ : (Z → ℝ) → ℝ} (H : ThetaNonneg τ) {α : Type*} {F : Filter α} [F.NeBot] {f : α → Z → ℝ}
    {g : ℝ} (hf : ∀ᶠ n in F, f n ∈ flowTestFunctions Z ∧ 0 ≤ f n) (h : ∀ l, Tendsto (fun n => moment τ (f n) l) F (𝓝 g)) :
    ∃ n : ℕ, g = n := by
  have H (k) : 0 ≤ ∏ m ∈ Finset.range (k + 1), (g - m) :=
    ge_of_tendsto (tendsto_theta h k 0) (hf.mono fun n h => H _ h.1 h.2 k)
  by_contra! h
  obtain ⟨k, hk⟩ := exists_nat_gt g
  have pos := (H k).lt_of_ne' (Finset.prod_ne_zero_iff.2 fun m _ => sub_ne_zero.2 (h m))
  have := H (k + 1)
  rw [Finset.prod_range_succ] at this
  push_cast at this
  nlinarith

end GaussianFoundations.Zeros
