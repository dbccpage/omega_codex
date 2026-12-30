import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal Pointwise
open Function Set

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 𝕜' : Coef} {Y Y' : Set P} {ρ σ : P → ℝ≥0} {f : P → Cl} {α : Type*}

def maxNorm (s : Finset (P → Cl)) (z : P) : ℝ≥0 := s.sup fun g => ‖g z‖₊

def NefOn (𝕜 : Coef) (Y : Set P) (ρ : P → ℝ≥0) : Prop := ∃ s : Finset (P → Cl), (∀ g ∈ s, IsFn 𝕜 g) ∧ EqOn (maxNorm s) ρ Y

def Nef (𝕜 : Coef) (ρ : P → ℝ≥0) : Prop := ∀ R, NefOn 𝕜 (region P R) ρ

def Domain (𝕜 : Coef) (Y : Set P) : Prop :=
  ∃ (R : ℕ) (s : Finset (P → Cl)), (∀ g ∈ s, IsFn 𝕜 g) ∧ Y = {z ∈ region P R | ∀ g ∈ s, ‖g z‖₊ ≤ 1}

structure IsPeak (ω : P → ℝ≥0) (C : ℕ) (θ : P → Cl) : Prop where
  isFn : IsFn ⊥ θ
  inv : IsFn ⊥ fun z => (θ z)⁻¹
  ne_zero (z) : θ z ≠ 0
  le (z) : ‖θ z‖₊ ≤ ω z
  decay (y z) : (‖θ y‖₊ / ω y * (‖θ z‖₊ / ω z)) ^ C * height z ≤ (ℓ * height y) ^ C

def Ample (ω : P → ℝ≥0) : Prop :=
  (∀ z, 0 < ω z) ∧ ∃ C, ∀ R, ∃ s : Finset (P → Cl), (∀ θ ∈ s, IsPeak ω C θ) ∧ EqOn (maxNorm s) ω (region P R)

theorem domain_region (𝕜 : Coef) (R) : Domain 𝕜 (region P R) := ⟨R, ∅, by simp⟩

theorem Domain.mono (h : Domain 𝕜 Y) (l : 𝕜 ≤ 𝕜') : Domain 𝕜' Y := let ⟨R, s, a, b⟩ := h; ⟨R, s, fun g m => (a g m).mono l, b⟩

namespace NefOn

theorem mono (h : NefOn 𝕜 Y ρ) (l : 𝕜 ≤ 𝕜') : NefOn 𝕜' Y ρ := h.imp fun _ h => ⟨fun g m => (h.1 g m).mono l, h.2⟩
theorem subset (h : NefOn 𝕜 Y ρ) (l : Y' ⊆ Y) : NefOn 𝕜 Y' ρ := h.imp fun _ h => ⟨h.1, h.2.mono l⟩
theorem congr (h : NefOn 𝕜 Y ρ) (e : EqOn ρ σ Y) : NefOn 𝕜 Y σ := h.imp fun _ h => ⟨h.1, h.2.trans e⟩
theorem _root_.SteinbergRankThree.Half.IsFn.nefOn (h : IsFn 𝕜 f) : NefOn 𝕜 Y (‖f ·‖₊) := ⟨{f}, by simpa, fun _ _ => by simp [maxNorm]⟩
theorem zero : NefOn 𝕜 Y 0 := ⟨∅, by simp, fun _ _ => rfl⟩
theorem one : NefOn 𝕜 Y 1 := isFn_one.nefOn.congr fun _ _ => nnnorm_one

theorem sup (a : NefOn 𝕜 Y ρ) (b : NefOn 𝕜 Y σ) : NefOn 𝕜 Y (ρ ⊔ σ) := by
  classical
  obtain ⟨⟨s, a, c⟩, t, b, d⟩ := And.intro a b
  exact ⟨s ∪ t, Finset.forall_mem_union.2 ⟨a, b⟩, fun z m => by rw [Pi.sup_apply, ← c m, ← d m]; exact Finset.sup_union⟩

theorem mul (a : NefOn 𝕜 Y ρ) (b : NefOn 𝕜 Y σ) : NefOn 𝕜 Y (ρ * σ) := by
  classical
  obtain ⟨⟨s, a, c⟩, t, b, d⟩ := And.intro a b
  refine ⟨s * t, Finset.forall_mem_image₂.2 fun f m g n => (a f m).mul (b g n), fun z m => ?_⟩
  rw [Pi.mul_apply, ← c m, ← d m, maxNorm.eq_1 s, NNReal.finset_sup_mul]
  exact (Finset.sup_image₂_left ..).trans (by simp [maxNorm, NNReal.mul_finset_sup])

theorem pow (a : NefOn 𝕜 Y ρ) (n : ℕ) : NefOn 𝕜 Y (ρ ^ n) := n.rec (pow_zero ρ ▸ one) fun n h => pow_succ ρ n ▸ h.mul a
theorem prod {s : Finset α} {ρ : α → P → ℝ≥0} (h : ∀ i ∈ s, NefOn 𝕜 Y (ρ i)) : NefOn 𝕜 Y (∏ i ∈ s, ρ i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h
theorem finsetSup {s : Finset α} {ρ : α → P → ℝ≥0} (h : ∀ i ∈ s, NefOn 𝕜 Y (ρ i)) : NefOn 𝕜 Y (s.sup ρ) :=
  Finset.sup_induction zero (fun _ a _ => sup a) h
theorem of_closure {𝓡 : Set (P → ℝ≥0)} (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) (m : σ ∈ Submonoid.closure 𝓡) : NefOn 𝕜 Y σ :=
  Submonoid.closure_induction h one (fun _ _ _ _ => mul) m

theorem comp (h : NefOn 𝕜 Y ρ) {φ : Q → P} (k : IsFn 𝕜 φ) {Z} (l : MapsTo φ Z Y) : NefOn 𝕜 Z fun z => ρ (φ z) := by
  classical
  obtain ⟨s, a, e⟩ := h
  exact ⟨s.image (· ∘ φ), Finset.forall_mem_image.2 fun g m => (a g m).comp k, fun z m => (Finset.sup_image ..).trans (e (l m))⟩

end NefOn

namespace Nef

theorem mono (h : Nef 𝕜 ρ) (l : 𝕜 ≤ 𝕜') : Nef 𝕜' ρ := fun R => (h R).mono l
theorem _root_.SteinbergRankThree.Half.IsFn.nef (h : IsFn 𝕜 f) : Nef 𝕜 (‖f ·‖₊) := fun _ => h.nefOn
theorem one : Nef 𝕜 (1 : P → ℝ≥0) := fun _ => .one
theorem sup (a : Nef 𝕜 ρ) (b : Nef 𝕜 σ) : Nef 𝕜 (ρ ⊔ σ) := fun R => (a R).sup (b R)
theorem mul (a : Nef 𝕜 ρ) (b : Nef 𝕜 σ) : Nef 𝕜 (ρ * σ) := fun R => (a R).mul (b R)
theorem pow (a : Nef 𝕜 ρ) (n : ℕ) : Nef 𝕜 (ρ ^ n) := fun R => (a R).pow n
theorem prod {s : Finset α} {ρ : α → P → ℝ≥0} (h : ∀ i ∈ s, Nef 𝕜 (ρ i)) : Nef 𝕜 (∏ i ∈ s, ρ i) := fun R => .prod fun i m => h i m R
theorem finsetSup {s : Finset α} {ρ : α → P → ℝ≥0} (h : ∀ i ∈ s, Nef 𝕜 (ρ i)) : Nef 𝕜 (s.sup ρ) := fun R => .finsetSup fun i m => h i m R
theorem ell (n : ℤ) : Nef 𝕜 fun _ : P => (ℓ : ℝ≥0) ^ n := by
  simpa using (isFn_const (P := P) (zpow_mem (natCast_mem 𝕜 ℓ) (-n))).nef

end Nef
end SteinbergRankThree.Half
