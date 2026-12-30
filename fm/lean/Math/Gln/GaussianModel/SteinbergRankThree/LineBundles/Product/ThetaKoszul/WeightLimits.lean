import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Defs

namespace SteinbergRankThree.Lam
open Maass Half Bundles Filter MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H P' Γ' H' : Type} {ρ τ ρ' τ' : σ → H → P → ℝ≥0} {δ ε t : ℝ} {α : Type*}

@[simp] theorem bulk_apply (t) (i : σ) (g : H) (z : P) : bulk t i g z = size t i := rfl
@[simp] theorem bulk_zero : (bulk 0 : σ → H → P → ℝ≥0) = 1 := by ext : 3; simp
theorem bulk_add (s t) : (bulk (s + t) : σ → H → P → ℝ≥0) = bulk s * bulk t := by ext : 3; simp [size_add]
theorem bulk_bulk (s t) (ρ : σ → H → P → ℝ≥0) : bulk s * (bulk t * ρ) = bulk (s + t) * ρ := by rw [bulk_add, mul_assoc]

namespace Close

theorem symm (h : Close δ ρ τ) : Close δ τ ρ := Eventually.mono h fun _ h g z => (h g z).symm

theorem mono (h : Close δ ρ τ) (l : δ ≤ ε) : Close ε ρ τ :=
  Eventually.mono h fun _ h g z => ⟨(h g z).1.trans (by gcongr), (h g z).2.trans (by gcongr)⟩

theorem trans (a : Close δ ρ ρ') (b : Close ε ρ' τ) : Close (δ + ε) ρ τ := by
  filter_upwards [a, b] with i a b g z
  constructor
  · grw [size_add, mul_assoc, (a g z).1, (b g z).1]
  · grw [add_comm, size_add, mul_assoc, (b g z).2, (a g z).2]

theorem mul (a : Close δ ρ τ) (b : Close ε ρ' τ') : Close (δ + ε) (ρ * ρ') (τ * τ') := by
  filter_upwards [a, b] with i a b g z
  simp only [Pi.mul_apply, size_add, mul_mul_mul_comm (size δ i) (size ε i)]
  exact ⟨mul_le_mul' (a g z).1 (b g z).1, mul_le_mul' (a g z).2 (b g z).2⟩

theorem comp (h : Close δ ρ τ) (u : H' → H) (φ : P' → P) : Close δ (fun i g z => ρ i (u g) (φ z)) fun i g z => τ i (u g) (φ z) :=
  Eventually.mono h fun _ h _ _ => h _ _

theorem of_log {a b : σ → H → P → ℝ} (h : ∀ᶠ i in σ.𝒰, ∀ g z, |a i g z - b i g z| ≤ δ * σ.N i) :
    Close δ (fun i g z => (ℓ : ℝ≥0) ^ a i g z) fun i g z => (ℓ : ℝ≥0) ^ b i g z := h.mono fun i h g z => by
  simp only [size, ← NNReal.rpow_add Torus.ell_ne, Torus.rpow_le_iff]
  constructor <;> linarith [abs_le.1 (h g z)]

end Close

namespace Akin

theorem of_eq (e : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z = τ i g z) : Akin ρ τ := fun _ p => e.mono fun _ e g z => by
  simpa only [e, and_self] using le_mul_of_one_le_left' (one_le_size.2 p.le)

@[refl] theorem refl (ρ : σ → H → P → ℝ≥0) : Akin ρ ρ := of_eq (by simp)
theorem symm (h : Akin ρ τ) : Akin τ ρ := fun δ p => (h δ p).symm
theorem trans (a : Akin ρ ρ') (b : Akin ρ' τ) : Akin ρ τ := fun δ p => add_halves δ ▸ (a _ (half_pos p)).trans (b _ (half_pos p))
theorem mul (a : Akin ρ τ) (b : Akin ρ' τ') : Akin (ρ * ρ') (τ * τ') := fun δ p => add_halves δ ▸ (a _ (half_pos p)).mul (b _ (half_pos p))

theorem pow (a : Akin ρ τ) : ∀ n : ℕ, Akin (ρ ^ n) (τ ^ n)
  | 0 => by simp only [pow_zero]; rfl
  | n + 1 => by simpa only [pow_succ] using (pow a n).mul a

end Akin

theorem akin_bulk (t) : Akin (bulk t : σ → H → P → ℝ≥0) fun i _ _ => (ℓ : ℝ≥0) ^ expo t i * (ℓ : ℝ≥0)⁻¹ ^ expo (-t) i := fun δ p => by
  have h : Tendsto (fun i : σ => ((expo t i - expo (-t) i) / σ.N i : ℝ)) σ.𝒰 (nhds t) := by
    obtain l | l := le_total 0 t
    · simpa [exponent_eq_zero_of_nonpos (neg_nonpos.2 l)] using tendsto_exponent_div (σ := σ) l
    · simpa [exponent_eq_zero_of_nonpos l, neg_div] using (tendsto_exponent_div (σ := σ) (neg_nonneg.2 l)).neg
  convert Close.of_log (δ := δ) (a := fun (i : σ) (_ : H) (_ : P) => t * σ.N i) (b := fun i _ _ => expo t i - expo (-t) i) ?_ using 1
  · rfl
  · simp [NNReal.rpow_sub Torus.ell_ne, div_eq_mul_inv]
  filter_upwards [Metric.tendsto_nhds.1 h δ p, σ.tendsto_N.eventually_gt_atTop 0] with i h n _ _
  have n : (0 : ℝ) < σ.N i := mod_cast n
  rw [dist_comm, Real.dist_eq, sub_div' n.ne', abs_div, abs_of_pos n, div_lt_iff₀ n] at h
  exact h.le

variable [Leaf P] [TopologicalSpace H] [MeasureSpace H]

theorem IsWeight.near (h : IsWeight ρ) : IsNearWeight ρ := fun δ p => ⟨ρ, h, Akin.refl ρ δ p⟩

protected theorem IsWeight.bulk (h : IsWeight ρ) (t) : IsWeight (bulk t * ρ) := (IsMetric.size t).1.mul h

namespace IsNearWeight

protected theorem bulk (t) : IsNearWeight (bulk t : σ → H → P → ℝ≥0) := (IsMetric.size t).1.near

theorem mul (a : IsNearWeight ρ) (b : IsNearWeight τ) : IsNearWeight (ρ * τ) := fun δ p =>
  let ⟨_, u, c⟩ := a _ (half_pos p)
  let ⟨_, v, d⟩ := b _ (half_pos p)
  ⟨_, u.mul v, add_halves δ ▸ c.mul d⟩

theorem congr (h : IsNearWeight ρ) (a : Akin ρ τ) : IsNearWeight τ := fun δ p =>
  let ⟨_, u, c⟩ := h _ (half_pos p)
  ⟨_, u, add_halves δ ▸ (a _ (half_pos p)).symm.trans c⟩

end IsNearWeight

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P']
  [MulAction Γ' H'] {p : Polarisation P Γ} {j k : Cocycle σ P Γ}

theorem IsNef.isNefApproximable_of_isNef (h : IsNef ρ) (e : j.Keeps ρ) : IsNefApproximable j ρ := fun δ p => ⟨ρ, h, e, Akin.refl ρ δ p⟩
theorem IsWide.isGood (h : IsWide p.ω ρ) (e : j.Keeps ρ) : IsGood p j ρ := fun δ p => ⟨ρ, h, e, Akin.refl ρ δ p⟩
theorem IsGood.isNefApproximable_of_isGood (h : IsGood p j ρ) : IsNefApproximable j ρ := fun δ o => (h δ o).imp fun _ h => ⟨h.1.isNef p.ample, h.2⟩
theorem IsNefApproximable.near (h : IsNefApproximable j ρ) : IsNearWeight ρ := fun δ o => (h δ o).imp fun _ h => ⟨h.1.1, h.2.2⟩
theorem IsGood.near (h : IsGood p j ρ) : IsNearWeight ρ := h.isNefApproximable_of_isGood.near

theorem Polarisation.isGood (p : Polarisation P Γ) (h : 0 < t) : IsGood p (p.cocycle (σ := σ) t) (p.weight (H := H) t) :=
  (p.isWide h).isGood (p.keeps_weight t)

theorem _root_.SteinbergRankThree.Bundles.Line.Nef.isFair_of_nef {μ : Line P Γ H} (h : μ.Nef) (t) : IsNefApproximable (μ.cocycle (σ := σ) t) (μ.weight t) :=
  (h.isNef t).isNefApproximable_of_isNef (μ.keeps_weight t)

namespace IsNefApproximable

theorem one : IsNefApproximable (1 : Cocycle σ P Γ) (1 : σ → H → P → ℝ≥0) := IsNef.one.isNefApproximable_of_isNef (.const _)

theorem of_close (h : ∀ δ > 0, ∃ τ, IsNefApproximable j τ ∧ Close δ ρ τ) : IsNefApproximable j ρ := fun δ p =>
  let ⟨_, h, c⟩ := h _ (half_pos p)
  let ⟨_, u, k, d⟩ := h _ (half_pos p)
  ⟨_, u, k, add_halves δ ▸ c.trans d⟩

theorem congr (h : IsNefApproximable j ρ) (e : j.Same k) (a : Akin ρ τ) : IsNefApproximable k τ :=
  of_close fun δ p => ⟨ρ, fun ε o => (h ε o).imp fun _ h => ⟨h.1, h.2.1.same e, h.2.2⟩, (a δ p).symm⟩

protected theorem bulk (t) : IsNefApproximable (1 : Cocycle σ P Γ) (bulk t : σ → H → P → ℝ≥0) :=
  (IsNef.isNefApproximable_of_isNef (by ordinary) (.const _)).congr (.refl _) (akin_bulk t).symm

theorem mul (a : IsNefApproximable j ρ) (b : IsNefApproximable k τ) : IsNefApproximable (j * k) (ρ * τ) := fun δ p =>
  let ⟨_, u, e, c⟩ := a _ (half_pos p)
  let ⟨_, v, f, d⟩ := b _ (half_pos p)
  ⟨_, u.mul v, e.mul f, add_halves δ ▸ c.mul d⟩

theorem prod {s : Finset α} {j : α → Cocycle σ P Γ} {ρ : α → σ → H → P → ℝ≥0} (h : ∀ a ∈ s, IsNefApproximable (j a) (ρ a)) :
    IsNefApproximable (∏ a ∈ s, j a) (∏ a ∈ s, ρ a) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons a s n ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons] using h.1.mul (ih h.2)

theorem pow (a : IsNefApproximable j ρ) (n : ℕ) : IsNefApproximable (j ^ n) (ρ ^ n) := by simpa using prod (s := Finset.range n) fun _ _ => a

theorem comap (h : IsNefApproximable j ρ) (f : Map P' Γ' H' P Γ H) :
    IsNefApproximable (j.comap f.hom f.leaf f.isFn f.leaf_smul) fun i g z => ρ i (f.base g) (f.leaf z) := fun δ p =>
  let ⟨_, u, e, c⟩ := h δ p
  ⟨_, u.comp f.continuous f.measurable f.isFn, e.comap _ _ f.base_smul, c.comp _ _⟩

end IsNefApproximable

namespace IsGood

theorem mul (a : IsGood p j ρ) (b : IsNefApproximable k τ) : IsGood p (j * k) (ρ * τ) := fun δ p =>
  let ⟨_, u, e, c⟩ := a _ (half_pos p)
  let ⟨_, v, f, d⟩ := b _ (half_pos p)
  ⟨_, u.mul_right v, e.mul f, add_halves δ ▸ c.mul d⟩

protected theorem bulk (a : IsGood p j ρ) (t) : IsGood p j (bulk t * ρ) := by simpa only [mul_one, mul_comm ρ] using a.mul (.bulk t)

theorem congr (h : IsGood p j ρ) (e : j.Same k) (a : Akin ρ τ) : IsGood p k τ := fun δ p =>
  let ⟨_, u, k, c⟩ := h _ (half_pos p)
  ⟨_, u, k.same e, add_halves δ ▸ (a _ (half_pos p)).symm.trans c⟩

end IsGood
end SteinbergRankThree.Lam
