import Gln.GaussianModel.SteinbergForms.Minors.Nets.LogarithmicMetric

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Picard MvPolynomial MeasureTheory Topology Filter
variable [Datum] {ι κ : Type} [Fintype ι] [Fintype κ] {χ χ' : Poly ι →ₗ[ℝ] ℝ} {𝒮 𝒯 : Set (Set LeafGroup)}

def Bounded (χ : Poly ι →ₗ[ℝ] ℝ) : Prop := ∀ T : Finset (Poly ι), ∃ C, ∀ x,
  (∀ o : Germ ι, ∃ c : Poly ι → ℝ, (∀ t, |c t| ≤ 1) ∧ o.res x = ∑ t ∈ T, c t • o.res t) → |χ x| ≤ C

structure IsCycle (χ : Poly ι →ₗ[ℝ] ℝ) : Prop where
  bounded : Bounded χ
  vertical {μ ν : Lines ι} : Line.Like μ.1 ν.1 → ∀ x, χ (X μ * x) = χ (X ν * x)

theorem IsCycle.mul_right (h : IsCycle χ) (y : Poly ι) : IsCycle (χ ∘ₗ LinearMap.mulRight ℝ y) := by
  classical
  refine ⟨fun T => ?_, fun l x => by simpa [mul_assoc] using h.vertical l (x * y)⟩
  obtain rfl | p := eq_or_ne y 0
  · exact ⟨0, by simp⟩
  have inj := mul_left_injective₀ p
  refine (h.bounded (T.image (· * y))).imp fun C h x k => h _ fun o => ?_
  obtain ⟨c, l, e⟩ := k o
  refine ⟨c ∘ Function.invFun (· * y), fun _ => l _, ?_⟩
  simp only [Finset.sum_image inj.injOn, Function.comp, show ∀ t, Function.invFun (· * y) (t * y) = t from Function.leftInverse_invFun inj,
    LinearMap.mulRight_apply, map_mul, e, Finset.sum_mul, smul_mul_assoc]

theorem Bounded.eq_zero (h : Bounded χ) {x} (k : ∀ o : Germ ι, o.res x = 0) : χ x = 0 := by_contra fun p => by
  obtain ⟨C, h⟩ := h ∅
  have := le_of_abs_le (h (((C + 1) / χ x) • x) fun o => ⟨0, by simp [k]⟩)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ p] at this; linarith

def divisor (e : Edge ι) : Poly ι := X ⟨_, twist_mem e⟩ - X ⟨_, graph_mem e⟩

variable (ι) in
def canonicalLineAlgebra : Subalgebra ℝ (Poly ι) := Algebra.adjoin ℝ (.range fun c : ι × Fin 2 => X ⟨_, canon_mem c.1 c.2⟩)

def HasSmall (𝒮 : Set (Set LeafGroup)) : Prop := ∀ u : LeafGroup, ∃ N ∈ 𝓝 u, ∀ U ⊆ N, IsOpen U → volume (frontier U) = 0 → U ∈ 𝒮

theorem HasSmall.inter (a : HasSmall 𝒮) (b : HasSmall 𝒯) : HasSmall (𝒮 ∩ 𝒯) := fun u =>
  let ⟨_, p, h⟩ := a u; let ⟨_, q, k⟩ := b u
  ⟨_, inter_mem p q, fun U s o z => ⟨h U (s.trans Set.inter_subset_left) o z, k U (s.trans Set.inter_subset_right) o z⟩⟩

theorem HasSmall.of_eventually (h : ∀ u : LeafGroup, ∀ᶠ U in (𝓝 u).smallSets, U ∈ 𝒮) : HasSmall 𝒮 := fun u =>
  (eventually_smallSets.1 (h u)).imp fun _ h => ⟨h.1, fun U s _ _ => h.2 U s⟩

def HasNumbers (χ : Poly ι →ₗ[ℝ] ℝ) (p : κ × Fin 2 → ι) (k : (κ → LeafGroup) → ℝ) : Prop := ∃ 𝒮, HasSmall 𝒮 ∧
  ∀ e : κ → Edge ι, (∀ i, (e i).U ∈ 𝒮 ∧ (e i).a = p (i, 0) ∧ (e i).b = p (i, 1)) →
    χ (∏ i, divisor (e i) ^ (2 * m)) = ∫ u in .pi .univ fun i => (e i).U, k u ∧
      ∀ q ∈ canonicalLineAlgebra ι, ∀ j : κ → ℕ, (∀ i, 1 ≤ j i ∧ j i ≤ 2 * m) → (∃ i, j i < 2 * m) → χ (q * ∏ i, divisor (e i) ^ j i) = 0

end SteinbergForms.Minors
