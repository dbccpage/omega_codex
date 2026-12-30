import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.TensorFunctions
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Module Submodule
variable {R H X Y I : Type} [Ring R] [AddCommGroup H] [Module R H] [Module ℂ H] {θ : I → X → ℂ} {E F : I → Submodule ℂ (X → ℂ)} {φ : X → I → H}

variable (R H) in
def mix (θ : I → X → ℂ) (E : I → Submodule ℂ (X → ℂ)) : Submodule R (X → I → H) :=
  span R {φ | ∃ (g : I → X → ℂ) (v : H), (∀ a, g a ∈ E a) ∧ φ = fun y a => (g a y / θ a y) • v}

theorem mix_mono (h : E ≤ F) : mix R H θ E ≤ mix R H θ F := span_mono fun _ ⟨g, v, m, e⟩ => ⟨g, v, fun a => h a (m a), e⟩

theorem map_mix (y : Y → X) : (mix R H θ E).map (.funLeft R _ y) = mix R H (fun a t => θ a (y t)) fun a => (E a).map (.funLeft ℂ ℂ y) := by
  rw [mix, map_span]
  refine congrArg _ (Set.ext fun φ => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨g, v, m, rfl⟩, rfl⟩
    exact ⟨_, v, fun a => mem_map_of_mem (m a), rfl⟩
  · rintro ⟨g, v, m, rfl⟩
    choose k m e using m
    exact ⟨_, ⟨k, v, m, rfl⟩, by simp only [← e]; rfl⟩

variable [Algebra ℂ R] [IsScalarTower ℂ R H]

variable (R H) in
def unmix (θ : I → X → ℂ) : (X → I → H) →ₗ[R] I → X → H where
  toFun φ a x := θ a x • φ x a
  map_add' _ _ := by ext; simp
  map_smul' r φ := by ext a x; exact smul_comm _ r _

variable [Fintype I]

theorem mix_eq (n : ∀ a x, θ a x ≠ 0) : mix R H θ E = (pi .univ fun a => tensor R H (E a)).comap (unmix R H θ) := by
  classical
  refine le_antisymm (span_le.2 ?_) fun φ m => ?_
  · rintro _ ⟨g, v, m, rfl⟩ a -
    simpa [unmix, smul_smul, mul_div_cancel₀, n] using smul_mem_tensor (R := R) (m a) v
  let L (a) : (X → H) →ₗ[R] X → I → H := .pi fun x => LinearMap.single R (fun _ => H) a ∘ₗ ((θ a x)⁻¹ • .proj x)
  have k (a) : tensor R H (E a) ≤ (mix R H θ E).comap (L a) := tensor_le.2 fun g m v => subset_span
    ⟨Pi.single a g, v, fun b => by by_cases h : b = a <;> simp [h, m], by ext x b; by_cases h : b = a <;> simp [L, h, smul_smul, div_eq_inv_mul]⟩
  rw [show φ = ∑ a, L a (unmix R H θ φ a) by ext x b; simp [L, unmix, n]]
  exact sum_mem fun a _ => k a (m a trivial)

variable [∀ a, FiniteDimensional ℂ (E a)]

theorem mem_mix (n : ∀ a x, θ a x ≠ 0) : φ ∈ mix R H θ E ↔ ∀ a (l : Dual ℂ H), (fun x => θ a x * l (φ x a)) ∈ E a := by
  simp [mix_eq n, mem_tensor, unmix, Function.comp_def]

variable [HasDim R]

theorem dim_mix (n : ∀ a x, θ a x ≠ 0) (h : dim (⊤ : Submodule R H) = 1) : dim (mix R H θ E) = (∑ a, finrank ℂ (E a) : ℕ) := by
  rw [← dim_map_eq (f := unmix R H θ), mix_eq n, map_comap_eq_of_surjective, dim_pi]
  · simp [dim_tensor, h]
  · exact fun w => ⟨fun x a => (θ a x)⁻¹ • w a x, by ext; simp [unmix, n]⟩
  · exact fun φ _ z => by ext x a; simpa [unmix, n] using congrFun₂ z a x

theorem realDim_mix (n : ∀ a x, θ a x ≠ 0) (h : dim (⊤ : Submodule R H) = 1) : realDim (mix R H θ E) = ∑ a, (finrank ℂ (E a) : ℝ) := by
  rw [realDim, dim_mix n h, ENNReal.toReal_natCast, Nat.cast_sum]
