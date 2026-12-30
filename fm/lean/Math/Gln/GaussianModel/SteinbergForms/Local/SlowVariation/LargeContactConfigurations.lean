import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.StepComparison
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.LargeContactTubes
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Defs

noncomputable section
namespace SteinbergForms.Local.Slow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree Filter Set Theta
open scoped Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {m : ℕ} {G H Δ A I J : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H}
  {mat : Δ →* GL (Fin (m + 1)) ℚ_[Datum.ℓ]} {k K₀ K : Lin} [Tensor k] [Tensor K₀] [Tensor K] [ValuedField K] [AdicField σ K] [Finite J]
  {𝒮 : Sections σ A toH mat} {ι : G →* H} (f : Filling.Chow.Generic (m := m) (H := H) (A := A) k K₀ K) {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K)

variable (𝒰) in
def Tamed (y : I → G × SteinbergForms.Leaf.Pt (m + 1)) : Prop := ∃ W, Tame W ∧ ∀ᶠ i in 𝒰, (y i).2 ∈ W

variable (𝒰) in
structure Beside (U : Set G) (a : ℕ) (c : ℝ) (y x : I → G × SteinbergForms.Leaf.Pt (m + 1)) : Prop where
  base : Tendsto (fun i => ‖(x i).2.base - (y i).2.base‖) 𝒰 (𝓝 0)
  near : ∀ᶠ i in 𝒰, (y i).1⁻¹ * (x i).1 ∈ U ∧ (x i).2 ∈ Filling.Cells.shell a (y i).2 c

theorem Tamed.beside {y : I → G × SteinbergForms.Leaf.Pt (m + 1)} {U a c} (u : U ∈ 𝓝 1) : Tamed 𝒰 y → Beside 𝒰 U a c y y
  | ⟨_, t, h⟩ => ⟨by simp, h.mono fun _ h => ⟨by simpa using mem_of_mem_nhds u, Filling.Cells.self_mem_shell t h _ _⟩⟩

variable [Unbounded 𝒰]

theorem converges_of_readable (g) {z : I → SteinbergForms.Leaf.Pt (m + 1)} {r C} (h : ∀ᶠ i in 𝒰, 𝒮.Readable (tube (z i) r) C) :
    𝒮.Converges V g (fun i => tube (z i) r) (𝒮.limit V g z r) := by
  classical
  obtain ⟨⟨D, d⟩, o, ho⟩ := And.intro (Unbounded.out (𝒱 := 𝒰)) h.exists
  have : ∃ x, 𝒮.Converges V g (fun i => tube (z i) r) x :=
    (𝒮.exists_converges V d g (C := C) (U := fun i => tube (z (if 𝒮.Readable (tube (z i) r) C then i else o)) r) fun i => by split <;> assumption).imp fun x c w =>
      let ⟨C, M, a, b, c⟩ := c w; ⟨C, M, a, fun D => by filter_upwards [b D, h] with i b h using by simpa only [h, ↓reduceIte] using b, c⟩
  rw [Sections.limit, dite_eq_left this]; exact this.choose_spec

theorem compared_of_beside [IsTopologicalGroup H] (cont : Continuous ι) {q q₀ q₁ q₂ : Option J → A × ℝ} {e η w w₁ w₂ N} (h₀ : Weaker 𝒮 K e η w w₁ N q₀ q₁)
    (h₁ : ∀ {α : Type} [Finite α] (f : α → _), Weaker 𝒮 K e η w w₁ N (fun j => q (f j)) fun j => q₁ (f j))
    (h₂ : ∀ {α : Type} [Finite α] (f : α → _), Weaker 𝒮 K e η w₁ w₂ N (fun j => q₁ (f j)) fun j => q₂ (f j)) (e0 : 0 < e) (η0 : 0 < η) :
    ∃ U ∈ 𝓝 1, ∀ᶠ a in atTop, ∀ y, Tamed 𝒰 y → ∀ M T, ∀ᶠ θ in atTop, ∀ x, Beside 𝒰 U a (2 * price (Real.exp f.ratio) f.matrix * (2 * θ / η)) y x →
      𝒮.Converges V (fun i => ι (x i).1 * f.adele) (fun i => tube ((x i).2.translate f.matrix) (Real.exp f.ratio)) (f.value 𝒮 ι V x) ∧
      Compared e θ M T ((f.value 𝒮 ι V y w).comap q₀) ((f.value 𝒮 ι V y w₂).comap q₂) ((f.value 𝒮 ι V x w).comap q) := by
  have r := Real.exp_pos f.ratio
  refine ⟨_, (by fun_prop : Continuous fun u => f.adele⁻¹ * ι u * f.adele).tendsto' 1 1 (by simp) (inter_mem h₀.1 (inv_mem_nhds_one H h₀.1)), ?_⟩
  filter_upwards [eventually_fine f.matrix] with a fine y ⟨B, ty, inside⟩ M T
  obtain ⟨W, l, tW, ρ, ρ0, mem⟩ := exists_tame_shell ty a
  have read := 𝒮.readable_tame (tW.translate f.matrix.det_ne_zero) r
  have conv {x : I → G × _} (h : ∀ᶠ i in 𝒰, (x i).2 ∈ W) :=
    converges_of_readable V (fun i => ι (x i).1 * f.adele) (z := fun i => (x i).2.translate f.matrix) (h.mono fun _ h => read.exists.choose_spec _ ⟨_, h, rfl⟩)
  obtain ⟨C, S, al, R⟩ := ((compared h₀ h₁ h₂ e0 (conv (inside.mono fun _ h => l h)) M T).and ((alike_of_shell tW fine r).and read)).exists
  have top := (tendsto_id.const_mul_atTop two_pos).atTop_div_const η0
  filter_upwards [S, top.eventually al, (top.const_mul_atTop (show 0 < 2 * price (Real.exp f.ratio) f.matrix by unfold price; positivity)).eventually mem]
    with θ S al mem x ⟨base, near⟩
  obtain ⟨τ, al, τ0⟩ := (al.and self_mem_nhdsWithin).exists
  have w : ∀ᶠ i in 𝒰, (x i).2 ∈ W := by filter_upwards [inside, near, base.eventually_lt_const ρ0] with i a b c using mem _ a _ b.2 c
  refine ⟨conv w, S (conv w) ?_⟩
  filter_upwards [near, w, inside, base.eventually_le_const τ0] with i ⟨⟨u, v⟩, sh⟩ w b d
  obtain ⟨a₁, a₂⟩ := al _ (l b) _ w d sh
  exact ⟨R _ ⟨_, w, rfl⟩, ⟨1, ⟨_, u, by simp [mul_assoc]⟩, by simpa using a₁⟩, 1, ⟨_, mem_inv.1 v, by simp [mul_assoc]⟩, by simpa using a₂⟩

end SteinbergForms.Local.Slow
