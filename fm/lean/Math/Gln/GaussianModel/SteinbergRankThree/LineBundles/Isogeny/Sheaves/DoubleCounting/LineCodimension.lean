import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.GenericLineSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.LineSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Square
open GaussianFoundations Lin.Sub Filter Module
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {Q Q' ν ι α β : Type} [Fintype ν] [Fintype ι] [Fintype α] [Fintype β]

theorem cut {S : FunctionSpace K Q ι} (h : IsSpace S) {T : α → (Q → ι → K.M) →ₗ[ℂ] Q' → ι → K.M} (t : ∀ j, IsLocal (T j)) {B : α → FunctionSpace K Q' ι}
    (b : ∀ j, IsSpace (B j)) (c : ℝ) (a : ∀ j, ∃ A, IsSpace A ∧ B j ≤ A ∧ (∀ φ ∈ S, T j φ ∈ A) ∧ dim A ≤ dim (B j) + c) :
    ∃ S' ≤ S, IsSpace S' ∧ dim S ≤ dim S' + Fintype.card α * c ∧ ∀ j, ∀ φ ∈ S', T j φ ∈ B j := by
  classical
  suffices ∀ s : Finset α, ∃ S' ≤ S, IsSpace S' ∧ dim S ≤ dim S' + s.card * c ∧ ∀ j ∈ s, ∀ φ ∈ S', T j φ ∈ B j by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨S, le_rfl, h, by simp⟩
  | insert j s n ih =>
    obtain ⟨R, l, r, d, m⟩ := ih
    obtain ⟨A, hA, lA, mA, dA⟩ := a j
    refine ⟨_, inf_le_left.trans l, r.inf_comap (t j) (b j), ?_, (Finset.forall_mem_insert ..).2 ⟨fun φ k => k.2, fun i hi φ k => m i hi φ k.1⟩⟩
    rw [Finset.card_insert_of_notMem n]; push_cast
    linarith [r.dim_sub_le (t j) (b j) hA lA fun φ k => mA φ (l k)]

theorem cut_zero {S : FunctionSpace K Q ι} (h : IsSpace S) {T : α → (Q → ι → K.M) →ₗ[ℂ] Q' → ι → K.M} (t : ∀ j, IsLocal (T j)) (c : ℝ)
    (a : ∀ j, ∃ A, IsSpace A ∧ (∀ φ ∈ S, T j φ ∈ A) ∧ dim A ≤ c) :
    ∃ S' ≤ S, IsSpace S' ∧ dim S ≤ dim S' + Fintype.card α * c ∧ ∀ j, ∀ φ ∈ S', T j φ = 0 :=
  cut h t (fun _ => .bot) c (by simpa [dim_bot] using a)

section
variable {τ : ℍ} {d d' : ι → ℤ} {c c' : ι → ℂ} {φ : ℂ → ι → K.M} {p : β → ℂ}

theorem zero_periodic (h : φ ∈ allSections K τ d c) {a y} (z : φ a = 0) (m : y - a ∈ periods τ) : φ y = 0 :=
  funext fun i => (allSections.automorphic h i).eq_zero_of_sub_mem (congrFun z i) m

theorem dim_poles {y : α → ℂ} (X : α → K.Sub ι) (Z : β → K.Sub ι) (ap : Apart τ p) (far : ∀ a b, y a - p b ∉ periods τ)
    (hd : ∀ i, d i - Fintype.card β = d' i) (hc : ∀ i, c i + ∑ b, p b = c' i) :
    dim ((allSections K τ d c ⊓ ⨅ a, through (y a) (X a)) ⊓ ⨅ b, through (p b) (Z b)) ≤
      dim (allSections K τ d' c' ⊓ ⨅ a, through (y a) (X a)) + ∑ b, rk (Z b) := by
  have s := ((isSpace_allSections (τ := τ) (d := d) (c := c)).inf_through y X).inf_through p Z
  have r := (isSpace_allSections (τ := τ) (d := d') (c := c')).inf_through y X
  let g (w : ℂ) := ∏ b, Isogeny.sigma τ (w - p b)
  grw [← s.dim_through p fun _ => ⊥, ← r.dim_map_le (.mulFun g), ← rk_pi]
  refine add_le_add ((s.inf_through _ _).dim_mono (r.map (.mulFun g)) fun φ h => ?_) ((excess_le_rk₂ ..).trans (rk_mono fun w k => ?_))
  · simp only [Submodule.mem_inf, Submodule.mem_iInf, mem_through, Lin.Sub.mem_bot] at h
    obtain ⟨ψ, m, rfl⟩ := allSections.exists_div h.1.1.1 ap h.2
    refine ⟨ψ, ⟨by simpa [hd, hc] using m, (Submodule.mem_iInf _).2 fun a => ?_⟩, mulFun_apply ..⟩
    have : g (y a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => sigma_ne_zero (far a b)
    rw [mem_through, ← inv_smul_smul₀ this (ψ _)]; exact SMulMemClass.smul_mem _ (h.1.1.2 a)
  · obtain ⟨φ, h, rfl⟩ := s.mem_values.1 k
    exact Lin.Sub.mem_pi.2 ((Submodule.mem_iInf _).1 h.2)

end

variable [Complete K] {τ : Bool → ℍ} {V : ι → Twist τ ν} {U : Subsheaf K ν ι}

variable (K) in
abbrev full (V : ι → Twist τ ν) (f s x) (n : ℤ) (c : ℂ) := allSections K (τ f) (fun i => (V i).deg f s + n) fun i => (V i).par f s x + c

def SectionDimBoundCost (V : ι → Twist τ ν) (U : Subsheaf K ν ι) (f : Bool) (s : ν → ℤ) (n : ℤ) (Y : α → ℂ) (D : ℝ) (x : Point ν) : Prop :=
  ∀ (β : Type) [Fintype β] (p : β → ℂ) (Z : β → K.Sub ι) (n' : ℤ) (c : ℂ), n' = n + Fintype.card β → Apart (τ f) p → (∀ a b, Y a - p b ∉ periods (τ f)) →
    ∃ A, IsSpace A ∧ dim A ≤ D + ∑ b, rk (Z b) ∧
      ∀ φ ∈ full K V f s x n' c, (∀ a, φ (Y a) ∈ U.at (x + ray f s (Y a))) → (∀ b, φ (p b) ∈ Z b) → φ ∈ A

theorem SectionDimBoundCost.of_comp {f s n D x} {Y : α → ℂ} (e : β → α) (h : SectionDimBoundCost V U f s n (Y ∘ e) D x) : SectionDimBoundCost V U f s n Y D x := fun γ _ p Z n' c q ap far =>
  let ⟨A, a, d, m⟩ := h γ p Z n' c q ap fun _ => far _
  ⟨A, a, d, fun φ k l => m φ k fun _ => l _⟩

theorem eventually_exists_sectionDimBoundCost (h : Algebraic V U) (f s) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℤ in atTop, ∃ (m : ℕ) (Y : Fin m → ℂ), ∀ᶠ x in generic (Point ν), SectionDimBoundCost V U f s n Y (n * rk U + degree V U f s + ε) x := by
  obtain ⟨n₀, g⟩ := h.dim_le f s (half_pos p)
  filter_upwards [eventually_ge_atTop n₀] with n l
  obtain ⟨m, k⟩ := dim_through_le V U f s n (half_pos p)
  obtain ⟨Y, k⟩ := (generic_curry ((tendsto_generic (differentiable_snd.prodMk differentiable_fst) Prod.swap_surjective).eventually k)).exists
  use m, Y
  filter_upwards [g, k, sections_top (K := K) V] with x g k top β _ p Z n' c e ap far
  refine ⟨_, (isSpace_allSections.inf_through Y fun a => U.at (x + ray f s (Y a))).inf_through p Z, ?_,
    fun φ a b c => ⟨⟨a, (Submodule.mem_iInf _).2 b⟩, (Submodule.mem_iInf _).2 c⟩⟩
  specialize k (c + ∑ b, p b); dsimp only [Prod.swap] at k; rw [top] at k
  grw [dim_poles _ Z ap far (d' := fun i => (V i).deg f s + n) (by omega) (fun _ => add_assoc ..), k, g n l]
  linarith
