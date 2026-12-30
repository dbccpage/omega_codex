import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SurfaceSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts.Diagonal
open Function
open scoped UpperHalfPlane
variable {S M ι : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} (F : Sheaf S M ι τ)
  (d : Bool → ι → ℕ) (c : Bool → ι → ℂ) {i j : ι} {φ : ℂ × ℂ → M}

def nodes (τ : ℍ) (n : ℕ) : Fin n → ℂ := (exists_apart τ (Fin n) Set.countable_empty).choose

theorem apart_nodes (τ : ℍ) (n : ℕ) : Apart τ (nodes τ n) := (exists_apart τ (Fin n) Set.countable_empty).choose_spec.1

def grid (τ : Bool → ℍ) (m n : ℕ) : Fin m × Fin n → ℂ × ℂ := Prod.map (nodes (τ true) m) (nodes (τ false) n)

theorem flat (f) (i : ι) : IsFlat (τ f) (F.Γ f (Pi.single i 1)) := F.flat f (by simp)

theorem compatible (n : j ≠ i) (f f') : Compatible f (Pi.single j 1) f' (Pi.single i 1) := by
  obtain rfl | e := eq_or_ne f f'
  · exact .of_dot (v := Pi.single i 1) (by simp) (by simp [n.symm]) (by simp)
  · exact .mixed e (by simp) (by simp) (by simp [n.symm])

abbrev axis (f : Bool) (i : ι) := F.Γ f (Pi.single i 1) (d f i) (c f i)

def surface (i : ι) : Submodule S (ℂ × ℂ → M) := (plane (axis F d c true i) (axis F d c false i)).comap (LinearEquiv.curry S M ℂ ℂ).toLinearMap

theorem realDim_surface [HasDim S] : realDim (surface F d c i) = realDim (plane (axis F d c true i) (axis F d c false i)) := by
  rw [surface, realDim_comap_of_injective (LinearEquiv.injective _), LinearEquiv.range, top_inf_eq]

theorem surface_eq_zero [HasDim S] {b n : ℕ} (h : F.IsSharp b) (l : (d true i - n : ℤ) * d false i < b ^ 2) (φ) (m : φ ∈ surface F d c i)
    (z : ∀ a, φ (grid τ n (d false i) a) = 0) : φ = 0 :=
  curry_injective <| h.eq_zero (by simp) m (apart_nodes _ n)
    (fun a => (flat F _ i).eq_zero (m.2 _) (apart_nodes _ (d false i)) (by simp) fun k => z (a, k)) (by simpa)

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

abbrev lag (f : Bool) (i : ι) := (F.Γ f (Pi.single i 1)).lag (τ f) (c f i) (nodes (τ f) (d f i))

def extend (i : ι) : (Fin (d true i) × Fin (d false i) → M) →ₗ[S] ℂ × ℂ → M where
  toFun w y := ∑ a, lag F d c true i a y.1 (∑ k, lag F d c false i k y.2 (w (a, k)))
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]

theorem extend_injective (i) : Injective (extend F d c i) :=
  LeftInverse.injective (g := (· ∘ grid τ _ _)) fun _ => funext fun a =>
    ((flat F true i).sum_lagrangeBasis_apply (apart_nodes _ _) _ _ a.1).trans ((flat F false i).sum_lagrangeBasis_apply (apart_nodes _ _) _ _ a.2)

variable {F d c}

theorem sum_coordInterpolant {f φ} (m : φ ∈ axis F d c f i) (z) : ∑ k, lag F d c f i k z (φ (nodes (τ f) _ k)) = φ z :=
  ((flat F f i).eq_sum_lagrangeBasis m (apart_nodes _ _) (by simp) z).symm

theorem surface_le_range (i) : surface F d c i ≤ LinearMap.range (extend F d c i) := fun φ m =>
  ⟨φ ∘ grid τ _ _, funext fun y => (Fintype.sum_congr _ _ fun _ => congrArg _ (sum_coordInterpolant (m.2 _) y.2)).trans (sum_coordInterpolant (m.1 y.2) y.1)⟩

theorem sum_coordInterpolant_mem_surface (n : j ≠ i) {f} {Ψ : Fin (d f j) → ℂ × ℂ → M} (m : ∀ k, Ψ k ∈ surface F d c i) (z) :
    (fun y => ∑ k, lag F d c f j k z (Ψ k y)) ∈ surface F d c i := by
  rw [← Finset.sum_fn]
  exact sum_mem fun k _ => ⟨fun y => F.lagrangeBasis_comp_mem (compatible n _ _) ((m k).1 y) _ _ _ _, fun y => F.lagrangeBasis_comp_mem (compatible n _ _) ((m k).2 y) _ _ _ _⟩

theorem surface_spread {α : Type} {p : α → ℂ × ℂ} (info : ∀ φ ∈ surface F d c i, (∀ a, φ (p a) = 0) → φ = 0) (n : j ≠ i) (Ψ : ℂ × ℂ → ℂ × ℂ → M)
    (h : ∀ z, (Ψ · z) ∈ surface F d c i) (k : ∀ a, Ψ (p a) ∈ surface F d c j) (y) : Ψ y ∈ surface F d c j := by
  suffices ∀ f (u : ℂ → ℂ × ℂ), (∀ a, Ψ (p a) ∘ u ∈ axis F d c f j) → Ψ y ∘ u ∈ axis F d c f j from
    ⟨fun z => this _ (·, z) fun a => (k a).1 z, fun z => this _ (z, ·) fun a => (k a).2 z⟩
  intro f u m
  have e z : ∑ k, lag F d c f j k z (Ψ y (u (nodes (τ f) _ k))) = (Ψ y ∘ u) z := sub_eq_zero.1 <| congrFun
    (info _ (sub_mem (sum_coordInterpolant_mem_surface n (fun k => h (u (nodes (τ f) _ k))) z) (h (u z))) fun a => sub_eq_zero.2 (sum_coordInterpolant (m a) z)) y
  exact funext e ▸ Line.cast ((flat F f j).sum_lagrange_mem _ _ _) (by simp) rfl
