import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half MeasureTheory
open scoped Pointwise

def steep : Filter (ℝ × ℝ) := comap Prod.fst (𝓝[>] 0) ⊓ comap (fun r => r.2 / r.1) atTop

variable {c : ℝ}

theorem tendsto_steep {I : Type*} {l : Filter I} {η e : I → ℝ} (a : Tendsto η l (𝓝[>] 0)) (b : Tendsto (fun i => e i / η i) l atTop) :
    Tendsto (fun i => (η i, e i)) l steep := tendsto_inf.2 ⟨tendsto_comap_iff.2 a, tendsto_comap_iff.2 b⟩

theorem steep_fst : Tendsto Prod.fst steep (𝓝[>] 0) := tendsto_comap.mono_left inf_le_left
theorem steep_ratio : Tendsto (fun r => r.2 / r.1) steep atTop := tendsto_comap.mono_left inf_le_right
theorem steep_small (p : 0 < c) : ∀ᶠ r in steep, r.1 ∈ Set.Ioo 0 c := steep_fst (Ioo_mem_nhdsGT p)

theorem steep_lt (c : ℝ) : ∀ᶠ r in steep, c * r.1 < r.2 := by
  filter_upwards [steep_small one_pos, steep_ratio.eventually_gt_atTop c] with r a b using (lt_div_iff₀ a.1).1 b

theorem steep_pos : ∀ᶠ r in steep, 0 < r.2 := by simpa using steep_lt 0

theorem steep_div (p : 0 < c) : Tendsto (fun r => (r.1, r.2 / c)) steep steep :=
  tendsto_steep steep_fst ((steep_ratio.atTop_div_const p).congr fun _ => div_right_comm ..)

theorem steep_const (p : 0 < c) : Tendsto (·, c) (𝓝[>] 0) steep := tendsto_steep tendsto_id (tendsto_inv_nhdsGT_zero.const_mul_atTop p)

theorem steep_sq : Tendsto (fun ε => (ε ^ 2, ε)) (𝓝[>] 0) steep :=
  tendsto_steep (tendsto_pow_nhdsGT two_ne_zero) (tendsto_inv_nhdsGT_zero.congr (by simp [sq]))

variable [Datum]

theorem IsThickness.exists_massDist_le {F : Addr → ℝ} (t : IsThickness F) : ∃ C, ∀ {A B δ}, IsThickness A → IsThickness B →
    (∀ u, max (A u) (B u) ≤ max (F u) 0) → (∀ u, |A u - B u| ≤ δ) → massDist A B ≤ C * δ := by
  refine ⟨density * ∫ u, max (F u) 0 ^ 2, fun {A B δ} a b l d => ?_⟩
  have i : Integrable fun u => max (F u) 0 ^ 2 := Continuous.integrable_of_hasCompactSupport (by have := t.continuous; fun_prop)
    (let ⟨_, k, h⟩ := t.compact; .intro k fun u n => by simp [h u n])
  rw [massDist, mass, mass, ← mul_sub, ← integral_sub (a.sup b).integrable_cube (a.inf b).integrable_cube, mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (integral_mono ((a.sup b).integrable_cube.sub (a.inf b).integrable_cube) (i.mul_const δ) fun u => ?_) density_pos.le
  have k {x y f : ℝ} (p : 0 ≤ y) (q : y ≤ x) (r : x ≤ f) (s : x - y ≤ δ) : x ^ 3 / 6 - y ^ 3 / 6 ≤ f ^ 2 * δ := by
    have : (x ^ 2 + x * y + y ^ 2) / 6 * (x - y) ≤ f ^ 2 * δ := mul_le_mul (by nlinarith) s (by linarith) (by positivity)
    linarith
  simp only [Pi.sup_apply, Pi.inf_apply]
  refine k (le_max_right ..) (max_le_max min_le_max le_rfl) (max_le (l u) (le_max_right ..)) ((le_abs_self _).trans ((abs_max_sub_max_le_abs ..).trans ?_))
  rw [max_sub_min_eq_abs', abs_abs]; exact d u

namespace Theta
variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {C : Set G} {ρ : ℕ} {η₀ : ℝ}

def OnCells (C : Set G) (ρ : ℕ) (η₀ : ℝ) (Q : ℝ → G → Hs → Set G → ℝ → Lam.Label K AffineLeaf Aff AffineTransversal → Prop) : Prop :=
  ∃ V ∈ 𝓝 (1 : G), ∃ B : Set AffineTransversal, IsCompact B ∧ ∀ s > 0, ∀ g ∈ C, ∀ z ∈ region Hs ρ, ∀ Z ⊆ g • V, MeasurableSet Z →
    ∀ η ∈ Set.Ioc 0 (s * η₀), ∀ L : Lam.Label K AffineLeaf Aff AffineTransversal, B ⊆ L.window → Q s g z Z η L

theorem onCells_all {ι : Type} [Finite ι] {Q : ι → _} (h : ∀ k, OnCells (K := K) C ρ η₀ (Q k)) :
    OnCells C ρ η₀ fun s g z Z η L => ∀ k, Q k s g z Z η L := by
  choose V v B b h using h
  exact ⟨_, iInter_mem.2 v, _, isCompact_iUnion b, fun s ps g x z y Z i m η j L w k =>
    h k s ps g x z y Z (i.trans (Set.smul_set_mono (Set.iInter_subset V k))) m η j L (Set.iUnion_subset_iff.1 w k)⟩

theorem OnCells.and {Q Q'} (h : OnCells (K := K) C ρ η₀ Q) (k : OnCells C ρ η₀ Q') : OnCells C ρ η₀ fun s g z Z η L => Q s g z Z η L ∧ Q' s g z Z η L := by
  simpa using onCells_all (Q := ![Q, Q']) (Fin.forall_fin_two.2 ⟨h, k⟩)

theorem onThinCells_of_eventually {Q} (h : ∀ C, IsCompact C → ∀ ρ, ∀ᶠ η in 𝓝[>] 0, OnCells (K := K) C ρ η Q) : OnThinCells Q := fun c ρ =>
  let ⟨η, ⟨V, n, h⟩, p⟩ := ((h _ c ρ).and self_mem_nhdsWithin).exists; ⟨V, n, η, p, h⟩

end Theta
end SteinbergRankThree.Coordinates
