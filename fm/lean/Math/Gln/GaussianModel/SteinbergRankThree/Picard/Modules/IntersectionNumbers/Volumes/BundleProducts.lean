import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.Defs

namespace SteinbergRankThree

open GaussianFoundations Maass Filter Topology

theorem eventually_fast {I : Type} [Countable I] {Q : I → ℕ → (ℕ → ℝ) → Prop} (h : ∀ i, ∀ᶠ n in atTop, ∀ᶠ t in atTop, ∀ u, u n = t → Q i n u) :
    ∀ᶠ u in atTop, ∀ i, ∀ᶠ n in atTop, Q i n u := by
  obtain ⟨f, j⟩ := exists_injective_nat I
  choose b k using fun n => eventually_atTop.1 <| ((Set.finite_Iic n).preimage j.injOn).eventually_all.2 fun i _ =>
    eventually_imp_distrib_left.2 (id (α := ∀ᶠ t in atTop, ∀ u, u n = t → Q i n u))
  filter_upwards [eventually_ge_atTop b] with u l i
  filter_upwards [h i, eventually_ge_atTop (f i)] with n h m using k n _ (l n) i m h u rfl

namespace Hodge.Variety

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ ξ' : V.Cl} {B B' : (ℕ → ℝ) → ℕ → Sys Ω}

structure Grows (B : (ℕ → ℝ) → ℕ → Sys Ω) (ξ : V.Cl) : Prop where
  finite (u n) : V.Finite (B u n)
  near {U} : U ∈ 𝓝 ξ → ∀ᶠ n in atTop, ∀ᶠ N : ℝ in atTop, ∃ X, V.Finite X ∧ N⁻¹ • V.cls X ∈ U ∧
    ∀ (u : ℕ → ℝ) (m : ℕ), N * m ≤ u n → Sys.Covers V.const 0 (B u n) (X ^ m)

theorem Approx.grows (L : Approx ξ) : Grows L.bundle ξ := by
  refine ⟨fun _ n => (L.finite n).pow _, fun o => (L.tendsto.eventually (eventually_mem_nhds_iff.2 o)).mono fun n o => ?_⟩
  have p := (L.pos n).le
  have x := L.finite n
  filter_upwards [((tendsto_nat_floor_mul_div_atTop p).smul_const _).eventually_mem o, eventually_ge_atTop 0] with N a z
  rw [div_eq_inv_mul, mul_smul, ← cls_pow x] at a
  refine ⟨_, x.pow _, a, fun u m l => ?_⟩
  have : ⌊L.c n * N⌋₊ * m ≤ ⌈L.c n * u n⌉₊ := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    grw [Nat.floor_le (by positivity), ← Nat.le_ceil, ← l, mul_assoc]
  rw [bundle, ← pow_mul, ← pow_mul_pow_sub _ this]
  exact Sys.covers_mul V.polarised_const_rich (x.over.pow _) (x.over.pow _)

namespace Grows

theorem one : Grows (fun _ => 1) (0 : V.Cl) := by
  convert Approx.grows (ξ := (0 : V.Cl)) ⟨1, 1, fun _ => .one, fun _ => one_pos, by simp [cls_one]⟩
  ext; simp [Approx.bundle]

variable (b : Grows B ξ)
include b

theorem nef : Nef ξ := mem_closure_iff_nhds.2 fun _ o =>
  let ⟨_, h⟩ := (b.near o).exists
  let ⟨_, ⟨X, _, m, _⟩, z⟩ := (h.and (eventually_ge_atTop 0)).exists
  ⟨_, m, X, _, inv_nonneg.2 z, rfl⟩

theorem mul (b' : Grows B' ξ') : Grows (fun u => B u * B' u) (ξ + ξ') := by
  refine ⟨fun u n => (b.finite u n).mul (b'.finite u n), fun o => ?_⟩
  obtain ⟨U, o, U', o', s⟩ := mem_nhds_prod_iff.1 (tendsto_add o)
  filter_upwards [b.near o, b'.near o'] with n h h'
  filter_upwards [h, h'] with N ⟨X, x, c, h⟩ ⟨X', x', c', h'⟩
  refine ⟨_, x.mul x', ?_⟩
  simp only [cls_mul x x', smul_add, mul_pow]
  exact ⟨s (Set.mk_mem_prod c c'), fun u m l => by simpa using (h u m l).mul (h' u m l) (b'.finite u n).over (x.over.pow m)⟩

theorem pow : ∀ j : ℕ, Grows (fun u => B u ^ j) ((j : ℝ) • ξ)
  | 0 => by simpa using one
  | j + 1 => by simpa [pow_succ, add_smul] using (pow j).mul b

end Grows

end Hodge.Variety

end SteinbergRankThree
