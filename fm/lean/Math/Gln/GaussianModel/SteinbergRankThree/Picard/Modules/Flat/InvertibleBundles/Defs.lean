import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.NefClasses

namespace SteinbergRankThree.Hodge.Variety

open GaussianFoundations Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ ξ' : V.Cl} {B B' : (ℕ → ℝ) → ℕ → Sys Ω} {X : Sys Ω}

structure Approx (ξ : V.Cl) where
  X : ℕ → Sys Ω
  c : ℕ → ℝ
  finite (n) : V.Finite (X n)
  pos (n) : 0 < c n
  tendsto : Tendsto (fun n => c n • V.cls (X n)) atTop (𝓝 ξ)

noncomputable def Approx.bundle (L : Approx ξ) (u : ℕ → ℝ) (n : ℕ) : Sys Ω := L.X n ^ ⌈L.c n * u n⌉₊

theorem Nef.nonempty_approx (h : Nef ξ) : Nonempty (Approx ξ) := by
  obtain ⟨a, m, t⟩ := mem_closure_iff_seq_limit.1 h
  have (n : ℕ) : ∃ (X : _) (c : ℝ), V.Finite X ∧ 0 < c ∧ c • V.cls X = a n := by
    by_cases z : a n = 0
    · exact ⟨1, 1, .of_width V.width_one, one_pos, by simp [z, cls_one]⟩
    obtain ⟨X, c, l, e⟩ := m n
    rw [← e, smul_eq_zero, not_or] at z
    exact ⟨X, c, not_not.1 (mt cls_of_not z.2), l.lt_of_ne' z.1, e⟩
  choose X c x p e using this
  exact ⟨X, c, x, p, by simpa only [e]⟩

structure IsBundle (B : (ℕ → ℝ) → ℕ → Sys Ω) (ξ : V.Cl) : Prop where
  finite (u n) : V.Finite (B u n)
  near {U} : U ∈ 𝓝 ξ → ∀ᶠ n in atTop, ∀ᶠ N : ℕ in atTop, ∃ X Y, V.Finite X ∧ V.Finite Y ∧ (N : ℝ)⁻¹ • V.cls X ∈ U ∧ (N : ℝ)⁻¹ • V.cls Y ∈ U ∧
    ∀ (u : ℕ → ℝ) (m : ℕ), u n = N * m → Sys.Incl V.const 0 (X ^ m) (B u n) ∧ Sys.Incl V.const 0 (B u n) (Y ^ m)

theorem incl_pow (x : V.Finite X) {a b : ℕ} (l : a ≤ b) : Sys.Incl V.const 0 (X ^ a) (X ^ b) :=
  pow_mul_pow_sub X l ▸ Sys.incl_mul V.polarised_const_rich V.swaps _ (x.over.pow _)

theorem Approx.isBundle (L : Approx ξ) : IsBundle L.bundle ξ := by
  refine ⟨fun _ n => (L.finite n).pow _, fun o => (L.tendsto.eventually (eventually_mem_nhds_iff.2 o)).mono fun n o => ?_⟩
  have p := (L.pos n).le
  have x := L.finite n
  filter_upwards [(((tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop).smul_const _).eventually_mem o,
    (((tendsto_nat_ceil_mul_div_atTop p).comp tendsto_natCast_atTop_atTop).smul_const _).eventually_mem o] with N a b
  simp only [Function.comp, div_eq_inv_mul, mul_smul, ← cls_pow x] at a b
  refine ⟨_, _, x.pow _, x.pow _, a, b, fun u m e => ?_⟩
  simp only [bundle, ← pow_mul, e, ← mul_assoc]
  refine ⟨incl_pow x ((Nat.le_floor ?_).trans (Nat.floor_le_ceil _)), incl_pow x (Nat.ceil_le.2 ?_)⟩ <;> push_cast <;> gcongr ?_ * _
  exacts [Nat.floor_le (by positivity), Nat.le_ceil _]

namespace IsBundle

theorem one : IsBundle (fun _ => 1) (0 : V.Cl) := by
  convert Approx.isBundle (ξ := (0 : V.Cl)) ⟨1, 1, fun _ => .of_width V.width_one, fun _ => one_pos, by simp [cls_one]⟩
  ext; simp [Approx.bundle]

variable (b : IsBundle B ξ)
include b

theorem «over» (𝓕 : Family V) (u) : 𝓕.Over (B u) := .of_forall fun n => (b.finite u n).over

theorem mul (b' : IsBundle B' ξ') : IsBundle (fun u => B u * B' u) (ξ + ξ') := by
  refine ⟨fun u n => (b.finite u n).mul (b'.finite u n), fun o => ?_⟩
  obtain ⟨U, o, U', o', s⟩ := mem_nhds_prod_iff.1 (tendsto_add o)
  filter_upwards [b.near o, b'.near o'] with n h h'
  filter_upwards [h, h'] with N ⟨X, Y, x, y, c, d, h⟩ ⟨X', Y', x', y', c', d', h'⟩
  refine ⟨_, _, x.mul x', y.mul y', ?_⟩
  simp only [cls_mul x x', cls_mul y y', smul_add, mul_pow]
  exact ⟨s (Set.mk_mem_prod c c'), s (Set.mk_mem_prod d d'), fun u m e =>
    ⟨by simpa using (h u m e).1.mul (h' u m e).1 le_rfl, by simpa using (h u m e).2.mul (h' u m e).2 le_rfl⟩⟩

theorem pow : ∀ j : ℕ, IsBundle (fun u => B u ^ j) ((j : ℝ) • ξ)
  | 0 => by simpa using one
  | j + 1 => by simpa [pow_succ, add_smul] using (pow j).mul b

end IsBundle

end SteinbergRankThree.Hodge.Variety
