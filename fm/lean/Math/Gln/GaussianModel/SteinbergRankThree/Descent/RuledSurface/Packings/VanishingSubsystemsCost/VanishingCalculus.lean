import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.VanishingSubsystemsCost.VanishingModuloSubspace

noncomputable section
namespace SteinbergRankThree.Surface.Var.Fresh
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge Hodge.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {z : P}
  {o : v.Fresh z} {T : Frame Ω G P} {E E' α : Profile G} {X Y Y' Z Z' D : Sys Ω} {N A B B' C C' : Ω.Sub Unit}
  {δ δ' e e' ε θ η Λ : ℝ}

theorem van_pad (o : v.Fresh z) (m : T ∈ v.frames) (e : S.Fits T E) (i : E'.Inside E) :
    ∀ᶠ α in thin G, o.Van E' 0 (sys (T.K z E) (T.K v.pt α)) (v.pad T α) := by
  have n := o.frames_eq.ge m
  filter_upwards [S.thin_fits e.mem, i.margin_left] with α f i
  refine van_sys.2 ⟨_, T.K v.pt α, rfl, o.rational T m E, T.K_le .., T.K_le .., by simp, o.var.field_K n α, ?_⟩
  rw [o.value_K n]
  exact o.centre.vanishes_K n e f i

namespace Van
variable (h : o.Van E δ Z X)
include h

theorem mono (e : E' ≤ E) (l : δ ≤ δ') : o.Van E' δ' Z X := let ⟨C, N, A, B, s, x, c, i, j, b, h⟩ := h
  ⟨C, N, A, B, s, x, c, i, j, b.trans (mul_le_mul_of_nonneg_right l X.rank_nonneg), h.mono e le_rfl⟩

theorem mul_right (x : o.IsOverBaseField X) (y : o.IsOverBaseField Y) : o.Van E δ (Z * Y) (X * Y) :=
  have c := o.le.const y.1
  (h.low.mul h.low ((low_zero le_rfl).van (δ := 0) (.refl c) y.1 (by simp)) y.1 (by simp)).van (h.isSub.mul_right c) (x.mul y).1 (by simp [mul_assoc])

theorem trans (s : X.IsSub v.const Y) (d : 0 ≤ δ) : o.Van E δ Z Y := by
  obtain ⟨M, N, A, -, l, rfl, rfl⟩ := s
  obtain ⟨C, B, s, c, i, j, b, h⟩ := van_sys.1 h
  exact van_sys.2 ⟨C, B, s, c, i.trans l, j.trans l, by grw [b, l], h⟩

theorem sup (h' : o.Van E δ' Z' X) : ∃ W, o.Van E (δ + δ') W X ∧ Z.IsSub v.const W ∧ Z'.IsSub v.const W := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨C, B, rfl, c, i, j, b, h⟩ := van_sys.1 h
  obtain ⟨C', B', rfl, c', i', j', b', h'⟩ := van_sys.1 h'
  exact ⟨_, van_sys.2 ⟨_, _, rfl, Class.sup _ c c', sup_le i i', sup_le j j', by grw [excess_sup_le₂, b, b', add_mul], h.sup h'⟩,
    Sys.isSub_sys c le_sup_left A, Sys.isSub_sys c' le_sup_right A⟩

theorem inf (x : o.IsOverBaseField X) (s : Y.IsSub o.old.const X) (r : Y.rank = X.rank) (r' : Z.rank = X.rank) (p : 0 < Λ) :
    ∃ K, o.Van E (δ + (X.hull v.const (2 * Λ) - X.hull v.const Λ) / Λ) K Y ∧
      Y.size - K.size ≤ (X.hull v.const (2 * Λ) - Z.hull v.const (2 * Λ)) * Y.rank := by
  obtain ⟨R, N, A, y, l, rfl, rfl⟩ := s
  obtain ⟨C, B, rfl, c, i, -, b, h⟩ := van_sys.1 h
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 x
  obtain ⟨M, m, min⟩ := o.exists_minimiser n a (Λ := 2 * Λ) (by positivity)
  simp only [Sys.rank_sys, Sys.hull_sys] at r r' ⊢
  refine ⟨sys (R ⊓ (C ⊔ M)) A, (low_sys.2 ⟨_, excess_sup_le₂ .., (h.sup (o.vanishes_mod_of_const_of_le m le_rfl)).mono le_rfl inf_le_right⟩).van
    (Sys.isSub_sys (Class.inf _ (o.le.const y) (Class.sup _ c min.mem)) inf_le_left A) (by simpa) ?_, ?_⟩
  · grw [b, Sys.rank_sys, r]; field_simp; linarith [min.tangent p.le]
  · rw [r, r', ← sub_div, div_mul_cancel₀ _ pos.ne', Sys.size_sys, Sys.size_sys, ← excess_eq_rank_sub_rank_inf₂, sup_comm]
    grw [l, exc_sup_eq_sub_of_le i, rawHull_le (N := C) min.nonneg min.mem, ← le_rawHull fun _ => min.cost_minimiser_excess_add_le]
    linarith

theorem low_pow (x : o.old.const X.source) (d : 0 ≤ δ) : ∀ n j : ℕ, o.Low ((j : ℝ) • E) (2 ^ j * (2⁻¹ + δ) ^ n * X.rank ^ n) (Z ^ n)
  | 0, j => ⟨⊤, ⊥, ⊤, (pow_zero Z).symm, by simp [one_le_pow₀], o.vanishes_mod_of_const_of_le (Class.top _) le_rfl⟩
  | n + 1, 0 => (low_zero (by positivity [X.rank_nonneg])).mono (Divisor.le_def.2 (by simp)) le_rfl
  | n + 1, j + 1 => pow_succ Z n ▸ ((low_pow x d n (j + 1)).mul (low_pow x d n j) h x
    (Divisor.le_def.2 fun g => by simp [add_nonneg, add_mul])).mono le_rfl (le_of_eq (by ring))

end Van

theorem exists_van_pow (o : v.Fresh z) (p : 0 ≤ θ) (l : θ < 1) : ∃ δ > 0, ∀ E Z X, o.IsOverBaseField X → o.Van E δ Z X → ∀ ε > 0,
    ∀ᶠ n : ℕ in atTop, o.Van ((θ * n) • E) ε (Z ^ n) (X ^ n) := by
  have lt : (2 : ℝ) ^ θ < 2 := Real.rpow_lt_self_of_one_lt one_lt_two l
  obtain ⟨δ, d, s⟩ := exists_pos_mul_lt (a := 1 - (2 : ℝ) ^ θ / 2) (by linarith) (2 ^ θ)
  refine ⟨δ, d, fun E Z X x h ε e => ?_⟩
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 ^ θ * (2⁻¹ + δ)) (by positivity) (by linarith)).eventually_le_const (half_pos e)] with n k
  have q : 0 ≤ θ * n := by positivity
  refine ((h.low_pow x.1 d.le n ⌈θ * n⌉₊).mono (Divisor.le_def.2 fun g => ?_) le_rfl).van (h.isSub.pow (o.le.const x.1) n) (x.pow n).1 ?_
  · simpa [q] using mul_le_mul_of_nonneg_right (Nat.le_ceil (θ * n)) (E.nonneg g)
  · rw [Sys.rank_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg X.rank_nonneg n)
    grw [← Real.rpow_natCast 2, Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one q).le, Real.rpow_add_one two_ne_zero,
      Real.rpow_mul_natCast zero_le_two]
    linarith [mul_pow ((2 : ℝ) ^ θ) (2⁻¹ + δ) n]

end SteinbergRankThree.Surface.Var.Fresh
