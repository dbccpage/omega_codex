import Gln.GaussianModel.Varieties.Product.OmegaSheaf
import Gln.GaussianModel.Varieties.Jets.Dimension

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Product
open Filter Topology RamanujanBound RamanujanBound.Variety Jets Module

variable {S : Blocks}

variable (S) in
def jetRank (δ : ℝ) : ℝ := ∏ i, if S.moving i then δ ^ (S.factor i).d / (S.factor i).d.factorial else 1

variable (S) in
theorem jetRank_pos : 0 < jetRank S 1 := Finset.prod_pos fun _ _ => by positivity

variable (S) in
theorem tendsto_rank {δ : ℝ} (h : δ ∈ Set.Ioc 0 1) :
    Tendsto (fun n : ℕ => (∏ i, (⌈δ * (S.units n i : ℕ)⌉₊ - 1 + (S.factor i).d).choose (S.factor i).d : ℕ) / S.volAt n) atTop (𝓝 (jetRank S δ)) := by
  simp only [Nat.cast_prod, Blocks.volAt, Blocks.vol, ← Finset.prod_div_distrib, Blocks.units]
  refine tendsto_finsetProd _ fun i _ => ?_
  split_ifs
  on_goal 2 => simp [show ⌈δ⌉₊ = 1 from (Nat.ceil_eq_iff one_ne_zero).2 (by simpa using h)]
  induction (S.factor i).d with
  | zero => simp
  | succ d t =>
    have := (t.mul (((tendsto_nat_ceil_mul_div_atTop h.1.le).comp tendsto_natCast_atTop_atTop).add (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)))).div_const (d + 1 : ℝ)
    rw [show δ ^ (d + 1) / (d + 1).factorial = δ ^ d / d.factorial * (δ + 0) / (d + 1) by push_cast [Nat.factorial_succ]; field_simp; ring]
    refine this.congr' ((eventually_gt_atTop 0).mono fun n p => ?_)
    obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (mul_pos h.1 (Nat.cast_pos.2 p))).ne'
    have := congr(($(Nat.add_one_mul_choose_eq (k + d) d) : ℝ))
    simp only [Function.comp_apply, e, Nat.succ_sub_one, ← add_assoc]
    push_cast at this ⊢; field_simp; linear_combination n ^ (d + 1) * this

variable (X : Variety Qbar) [e : Embedded X S]

theorem finrank_sub (J : Ideal (X.prod X).A) [(X.prod X).Homog J] (d) : finrank Qbar (((X.prod X).O.sub J).deg d) = finrank Qbar ↥((X.prod X).deg d ⊓ J.restrictScalars Qbar) :=
  LinearEquiv.finrank_eq { toFun y := ⟨y.1.1, y.2, y.1.2⟩, invFun y := ⟨⟨y.1, y.2.2⟩, y.2.1⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }

theorem eventually_excess : ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, ∀ ε > 0, ∃ s, ∀ᶠ n : ℕ in atTop, ∀ v ∈ Set.Icc (a • S.units n) (b • S.units n), ∀ w ∈ Set.Icc (a • S.units n) (b • S.units n),
    excess X (S.units n) s (e.unit v, e.unit w) ≤ ε * S.volAt n ^ 2 := by
  filter_upwards [exists_spots X, finrank_thick_sub X] with a A B b ε p
  obtain ⟨C, B⟩ := B b
  have : Continuous (jetRank S) := continuous_finsetProd _ fun i _ => by split_ifs <;> fun_prop
  obtain ⟨δ, l, m⟩ := ((((((continuous_const (y := jetRank S 1)).sub this).const_mul C).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds |>.eventually_lt_const p).and (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨s, A⟩ := A b δ 1 m.2 le_rfl
  refine ⟨s, ?_⟩
  filter_upwards [(((tendsto_rank S ⟨one_pos, le_rfl⟩).sub (tendsto_rank S ⟨m.1, m.2.le⟩)).const_mul C).eventually_lt_const l, eventually_gt_atTop 0] with n l n0 v hv w hw
  have pos := S.units_pos n0
  have le (i) : ⌈δ * (S.units n i : ℕ)⌉₊ ≤ S.units n i := Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) m.2.le)
  have B := B ⟨_, _, pos, le_rfl⟩ ⟨S.units n, _, fun i => Nat.ceil_pos.2 (mul_pos m.1 (Nat.cast_pos.2 (pos i))), le⟩ le v hv w hw
  have A := A _ pos (v - a • S.units n) (tsub_le_self.trans hv.2) (w - a • S.units n) (tsub_le_self.trans hw.2)
  simp only [← Class.unit_nsmul, ← Class.unit_add, add_tsub_cancel_of_le hv.1, add_tsub_cancel_of_le hw.1] at A
  rw [finrank_sub, finrank_sub] at B
  simp only [Size.vol, Blocks.cast_units, Size.rank, ← Blocks.volAt.eq_1] at B
  simp only [one_mul, Nat.ceil_natCast] at l
  simp only [Blocks.cast_units] at l
  have := S.volAt_pos n0
  grw [excess, Submodule.finrank_mono (s := (X.prod X).deg (e.unit v, e.unit w) ⊓ (⨅ p ∈ s, pairIdeal X 1 (S.units n) p).restrictScalars Qbar)
    (t := (X.prod X).deg (e.unit v, e.unit w) ⊓ (e.thick _).restrictScalars Qbar) fun f h => ⟨h.1, A f h.1 (by simpa using h.2)⟩, B, ← l]
  apply le_of_eq; field_simp; ring

end GaussianVarieties.Product
