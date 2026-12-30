import Gln.GaussianModel.RankTwo.Lift.Basic.ProportionsAndDeficits

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N M : Amb K P} {X Y Z I J : K.Mod Unit} {θ s t μ : ℝ} {w : Weight P}

namespace Data

variable {𝒟 : Kit.Data K P} {𝒦 : Kit K P}

theorem within_zero (l : X ≤ N.source) : X ≲ 𝒟.zero N θ := l.trans_within ⟨θ, le_sup_left⟩

theorem Frame.twist_le_jet (n : 𝒦.Frame N) (t : 1 ≤ θ) : twist θ N.source ≤ 𝒦.jet N θ := (𝒦.jet_mem n t).1

theorem Frame.within_jet (n : 𝒦.Frame N) (t : 1 ≤ θ) (l : X ≤ N.source) : X ≲ 𝒦.jet N θ := l.trans_within ⟨θ, n.twist_le_jet t⟩

structure Priced (𝒦 : Kit.Data K P) (N : Amb K P) (w : Weight P) (θ : ℝ) (J : K.Mod Unit) (μ : ℝ) : Prop where
  valid : N.Valid
  depth : 0 ≤ θ
  price : 0 ≤ μ
  coeffAddOneLeSq : μ + 1 ≤ 𝒦.H ^ 2
  lies : Lies N.sites J
  twist_le : twist θ N.source ≤ J
  le : J ≤ N.source
  share_le : N.share w θ J ≤ 𝒦.η
  length_le {X : K.Mod Unit} : X ≤ N.source → 𝒦.length N X J ≤ μ * N.share w θ X + 𝒦.η

theorem Priced.within (p : 𝒟.Priced N w θ J μ) (l : X ≤ N.source) : X ≲ J := l.trans_within ⟨θ, p.twist_le⟩

syntax "within_source" : tactic

macro_rules | `(tactic| within_source) => `(tactic| first
  | (with_reducible apply Kit.Data.within_zero); in_source
  | (with_reducible apply Kit.Data.Frame.within_jet); amb; degs; in_source
  | (with_reducible apply Kit.Data.Priced.within); (with_reducible assumption); in_source
  | (with_reducible refine Within.trans_le ?_ le_sup_right); within_source
  | (with_reducible refine Within.trans_le ?_ le_sup_left); within_source
  | (with_reducible apply Within.inf) <;> within_source)

macro_rules | `(tactic| within) => `(tactic| first | with_reducible assumption | within_source)

theorem Late.one_le_count (n : 𝒦.Late N) : 1 ≤ N.count := by obtain ⟨T, M, t, -, -, -, rfl⟩ := n; simp [𝒦.count t]

namespace Frame

variable (n : 𝒦.Frame N)
include n

theorem tot_le : N.tot + 1 ≤ 𝒦.H := by linarith [n.size, (Nat.one_le_cast (α := ℝ)).2 n.late.one_le_count]

theorem tot_sq_le : N.tot ^ 2 + 1 ≤ 𝒦.H ^ 2 := by nlinarith [n.tot_le, n.valid.tot_nonneg]

theorem vol_le : N.vol + 1 ≤ 𝒦.H ^ 2 := by
  have := n.tot_sq_le; have := n.valid.vol_nonneg
  unfold Amb.vol Amb.tot at *; nlinarith [sq_nonneg (N.deg true), sq_nonneg (N.deg false)]

theorem share_zero_le (w) (h : θ ≤ 𝒦.H) : N.share w θ (𝒦.zero N θ) ≤ N.share w 𝒦.H (N.source ⊓ sub (𝒦.rel N)) := by
  rw [zero, sup_comm, Amb.share_sup_twist]; gcongr

theorem share_zero (θ) (h : θ ≤ 𝒦.H := by degs) : N.share 𝒦.w θ (𝒦.zero N θ) ≤ 𝒦.η := (n.share_zero_le _ h).trans (𝒦.share_rel n)

theorem share_zero' (θ) (h : θ ≤ 𝒦.H := by degs) : N.share 𝒦.γ θ (𝒦.zero N θ) ≤ 𝒦.η := (n.share_zero_le _ h).trans (𝒦.share_rel' n)

theorem proportion_part_zero (i θ) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) : N.share (𝒦.page i) θ (𝒦.zero N θ) ≤ 𝒦.η :=
  (𝒦.proportion_part_le i N θ (𝒦.zero N θ)).trans (n.share_zero θ)

theorem price_lengthLeMulShare_of_mem_Icc (θ) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) : 𝒦.Priced N 𝒦.w θ (𝒦.zero N θ) N.vol :=
  ⟨n.valid, h.1, n.valid.vol_nonneg, n.vol_le, n.lies_zero θ, le_sup_left, zero_le h.1, n.share_zero θ, 𝒦.balanced n h⟩

theorem price_length_dimension_bound_of_one_le (θ) (h : 1 ≤ θ := by degs) (b : ∀ i, 2 * θ ≤ N.deg i := by amb) : 𝒦.Priced N 𝒦.γ θ (𝒦.jet N θ) (2 * θ * N.tot) :=
  have := n.valid.tot_nonneg
  ⟨n.valid, by positivity, by positivity, by nlinarith [n.tot_sq_le, b true, n.valid.deg_le_tot true], 𝒦.jet_lies n h, n.twist_le_jet h, n.jet_le h,
    𝒦.share_jet n h b, 𝒦.gauss_le n h b⟩

end Frame

theorem Priced.length_le_of_share (p : 𝒦.Priced N w θ J μ) (h : N.share w θ X ≤ s + 𝒦.η) (l : X ≤ N.source := by amb) :
    𝒦.length N X J ≤ μ * s + 𝒦.H ^ 2 * 𝒦.η := by
  linear_combination p.length_le l + mul_le_mul_of_nonneg_left h p.price + mul_le_mul_of_nonneg_right p.coeffAddOneLeSq 𝒦.η_pos.le

theorem Priced.length_small (p : 𝒦.Priced N w θ J μ) (h : N.share w θ X ≤ 𝒦.η) (l : X ≤ N.source := by amb) : 𝒦.length N X J ≤ 𝒦.H ^ 2 * 𝒦.η := by
  simpa using p.length_le_of_share (s := 0) (X := X) (by simpa)

@[gcongr] theorem zero_anti (h : s ≤ t) : 𝒟.zero N t ≤ 𝒟.zero N s := by unfold zero; gcongr

end Data

variable (𝒦 : Kit K P)

theorem H_pos : 0 < 𝒦.H := one_pos.trans_le 𝒦.one_le

theorem η_le (k : ℕ) : 𝒦.η ≤ 𝒦.H ^ k * 𝒦.η := le_mul_of_one_le_left 𝒦.η_pos.le (one_le_pow₀ 𝒦.one_le)

theorem error_mono {k l : ℕ} (h : k ≤ l) : 𝒦.H ^ k * 𝒦.η ≤ 𝒦.H ^ l * 𝒦.η := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ 𝒦.one_le h) 𝒦.η_pos.le

theorem unit_pos (g) : 0 < 𝒦.unit g := one_pos.trans_le (𝒦.one_le_unit g)

theorem scale_pos (n : N.Valid) : 0 < 𝒦.unit N.gen * N.rank := mul_pos (𝒦.unit_pos _) n.rank_pos

theorem length_nonneg (N X J) (n : N.Valid := by amb) : 0 ≤ 𝒦.length N X J := div_nonneg (len_nonneg ..) (𝒦.scale_pos n).le

theorem length_of_le (N) (l : X ≤ J) : 𝒦.length N X J = 0 := by simp [Data.length, len_of_le l]

theorem length_sup_of_le (N X) (l : Y ≤ J) : 𝒦.length N (X ⊔ Y) J = 𝒦.length N X J := by simp [Data.length, len_sup_of_le l]

theorem length_inf_of_le (N J) (l : X ≤ I) : 𝒦.length N X (J ⊓ I) = 𝒦.length N X J := by simp [Data.length, len_inf_of_le l]

@[gcongr] theorem length_mono (N) (l : X ≤ Y) (j : J ≤ I) (n : N.Valid := by amb) (v : Y ≲ J := by within) : 𝒦.length N X I ≤ 𝒦.length N Y J :=
  div_le_div_of_nonneg_right (len_mono l j) (𝒦.scale_pos n).le

theorem length_sup_eq (N X Y J) (v : X ⊔ Y ≲ J := by within) : 𝒦.length N (X ⊔ Y) J = 𝒦.length N X (Y ⊔ J) + 𝒦.length N Y J := by
  simp only [Data.length, len_sup_eq X Y J, add_div]

theorem length_inf_eq (N X I J) (v : X ≲ I ⊓ J := by within) : 𝒦.length N X (I ⊓ J) = 𝒦.length N X I + 𝒦.length N (X ⊓ I) J := by
  simp only [Data.length, len_inf_eq X I J, add_div]

theorem length_triangle (N X Y J) (n : N.Valid := by amb) (v : X ≲ Y := by within) (v' : Y ≲ J := by within) :
    𝒦.length N X J ≤ 𝒦.length N X Y + 𝒦.length N Y J := (div_le_div_of_nonneg_right (len_triangle X Y J) (𝒦.scale_pos n).le).trans (add_div ..).le

theorem length_sup_le (N X Y J) (n : N.Valid := by amb) (v : X ⊔ Y ≲ J := by within) : 𝒦.length N (X ⊔ Y) J ≤ 𝒦.length N X J + 𝒦.length N Y J :=
  (div_le_div_of_nonneg_right (len_sup_le X Y J) (𝒦.scale_pos n).le).trans (add_div ..).le

theorem length_le_add (N X Y J) (n : N.Valid := by amb) (v : X ⊔ Y ≲ J := by within) : 𝒦.length N X J ≤ 𝒦.length N X (Y ⊔ J) + 𝒦.length N Y J :=
  (𝒦.length_mono N le_sup_left le_rfl n v).trans (𝒦.length_sup_eq N X Y J).le

theorem length_le_add_inf (N X I J) (n : N.Valid := by amb) (v : X ≲ I ⊓ J := by within) : 𝒦.length N X J ≤ 𝒦.length N X I + 𝒦.length N (X ⊓ I) J :=
  (𝒦.length_mono N le_rfl inf_le_right n v).trans (𝒦.length_inf_eq N X I J).le

theorem length_submodular (N X Y J) (n : N.Valid := by amb) (v : X ⊔ Y ≲ J := by within) :
    𝒦.length N (X ⊔ Y) J + 𝒦.length N (X ⊓ Y) J ≤ 𝒦.length N X J + 𝒦.length N Y J := by
  simpa only [Data.length, add_div] using div_le_div_of_nonneg_right (len_submodular_left X Y J) (𝒦.scale_pos n).le

theorem length_modular (N X Y J) (v : X ⊔ Y ≲ J := by within) :
    𝒦.length N (X ⊔ Y) J + 𝒦.length N ((X ⊔ J) ⊓ Y) J = 𝒦.length N X J + 𝒦.length N Y J := by
  have := len_modular_left (le_sup_right (a := X) (b := J)) Y
  rw [sup_right_comm, len_sup, len_sup] at this
  simp only [Data.length, ← add_div, this]

theorem dim_def (N θ X) : 𝒦.dim N θ X = 𝒦.length N X (𝒦.zero N θ) := rfl

theorem dim_nonneg (N θ X) (n : N.Valid := by amb) : 0 ≤ 𝒦.dim N θ X := 𝒦.length_nonneg N _ _

theorem dim_of_le (l : X ≤ 𝒦.zero N θ) : 𝒦.dim N θ X = 0 := 𝒦.length_of_le N l

@[simp] theorem dim_sup_zero (N θ X) : 𝒦.dim N θ (X ⊔ 𝒦.zero N θ) = 𝒦.dim N θ X := 𝒦.length_sup_of_le N X le_rfl

@[simp] theorem dim_sup_twist (N θ X) : 𝒦.dim N θ (X ⊔ twist θ N.source) = 𝒦.dim N θ X := 𝒦.length_sup_of_le N X le_sup_left

@[gcongr] theorem dim_mono (N) (h : s ≤ t) (i : X ≤ Y) (n : N.Valid := by amb) (l : Y ≤ N.source := by amb) : 𝒦.dim N s X ≤ 𝒦.dim N t Y :=
  𝒦.length_mono N i (Data.zero_anti h) n (Data.within_zero l)

theorem dim_le_dim (N θ) (i : X ≤ Y) (n : N.Valid := by amb) (l : Y ≤ N.source := by amb) : 𝒦.dim N θ X ≤ 𝒦.dim N θ Y := 𝒦.dim_mono N le_rfl i

theorem dim_sup_eq (N θ X Y) (l : X ⊔ Y ≤ N.source := by amb) : 𝒦.dim N θ (X ⊔ Y) = 𝒦.length N X (Y ⊔ 𝒦.zero N θ) + 𝒦.dim N θ Y :=
  𝒦.length_sup_eq N X Y (𝒦.zero N θ)

theorem dim_sup_le (N θ X Y) (n : N.Valid := by amb) (l : X ⊔ Y ≤ N.source := by amb) : 𝒦.dim N θ (X ⊔ Y) ≤ 𝒦.dim N θ X + 𝒦.dim N θ Y :=
  𝒦.length_sup_le N X Y (𝒦.zero N θ)

theorem dim_le_add (N θ X Y) (n : N.Valid := by amb) (l : X ⊔ Y ≤ N.source := by amb) : 𝒦.dim N θ X ≤ 𝒦.length N X (Y ⊔ 𝒦.zero N θ) + 𝒦.dim N θ Y :=
  𝒦.length_le_add N X Y (𝒦.zero N θ)

theorem dim_submodular (N θ X Y) (n : N.Valid := by amb) (l : X ⊔ Y ≤ N.source := by amb) :
    𝒦.dim N θ (X ⊔ Y) + 𝒦.dim N θ (X ⊓ Y) ≤ 𝒦.dim N θ X + 𝒦.dim N θ Y := 𝒦.length_submodular N X Y (𝒦.zero N θ)

theorem dim_modular (N θ X Y) (l : X ⊔ Y ≤ N.source := by amb) :
    𝒦.dim N θ (X ⊔ Y) + 𝒦.dim N θ ((X ⊔ 𝒦.zero N θ) ⊓ Y) = 𝒦.dim N θ X + 𝒦.dim N θ Y := 𝒦.length_modular N X Y (𝒦.zero N θ)

theorem dim_le_share (N θ X) (n : 𝒦.Frame N := by amb) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (l : X ≤ N.source := by amb) :
    𝒦.dim N θ X ≤ N.vol * N.share 𝒦.w θ X + 𝒦.η := 𝒦.balanced n h l

theorem dim_le (N θ X) (n : 𝒦.Frame N := by amb) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (l : X ≤ N.source := by amb) : 𝒦.dim N θ X ≤ θ * N.vol + 𝒦.η := by
  linear_combination 𝒦.balanced n h l + mul_le_mul_of_nonneg_left (N.share_le_depth 𝒦.w θ X) n.valid.vol_nonneg

theorem deficit_le_length (N θ X) (n : 𝒦.Frame N := by amb) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (l : X ≤ N.source := by amb) :
    N.vol * N.deficit 𝒦.w θ X ≤ 𝒦.length N N.source (X ⊔ 𝒦.zero N θ) + 2 * 𝒦.η := by
  rw [Amb.deficit_eq]; linarith [𝒦.balanced n h l, 𝒦.le_dim n h, 𝒦.dim_le_add N θ N.source X]

theorem dim_eq_len (N θ X) (l : X ≤ N.source := by amb) (h : 0 ≤ θ := by degs) :
    𝒦.dim N θ X = len X (twist θ (N.source ⊔ sub (𝒦.rel N))) / (𝒦.unit N.gen * N.rank) := by
  rw [dim_def, Data.length, Data.zero, inf_comm, ← sup_inf_assoc_of_le _ (twist_le _ h), len_inf_of_le l, Hom.map_sup, twist_sub]

theorem dim_twist (N s t X) (l : X ≤ N.source := by amb) (h : 0 ≤ s := by degs) (h' : 0 ≤ t := by degs) : 𝒦.dim N (s + t) (twist s X) = 𝒦.dim N t X := by
  rw [𝒦.dim_eq_len N t X, 𝒦.dim_eq_len N (s + t) (twist s X), ← twist_twist, len_twist s X (twist t (N.source ⊔ sub (𝒦.rel N)))]

theorem gauss_def (N θ X) : 𝒦.gauss N θ X = 𝒦.length N X (𝒦.jet N θ) := rfl

theorem gauss_nonneg (N θ X) (n : N.Valid := by amb) : 0 ≤ 𝒦.gauss N θ X := 𝒦.length_nonneg N _ _

@[simp] theorem gauss_sup_jet (N θ X) : 𝒦.gauss N θ (X ⊔ 𝒦.jet N θ) = 𝒦.gauss N θ X := 𝒦.length_sup_of_le N X le_rfl

@[gcongr] theorem gauss_mono (N θ) (i : X ≤ Y) (n : 𝒦.Frame N := by amb) (h : 1 ≤ θ := by degs) (l : Y ≤ N.source := by amb) :
    𝒦.gauss N θ X ≤ 𝒦.gauss N θ Y := 𝒦.length_mono N i le_rfl n.valid (n.within_jet h l)

end RankTwoForms.Lift.Kit
