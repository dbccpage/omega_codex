import Gln.GaussianModel.RankTwo.Lift.Basic.UnitLatticeRank

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N D : Amb K P} {X : K.Mod Unit} {E : Bool → K.Mod Unit} {θ ζ e : ℝ} {μ : Bool → ℝ}
  {S : Set Site}

def Data.layer (𝒦 : Kit.Data K P) (N : Amb K P) (σ : ℝ) (X : K.Mod Unit) : K.Mod Unit := twist (-σ) (X ⊔ N.source ⊓ sub (𝒦.rel N)) ⊓ N.source

structure Data.Separator (𝒦 : Kit.Data K P) (ζ : ℝ) (D : Amb K P) (E : Bool → K.Mod Unit) : Prop where
  plain : 𝒦.Plain D
  gen : D.gen = 0
  count : D.count ≤ 9
  deg (i) : D.deg i = ζ
  le (i) : E i ≤ D.source
  lies (i) : Lies D.sites (E i)
  share (i) : D.share (𝒦.page !i) ζ (E i) ≤ 𝒦.η
  generates : 𝒦.H ≤ D.share 𝒦.w 𝒦.H (E true ⊔ E false) + 𝒦.η

theorem Data.Separator.size {𝒦 : Kit.Data K P} (h : 𝒦.Separator ζ D E) : D.size ≤ 2 * ζ + 9 := by
  have : (D.count : ℝ) ≤ 9 := mod_cast h.count
  simp only [Amb.size, Amb.tot, h.deg]; linarith

variable (𝒦 : Kit K P)

theorem exists_separator' (ζ : ℝ) (S : Set Site) (h : ζ ∈ Set.Icc 𝒦.H⁻¹ 𝒦.H) (c : S.Countable := by amb) :
    ∃ D E, 𝒦.Separator ζ D E ∧ Disjoint S D.sites := by
  obtain ⟨D, E, p, d, g, c, h, -, w, -⟩ := 𝒦.exists_separator h c
  exact ⟨D, E, ⟨p, g, c, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2, w⟩, d⟩

theorem layer_le (N σ X) : 𝒦.layer N σ X ≤ N.source := inf_le_right

theorem twist_layer_le (N σ X) : twist σ (𝒦.layer N σ X) ≤ X ⊔ N.source ⊓ sub (𝒦.rel N) := twist_le_iff.2 inf_le_left

theorem lies_layer (N σ X) (n : 𝒦.Frame N := by amb) (s : N.sites ⊆ S := by sites) (x : Lies S X := by sites) : Lies S (𝒦.layer N σ X) := by
  unfold Data.layer; sites

theorem dim_sup_rel (N θ X) : 𝒦.dim N θ (X ⊔ N.source ⊓ sub (𝒦.rel N)) = 𝒦.dim N θ X := 𝒦.length_sup_of_le N X le_sup_right

theorem dim_add (N σ s X) (l : X ≤ N.source := by amb) (h : 0 ≤ σ := by degs) (h' : 0 ≤ s := by degs) :
    𝒦.dim N (σ + s) X = 𝒦.dim N σ X + 𝒦.dim N s (𝒦.layer N σ X) := by
  rw [← 𝒦.dim_twist N σ s _ (𝒦.layer_le N σ X), ← 𝒦.dim_sup_rel N σ X, ← 𝒦.dim_sup_rel N _ X, ← 𝒦.dim_sup_rel N _ (twist σ _)]
  have e := 𝒦.length_inf_eq N (X ⊔ N.source ⊓ sub (𝒦.rel N)) (𝒦.zero N σ) (𝒦.zero N (σ + s))
  rw [inf_eq_right.2 (Data.zero_anti (le_add_of_nonneg_right h'))] at e
  rw [Data.layer, Hom.map_inf, twist_twist, add_neg_cancel, twist_zero, inf_sup_assoc_of_le _ le_sup_right]
  exact e

theorem dim_add_le (N σ s X) (n : 𝒦.Frame N := by amb) (l : X ≤ N.source := by amb) (h : 0 ≤ σ := by degs) (h' : s ∈ Set.Icc 0 𝒦.H := by degs) :
    𝒦.dim N (σ + s) X ≤ 𝒦.dim N σ X + s * N.vol + 𝒦.η := by linarith [𝒦.dim_add N σ s X, 𝒦.dim_le N s _ n h' (𝒦.layer_le N σ X)]

theorem dim_le_of_layers {c : ℝ} (N θ X) (k : ∀ σ s, 0 ≤ σ → s ∈ Set.Icc 0 ζ → σ + s ≤ θ →
      𝒦.dim N s (𝒦.layer N σ X) ≤ ∑ i, μ i * N.share (𝒦.page i) s (𝒦.layer N σ X) + c * s + e)
    (m : ∀ i, 0 ≤ μ i := by amb) (p : 0 < ζ := by degs) (q : 0 ≤ e := by degs) (n : 𝒦.Frame N := by amb) (l : X ≤ N.source := by amb)
    (h : θ ∈ Set.Icc 0 𝒦.H := by degs) : 𝒦.dim N θ X ≤ ∑ i, μ i * (N.share (𝒦.page i) θ X + 𝒦.η) + c * θ + (θ / ζ + 1) * e := by
  have main (j : ℕ) : ∀ t ∈ Set.Icc 0 θ, t ≤ j * ζ →
      𝒦.dim N t X ≤ ∑ i, μ i * N.share (𝒦.page i) t (X ⊔ N.source ⊓ sub (𝒦.rel N)) + c * t + j * e := by
    induction j with
    | zero =>
      intro t a b
      obtain rfl : t = 0 := le_antisymm (by simpa using b) a.1
      rw [𝒦.dim_of_le (le_sup_of_le_left (by rwa [twist_zero])), Nat.cast_zero, zero_mul, mul_zero, add_zero, add_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (m i) (N.share_nonneg _ _ _)
    | succ j ih =>
      intro t a b
      obtain ⟨σ, s, rfl, u, v, w⟩ : ∃ σ s, σ + s = t ∧ 0 ≤ σ ∧ s ∈ Set.Icc 0 ζ ∧ σ ≤ j * ζ := by
        rcases le_total t ζ with r | r
        · exact ⟨0, t, zero_add t, le_rfl, ⟨a.1, r⟩, by positivity⟩
        · exact ⟨t - ζ, ζ, by ring, by linarith, ⟨p.le, le_rfl⟩, by push_cast at b; linarith⟩
      have := Finset.sum_le_sum (s := .univ) fun i _ =>
        mul_le_mul_of_nonneg_left (N.share_slice (𝒦.page i) σ s (X ⊔ N.source ⊓ sub (𝒦.rel N)) (h := v.1)) (m i)
      simp only [mul_add, Finset.sum_add_distrib] at this
      have x := k σ s u v a.2; have y := 𝒦.dim_add N σ s X l u v.1
      simp only [Data.layer] at x y
      push_cast; linarith [ih σ ⟨u, by linarith [a.2, v.1]⟩ w]
  grw [main ⌈θ / ζ⌉₊ θ ⟨h.1, le_rfl⟩ ((div_le_iff₀ p).1 (Nat.le_ceil _))]
  gcongr ∑ i, _ * ?_ + _ + ?_ * _ with i
  · exact m i
  · grw [N.share_sup_le (𝒦.page i) θ X (N.source ⊓ sub (𝒦.rel N)), 𝒦.proportion_part_le i N θ (N.source ⊓ sub (𝒦.rel N)), ← 𝒦.share_rel n]
    gcongr; exact h.2
  · exact (Nat.ceil_lt_add_one (div_nonneg h.1 p.le)).le

namespace Data.Separator

variable {𝒦}

theorem deficit_le (s : 𝒦.Separator ζ D E) (θ) (h : θ ≤ 𝒦.H := by degs) : D.deficit 𝒦.w θ (E true ⊔ E false) ≤ 𝒦.η := by
  grw [Amb.deficit_mono 𝒦.w h le_rfl s.plain.valid (sup_le (s.le _) (s.le _)), Amb.deficit_eq]
  linarith [s.generates]

theorem dim_le (s : 𝒦.Separator ζ D E) (N θ X) (n : 𝒦.Frame N := by amb) (f : 𝒦.Frame (N * D) := by amb) (h : θ ∈ Set.Icc 0 𝒦.H := by degs)
    (d : Disjoint N.sites D.sites := by sites) (l : X ≤ N.source := by amb) (o : Lies D.sitesᶜ X := by sites) :
    𝒦.dim N θ X ≤ ∑ i, 𝒦.dim (N * D) θ (X * E i) + 2 * (𝒦.H ^ 2 * 𝒦.η) := by
  have := s.plain; have := s.gen; have := s.le true; have := s.le false; have := s.lies true; have := s.lies false
  have a := 𝒦.dim_le_mul N D θ X (E true ⊔ E false)
  have b := 𝒦.dim_sup_le (N * D) θ (X * E true) (X * E false)
  rw [mul_sup_eq] at a
  rw [Fintype.sum_bool]
  nlinarith [mul_le_mul_of_nonneg_left (s.deficit_le θ) n.valid.vol_nonneg, n.vol_le, 𝒦.η_pos]

theorem dim_le_of_layers {c : Bool → ℝ} (s : 𝒦.Separator ζ D E) (N θ X)
    (k : ∀ i σ s Y, 0 ≤ σ → s ∈ Set.Icc 0 ζ → σ + s ≤ θ → Y ≤ N.source → Lies D.sitesᶜ Y → twist σ Y ≤ X ⊔ N.source ⊓ sub (𝒦.rel N) →
      𝒦.dim (N * D) s (Y * E i) ≤ μ i * N.share (𝒦.page i) s Y + c i * s + e)
    (m : ∀ i, 0 ≤ μ i := by amb) (p : 0 < ζ := by degs) (q : 0 ≤ e := by degs) (n : 𝒦.Frame N := by amb) (f : 𝒦.Frame (N * D) := by amb)
    (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites D.sites := by sites) (l : X ≤ N.source := by amb) (o : Lies D.sitesᶜ X := by sites) :
    𝒦.dim N θ X ≤ ∑ i, (μ i * (N.share (𝒦.page i) θ X + 𝒦.η) + c i * θ) + (θ / ζ + 1) * (2 * e + 2 * (𝒦.H ^ 2 * 𝒦.η)) := by
  have := 𝒦.η_pos
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  refine 𝒦.dim_le_of_layers N θ X fun σ t a b r => ?_
  have y := 𝒦.layer_le N σ X
  have z : Lies D.sitesᶜ _ := 𝒦.lies_layer N σ X
  have u := s.dim_le N t (𝒦.layer N σ X)
  have v := fun i => k i σ t _ a b r y z (𝒦.twist_layer_le N σ X)
  simp only [Fintype.sum_bool] at u ⊢
  linarith [v true, v false]

end Data.Separator

end RankTwoForms.Lift.Kit
