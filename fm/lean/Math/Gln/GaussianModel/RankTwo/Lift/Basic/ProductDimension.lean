import Gln.GaussianModel.RankTwo.Lift.Basic.LengthsAndDimensions

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N M Q : Amb K P} {X Y Z I J : K.Mod Unit} {θ μ ν ρ : ℝ} {w : Weight P} (𝒦 : Kit K P)

theorem length_mul (N M : Amb K P) (X J Y : K.Mod Unit) (g : M.gen ≤ N.gen := by degs) (v : X ≲ J := by within) (b : Y ≲ ball 0 := by within)
    (a : Apart X Y := by sites) (a' : Apart J Y := by sites) : 𝒦.length (N * M) (X * Y) (J * Y) = rk (span Y) / M.rank * 𝒦.length N X J := by
  simp only [Data.length, len_mul_left X J Y, fibreRank_eq₂ Y, Amb.mul_gen, max_eq_left g, Amb.mul_rank]; ring

theorem length_mul_const (N Q : Amb K P) (X J) (q : Q.IsConst := by amb) (v : X ≲ J := by within) (a : Apart X Q.source := by sites)
    (a' : Apart J Q.source := by sites) : 𝒦.length (N * Q) (X * Q.source) (J * Q.source) = 𝒦.length N X J := by
  have := q.1.integral
  rw [𝒦.length_mul N Q X J Q.source, ← q.rank, div_self q.1.rank_pos.ne', one_mul]

theorem length_eq_const (N M Q : Amb K P) (X J) (r : Q.rank = ρ * M.rank) (q : Q.IsConst := by amb) (g : M.gen ≤ N.gen := by degs) :
    𝒦.length (N * M) X J = ρ * 𝒦.length (N * Q) X J := by
  have : ρ ≠ 0 := left_ne_zero_of_mul (r ▸ q.1.rank_pos.ne')
  simp only [Data.length, Amb.mul_gen, max_eq_left g, q.gen, Nat.max_zero, Amb.mul_rank, r]; field_simp

namespace Data.Priced

variable {𝒦}

theorem length_mul_small (p : 𝒦.Priced N w θ J μ) (p' : 𝒦.Priced (N * M) w θ I ν) (Y) (m : M.Valid := by amb)
    (d : Disjoint N.sites M.sites := by sites) (l : Y ≤ M.source := by amb) (o : Lies N.sitesᶜ Y := by sites) :
    𝒦.length (N * M) (J * Y) I ≤ 𝒦.H ^ 2 * 𝒦.η := by
  have := p.valid; have := p.lies; have := p.le
  exact p'.length_small ((N.share_mul_le_left w M θ J Y).trans p.share_le)

theorem length_mul_le (p : 𝒦.Priced N w θ J μ) (p' : 𝒦.Priced (N * M) w θ I ν) (X Z Y : K.Mod Unit) (m : M.Valid := by amb) (g : M.gen ≤ N.gen := by degs)
    (d : Disjoint N.sites M.sites := by sites) (x : X ≤ N.source := by amb) (l : Y ≤ M.source := by amb) (o : Lies N.sitesᶜ Y := by sites)
    (a : Apart X Y := by sites) (a' : Apart Z Y := by sites) :
    𝒦.length (N * M) (X * Y) (Z * Y ⊔ I) ≤ rk (span Y) / M.rank * 𝒦.length N X (Z ⊔ J) + 𝒦.H ^ 2 * 𝒦.η := by
  have := p.valid; have := p.lies; have := p.le; have := m.integral
  have : X * Y ≲ (Z ⊔ J) * Y := Within.mul (by within) .rfl
  have : J * Y ≲ I := by within
  grw [← 𝒦.length_mul N M X (Z ⊔ J) Y, ← p.length_mul_small p' Y]
  rw [sup_mul_eq] at *
  grw [𝒦.length_triangle (N * M) (X * Y) (Z * Y ⊔ J * Y) (Z * Y ⊔ I), add_le_add_iff_left, sup_comm (Z * Y) (J * Y), 𝒦.length_sup_of_le _ _ le_sup_left]
  gcongr; exact le_sup_right

theorem le_length_mul_const (p : 𝒦.Priced N w θ J μ) (p' : 𝒦.Priced (N * Q) w θ I ν) (X Z : K.Mod Unit) (q : Q.IsConst := by amb)
    (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb) (a : Apart X Q.source := by sites) (a' : Apart Z Q.source := by sites) :
    𝒦.length N X (Z ⊔ J) + 𝒦.length (N * Q) (N * Q).source I ≤
      𝒦.length (N * Q) (X * Q.source) (Z * Q.source ⊔ I) + 𝒦.length N N.source J + 𝒦.H ^ 2 * 𝒦.η := by
  have := p.valid; have := p.lies; have := p.le; have := p'.le
  have : (N * Q).source ≲ J * Q.source := Within.mul (I := N.source) (by within) .rfl
  have : X * Q.source ≤ (N * Q).source := by amb
  have j : I ⊔ J * Q.source ≤ (N * Q).source := by amb
  have e₁ := 𝒦.length_sup_eq (N * Q) (N * Q).source I (J * Q.source)
  have e₂ := 𝒦.length_le_add (N * Q) (N * Q).source (J * Q.source) I
  have e₃ := 𝒦.length_le_add (N * Q) (X * Q.source) I (Z * Q.source ⊔ J * Q.source)
  have e₄ : 𝒦.length (N * Q) (N * Q).source _ = _ := 𝒦.length_mul_const N Q N.source J
  rw [sup_eq_left.2 p'.le, sup_comm] at e₁
  rw [← 𝒦.length_mul_const N Q X (Z ⊔ J), sup_mul_eq]
  linarith [p.length_mul_small p' Q.source, 𝒦.length_mono (N * Q) (le_refl I) (le_sup_right (a := Z * Q.source) (b := J * Q.source)),
    𝒦.length_mono (N * Q) (le_refl (X * Q.source)) (show Z * Q.source ⊔ I ≤ I ⊔ (Z * Q.source ⊔ J * Q.source) by order)]

theorem length_le_const (p : 𝒦.Priced (N * Q) w θ J μ) (p' : 𝒦.Priced (N * M) w θ I ν) (X) (r : Q.rank = ρ * M.rank) (h : 1 ≤ ρ := by degs)
    (n : N.Valid := by amb) (m : M.Valid := by amb) (q : Q.IsConst := by amb) (g : M.gen ≤ N.gen := by degs)
    (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb) (l : X ≤ (N * Q).source := by amb) :
    𝒦.length (N * M) X I ≤ ρ * (𝒦.length (N * Q) X J + 𝒦.H ^ 2 * 𝒦.η) := by
  have := p.le; have := p'.price; have := 𝒦.η_pos
  have j : J ≤ (N * M).source := by amb
  have a := N.share_le_const w M Q θ J
  grw [r, mul_div_cancel_right₀ _ m.rank_pos.ne', p.share_le] at a
  grw [𝒦.length_triangle (N * M) X J I, p'.length_le j, a, 𝒦.length_eq_const N M Q X J r, ← p'.coeffAddOneLeSq]
  nlinarith

theorem length_const_le_add (p : 𝒦.Priced (N * Q) w θ J μ) (p' : 𝒦.Priced (N * M) w θ I ν) (X) (r : Q.rank = ρ * M.rank) (h : 0 ≤ ρ := by degs)
    (n : N.Valid := by amb) (m : M.Valid := by amb) (q : Q.IsConst := by amb) (g : M.gen ≤ N.gen := by degs)
    (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb) (l : X ≤ (N * Q).source := by amb) :
    ρ * 𝒦.length (N * Q) X J ≤ 𝒦.length (N * M) X I + ρ * 𝒦.length (N * Q) (X ⊓ I) J := by
  grw [𝒦.length_eq_const N M Q X I r, 𝒦.length_le_add_inf (N * Q) X I J, mul_add]

theorem length_const_le (p : 𝒦.Priced (N * Q) w θ J μ) (p' : 𝒦.Priced (N * M) w θ I ν) (X) (r : Q.rank = M.rank)
    (n : N.Valid := by amb) (m : M.Valid := by amb) (q : Q.IsConst := by amb) (g : M.gen ≤ N.gen := by degs)
    (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb) (l : X ≤ (N * Q).source := by amb) :
    𝒦.length (N * Q) X J ≤ 𝒦.length (N * M) X I + μ * M.deficit w θ Q.source + 𝒦.H ^ 2 * 𝒦.η := by
  have := p.depth; have := p'.le
  have a := N.share_const_le w M Q θ (X ⊓ I) r
  grw [(N * M).share_le_share w θ (inf_le_right (a := X) (b := I)), p'.share_le, add_comm] at a
  linarith [p.length_le_of_share a, p.length_const_le_add p' X (r.trans (one_mul _).symm)]

end Data.Priced

theorem dim_mul_le (N M : Amb K P) (θ X Y) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (f : 𝒦.Frame (N * M) := by amb)
    (g : M.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites M.sites := by sites) (x : X ≤ N.source := by amb)
    (l : Y ≤ M.source := by amb) (o : Lies N.sitesᶜ Y := by sites) (a : Apart X Y := by sites) :
    𝒦.dim (N * M) θ (X * Y) ≤ rk (span Y) / M.rank * 𝒦.dim N θ X + 𝒦.H ^ 2 * 𝒦.η := by
  simpa [dim_def] using (n.price_lengthLeMulShare_of_mem_Icc θ).length_mul_le (f.price_lengthLeMulShare_of_mem_Icc θ) X ⊥ Y

theorem dim_mul_const_le (N Q : Amb K P) (θ X) (n : 𝒦.Frame N := by amb) (q : Q.IsConst := by amb) (h : θ ∈ Set.Icc 0 𝒦.H := by degs)
    (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb) (a : Apart X Q.source := by sites) :
    𝒦.dim (N * Q) θ (X * Q.source) ≤ 𝒦.dim N θ X + 𝒦.H ^ 2 * 𝒦.η := by
  simpa only [← q.rank, div_self q.1.rank_pos.ne', one_mul] using 𝒦.dim_mul_le N Q θ X Q.source

theorem length_le_mul_const (N Q : Amb K P) (θ) (X Z : K.Mod Unit) (n : 𝒦.Frame N := by amb) (q : Q.IsConst := by amb) (h : θ ∈ Set.Icc 0 𝒦.H := by degs)
    (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb) (a : Apart X Q.source := by sites) (a' : Apart Z Q.source := by sites) :
    𝒦.length N X (Z ⊔ 𝒦.zero N θ) ≤ 𝒦.length (N * Q) (X * Q.source) (Z * Q.source ⊔ 𝒦.zero (N * Q) θ) + 3 * (𝒦.H ^ 2 * 𝒦.η) := by
  have f := n.mul_const q d
  have a := 𝒦.le_dim f h; have b := 𝒦.dim_le N θ N.source
  simp only [dim_def, q.mul_vol] at a b
  linarith [(n.price_lengthLeMulShare_of_mem_Icc θ).le_length_mul_const (f.price_lengthLeMulShare_of_mem_Icc θ) X Z, 𝒦.η_le 2]

theorem dim_le_mul_const (N Q : Amb K P) (θ X) (n : 𝒦.Frame N := by amb) (q : Q.IsConst := by amb) (h : θ ∈ Set.Icc 0 𝒦.H := by degs)
    (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb) (a : Apart X Q.source := by sites) :
    𝒦.dim N θ X ≤ 𝒦.dim (N * Q) θ (X * Q.source) + 3 * (𝒦.H ^ 2 * 𝒦.η) := by simpa [dim_def] using 𝒦.length_le_mul_const N Q θ X ⊥

theorem dim_le_const (N M Q : Amb K P) (θ X) (r : Q.rank = M.rank) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (q : Q.IsConst := by amb)
    (f : 𝒦.Frame (N * M) := by amb) (g : M.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs)
    (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb) (l : X ≤ (N * Q).source := by amb) :
    𝒦.dim (N * M) θ X ≤ 𝒦.dim (N * Q) θ X + 𝒦.H ^ 2 * 𝒦.η := by
  simpa [dim_def] using ((n.mul_const q (by sites)).price_lengthLeMulShare_of_mem_Icc θ).length_le_const (f.price_lengthLeMulShare_of_mem_Icc θ) X (r.trans (one_mul _).symm)

theorem dim_const_le (N M Q : Amb K P) (θ X) (r : Q.rank = M.rank) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (q : Q.IsConst := by amb)
    (f : 𝒦.Frame (N * M) := by amb) (g : M.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs)
    (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb) (l : X ≤ (N * Q).source := by amb) :
    𝒦.dim (N * Q) θ X ≤ 𝒦.dim (N * M) θ X + N.vol * M.deficit 𝒦.w θ Q.source + 𝒦.H ^ 2 * 𝒦.η := by
  simpa only [dim_def, q.mul_vol] using ((n.mul_const q (by sites)).price_lengthLeMulShare_of_mem_Icc θ).length_const_le (f.price_lengthLeMulShare_of_mem_Icc θ) X r

theorem dim_const_le_deficit_part (k) (N M Q : Amb K P) (θ X) (r : Q.rank = M.rank) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (q : Q.IsConst := by amb)
    (f : 𝒦.Frame (N * M) := by amb) (g : M.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs)
    (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb) (l : X ≤ (N * Q).source := by amb) :
    𝒦.dim (N * Q) θ X ≤ 𝒦.dim (N * M) θ X + N.vol * (M.deficit (𝒦.page k) θ Q.source + (N * Q).share (𝒦.page !k) θ X) + 𝒦.H ^ 2 * 𝒦.η := by
  have p := (n.mul_const q (by sites)).price_lengthLeMulShare_of_mem_Icc θ
  have a : (N * Q).share 𝒦.w θ (X ⊓ 𝒦.zero (N * M) θ) ≤ M.deficit (𝒦.page k) θ Q.source + (N * Q).share (𝒦.page !k) θ X + 𝒦.η := by
    linarith [𝒦.share_page_add_share_page_not k (N * Q) θ (X ⊓ 𝒦.zero (N * M) θ), N.share_const_le (𝒦.page k) M Q θ (X ⊓ 𝒦.zero (N * M) θ) r, f.proportion_part_zero k θ,
      (N * M).share_le_share (𝒦.page k) θ (inf_le_right (a := X) (b := 𝒦.zero (N * M) θ)),
      (N * Q).share_le_share (𝒦.page !k) θ (inf_le_left (a := X) (b := 𝒦.zero (N * M) θ))]
  rw [q.mul_vol] at p
  simp only [dim_def]
  linarith [p.length_le_of_share a, p.length_const_le_add (f.price_lengthLeMulShare_of_mem_Icc θ) X (r.trans (one_mul _).symm)]

theorem gauss_mul_le (N M : Amb K P) (θ X Y) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (f : 𝒦.Frame (N * M) := by amb)
    (g : M.gen ≤ N.gen := by degs) (h : 1 ≤ θ := by degs) (b : ∀ i, 2 * θ ≤ N.deg i := by amb) (d : Disjoint N.sites M.sites := by sites)
    (x : X ≤ N.source := by amb) (l : Y ≤ M.source := by amb) (o : Lies N.sitesᶜ Y := by sites) (a : Apart X Y := by sites) :
    𝒦.gauss (N * M) θ (X * Y) ≤ rk (span Y) / M.rank * 𝒦.gauss N θ X + 𝒦.H ^ 2 * 𝒦.η := by
  simpa [gauss_def] using (n.price_length_dimension_bound_of_one_le θ).length_mul_le (f.price_length_dimension_bound_of_one_le θ) X ⊥ Y

end RankTwoForms.Lift.Kit
