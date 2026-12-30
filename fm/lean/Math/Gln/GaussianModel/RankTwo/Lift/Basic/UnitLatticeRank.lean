import Gln.GaussianModel.RankTwo.Lift.Basic.ProductDimension
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Hull

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N M Q : Amb K P} {X Y Z I J Γ : K.Mod Unit} {θ μ ν e : ℝ} {w : Weight P} {S T : Set Site}

namespace Kit.Data.Priced

variable {𝒦 : Kit K P}

theorem length_le_hull (p : 𝒦.Priced N w θ J μ) (l : X ≤ N.source) :
    𝒦.length N X J ≤ w.lenHull (μ * 𝒦.unit N.gen) X (vanish N.source N.kernel fun _ => θ) / (𝒦.unit N.gen * N.rank) + 𝒦.η := by
  have n := p.valid; have := p.price; have := 𝒦.unit_pos N.gen; have := n.rank_pos
  obtain ⟨Y, ⟨i, v, e⟩, -⟩ := w.exists_isLenMinimiser (μ * 𝒦.unit N.gen) X (vanish N.source N.kernel fun _ => θ)
  grw [𝒦.length_triangle N X Y J, p.length_le (i.trans l), ← e]
  apply le_of_eq; unfold length Amb.share; field_simp; ring

theorem hull_le_length (p : 𝒦.Priced N w θ J ν) (l : X ≤ N.source) (h : 0 ≤ μ) :
    w.lenHull (μ * 𝒦.unit N.gen) X (vanish N.source N.kernel fun _ => θ) / (𝒦.unit N.gen * N.rank) ≤ 𝒦.length N X J + μ * 𝒦.η := by
  have n := p.valid; have := p.le; have := 𝒦.unit_pos N.gen; have := n.rank_pos; have := p.within l
  obtain ⟨Y, y, -⟩ := w.exists_isLenMinimiser (μ * 𝒦.unit N.gen) X (vanish N.source N.kernel fun _ => θ)
  grw [← y.eq, y.cost_minimiser_length_le (inf_le_left (a := X) (b := J)), len_inf, ← p.share_le, ← N.share_le_share w θ (inf_le_right (a := X) (b := J))]
  apply le_of_eq; unfold length Amb.share; field_simp

theorem length_le_mul_of_share (p : 𝒦.Priced N w θ J μ) (p' : 𝒦.Priced (N * M) w θ I ν) (X Y : K.Mod Unit)
    (h : ∀ Z ≤ X, Lies M.sitesᶜ Z → Apart Z Y → N.share w θ Z ≤ (N * M).share w θ (Z * Y) + e) (m : M.Valid := by amb) (g : M.gen ≤ N.gen := by degs)
    (d : Disjoint N.sites M.sites := by sites) (x : X ≤ N.source := by amb) (l : Y ≤ M.source := by amb) (o : Lies M.sitesᶜ X := by sites)
    (o' : Lies N.sitesᶜ Y := by sites) (a : Apart X Y := by sites) : 𝒦.length N X J ≤ 𝒦.length (N * M) (X * Y) I + μ * e + 𝒦.H ^ 2 * 𝒦.η := by
  have n := p.valid; have := p.price; have := 𝒦.unit_pos N.gen; have := n.rank_pos; have := m.rank_pos; have := m.integral
  have b := p'.hull_le_length (X := X * Y) (by amb) p.price
  obtain ⟨S, s, s'⟩ := a
  obtain ⟨T, t, c, t'⟩ := Lies.exists_countable (Lies.inter s o)
  have k := w.mul_lenHull_le_of_lenShare (Z := Y) (M := X) (B := vanish N.source N.kernel fun _ => θ)
    (C := vanish (N * M).source (N * M).kernel fun _ => θ) (y := M.rank) (ε := e * (N.rank * M.rank)) (n.countable.union c) (μ * 𝒦.unit N.gen)
    (b := fun z => by rw [vanish_apply]; sites) (fun z => ?_) fun Z i z => ?_
  · rw [← mul_eq_smul, mul_comm Y, ← le_div_iff₀' m.rank_pos] at k
    rw [Amb.mul_gen, max_eq_left g, Amb.mul_rank, div_le_iff₀ (by positivity)] at b
    have := 𝒦.η_pos
    grw [p.length_le_hull x, k, b, ← p.coeffAddOneLeSq]
    apply le_of_eq; field_simp; ring
  · simp only [vanish_apply, ← mul_eq_smul]
    rw [mul_sup_eq, mul_twist, mul_sub_eq, mul_comm]
    exact sup_le_sup ((twist θ).mono (by amb)) (sub_le_sub_iff_le.2 (inf_le_right.trans le_sup_left))
  · have := mul_le_mul_of_nonneg_right (h Z i (by sites) (by sites)) (mul_pos n.rank_pos m.rank_pos).le
    rw [← mul_eq_smul, mul_comm Y]
    convert this using 1 <;> simp only [Amb.share, Amb.mul_rank] <;> field_simp

theorem length_le_mul (p : 𝒦.Priced N w θ J μ) (p' : 𝒦.Priced (N * M) w θ I ν) (X Y) (m : M.Valid := by amb) (g : M.gen ≤ N.gen := by degs)
    (d : Disjoint N.sites M.sites := by sites) (x : X ≤ N.source := by amb) (l : Y ≤ M.source := by amb) (o : Lies M.sitesᶜ X := by sites)
    (o' : Lies N.sitesᶜ Y := by sites) (a : Apart X Y := by sites) :
    𝒦.length N X J ≤ 𝒦.length (N * M) (X * Y) I + μ * M.deficit w θ Y + 𝒦.H ^ 2 * 𝒦.η :=
  p.length_le_mul_of_share p' X Y fun Z _ _ _ => by
    have := N.deficit_mul_le w M θ Z Y p.valid (h := p.depth)
    unfold Amb.deficit at *; linarith

theorem length_le_mul_source (p : 𝒦.Priced N w θ J μ) (p' : 𝒦.Priced (N * M) w θ I ν) (X) (m : M.Valid := by amb) (g : M.gen ≤ N.gen := by degs)
    (d : Disjoint N.sites M.sites := by sites) (x : X ≤ N.source := by amb) (o : Lies M.sitesᶜ X := by sites) :
    𝒦.length N X J ≤ 𝒦.length (N * M) (X * M.source) I + 𝒦.H ^ 2 * 𝒦.η := by
  simpa [Amb.deficit, M.share_source w θ m p.depth] using p.length_le_mul p' X M.source

end Data.Priced

variable (𝒦 : Kit K P)

theorem dim_le_mul (N M : Amb K P) (θ X Y) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (f : 𝒦.Frame (N * M) := by amb)
    (g : M.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites M.sites := by sites) (x : X ≤ N.source := by amb)
    (l : Y ≤ M.source := by amb) (o : Lies M.sitesᶜ X := by sites) (o' : Lies N.sitesᶜ Y := by sites) (a : Apart X Y := by sites) :
    𝒦.dim N θ X ≤ 𝒦.dim (N * M) θ (X * Y) + N.vol * M.deficit 𝒦.w θ Y + 𝒦.H ^ 2 * 𝒦.η := (n.price_lengthLeMulShare_of_mem_Icc θ).length_le_mul (f.price_lengthLeMulShare_of_mem_Icc θ) X Y

theorem dim_le_dim_mul_lattice (k) (N M : Amb K P) (θ X Y) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (f : 𝒦.Frame (N * M) := by amb)
    (g : M.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites M.sites := by sites) (x : X ≤ N.source := by amb)
    (l : Y ≤ M.source := by amb) (o : Lies M.sitesᶜ X := by sites) (o' : Lies N.sitesᶜ Y := by sites) (a : Apart X Y := by sites) :
    𝒦.dim N θ X ≤ 𝒦.dim (N * M) θ (X * Y) + N.vol * (M.deficit (𝒦.page k) θ Y + N.share (𝒦.page !k) θ X) + 𝒦.H ^ 2 * 𝒦.η :=
  (n.price_lengthLeMulShare_of_mem_Icc θ).length_le_mul_of_share (f.price_lengthLeMulShare_of_mem_Icc θ) X Y fun Z i _ _ => by
    have := N.deficit_mul_le (𝒦.page k) M θ Z Y
    unfold Amb.deficit at *
    linarith [𝒦.share_page_add_share_page_not k N θ Z, 𝒦.proportion_part_le k (N * M) θ (Z * Y), N.share_le_share (𝒦.page !k) θ i]

theorem share_le_dim (N M : Amb K P) (θ Y) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (f : 𝒦.Frame (N * M) := by amb)
    (g : M.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites M.sites := by sites) (l : Y ≤ M.source := by amb)
    (o : Lies N.sitesᶜ Y := by sites) : N.vol * M.share 𝒦.w θ Y ≤ 𝒦.dim (N * M) θ (N.source * Y) + 2 * (𝒦.H ^ 2 * 𝒦.η) := by
  have := 𝒦.dim_le_mul N M θ N.source Y
  rw [Amb.deficit_eq] at this
  linarith [𝒦.le_dim n h, 𝒦.η_le 2]

theorem gauss_le_mul (N M : Amb K P) (θ X Y) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (f : 𝒦.Frame (N * M) := by amb)
    (g : M.gen ≤ N.gen := by degs) (h : 1 ≤ θ := by degs) (b : ∀ i, 2 * θ ≤ N.deg i := by amb) (d : Disjoint N.sites M.sites := by sites)
    (x : X ≤ N.source := by amb) (l : Y ≤ M.source := by amb) (o : Lies M.sitesᶜ X := by sites) (o' : Lies N.sitesᶜ Y := by sites)
    (a : Apart X Y := by sites) : 𝒦.gauss N θ X ≤ 𝒦.gauss (N * M) θ (X * Y) + 2 * θ * N.tot * M.deficit 𝒦.γ θ Y + 𝒦.H ^ 2 * 𝒦.η :=
  (n.price_length_dimension_bound_of_one_le θ).length_le_mul (f.price_length_dimension_bound_of_one_le θ) X Y

theorem gauss_le_mul_const (N Q : Amb K P) (θ X) (n : 𝒦.Frame N := by amb) (q : Q.IsConst := by amb) (h : 1 ≤ θ := by degs)
    (b : ∀ i, 2 * θ ≤ N.deg i := by amb) (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb) (o : Lies Q.sitesᶜ X := by sites) :
    𝒦.gauss N θ X ≤ 𝒦.gauss (N * Q) θ (X * Q.source) + 𝒦.H ^ 2 * 𝒦.η := (n.price_length_dimension_bound_of_one_le θ).length_le_mul_source ((n.mul_const q d).price_length_dimension_bound_of_one_le θ) X

theorem exists_system_of_generation (g : ℕ) (i) (a b : ℝ) (S : Set Site) (l : g ∈ Set.Icc 1 9 := by degs) (h : a ∈ Set.Icc 0 𝒦.H := by degs)
    (h' : b ∈ Set.Icc 0 𝒦.H := by degs) (c : S.Countable := by amb) :
    ∃ T, 𝒦.Late T ∧ Disjoint S T.sites ∧ T.gen = g ∧ T.deg i = a ∧ T.deg (!i) = b ∧ T.size = a + b + 3 := by
  obtain ⟨T, _, _, _⟩ := 𝒦.exists_base l c
  have := 𝒦.base ‹_› (by degs)
  obtain ⟨F, _, _, _, _, _⟩ := 𝒦.exists_rod i (S := S ∪ T.sites) h (by amb)
  obtain ⟨G, _, _, _, _, e⟩ := 𝒦.exists_rod (!i) (S := S ∪ T.sites ∪ F.sites) h' (by amb)
  rw [Bool.not_not] at e
  exact ⟨T * F * G, by amb⟩

theorem le_rk (M : Amb K P) (m : 𝒦.Plain M := by amb) (g : M.gen ≤ 8 := by degs) (s : M.size + 5 ≤ 𝒦.H := by degs)
    (e : 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 := by degs) : (M.tot + M.vol) * M.rank ≤ rk (span M.source) := by
  obtain ⟨T, t, _, _, a, b, _⟩ := 𝒦.exists_system_of_generation 9 true 1 1 M.sites
  have f : 𝒦.Frame (T * M) := by amb
  have v : (T * M).vol = M.tot + M.vol + 1 := by rw [T.mul_vol M true, a, b, M.tot_eq true, M.vol_eq true]; ring
  have r := m.valid.rank_pos; have η := 𝒦.η_pos
  have k := 𝒦.le_dim (θ := 1) f (by degs)
  have := rk_nonneg (span M.source)
  grw [Amb.mul_source, 𝒦.dim_mul_le T M 1 T.source M.source, 𝒦.dim_le T 1 T.source, T.vol_eq true, a, b] at k
  rw [← le_div_iff₀ r]
  by_contra! h
  nlinarith [f.vol_le, mul_lt_mul_of_pos_right h η]

end RankTwoForms.Lift.Kit
