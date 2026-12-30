import Gln.GaussianModel.RankTwo.Lift.Basic.UnitLatticeRank

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N V Q : Amb K P} {X Y Z I J L Γ : K.Mod Unit} {θ μ μ' ν ρ c e : ℝ} {w : Weight P}
  {S T : Set Site} {𝒥 : K.Mod Unit → K.Mod Unit → ℝ → Prop}

structure Amb.IsMatrix (Q V : Amb K P) (ρ : ℝ) : Prop where
  const : Q.IsConst
  valid : V.Valid
  subset : V.sites ⊆ Q.sites
  le : Q.source ≤ V.source
  rank : Q.rank = ρ * V.rank

theorem Amb.IsMatrix.pos (h : Q.IsMatrix V ρ) : 0 < ρ := pos_of_mul_pos_left (h.rank ▸ h.const.1.rank_pos) h.valid.rank_pos.le

theorem IsGeneral.isMatrix (g : IsGeneral 𝒥 S T Y Γ) (r : rk (span Γ) = ρ * V.rank) (p : 0 < ρ := by degs) (v : V.Valid := by amb)
    (c : S.Countable := by amb) (s : V.sites ⊆ S := by sites) (l : Y ≤ V.source := by amb) : (Amb.const (S ∪ T) Γ).IsMatrix V ρ :=
  ⟨Amb.isConst_const (c.union g.countable) g.lies (g.le.trans (l.trans v.integral)) (r ▸ mul_pos p v.rank_pos), v, by sites, g.le.trans l, r⟩

namespace Kit.Data.Priced

variable {𝒦 : Kit K P}

theorem hall (p : 𝒦.Priced N w θ J μ) (p' : 𝒦.Priced (N * V) w θ I ν) (G : IsGeneral 𝒥 S T Y Γ) (X)
    (j : 𝒥 X I (𝒦.η * (𝒦.unit (N * V).gen * (N * V).rank))) (r : c * V.rank ≤ rk (span Γ))
    (h : ∀ Z ≤ X, Lies (S ∪ T)ᶜ Z → c * 𝒦.length N Z J ≤ 𝒦.length (N * V) (Z * Y) I + e) (k : 0 ≤ c := by degs) (v : V.Valid := by amb)
    (g : V.gen ≤ N.gen := by degs) (s : V.sites ⊆ S := by sites) (d : Disjoint N.sites (S ∪ T) := by sites) (x : X ≤ N.source := by amb)
    (l : Y ≤ V.source := by amb) (o : Lies (S ∪ T)ᶜ X := by sites) (y : Lies S Y := by sites) :
    c * 𝒦.length N X J ≤ 𝒦.length (N * V) (X * Γ) I + e + 𝒦.η := by
  have n := p.valid; have := p'.lies; have u := 𝒦.scale_pos p'.valid; have := 𝒦.unit_pos N.gen; have := n.rank_pos; have := v.rank_pos
  rw [add_right_comm, ← sub_le_iff_le_add, length.eq_1 _ (N * V), div_add' _ _ _ u.ne', le_div_iff₀ u]
  refine G.hall j o (by sites) (x.trans n.integral).within (by within) fun Z i z a => ?_
  have b := mul_le_mul_of_nonneg_right ((le_div_iff₀ v.rank_pos).2 r) (𝒦.length_nonneg N X Z)
  have : c * 𝒦.length N X J - e ≤ rk (span Γ) / V.rank * 𝒦.length N X Z + 𝒦.length (N * V) (Z * Y) I := by
    linarith [h Z i z, mul_le_mul_of_nonneg_left (𝒦.length_triangle N X Z J) k]
  grw [this]
  apply le_of_eq; simp only [length, Amb.mul_gen, max_eq_left g, Amb.mul_rank]; field_simp

variable (p : 𝒦.Priced N w θ J μ) (q : 𝒦.Priced (N * Q) w θ L μ') (p' : 𝒦.Priced (N * V) w θ I ν) (m : Q.IsMatrix V ρ)
include p q p' m

theorem le_solutions (X) (g : V.gen ≤ N.gen := by degs) (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb)
    (o : Lies Q.sitesᶜ X := by sites) :
    𝒦.length N X J ≤ 𝒦.length (N * Q) (X * Q.source ⊓ I) L + 𝒦.length (N * V) (X * Q.source) I / ρ + 𝒦.H ^ 2 * 𝒦.η := by
  have := p.valid; have r := m.pos; have := m.const; have := m.valid; have := m.subset; have := m.le
  rw [𝒦.length_eq_const N V Q _ I m.rank, mul_div_cancel_left₀ _ r.ne']
  linarith [p.length_le_mul_source q X, 𝒦.length_le_add_inf (N * Q) (X * Q.source) I L]

theorem solutions_le (X Z) (z : Z ≤ X * Q.source) (r : 1 ≤ ρ := by degs) (g : V.gen ≤ N.gen := by degs) (d : Disjoint N.sites Q.sites := by sites)
    (x : X ≤ N.source := by amb) (o : Lies Q.sitesᶜ X := by sites) : 𝒦.length (N * Q) Z L + 𝒦.length (N * V) (X * Q.source) I / ρ ≤
      𝒦.length N X J + 𝒦.length (N * V) Z I + 2 * (𝒦.H ^ 2 * 𝒦.η) := by
  have := p.valid; have := p.lies; have := p.le; have := m.const; have := m.valid; have := m.subset; have := m.le
  have a : X * Q.source ≲ J * Q.source := (p.within x).mul .rfl
  have b : J * Q.source ≲ I := by within
  have : J * Q.source ≲ L := by within
  have k (Y) : 𝒦.length (N * Q) Y I ≤ 𝒦.length (N * V) Y I := by
    rw [𝒦.length_eq_const N V Q _ I m.rank]; exact le_mul_of_one_le_left (𝒦.length_nonneg (N * Q) _ _) r
  have e := 𝒦.length_sup_eq (N * Q) (X * Q.source) Z (J * Q.source) (a.sup (z.trans_within a))
  rw [sup_eq_left.2 z, 𝒦.length_mul_const N Q X J] at e
  rw [𝒦.length_eq_const N V Q (X * _) I m.rank, mul_div_cancel_left₀ _ m.pos.ne']
  have v := ((z.trans_within a).trans b).sup b
  linarith [𝒦.length_triangle (N * Q) Z (J * Q.source) L q.valid (z.trans_within a), p.length_mul_small q Q.source, p.length_mul_small p' Q.source,
    𝒦.length_triangle (N * Q) (X * Q.source) (Z ⊔ J * Q.source) I q.valid (a.trans_le le_sup_right), 𝒦.length_sup_le (N * Q) Z (J * Q.source) I,
    k Z, k (J * Q.source)]

end Data.Priced

variable (𝒦 : Kit K P)

theorem le_solutions (m : Q.IsMatrix V ρ) (N θ X) (n : 𝒦.Frame N := by amb) (f : 𝒦.Frame (N * V) := by amb) (g : V.gen ≤ N.gen := by degs)
    (t : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb) (o : Lies Q.sitesᶜ X := by sites) :
    𝒦.dim N θ X ≤ 𝒦.dim (N * Q) θ (X * Q.source ⊓ 𝒦.zero (N * V) θ) + 𝒦.dim (N * V) θ (X * Q.source) / ρ + 𝒦.H ^ 2 * 𝒦.η :=
  (n.price_lengthLeMulShare_of_mem_Icc θ).le_solutions ((n.mul_const m.const d).price_lengthLeMulShare_of_mem_Icc θ) (f.price_lengthLeMulShare_of_mem_Icc θ) m X

theorem solutions_le (m : Q.IsMatrix V ρ) (N θ X Z) (z : Z ≤ X * Q.source) (r : 1 ≤ ρ := by degs) (n : 𝒦.Frame N := by amb)
    (f : 𝒦.Frame (N * V) := by amb) (g : V.gen ≤ N.gen := by degs) (t : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites Q.sites := by sites)
    (x : X ≤ N.source := by amb) (o : Lies Q.sitesᶜ X := by sites) :
    𝒦.dim (N * Q) θ Z + 𝒦.dim (N * V) θ (X * Q.source) / ρ ≤ 𝒦.dim N θ X + 𝒦.dim (N * V) θ Z + 2 * (𝒦.H ^ 2 * 𝒦.η) :=
  (n.price_lengthLeMulShare_of_mem_Icc θ).solutions_le ((n.mul_const m.const d).price_lengthLeMulShare_of_mem_Icc θ) (f.price_lengthLeMulShare_of_mem_Icc θ) m X Z z

theorem le_solutions' (m : Q.IsMatrix V ρ) (N θ X) (n : 𝒦.Frame N := by amb) (f : 𝒦.Frame (N * V) := by amb) (g : V.gen ≤ N.gen := by degs)
    (t : 1 ≤ θ := by degs) (b : ∀ i, 2 * θ ≤ N.deg i := by amb) (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb)
    (o : Lies Q.sitesᶜ X := by sites) :
    𝒦.gauss N θ X ≤ 𝒦.gauss (N * Q) θ (X * Q.source ⊓ 𝒦.jet (N * V) θ) + 𝒦.gauss (N * V) θ (X * Q.source) / ρ + 𝒦.H ^ 2 * 𝒦.η :=
  have := m.const; have := m.valid
  (n.price_length_dimension_bound_of_one_le θ).le_solutions ((n.mul_const m.const d).price_length_dimension_bound_of_one_le θ) (f.price_length_dimension_bound_of_one_le θ) m X

theorem solutions_le' (m : Q.IsMatrix V ρ) (N θ X Z) (z : Z ≤ X * Q.source) (r : 1 ≤ ρ := by degs) (n : 𝒦.Frame N := by amb)
    (f : 𝒦.Frame (N * V) := by amb) (g : V.gen ≤ N.gen := by degs) (t : 1 ≤ θ := by degs) (b : ∀ i, 2 * θ ≤ N.deg i := by amb)
    (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb) (o : Lies Q.sitesᶜ X := by sites) :
    𝒦.gauss (N * Q) θ Z + 𝒦.gauss (N * V) θ (X * Q.source) / ρ ≤ 𝒦.gauss N θ X + 𝒦.gauss (N * V) θ Z + 2 * (𝒦.H ^ 2 * 𝒦.η) :=
  have := m.const; have := m.valid
  (n.price_length_dimension_bound_of_one_le θ).solutions_le ((n.mul_const m.const d).price_length_dimension_bound_of_one_le θ) (f.price_length_dimension_bound_of_one_le θ) m X Z z

end RankTwoForms.Lift.Kit
