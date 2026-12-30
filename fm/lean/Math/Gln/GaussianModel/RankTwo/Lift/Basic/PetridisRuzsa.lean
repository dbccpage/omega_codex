import Gln.GaussianModel.RankTwo.Lift.Basic.UnitLatticeRank
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.PetridisInequality

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒦 : Kit K P)

theorem petridis (N A B : Amb K P) (θ X S C) (T U : Set Site) (c : ℝ) (k : 0 ≤ c := by degs) (n : N.Valid := by amb) (a : A.Valid := by amb)
    (b : B.Valid := by amb) (f₁ : 𝒦.Frame (N * A) := by amb) (f₂ : 𝒦.Frame (N * B) := by amb) (f : 𝒦.Frame (N * A * B) := by amb)
    (g : A.gen ≤ N.gen ∨ B.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (u : U.Countable := by amb)
    (l : X ≤ N.source ∧ S ≤ A.source ∧ C ≤ B.source := by amb)
    (d : N.sites ⊆ T ∧ A.sites ⊆ U ∧ Disjoint T U ∧ Disjoint (T ∪ U) B.sites ∧ Lies T X ∧ Lies U S ∧ Lies (T ∪ U)ᶜ C := by amb) :
    ∃ Y ≤ X, X ≲ Y ∧ Lies T Y ∧ c * 𝒦.length N X Y + 𝒦.dim (N * A) θ (Y * S) ≤ 𝒦.dim (N * A) θ (X * S) ∧
      𝒦.dim (N * A * B) θ (Y * S * C) ≤ c * 𝒦.dim (N * B) θ (Y * C) + 2 * (𝒦.H ^ 2 * 𝒦.η) := by
  obtain ⟨_, _, _⟩ := l; obtain ⟨_, _, _, _, _, _, _⟩ := d
  have := n.rank_pos; have := a.rank_pos; have := b.rank_pos; have := b.integral
  have := 𝒦.unit_pos N.gen; have := 𝒦.unit_pos (N * A).gen; have := 𝒦.unit_pos (N * B).gen
  have p : IsPencil U S X (𝒦.zero (N * A) θ) := ⟨u, by rw [← mul_eq_smul, mul_comm S]; within, by sites, by sites⟩
  obtain ⟨Y, y⟩ := p.exists_isHallMin (c * 𝒦.unit (N * A).gen * A.rank / 𝒦.unit N.gen)
  have i := y.le
  have o : Lies T Y := y.lies (by sites) (by sites)
  refine ⟨Y, i, y.within, o, ?_, ?_⟩
  · have e := div_le_div_of_nonneg_right (y.eq.trans_le (p.hallLen_le_len _ y.nonneg)) (𝒦.scale_pos f₁.valid).le
    simp only [← mul_eq_smul, mul_comm S] at e
    refine le_of_eq_of_le ?_ e
    simp only [Data.dim, Data.length, Amb.mul_rank]; field_simp
  have v : Y * C ≲ Y * C ⊓ 𝒦.zero (N * B) θ := Within.rfl.inf (by within)
  have e := y.petridis (Z := C) (V := Y * C ⊓ 𝒦.zero (N * B) θ) (inf_le_left.trans (mul_comm Y C).le) ((mul_comm C Y).le.trans_within v)
  have w := Within.mul (Within.refl S) v
  simp only [← mul_eq_smul, mul_comm C, len_inf] at e
  rw [show S * (Y * C) = Y * S * C by ac_rfl] at e w
  have s₁ := (f₁.price_lengthLeMulShare_of_mem_Icc θ).length_mul_small (f.price_lengthLeMulShare_of_mem_Icc θ) C
  have j : S * (Y * C ⊓ 𝒦.zero (N * B) θ) ≤ 𝒦.zero (N * B) θ * S := by rw [mul_comm S]; exact mul_le_mul_of_apart inf_le_right le_rfl
  have s₂ := (f₂.price_lengthLeMulShare_of_mem_Icc θ).length_mul_small ((mul_right_comm N A B ▸ f).price_lengthLeMulShare_of_mem_Icc θ) S
  have z : 𝒦.zero (N * B) θ * S ≤ (N * B * A).source := by amb
  rw [mul_right_comm N B A] at s₂ z
  have z' : 𝒦.zero (N * A) θ * C ≤ (N * A * B).source := by amb
  have t := 𝒦.length_triangle (N * A * B) _ _ (𝒦.zero (N * A * B) θ) f.valid (w.trans_le le_sup_left) (Data.within_zero (sup_le (j.trans z) z'))
  have t' := 𝒦.length_sup_le (N * A * B) _ _ (𝒦.zero (N * A * B) θ) f.valid (Data.within_zero (sup_le (j.trans z) z'))
  have m := 𝒦.length_mono (N * A * B) j (le_refl (𝒦.zero (N * A * B) θ)) f.valid (Data.within_zero z)
  have : 𝒦.length (N * A * B) (Y * S * C) (S * (Y * C ⊓ 𝒦.zero (N * B) θ) ⊔ 𝒦.zero (N * A) θ * C) ≤ c * 𝒦.dim (N * B) θ (Y * C) := by
    refine (div_le_div_of_nonneg_right e (𝒦.scale_pos f.valid).le).trans_eq ?_
    have : 𝒦.unit (N * A * B).gen = 𝒦.unit (N * A).gen * 𝒦.unit (N * B).gen / 𝒦.unit N.gen := by
      rw [eq_div_iff (by positivity)]
      rcases g with g | g
      · simp only [Amb.mul_gen, max_eq_left g]; ring
      · simp only [Amb.mul_gen, max_eq_left g, max_eq_left (le_max_of_le_left g)]
    simp only [this, Data.dim, Data.length, Amb.mul_rank]; field_simp
  rw [dim_def]; linarith

theorem ruzsa {μ μ' e e' : ℝ} (N A B : Amb K P) (θ X S C) (T U : Set Site) (c : ℝ) (s : K.Mod Unit → ℝ)
    (h₁ : ∀ Y ≤ X, Lies T Y → 𝒦.dim (N * B) θ (Y * C) ≤ μ * s Y + e) (h₂ : ∀ Y ≤ X, Lies T Y → μ' * s Y ≤ 𝒦.dim (N * A * B) θ (Y * S * C) + e')
    (k : 0 ≤ c := by degs) (n : N.Valid := by amb) (a : A.Valid := by amb)
    (b : B.Valid := by amb) (f₁ : 𝒦.Frame (N * A) := by amb) (f₂ : 𝒦.Frame (N * B) := by amb) (f : 𝒦.Frame (N * A * B) := by amb)
    (g : A.gen ≤ N.gen ∨ B.gen ≤ N.gen := by degs) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (u : U.Countable := by amb)
    (l : X ≤ N.source ∧ S ≤ A.source ∧ C ≤ B.source := by amb)
    (d : N.sites ⊆ T ∧ A.sites ⊆ U ∧ Disjoint T U ∧ Disjoint (T ∪ U) B.sites ∧ Lies T X ∧ Lies U S ∧ Lies (T ∪ U)ᶜ C := by amb) :
    ∃ Y ≤ X, Lies T Y ∧ (μ' - c * μ) * s Y ≤ c * e + e' + 2 * (𝒦.H ^ 2 * 𝒦.η) ∧ c * (𝒦.dim N θ X - 𝒦.dim N θ Y) ≤ 𝒦.dim (N * A) θ (X * S) := by
  obtain ⟨Y, i, v, y, p, q⟩ := 𝒦.petridis N A B θ X S C T U c k n a b f₁ f₂ f g h u l d
  have t : 𝒦.dim N θ X ≤ 𝒦.length N X Y + 𝒦.dim N θ Y := 𝒦.length_triangle N X Y _ n v (Data.within_zero (i.trans l.1))
  exact ⟨Y, i, y, by linarith [h₂ Y i y, mul_le_mul_of_nonneg_left (h₁ Y i y) k],
    by linarith [mul_le_mul_of_nonneg_left t k, 𝒦.dim_nonneg (N * A) θ (Y * S)]⟩

def Data.loss (𝒦 : Kit.Data K P) (N : Amb K P) (θ : ℝ) : ℝ := 2 * θ * N.vol * (N.tot + 1) / 𝒦.H + 6 * (𝒦.H ^ 4 * 𝒦.η)

theorem loss_nonneg (N : Amb K P) (θ) (n : N.Valid := by amb) (h : 0 ≤ θ := by degs) : 0 ≤ 𝒦.loss N θ := by
  have := n.vol_nonneg; have := n.tot_nonneg; have := 𝒦.H_pos; have := 𝒦.η_pos
  unfold Data.loss; positivity

theorem dim_matching {V : Amb K P} {i A} (v : 𝒦.Rod i A V) (N : Amb K P) (θ X) (ρ : ℝ) (r : ρ * N.deg i ≤ A) (r' : ρ ∈ Set.Icc 0 (𝒦.H ^ 2))
    (a : 1 ≤ A := by degs) (n : 𝒦.Late N := by amb) (g : N.gen ≤ 8 := by degs) (s : (N * V).size + 3 ≤ 𝒦.H / 2 := by degs)
    (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites V.sites := by sites) (x : X ≤ N.source := by amb) (o : Lies V.sitesᶜ X := by sites) :
    ρ * 𝒦.dim N θ X ≤ 𝒦.dim (N * V) θ (X * V.source) + ρ * 𝒦.loss N θ := by
  obtain ⟨T, _, _, _⟩ := Lies.exists_countable o
  obtain ⟨C, _, _, _, c, c', _⟩ := 𝒦.exists_system_of_generation 9 i 0 (𝒦.H / 2) (N.sites ∪ T ∪ V.sites)
  have f : 𝒦.Frame N := by amb
  have F : 𝒦.Frame (N * V * C) := by amb
  have H := 𝒦.H_pos; have η := 𝒦.η_pos; have b := n.valid.deg_nonneg (!i); have := n.valid.tot_nonneg; have vol := n.valid.vol_nonneg
  obtain ⟨t, e⟩ : ∃ t, t = 2 * (N.tot + 1) / 𝒦.H := ⟨_, rfl⟩
  have t₀ : 0 ≤ t := by rw [e]; positivity
  have t₁ : t ≤ 1 := by rw [e, div_le_one H]; clear e; degs
  have k : 0 ≤ ρ * (1 - t) := mul_nonneg r'.1 (sub_nonneg.2 t₁)
  have k' : ρ * (1 - t) ≤ ρ := mul_le_of_le_one_right r'.1 (by linarith)
  obtain ⟨Y, l, -, p, q⟩ := 𝒦.ruzsa (μ := (N * C).vol) (μ' := (C * V).vol) (e := 𝒦.η) (e' := 2 * (𝒦.H ^ 2 * 𝒦.η)) N V C θ X V.source C.source
    (N.sites ∪ T) V.sites (ρ * (1 - t)) (N.share 𝒦.w θ)
    (fun Y _ _ => by rw [← N.share_mul_source 𝒦.w C θ Y]; exact 𝒦.dim_le_share (N * C) θ (Y * C.source))
    (fun Y _ _ => by
      have := 𝒦.share_le_dim (C * V) N θ Y
      rwa [show C * V * N = N * V * C by ac_rfl, Amb.mul_source, show C.source * V.source * Y = Y * V.source * C.source by ac_rfl] at this)
  have u : 1 ≤ (C * V).vol - ρ * (1 - t) * (N * C).vol := by
    rw [C.mul_vol V i, N.mul_vol C i, c, c', v.deg, v.deg']
    rw [eq_div_iff H.ne'] at e
    have : 1 ≤ 𝒦.H / 2 - (1 - t) * (N.deg (!i) + 𝒦.H / 2) := by linarith [n.valid.deg_le_tot (!i), mul_nonneg t₀ b]
    linarith [one_le_mul_of_one_le_of_one_le a this, mul_le_mul_of_nonneg_right r (mul_nonneg (sub_nonneg.2 t₁) (add_nonneg b (half_pos H).le))]
  have : N.share 𝒦.w θ Y ≤ 5 * (𝒦.H ^ 2 * 𝒦.η) := by
    linarith [mul_le_mul_of_nonneg_right u (N.share_nonneg 𝒦.w θ Y), mul_le_mul_of_nonneg_right (k'.trans r'.2) η.le]
  have y : 𝒦.dim N θ Y ≤ 5 * (𝒦.H ^ 4 * 𝒦.η) := by
    linarith [𝒦.dim_le_share N θ Y, mul_le_mul_of_nonneg_left this vol, 𝒦.η_le 2, mul_le_mul_of_nonneg_right f.vol_le (η.le.trans (𝒦.η_le 2))]
  have z : t * 𝒦.dim N θ X ≤ t * θ * N.vol + 𝒦.H ^ 4 * 𝒦.η := by
    linarith [mul_le_mul_of_nonneg_left (𝒦.dim_le N θ X) t₀, 𝒦.η_le 4, mul_le_mul_of_nonneg_right t₁ η.le]
  rw [show 𝒦.loss N θ = t * θ * N.vol + 6 * (𝒦.H ^ 4 * 𝒦.η) by rw [e, Data.loss]; ring]
  linarith [mul_le_mul_of_nonneg_left z r'.1, mul_le_mul k' y (𝒦.dim_nonneg N θ Y) r'.1]

end RankTwoForms.Lift.Kit
