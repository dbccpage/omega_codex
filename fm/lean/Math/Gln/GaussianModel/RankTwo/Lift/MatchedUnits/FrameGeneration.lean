import Gln.GaussianModel.RankTwo.Lift.Basic.UnitLatticeRank

noncomputable section

namespace RankTwoForms.Lift.Match

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Kit Kit.Data Amb

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒦 : Kit K P)

theorem length_source (N X J) (l : X ≤ N.source := by amb) (v : N.source ≲ J := by within) :
    𝒦.length N N.source J = 𝒦.length N N.source (X ⊔ J) + 𝒦.length N X J := by
  rw [← 𝒦.length_sup_eq N N.source X J (v.sup (l.trans_within v)), sup_eq_left.2 l]

theorem length_chain (N X A Y J) (n : N.Valid := by amb) (v : X ≲ A ⊔ Y := by within) (v' : Y ≲ J := by within) :
    𝒦.length N X (A ⊔ J) ≤ 𝒦.length N X (A ⊔ Y) + 𝒦.length N Y J :=
  (𝒦.length_triangle N X (A ⊔ Y) (A ⊔ J) n v (Within.rfl.sup_sup v')).trans <| add_le_add le_rfl <|
    div_le_div_of_nonneg_right (by simpa using len_sup_sup A Y A J .rfl v') (𝒦.scale_pos n).le

theorem fill (N M : Amb K P) (θ Y) (n : 𝒦.Frame N := by amb) (m : M.Valid := by amb) (f : 𝒦.Frame (N * M) := by amb)
    (g : M.gen ≤ N.gen := by degs) (h : 1 ≤ θ := by degs) (b : ∀ i, 2 * θ ≤ N.deg i := by amb) (d : Disjoint N.sites M.sites := by sites)
    (l : Y ≤ M.source := by amb) (o : Lies N.sitesᶜ Y := by sites) :
    𝒦.length (N * M) (N * M).source (N.source * Y ⊔ 𝒦.jet (N * M) θ) ≤
      θ ^ 2 * M.tot / 2 + 2 * θ ^ 3 + 2 * θ * N.tot * M.deficit 𝒦.γ θ Y + 𝒦.H ^ 2 * 𝒦.η := by
  have h₁ := 𝒦.gauss_le_mul N M θ N.source Y
  have h₂ := (abs_le.1 (𝒦.gauss_source n h b)).1
  have h₃ := (abs_le.1 (𝒦.gauss_source f h fun i => by degs [b i])).2
  have h₄ := length_source 𝒦 (N * M) (N.source * Y) (𝒦.jet (N * M) θ)
  simp only [Data.gauss, mul_tot] at h₁ h₂ h₃
  linarith

structure Diagonal (Θ : ℝ) (D : Amb K P) (δ : K.Mod Unit) : Prop where
  plain : 𝒦.Plain D
  gen : D.gen = 0
  deg (i) : D.deg i = Θ
  le : δ ≤ D.source
  lies : Lies D.sites δ
  rank : rk (span δ) = D.rank
  gauss : D.share 𝒦.γ Θ δ ≤ 𝒦.η
  points {θ} : θ ≤ 𝒦.H → D.deficit 𝒦.w θ δ ≤ 𝒦.η

namespace Diagonal

variable {𝒦} {N M D : Amb K P} {Θ ζ : ℝ} {δ g X : K.Mod Unit} (s : Diagonal 𝒦 Θ D δ)
include s

theorem tot : D.tot = 2 * Θ := by simp [Amb.tot, s.deg, two_mul]

theorem dim_le (n : 𝒦.Frame N) (f : 𝒦.Frame (N * D)) (d : Disjoint N.sites D.sites) (h : ζ ∈ Set.Icc 0 𝒦.H) (l : X ≤ N.source)
    (o : Lies D.sitesᶜ X) : 𝒦.dim N ζ X ≤ 𝒦.dim (N * D) ζ (X * δ) + 2 * (𝒦.H ^ 2 * 𝒦.η) := by
  have ⟨_, _, _, _, _, _, _, _⟩ := s
  have h₁ := 𝒦.dim_le_mul N D ζ X δ
  have h₂ := mul_le_mul_of_nonneg_left (s.points h.2) n.valid.vol_nonneg
  linarith [mul_le_mul_of_nonneg_right n.vol_le 𝒦.η_pos.le, 𝒦.η_pos]

theorem jet_le (n : 𝒦.Frame N) (f : 𝒦.Frame (N * D)) (d : Disjoint N.sites D.sites) (h : 1 ≤ Θ) (b : ∀ i, 4 * Θ ≤ N.deg i) :
    𝒦.length (N * D) (𝒦.jet (N * D) (2 * Θ)) (N.source * δ ⊔ 𝒦.zero (N * D) Θ) ≤ 8 * Θ ^ 3 + 7 * (𝒦.H ^ 2 * 𝒦.η) := by
  have := s.plain; have := s.le; have := s.lies
  have t : 4 * Θ ≤ 𝒦.H := by degs [b true]
  have h' : 1 ≤ 2 * Θ := by linarith
  have b₁ (i) : 2 * Θ ≤ N.deg i := by degs [b i]
  have b₂ (i) : 2 * Θ ≤ (N * D).deg i := by degs [b i]
  have b₃ (i) : 2 * (2 * Θ) ≤ (N * D).deg i := by degs [b i]
  have j := n.jet_le h
  have j' := f.jet_le h
  have p := f.price_length_dimension_bound_of_one_le (2 * Θ)
  have u : (N * D).share 𝒦.γ (2 * Θ) (𝒦.jet N Θ * δ) ≤ 𝒦.η + 𝒦.η := by
    rw [two_mul]; linarith [share_mul_le_add 𝒦.γ N D Θ Θ (𝒦.jet N Θ) δ, s.gauss, 𝒦.share_jet n h b₁]
  have v : (N * D).share 𝒦.γ (2 * Θ) (twist Θ (𝒦.jet (N * D) Θ)) ≤ 𝒦.η := by
    rw [two_mul, share_twist _ _ _ _ _ j']; exact 𝒦.share_jet f h b₂
  replace u := p.length_le_of_share u
  replace v := p.length_small v
  have z := p.length_small (f.share_zero' (2 * Θ))
  have c₁ : 𝒦.length (N * D) (𝒦.zero (N * D) Θ) (twist Θ (𝒦.jet (N * D) Θ) ⊔ 𝒦.zero (N * D) (2 * Θ)) ≤ 𝒦.gauss (N * D) Θ (N * D).source := by
    have w := f.within_jet h le_rfl
    refine div_le_div_of_nonneg_right ((len_sup_sup _ _ _ _ (by simpa using w) (.of_le le_sup_right)).trans ?_) (𝒦.scale_pos f.valid).le
    rw [len_twist _ _ _ w]; exact add_le_of_nonpos_right (len_of_le le_sup_right).le
  have c₂ := s.dim_le (ζ := Θ) n f d (by degs) j (by sites)
  have c₃ := 𝒦.length_triangle N N.source (𝒦.jet N Θ) (𝒦.zero N Θ)
  have i₁ : twist Θ (𝒦.jet (N * D) Θ) ⊔ 𝒦.zero (N * D) (2 * Θ) ≤ 𝒦.zero (N * D) Θ :=
    sup_le (le_sup_of_le_left ((twist Θ).mono j')) (zero_anti (by linarith))
  have i₂ : 𝒦.jet N Θ * δ ≤ N.source * δ := mul_le_mul_of_apart j le_rfl
  have l₁ : 𝒦.jet N Θ * δ ≤ (N * D).source := by amb
  have l₂ : twist Θ (𝒦.jet (N * D) Θ) ≤ (N * D).source := by amb
  generalize 𝒦.jet N Θ * δ = U at *
  generalize twist Θ (𝒦.jet (N * D) Θ) = V at *
  have a₁ := 𝒦.length_sup_le (N * D) U (V ⊔ 𝒦.zero (N * D) (2 * Θ)) (𝒦.jet (N * D) (2 * Θ))
  have a₂ := 𝒦.length_sup_le (N * D) V (𝒦.zero (N * D) (2 * Θ)) (𝒦.jet (N * D) (2 * Θ))
  have a₃ := 𝒦.length_triangle (N * D) (N * D).source (𝒦.zero (N * D) Θ) (V ⊔ 𝒦.zero (N * D) (2 * Θ))
  have a₄ := length_source 𝒦 (N * D) U (V ⊔ 𝒦.zero (N * D) (2 * Θ))
  have a₅ := 𝒦.length_mono (N * D) (le_refl U) i₁
  have a₆ := length_source 𝒦 (N * D) (𝒦.jet (N * D) (2 * Θ)) (U ⊔ (V ⊔ 𝒦.zero (N * D) (2 * Θ)))
  have a₇ := length_source 𝒦 (N * D) (U ⊔ (V ⊔ 𝒦.zero (N * D) (2 * Θ))) (𝒦.jet (N * D) (2 * Θ))
  have a₈ := 𝒦.length_mono (N * D) (le_refl (𝒦.jet (N * D) (2 * Θ))) (sup_le_sup i₂ i₁)
  rw [sup_comm (𝒦.jet _ _)] at a₆
  have d₁ := 𝒦.dim_le (N * D) Θ (N * D).source
  have d₂ := 𝒦.le_dim (θ := Θ) n (by degs)
  have g₁ := (abs_le.1 (𝒦.gauss_source n h b₁)).2
  have g₂ := (abs_le.1 (𝒦.gauss_source f h b₂)).2
  have g₃ := (abs_le.1 (𝒦.gauss_source f h' b₃)).1
  have e := mul_le_mul_of_nonneg_right p.coeffAddOneLeSq 𝒦.η_pos.le
  simp only [Data.gauss, Data.dim, Amb.tot, Amb.vol, mul_deg, s.deg] at c₁ c₂ d₁ d₂ g₁ g₂ g₃ e u
  linarith [𝒦.η_le 2, 𝒦.η_pos]

theorem meet_le (n : 𝒦.Late N) (m : 𝒦.Plain M) (f : 𝒦.Frame (N * M * D)) (k : M.gen < N.gen) (d : Disjoint N.sites M.sites)
    (d' : Disjoint (N * M).sites D.sites) (h : 1 ≤ Θ) (z : ζ ∈ Set.Icc 0 Θ) (b : ∀ i, 4 * Θ ≤ N.deg i) (l : g ≤ M.source)
    (o : Lies (N * D).sitesᶜ g) (r : rk (span g) = M.rank) :
    𝒦.dim (N * M * D) ζ (((N * D).source * g ⊔ 𝒦.zero (N * M * D) ζ) ⊓ (N * M).source * δ) ≤
      ζ * N.vol + 2 * Θ ^ 2 * M.tot + 4 * Θ * N.tot * M.deficit 𝒦.γ (2 * Θ) g + 40 * Θ ^ 3 + 13 * (𝒦.H ^ 2 * 𝒦.η) := by
  have := s.plain; have := s.le; have := s.lies; have := s.gen
  have z' : ζ ∈ Set.Icc 0 𝒦.H := by degs [b true]
  have f₁ : 𝒦.Frame (N * M) := by amb
  have f₂ : 𝒦.Frame (N * D) := by amb
  have f₃ : 𝒦.Frame (N * D * M) := mul_right_comm N M D ▸ f
  have h₁ := 𝒦.dim_mul_le (N * D) M ζ (N * D).source g
  have h₂ := 𝒦.dim_mul_le (N * M) D ζ (N * M).source δ
  have h₃ := fill 𝒦 (N * D) M (2 * Θ) g (b := fun i => by degs [b i])
  have h₄ := s.jet_le f₁ f d' h fun i => by degs [b i]
  have l₁ : (N * D).source * g ≤ (N * D * M).source := by amb
  have l₂ : (N * M).source * δ ≤ (N * M * D).source := by amb
  rw [mul_right_comm N D M] at h₁ h₃ l₁
  rw [r, div_self m.valid.rank_pos.ne'] at h₁
  rw [s.rank, div_self s.plain.valid.rank_pos.ne'] at h₂
  generalize (N * D).source * g = A at *
  generalize (N * M).source * δ = W at *
  have a₁ := 𝒦.dim_modular (N * M * D) ζ A W
  have a₂ := length_source 𝒦 (N * M * D) (A ⊔ W) (𝒦.zero (N * M * D) ζ)
  have a₃ := length_chain 𝒦 (N * M * D) (N * M * D).source A (𝒦.jet (N * M * D) (2 * Θ)) (W ⊔ 𝒦.zero (N * M * D) ζ)
  have a₄ := 𝒦.length_mono (N * M * D) (le_refl (𝒦.jet (N * M * D) (2 * Θ)))
    (sup_le_sup_left (zero_anti (𝒟 := 𝒦.toData) (N := N * M * D) z.2) W)
  rw [sup_assoc] at a₂
  have d₁ := 𝒦.dim_le (N * D) ζ (N * D).source
  have d₂ := 𝒦.dim_le (N * M) ζ (N * M).source
  have d₃ := 𝒦.le_dim f z'
  have e : Θ ^ 2 * M.deficit 𝒦.γ (2 * Θ) g ≤ Θ ^ 2 * (2 * Θ) := by
    rw [deficit_eq]; gcongr; linarith [share_nonneg 𝒦.γ M (2 * Θ) g]
  have e' : 0 ≤ ζ * Θ * M.tot := mul_nonneg (mul_nonneg z.1 (by linarith)) m.valid.tot_nonneg
  simp only [Data.dim, Amb.tot, Amb.vol, mul_deg, s.deg] at h₁ h₂ h₃ a₁ d₁ d₂ d₃ e' ⊢
  linarith [𝒦.η_le 2]

end Diagonal

end RankTwoForms.Lift.Match
