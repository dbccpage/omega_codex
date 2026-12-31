import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.FrameGeneration
import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.Defs

noncomputable section

namespace RankTwoForms.Lift.Match

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Kit Kit.Data Amb

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N M D : Amb K P} {Θ e σ ζ : ℝ} {g E I Z : K.Mod Unit} {S : Set Site}

theorem untwist (u : 𝒦.Divisor Θ e M S g) (n : 𝒦.Frame N) (f : 𝒦.Frame (N * M)) (k : M.gen ≤ N.gen) (d : Disjoint N.sites S) (s : 0 ≤ σ)
    (z : 0 ≤ ζ) (t : σ + ζ ≤ 𝒦.H) (l : Z ≤ (N * M).source) (l' : I ≤ (N * M).source) (h : twist σ Z ≤ N.source * g ⊔ I) :
    𝒦.length (N * M) Z (N.source * g ⊔ 𝒦.zero (N * M) ζ) ≤ 2 * 𝒦.H ^ 2 * (N * M).share 𝒦.w (σ + ζ) I + 4 * (𝒦.H ^ 11 * 𝒦.η) := by
  obtain ⟨m, c, sb, o, le, r, p, -⟩ := u
  have q : (const S g : Amb K P).IsConst := isConst_const c o (le.trans m.valid.integral) (r ▸ m.valid.rank_pos)
  have a : N.source * g ≤ (N * M).source := by amb
  obtain ⟨Y, y, y', y''⟩ : ∃ Y ≤ (N * const S g).source, Y ≤ I ⊔ twist σ (N * M).source ∧ twist σ Z ≤ Y ⊔ I := by
    refine ⟨N.source * g ⊓ (I ⊔ twist σ (N * M).source), inf_le_left, inf_le_right, ?_⟩
    rw [sup_comm _ I, ← sup_inf_assoc_of_le _ le_sup_left, sup_comm I]
    exact le_inf h (le_sup_of_le_right ((twist σ).mono l))
  have h₁ := 𝒦.dim_const_le N M (const S g) σ Y r
  have h₂ := 𝒦.dim_le_dim (N * M) σ y'
  rw [dim_sup_twist] at h₂
  have h₃ := (𝒦.dim_mono (N * M) (le_add_of_nonneg_right z : σ ≤ _) (le_refl I)).trans (𝒦.dim_le_share (N * M) (σ + ζ) I)
  have f' := n.mul_const q d
  obtain ⟨R, b, b', b''⟩ : ∃ R ≤ (N * M).source, (N * M).share 𝒦.w (σ + ζ) R ≤ 𝒦.η ∧ 𝒦.zero (N * const S g) σ ≤ twist σ (N.source * g) ⊔ R := by
    refine ⟨𝒦.zero (N * const S g) (σ + ζ), (Data.zero_le (by positivity)).trans a, ?_, sup_le_sup_left le_sup_right _⟩
    have := share_le_const 𝒦.w N M (const S g) (σ + ζ) (𝒦.zero (N * const S g) (σ + ζ))
    rw [const_rank, r, div_self m.valid.rank_pos.ne'] at this
    linarith [f'.share_zero (σ + ζ)]
  have v : Y ⊔ I ≲ 𝒦.zero (N * const S g) σ ⊔ I := (within_zero y).sup_sup .rfl
  have i : 𝒦.zero (N * const S g) σ ⊔ I ≤ twist σ (N.source * g ⊔ twist (-σ) (R ⊔ I)) := by
    rw [Hom.map_sup (twist σ), twist_twist, add_neg_cancel, twist_zero, ← sup_assoc]; exact sup_le_sup_right b'' I
  have w : Z ≲ N.source * g ⊔ twist (-σ) (R ⊔ I) := twist_within_iff.1 (within_twist_iff.1 (v.mono y'' i))
  have h₄ : 𝒦.length (N * M) Z (N.source * g ⊔ twist (-σ) (R ⊔ I)) ≤ 𝒦.dim (N * const S g) σ Y := by
    rw [𝒦.length_eq_const (ρ := 1) N M (const S g) _ _ (by simp [r]), one_mul]
    refine div_le_div_of_nonneg_right ?_ (𝒦.scale_pos f'.valid).le
    rw [← len_twist σ _ _ w]
    exact (len_mono y'' i v).trans (len_sup_right _ _ _ (within_zero y))
  have h₅ := 𝒦.length_le_add_inf (N * M) Z _ (N.source * g ⊔ 𝒦.zero (N * M) ζ) f.valid (w.inf (by within))
  have j : Z ⊓ (N.source * g ⊔ twist (-σ) (R ⊔ I)) ≤ twist (-σ) (R ⊔ I) ⊓ (N * M).source ⊔ N.source * g := by
    rw [sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ a, inf_comm]; exact inf_le_inf_left _ l
  have h₆ := 𝒦.length_mono (N * M) j (le_refl (N.source * g ⊔ 𝒦.zero (N * M) ζ))
  rw [𝒦.length_sup_of_le _ _ le_sup_left] at h₆
  have h₇ := 𝒦.length_mono (N * M) (le_refl (twist (-σ) (R ⊔ I) ⊓ (N * M).source)) (le_sup_right (a := N.source * g) (b := 𝒦.zero (N * M) ζ))
  have h₈ := (f.price_lengthLeMulShare_of_mem_Icc ζ).length_le_of_share (X := twist (-σ) (R ⊔ I) ⊓ (N * M).source) (s := (N * M).share 𝒦.w (σ + ζ) I) <| by
    linarith [share_slice 𝒦.w (N * M) σ ζ (R ⊔ I), share_nonneg 𝒦.w (N * M) σ (R ⊔ I), share_sup_le 𝒦.w (N * M) (σ + ζ) R I]
  have e₁ : N.vol * M.deficit 𝒦.w σ g ≤ 𝒦.H ^ 2 * (𝒦.H ^ 9 * 𝒦.η) := by
    refine mul_le_mul (by linarith [n.vol_le]) ?_ (deficit_nonneg 𝒦.w M σ g) (by positivity)
    linarith [deficit_mono (N := M) 𝒦.w (by linarith : σ ≤ 𝒦.H) (le_refl g), deficit_eq M 𝒦.w 𝒦.H g]
  have e₂ := share_nonneg 𝒦.w (N * M) (σ + ζ) I
  rw [const_source] at h₁
  linarith [mul_le_mul_of_nonneg_right f.vol_le e₂, 𝒦.η_le 11, 𝒦.error_mono (by norm_num : 2 ≤ 11)]

theorem share_mul_division_bound (i) (N D : Amb K P) (θ X E) (n : N.Valid := by amb) (m : D.Valid := by amb) (d : Disjoint N.sites D.sites := by sites)
    (l : X ≤ N.source := by amb) (l' : E ≤ D.source := by amb) (o : Lies D.sitesᶜ X := by sites) (o' : Lies D.sites E := by sites) :
    (N * D).share 𝒦.w θ (X * E) ≤ N.share (𝒦.page i) θ X + D.share (𝒦.page !i) θ E :=
  𝒦.share_page_add_share_page_not i .. ▸ add_le_add (share_mul_le_left _ N D θ X E) (share_mul_le_right _ N D θ X E)

variable (𝒦) in
theorem _root_.RankTwoForms.Lift.Kit.hasDivision : 𝒦.HasDivision := by
  intro Θ e σ ζ N M S g Z I i u t η n k d b sz s z st l l' h
  have ⟨m, c, sb, o, le, r, _, ga⟩ := u
  obtain ⟨⟨T, c₁, o₁⟩, T', c₂, o₂⟩ := And.intro (exists_lies Z) (exists_lies I)
  replace sz : (N * M).size ≤ 𝒦.H / 2 := sz
  have H : 16 * Θ ≤ 𝒦.H := by degs [b true, b false]
  obtain ⟨D, E, pl, d', gen, cnt, hE, γ, -, δ, lδ, oδ, rδ, wδ⟩ := 𝒦.exists_separator (θ := Θ) (S := N.sites ∪ S ∪ T ∪ T')
    ⟨(inv_le_one_of_one_le₀ 𝒦.one_le).trans (by linarith), by linarith⟩ (by amb)
  obtain ⟨-, l₁, o₃, s₁⟩ := hE i
  obtain ⟨-, l₂, o₄, s₂⟩ := hE !i
  rw [show E true ⊔ E false = E i ⊔ E !i by cases i <;> simp [sup_comm]] at γ lδ
  have l₃ : δ ≤ D.source := lδ.trans (sup_le l₁ l₂)
  have dg : Diagonal 𝒦 Θ D δ := ⟨pl, gen, fun i => (hE i).1, l₃, oδ, rδ, (share_le_share _ D Θ lδ).trans γ, fun h => by
    linarith [deficit_mono (N := D) 𝒦.w h (le_refl δ), deficit_eq D 𝒦.w 𝒦.H δ]⟩
  have sD : D.size ≤ 2 * Θ + 9 := by rw [size_eq, dg.tot]; gcongr; exact_mod_cast cnt
  clear hE cnt
  have z' : ζ ∈ Set.Icc 0 𝒦.H := ⟨z, by linarith⟩
  have f₀ : 𝒦.Frame N := by amb
  have f₁ : 𝒦.Frame (N * M) := by amb
  have f₂ : 𝒦.Frame (N * D) := by amb
  have f : 𝒦.Frame (N * M * D) := by amb
  have inc {E} (l : E ≤ D.source) (o : Lies D.sites E) : N.source * g * E ≤ (N * D).source * g := by
    rw [mul_right_comm]; exact mul_le_mul_of_apart (mul_le_mul_of_apart le_rfl l) le_rfl
  have cm := mul_right_comm N D M
  have h₁ := untwist (Z := Z * E i) (I := I * E i) u f₂ (cm ▸ f) (by degs) (by sites) s z (by linarith) (by rw [cm]; amb) (by rw [cm]; amb) <| by
    rw [← twist_mul]
    refine (mul_le_mul_of_apart h (le_refl (E i))).trans ?_
    rw [sup_mul_eq]; exact sup_le_sup_right (inc l₁ o₃) _
  have a : (N * D).source * g ≤ (N * D * M).source := by amb
  rw [cm] at h₁ a
  have h₂ : (N * M * D).share 𝒦.w (σ + ζ) (I * E i) ≤ (N * M).share (𝒦.page i) (σ + ζ) I + 𝒦.η := by
    linarith [share_mul_division_bound (𝒦 := 𝒦) i (N * M) D (σ + ζ) I (E i), share_mono (N := D) (𝒦.page !i) st (le_refl (E i))]
  have h₃ := (f.price_lengthLeMulShare_of_mem_Icc ζ).length_le_of_share (X := Z * E !i) (s := (N * M).share (𝒦.page !i) ζ Z) <| by
    linarith [share_mul_division_bound (𝒦 := 𝒦) (!i) (N * M) D ζ Z (E !i), share_mono (N := D) (𝒦.page !!i) (by linarith : ζ ≤ Θ) (le_refl (E !i))]
  have j : (Z ⊔ N.source * g) * δ ≤ Z * E i ⊔ Z * E (!i) ⊔ (N * D).source * g := by
    rw [sup_mul_eq, ← mul_sup_eq (I := Z)]; exact sup_le_sup (mul_le_mul_of_apart le_rfl lδ) (inc l₃ oδ)
  have l₄ : Z ⊔ N.source * g ≤ (N * M).source := by amb
  have j' : (Z ⊔ N.source * g) * δ ≤ (N * M).source * δ := mul_le_mul_of_apart l₄ le_rfl
  have h₄ := dg.meet_le n m f k (by sites) (by sites) (by linarith) ⟨z, by linarith⟩ b le (by sites) r
  have h₅ := dg.dim_le f₁ f (by sites) z' l₄ (by sites)
  have l₅ : (N * M).source * δ ≤ (N * M * D).source := by amb
  have l₆ := j'.trans l₅
  generalize (N * D).source * g = A at *
  generalize (Z ⊔ N.source * g) * δ = X at *
  have a₁ := 𝒦.length_mono (N * M * D) j (le_refl (A ⊔ 𝒦.zero (N * M * D) ζ))
  rw [𝒦.length_sup_of_le _ _ le_sup_left] at a₁
  have a₂ := 𝒦.length_sup_le (N * M * D) (Z * E i) (Z * E !i) (A ⊔ 𝒦.zero (N * M * D) ζ)
  have a₃ := 𝒦.length_mono (N * M * D) (le_refl (Z * E !i)) (le_sup_right (a := A) (b := 𝒦.zero (N * M * D) ζ))
  have a₄ := 𝒦.length_le_add_inf (N * M * D) X (A ⊔ 𝒦.zero (N * M * D) ζ) (𝒦.zero (N * M * D) ζ)
  have a₅ := 𝒦.dim_le_dim (N * M * D) ζ (inf_le_inf_left (A ⊔ 𝒦.zero (N * M * D) ζ) j')
  rw [inf_comm X] at a₄
  have a₆ := 𝒦.dim_sup_eq (N * M) ζ Z (N.source * g)
  have a₇ := 𝒦.share_le_dim N M ζ g
  have e₁ : N.vol * (ζ - M.share 𝒦.w ζ g) ≤ 𝒦.H ^ 2 * (𝒦.H ^ 9 * 𝒦.η) := by
    rw [← deficit_eq]
    refine mul_le_mul (by linarith [f₀.vol_le]) ?_ (deficit_nonneg 𝒦.w M ζ g) (by positivity)
    linarith [deficit_mono (N := M) 𝒦.w z'.2 (le_refl g), deficit_eq M 𝒦.w 𝒦.H g]
  have e₂ : Θ * N.tot * M.deficit 𝒦.γ (2 * Θ) g ≤ Θ * N.tot * e :=
    mul_le_mul_of_nonneg_left (by rw [deficit_eq]; linarith) (mul_nonneg (by linarith) n.valid.tot_nonneg)
  have H₂ : 2 * 𝒦.H ^ 2 ≤ 𝒦.H ^ 9 := le_trans (by rw [pow_succ' _ 2]; gcongr; linarith) (pow_le_pow_right₀ 𝒦.one_le (by norm_num : 3 ≤ 9))
  have e₃ := mul_le_mul_of_nonneg_right H₂ (share_nonneg (𝒦.page i) (N * M) (σ + ζ) I)
  have e₄ := mul_le_mul_of_nonneg_right (by linarith [f.vol_le, sq_nonneg 𝒦.H] : (N * M * D).vol ≤ 𝒦.H ^ 9) (share_nonneg (𝒦.page !i) (N * M) ζ Z)
  have e₅ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg 𝒦.H)
  simp only [Data.dim] at h₄ h₅ a₅ a₆ a₇
  linarith [𝒦.error_mono (by norm_num : 2 ≤ 30), 𝒦.error_mono (by norm_num : 11 ≤ 30), one_le_pow₀ (n := 3) (by linarith : 1 ≤ Θ)]

end RankTwoForms.Lift.Match
