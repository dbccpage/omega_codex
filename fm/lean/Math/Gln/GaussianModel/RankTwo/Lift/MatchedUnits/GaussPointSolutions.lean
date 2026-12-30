import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.FrameGeneration
import Gln.GaussianModel.RankTwo.Lift.Basic.MatrixSolutions
import Gln.GaussianModel.RankTwo.Lift.TwistedBlockConstruction

noncomputable section

namespace RankTwoForms.Lift.Match

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Kit Kit.Data Amb

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N F V Q : Amb K P} {θ ρ w a A : ℝ} {B X : K.Mod Unit}

structure Wide (𝒦 : Kit K P) (V Q : Amb K P) (ρ w : ℝ) : Prop where
  rod : 𝒦.Rod true (ρ * w) V
  matrix : Q.IsMatrix V ρ
  one_le : 1 ≤ ρ
  le_H : ρ ≤ 𝒦.H
  hall {N : Amb K P} {θ : ℝ} : 𝒦.Frame N → 𝒦.Frame (N * V) → Disjoint N.sites Q.sites → 1 ≤ θ → (∀ i, 2 * θ ≤ N.deg i) → w ≤ N.tot →
    ρ * (θ ^ 2 * w / 2 - 2 * θ ^ 3) ≤ 𝒦.gauss (N * V) θ (N * Q).source + 𝒦.η + 𝒦.η

theorem wide (G : 𝒦.Cut true A w) (p : 1 ≤ w) (l : w ≤ A) (s : A + 14 ≤ 𝒦.H) (e : 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1) : Wide 𝒦 G.V G.Q (A / w) w := by
  obtain ⟨V, pl, gen, cnt, dg, dg', T, Γ, G, rk⟩ := G
  have r : 𝒦.Rod true A V := ⟨pl, gen, dg, dg'⟩
  have w₀ : 0 < w := by linarith
  have A₀ : 0 < A := by linarith
  have k := div_le_self A₀.le p
  have big := 𝒦.le_rk V (s := by rw [size_eq, r.tot]; linarith [show (V.count : ℝ) ≤ 9 by exact_mod_cast cnt])
  rw [min_eq_left (le_trans (mul_le_mul_of_nonneg_right (by linarith [r.tot, r.valid.vol_nonneg]) r.valid.rank_pos.le) big)] at rk
  show Wide 𝒦 V (const (V.sites ∪ T) Γ) (A / w) w
  refine ⟨by rwa [div_mul_cancel₀ _ w₀.ne'], G.isMatrix rk, (one_le_div w₀).2 l, by linarith, fun {N θ} n f d h b t => ?_⟩
  have t₀ : 0 < N.tot + θ := by linarith
  have c : A / (N.tot + θ) ≤ A / w := by gcongr; linarith
  have b' (i) : 2 * θ ≤ (N * V).deg i := by degs [b i]
  have H := (n.price_length_dimension_bound_of_one_le θ).hall (c := A / (N.tot + θ)) (e := 𝒦.η) (f.price_length_dimension_bound_of_one_le θ h b') G N.source ⟨N, θ, n.late, d, f, le_rfl, rfl, .inr ⟨h, b', rfl⟩⟩
    (rk ▸ mul_le_mul_of_nonneg_right c r.valid.rank_pos.le) fun Z z o => by
      have := 𝒦.matching n.late pl gen dg' (by sites) f h b z (by sites)
      rw [div_mul_eq_mul_div, div_le_iff₀ t₀]
      simp only [Data.gauss, dg] at this
      linarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ N.tot + θ) 𝒦.η_pos.le]
  refine le_trans ?_ H
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.1 (𝒦.gauss_source n h b)).1 (div_pos A₀ t₀).le
  have h₂ := congrArg (θ ^ 2 * ·) ((div_mul_cancel₀ A t₀.ne').trans (div_mul_cancel₀ A w₀.ne').symm)
  have h₃ : 0 ≤ θ ^ 3 := by positivity
  simp only [Data.gauss] at h₁ h₂
  generalize A / (N.tot + θ) = x at *
  linarith [mul_le_mul_of_nonneg_left c h₃, mul_nonneg h₃ (div_pos A₀ w₀).le]

namespace Wide

variable (c : Wide 𝒦 V Q ρ w)
include c

theorem length_eq (N X J) : 𝒦.length (N * V) X J = ρ * 𝒦.length (N * Q) X J :=
  𝒦.length_eq_const N V Q X J c.matrix.rank c.matrix.const (c.rod.gen ▸ Nat.zero_le _)

theorem length_le (n : (N * Q).Valid) (X J) : 𝒦.length (N * Q) X J ≤ 𝒦.length (N * V) X J :=
  c.length_eq N X J ▸ le_mul_of_one_le_left (𝒦.length_nonneg _ _ _ n) c.one_le

theorem source_le (n : N.Valid) (d : Disjoint N.sites Q.sites) : (N * Q).source ≤ (N * V).source := by
  have ⟨_, _, _, l, _⟩ := c.matrix
  exact mul_le_mul_of_apart le_rfl l

theorem share_jet (n : 𝒦.Frame N) (d : Disjoint N.sites Q.sites) (h : 1 ≤ θ) (b : ∀ i, 2 * θ ≤ N.deg i) :
    (N * V).share 𝒦.γ θ (𝒦.jet (N * Q) θ) ≤ 𝒦.H * 𝒦.η := by
  have ⟨q, v, _, _, r⟩ := c.matrix
  have f := n.mul_const q d
  refine (share_le_const 𝒦.γ N V Q θ (𝒦.jet (N * Q) θ)).trans ?_
  rw [r, mul_div_cancel_right₀ _ v.rank_pos.ne']
  exact mul_le_mul c.le_H (𝒦.share_jet f h fun i => by degs [b i]) (share_nonneg _ _ _ _) 𝒦.H_pos.le

theorem equations (n : 𝒦.Frame N) (f : 𝒦.Frame (N * V)) (d : Disjoint N.sites Q.sites) (h : 1 ≤ θ) (b : ∀ i, 2 * θ ≤ N.deg i) (t : w ≤ N.tot)
    (l : X ≤ (N * Q).source) (v : (N * Q).source ≲ X) :
    θ ^ 2 * w / 2 ≤ 𝒦.length (N * Q) (N * Q).source X + 𝒦.H ^ 2 * (N * V).share 𝒦.γ θ X + 2 * θ ^ 3 + 3 * 𝒦.η := by
  replace l := l.trans (c.source_le n.valid d)
  have p := f.price_length_dimension_bound_of_one_le θ h fun i => by degs [b i, c.rod]
  have s := share_nonneg 𝒦.γ (N * V) θ X
  have h₁ := c.hall n f d h b t
  have h₂ := 𝒦.length_triangle (N * V) (N * Q).source X (𝒦.jet (N * V) θ)
  rw [c.length_eq N _ X] at h₂
  have h₃ := le_mul_of_one_le_left (by have := 𝒦.η_pos; positivity : 0 ≤ 𝒦.H ^ 2 * (N * V).share 𝒦.γ θ X + 3 * 𝒦.η) c.one_le
  refine le_of_mul_le_mul_left ?_ c.matrix.pos
  rw [Data.gauss] at h₁
  linarith [p.length_le l, mul_le_mul_of_nonneg_right p.coeffAddOneLeSq s]

theorem transverse {u T} (n : 𝒦.Late N) (r : 𝒦.Rod true a F) (f : 𝒦.Frame (N * F * V)) (d : Disjoint N.sites F.sites)
    (d' : Disjoint (N * F).sites Q.sites) (h : 1 ≤ θ) (b : ∀ i, 2 * θ ≤ N.deg i) (t : w ≤ N.tot) (l : X ≤ (N * F * V).source)
    (v : (N * Q).source * u ≲ X) (i : u ≤ F.source) (k : T.Countable) (o : Lies T u) (e : Disjoint (N * Q).sites T) (rk : rk (span u) = F.rank) :
    θ ^ 2 * w / 2 ≤ 𝒦.length (N * F * Q) ((N * Q).source * u) X + 𝒦.H ^ 2 * ((N * F * V).share 𝒦.γ θ X + F.deficit 𝒦.γ θ u) + 2 * θ ^ 3 + 3 * 𝒦.η := by
  have := c.rod; have := c.matrix.const; have := c.matrix.subset
  have q : (const T u : Amb K P).IsConst := isConst_const k o (i.trans r.valid.integral) (rk ▸ r.valid.rank_pos)
  have f₁ : 𝒦.Frame (N * const T u) := by amb
  have s : (N * const T u * Q).source = (N * Q).source * u := mul_right_comm ..
  have l' : X ⊓ (N * Q).source * u ≤ (N * const T u * Q).source := s ▸ inf_le_right
  have h₁ := c.equations f₁ (by amb) (by sites) h (by simpa using b) (by simpa using t) l' (s ▸ v.inf .rfl)
  have h₂ := share_const_le 𝒦.γ (N * V) F (const T u) θ (X ⊓ (N * Q).source * u) rk
    (l := mul_right_comm N _ V ▸ l'.trans (c.source_le f₁.valid (by sites)))
  rw [mul_right_comm N V, mul_right_comm N V, const_source] at h₂
  have h₃ := share_le_share 𝒦.γ (N * F * V) θ (inf_le_left (a := X) (b := (N * Q).source * u))
  have h₄ (Y) : 𝒦.length (N * const T u * Q) Y X = 𝒦.length (N * F * Q) Y X := by simp [Data.length, r.gen, rk]
  rw [s, 𝒦.length_inf_of_le _ _ le_rfl, h₄] at h₁
  linarith [mul_le_mul_of_nonneg_left (h₂.trans (add_le_add h₃ le_rfl)) (sq_nonneg 𝒦.H)]

theorem deficit_sq (n : 𝒦.Late N) (r : 𝒦.Rod true a F) (f : 𝒦.Frame (N * F * V)) (d : Disjoint N.sites F.sites)
    (d' : Disjoint (N * F).sites Q.sites) (h : 1 ≤ θ) (b : ∀ i, 2 * θ ≤ N.deg i) (t : N.tot = w) (k : w + a ≤ θ * ρ) (l : B ≤ (N * F * Q).source)
    (v : (N * F * Q).source ≲ B) : a * (N * F * Q).deficit 𝒦.γ θ B ^ 2 / 4 ≤
      7 * θ ^ 3 + 𝒦.length (N * F * Q) ((N * F * Q).source ⊓ 𝒦.jet (N * F * V) θ) B + 7 * (𝒦.H ^ 3 * 𝒦.η) := by
  have := c.rod; have q := c.matrix.const; have := c.matrix.subset
  have f₁ : 𝒦.Frame (N * F) := by amb
  have f₂ := f₁.mul_const q d'
  have b₁ (i) : 2 * θ ≤ (N * F).deg i := by degs [b i]
  have b₂ (i) : 2 * θ ≤ (N * F * V).deg i := by degs [b i]
  have cm := mul_right_comm N Q F
  have x : B ⊓ 𝒦.jet (N * F * V) θ ≤ (N * F * Q).source := inf_le_of_left_le l
  obtain ⟨u, i, o, rk, su, h₁⟩ := 𝒦.cut' (N := N * Q) (X := B ⊓ 𝒦.jet (N * F * V) θ) (by amb) r.plain r.gen r.deg' (by sites) (cm ▸ f₂) h
    (fun i => by degs [b i]) (by rwa [cm]) Set.countable_empty
  obtain ⟨T, sb, cT, o⟩ := Lies.exists_countable o
  have lu : (N * Q).source * u ≤ (N * Q * F).source := by amb
  rw [cm] at h₁ lu
  have j := (f₂.jet_le h).trans (c.source_le f₁.valid d')
  have j' := f.jet_le h
  have h₂ := c.transverse (X := B ⊓ 𝒦.jet (N * F * V) θ ⊔ 𝒦.jet (N * F * Q) θ) n r f d d' h b t.ge (sup_le (inf_le_of_right_le j') j)
    ((f₂.within_jet h lu).trans_le le_sup_right) i cT o (by sites) rk
  have h₃ : (N * F * V).share 𝒦.γ θ (B ⊓ 𝒦.jet (N * F * V) θ ⊔ 𝒦.jet (N * F * Q) θ) + F.deficit 𝒦.γ θ u ≤ 𝒦.H * 𝒦.η + 2 * 𝒦.η := by
    linarith [share_le_of_le_sup 𝒦.γ (N * F * V) θ (sup_le_sup_right (inf_le_right (a := B)) _) f.valid j' j, c.share_jet f₁ d' h b₁,
      𝒦.share_jet f h b₂, deficit_eq F 𝒦.γ θ u]
  have h₄ := 𝒦.length_sup_eq (N * F * Q) _ _ _ (f₂.within_jet h (sup_le lu x))
  have h₅ := 𝒦.le_solutions' c.matrix (N * F) θ (N * F).source
  have h₆ := 𝒦.length_le_add_inf (N * F * Q) ((N * F * Q).source ⊓ 𝒦.jet (N * F * V) θ) B _ f₂.valid
    (inf_le_left.trans_within (v.inf (f₂.within_jet h le_rfl)))
  rw [inf_right_comm, inf_eq_right.2 l] at h₆
  have θ₃ : 0 ≤ θ ^ 3 := by positivity
  have h₇ : 𝒦.gauss (N * F * V) θ (N * F * Q).source / ρ ≤ θ ^ 2 * w / 2 + 2 * θ ^ 3 := by
    have := (abs_le.1 (𝒦.gauss_source f h b₂)).2
    rw [mul_tot, mul_tot, t, r.tot, c.rod.tot] at this
    rw [div_le_iff₀ c.matrix.pos]
    linarith [𝒦.gauss_mono (N * F * V) θ (c.source_le f₁.valid d'), mul_le_mul_of_nonneg_left k (sq_nonneg θ), mul_le_mul_of_nonneg_left c.one_le θ₃]
  have h₈ := (abs_le.1 (𝒦.gauss_source f₁ h b₁)).1
  have h₉ := (abs_le.1 (𝒦.gauss_source f₂ h fun i => by degs [b i])).2
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (deficit_nonneg 𝒦.γ (N * F * Q) θ B)
    (deficit_mono 𝒦.γ le_rfl (inf_le_left (b := 𝒦.jet (N * F * V) θ)) f₂.valid l) 2) (r.deg ▸ r.valid.deg_nonneg true)
  rw [← deficit_eq, r.deg, sup_comm] at h₁
  rw [← mul_source] at h₅
  rw [mul_tot, q.tot] at h₉
  simp only [Data.gauss] at h₁ h₅ h₇ h₈ h₉
  linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg 𝒦.H), 𝒦.η_le 3, 𝒦.error_mono (by norm_num : 2 ≤ 3)]

end Wide

end RankTwoForms.Lift.Match
