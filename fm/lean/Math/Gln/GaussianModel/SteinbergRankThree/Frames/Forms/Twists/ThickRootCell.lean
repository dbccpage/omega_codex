import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.ThinFrameJets
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic

noncomputable section

namespace SteinbergRankThree.Twists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface Including

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T T' L : Frame Ω G P} {E α ψ : Profile G} {N A B N' A' B' : Ω.Sub Unit} {ε η c : ℝ} {R : Set Site}

theorem thicken (h : Into v.const η (sys N A) (sys N' A')) (x : (sys N A).Over v.const v.field) (y : (sys N' A').Over v.const v.field) (p : 0 < η)
    (e : S.IsCell E) (r : R.Countable) (o : On R N ∧ On R A ∧ On R N' ∧ On R A') (b : On R B) (b' : On R B') (c0 : 0 < c) (pos : 0 < exc N' B')
    (lo : ∀ Y ≤ N, c * exc Y B ≤ v.acts E Y A) (hi : v.acts E B' A' = 0) (small : exc N A ≤ 2 * c * exc N B)
    (ranks : exc N' B' * exc N A ≤ (1 + η) * exc N B * exc N' A') : Into v.const (14 * η) (sys N B) (sys N' B') := by
  obtain ⟨Q, Q', f, q, q', z, z', s, s', eq, k, -, maps, -, -, d⟩ := h.exists_spectators v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) x y
    (δ := 3 * η) (by linarith) Set.countable_empty r (by simp) o
  rw [Set.empty_union] at s s'
  obtain ⟨⟨n, a, -⟩, n', a', p'⟩ := And.intro (Sys.over_sys.1 x) (Sys.over_sys.1 y)
  have rank {N B Q : Ω.Sub Unit} (n : On R N) (b : On R B) (s : On Rᶜ Q) : exc (N ⊓ Q) B = exc N B * rk Q := by
    simpa using congrArg Sys.rank (sys_inf n b s)
  refine .of_mul_const ?_ q z q' z'
  rw [← sys_inf o.1 b s, ← sys_inf o.2.2.1 b' s']
  have Q0 := rk_nonneg Q
  refine (into_of_rel (η := 0) (ε := 6 * η) (δ := η) v.rich (Class.inf _ n' q') ?_ k ?_ ?_ ?_ p.le).mono (by linarith)
  · rw [rank o.2.2.1 b' s']; exact mul_pos pos ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 z'))
  · rw [zero_mul]; exact (excess_eq_zero₂.2 (Lin.Map.image_le_iff.1 maps)).le
  · let Y := N ⊓ Q ⊓ f.preimage (N' ⊓ Q' ⊓ B')
    have u : v.const (N ⊓ Q) := Class.inf _ n q
    have w : v.field (f.preimage A') := Class.relPreimage _ (v.const_le k) a'
    have h₁ := v.acts_le_add e a (Class.inf _ (v.const_le u) w) Y Y
    have h₂ := v.acts_sup_add_inf e (v.const_le u) w Y Y
    have h₃ := v.acts_mono e a' a' (Y := f.image Y) (Z := B') ((Lin.Map.image_le_iff.2 inf_le_right).trans inf_le_right) le_rfl
    rw [sup_idem, inf_idem, v.acts_const_right e u, excess_eq_zero₂.2 inf_le_left, v.acts_preimage e a' k] at h₂
    have h₄ : exc (N ⊓ Q ⊓ f.preimage A') A ≤ 3 * η * (2 * c * exc N B * rk Q) := by
      grw [← small, ← d, dist_comm, ← excess_le_dist₂]; exact excess_mono₃ le_rfl inf_le_right
    rw [rank o.1 b s]
    refine le_of_mul_le_mul_left ((lo Y (inf_le_of_left_le inf_le_left)).trans ?_) c0
    linarith [v.acts_nonneg E Y (N ⊓ Q ⊔ f.preimage A'), excess_eq_zero₂.2 (le_refl Y)]
  · rw [rank o.1 b s, rank o.2.2.1 b' s']
    exact le_of_mul_le_mul_left (by linear_combination rk Q * ranks - exc N' B' * eq) p'

theorem exc_space_inf_space_eq_mul (m : T ∈ v.frames) (n : L ∈ v.frames) (d : Disjoint T.sites L.sites) (f : S.Fits T α) (g : S.Fits L α) (e : S.Fits T ψ) :
    exc (T.space ⊓ L.space) (T.D L α ⊔ T.K v.pt ψ) = T.unit * ψ.area * (L.unit * α.area) := by
  have a := v.excess_diagonal_kernel f g d e
  have b := congrArg Sys.rank (sys_inf T.on_space (T.on_K v.pt ψ) (On.compl L.on_space d))
  have c : exc (T.space ⊓ L.space) (T.D L α ⊔ T.K v.pt ψ) + exc (T.D L α) (T.K v.pt ψ) = exc (T.space ⊓ L.space) (T.K v.pt ψ) := by
    simp only [exc, ← sup_assoc, sup_eq_left.2 (T.D_le L α)]; ring
  simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂, S.exc_K e] at b
  linarith

theorem over_leaf (m : T ∈ v.frames) (n : L ∈ v.frames) (d : Disjoint T.sites L.sites) (f : S.Fits T α) (g : S.Fits L α) (e : S.Fits T ψ) (a : α ≠ 0)
    (z : ψ ≠ 0) : (sys (T.space ⊓ L.space) (T.D L α ⊔ T.K v.pt ψ)).Over v.const v.field :=
  Sys.over_sys.2 ⟨Class.inf _ (v.const_space m) (v.const_space n), Class.sup _ (v.const_le (v.const_D m n d f g)) (v.field_K m ψ),
    exc_space_inf_space_eq_mul v m n d f g e ▸ mul_pos (mul_pos T.unit_pos (Divisor.area_pos.2 z)) (mul_pos L.unit_pos (Divisor.area_pos.2 a))⟩

theorem exists_lower (z : ψ ≠ 0) (l : 1 < c) : ∃ δ > 0, ψ.lower δ ≠ 0 ∧ ψ.area ≤ c * (ψ.lower δ).area := by
  have a := Divisor.area_pos.2 z
  obtain ⟨δ, p, h⟩ := ((ψ.tendsto_area_lower.const_mul c).eventually_const_le (lt_mul_left a l)).exists_gt
  exact ⟨δ, p, Divisor.area_pos.1 (pos_of_mul_pos_right (a.trans_le h) (by linarith)), h⟩

theorem into_lower (f : S.Fits T ψ) (l : α ≤ ψ) (z : α ≠ 0) (p : 0 ≤ η) (h : ψ.area ≤ (1 + η) * α.area) : Into v.const (2 * η) (v.pad T ψ) (v.pad T α) := by
  have u := T.unit_pos
  refine into_of_dist v.rich (by rw [S.exc_K (f.mono l)]; exact mul_pos u (Divisor.area_pos.2 z)) ?_
  rw [dist_comm, dist_kernel, S.exc_K f, S.exc_K (f.mono l), excess_eq_zero₂.2 (inf_le_of_right_le (T.K_anti _ l))]
  linear_combination T.unit * h + η * T.unit * Divisor.area_mono l

theorem into_leaf (m : T ∈ v.frames) (m' : T' ∈ v.frames) (n : L ∈ v.frames) (d : Disjoint T.sites L.sites) (f : S.Fits T α) (g : S.Fits L α)
    (e : S.Fits T ψ) (e' : S.Fits T' ψ) (a : α ≠ 0) (z : ψ ≠ 0) (p : 0 < ε)
    (h : ∀ φ ≤ α, φ ≠ 0 → ∀ η > 0, ∀ᶠ γ in thin G, Into v.const η (v.pad T' γ) (v.pad T γ * v.pad L φ)) :
    Into v.const ε (v.pad T' ψ) (sys (T.space ⊓ L.space) (T.D L α ⊔ T.K v.pt ψ)) := by
  obtain ⟨η, η0, l⟩ := exists_between (lt_min one_pos (div_pos p (by norm_num : (0 : ℝ) < 16)))
  rw [lt_min_iff] at l
  obtain ⟨c, c1, cube⟩ := (((continuous_pow 3).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_le_const (lt_add_of_pos_right 1 η0)).exists_gt
  have pw {n : ℕ} (l : n ≤ 3) := (pow_le_pow_right₀ c1.le l).trans cube
  obtain ⟨δ, δ0, a₁, ha⟩ := exists_lower a c1
  obtain ⟨δ₁, p₁, z₁, h₁⟩ := exists_lower z c1
  obtain ⟨δ₂, p₂, z₂, h₂⟩ := exists_lower z₁ c1
  obtain ⟨γ, h, γ0, i, i₁, ⟨i₂, f₂⟩, f₀, f₁⟩ := ((h _ (α.lower_le_self δ) a₁ η η0).and <| thin_ne_zero.and <| (thin_inGraphs α δ0).and <|
    (ψ.inside_lower p₁).margin_left.and <| (tendsto_star_thin.eventually (((ψ.lower δ₁).inside_lower p₂).margin_left.and (S.thin_fits e'.mem))).and <|
    (S.thin_fits e.mem).and (S.thin_fits e'.mem)).exists
  have cell := (e.lower δ₁).isCell z₁
  have e₂ := (e'.lower δ₁).lower δ₂
  have y := (v.over_pad m f₀ γ0).mul (v.over_pad n (g.lower δ) a₁)
  have r := Sys.rank_mul (v.pad T γ) (v.pad L (α.lower δ))
  rw [v.rank_pad f₀, v.rank_pad (g.lower δ)] at r
  simp only [Var.pad, sys_mul T.on_space (T.on_K ..) (On.compl L.on_space d) (On.compl (L.on_K ..) d), Sys.rank_sys] at h y r
  have k := (Sys.over_sys.1 y).2.1
  have := T.unit_pos; have := T'.unit_pos; have := L.unit_pos; have := cell.pos; have := Divisor.area_pos.2 γ0; have := Divisor.area_pos.2 z₂
  have := Divisor.area_pos.2 a; have := Divisor.area_pos.2 a₁; have := one_pos.trans c1
  obtain ⟨R, cnt, s, s', t⟩ := Site.exists_large ((Site.eventually_subset T.countable).and
    ((Site.eventually_subset T'.countable).and (Site.eventually_subset L.countable)))
  have o (ψ) := On.mono (T.on_K v.pt ψ) s
  refine ((into_lower v e' (((ψ.lower δ₁).lower_le_self δ₂).trans (ψ.lower_le_self _)) z₂ η0.le (by grw [h₁, h₂, ← mul_assoc, ← sq, pw (by simp)])).trans <|
    thicken v (R := R) (c := γ.area / (ψ.lower δ₁).area) h (v.over_pad m' f₁ γ0) y η0 cell cnt
      ⟨On.mono T'.on_space s', On.mono (T'.on_K ..) s', Class.inf _ (On.mono T.on_space s) (On.mono L.on_space t), Class.sup _ (o _) (On.mono (L.on_K ..) t)⟩
      (On.mono (T'.on_K ..) s') (Class.sup _ (On.mono (T.on_D L α) (Set.union_subset s t)) (o ψ)) (by positivity)
      (Sys.over_sys.1 (over_leaf v m n d f g e a z)).2.2 (fun Y l => ?_) (le_antisymm ?_ (v.acts_nonneg ..)) ?_ ?_).mono (by linarith)
  · rw [div_mul_eq_mul_div, div_le_iff₀' cell.pos]; simpa using v.le_acts_K cell m' e₂ f₁ f₂ i₂ (Y := Y) (by simpa)
  · grw [v.acts_sup_le cell k, v.acts_const_left cell k (v.const_D m n d f g), v.acts_mono cell k (v.field_K m γ) le_rfl le_sup_left,
      v.acts_K_eq_zero cell m f₀ i₁, excess_eq_zero₂.2 ((Frame.D_le_box (i := i) ..).trans (sup_le_sup inf_le_left inf_le_right)), add_zero]
  · rw [S.exc_K f₁, S.exc_K e₂]; field_simp
    grw [h₂, ← pow_one c, pw (by simp), l.1]; linarith
  · grw [S.exc_K f₁, S.exc_K e₂, r, exc_space_inf_space_eq_mul v m n d f g e, ← cube, h₁, h₂, ha]; exact le_of_eq (by ring)

end SteinbergRankThree.Twists
