import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.HullInvariance.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.ProportionComparison
import Gln.GaussianModel.RankTwo.Heights.Frames.BalanceDescent
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology Heights.Complete

variable {K : Lin} [Tensor K] {P : Type} {a b a' b' e θ η ξ μ : ℝ} {U : Set Site} {N : Space K P} {Y Y' : Samp K P}

theorem exists_copy_iso (n : N.Valid) (i : N.toSample₂.Iso Y) (c : U.Countable) : ∃ M : Space K P, M.Valid ∧ Disjoint U M.sites ∧ M.toSample₂ = Y :=
  (Space.exists_off (congrFun (i.rank_eq.symm.trans n.rank_toSample)) n.rank_pos c).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩

theorem eventually_huge (a b : ℝ) (x : 0 < ξ) : ∀ᶠ A in atTop, 0 < A ∧ (A + a) * (A + b) < (1 + ξ) * (A * A) := by
  have t (c : ℝ) : Tendsto (fun A => 1 + c / A) atTop (𝓝 (1 + 0)) := (tendsto_id.const_div_atTop c).const_add 1
  filter_upwards [((t a).mul (t b)).eventually_lt_const (u := 1 + ξ) (by simpa), eventually_gt_atTop 0] with A h p
  exact ⟨p, by field_simp at h; linarith⟩

variable [ValuedField K] {𝓢 : Surface K P}

variable (𝓢) in
def DimLe (ξ μ : ℝ) (Y : Samp K P) : Prop := ∃ Λ > 0, ∃ c ≤ (1 + ξ) * μ, c ≤ ξ * Λ ∧ Y.hull (𝓢.w + 𝓢.g) Λ ≤ c * 𝓢.w Y.rank

theorem DimLe.iso (h : DimLe 𝓢 ξ μ Y) (i : Y.Iso Y') : DimLe 𝓢 ξ μ Y' := h.imp fun Λ ⟨l, h⟩ => ⟨l, by rwa [← i.hull_eq _ l.le, ← i.rank_eq]⟩

theorem DimLe.exists_isRel (h : DimLe 𝓢 ξ μ N.toSample₂) (n : N.Valid) : ∃ R ≤ N.source, ∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), N.IsRel v R ξ μ := by
  obtain ⟨Λ, l, c, x, y, h⟩ := h
  have := n.hasLim; have r := n.rank_pos.le
  let R := (𝓢.w + 𝓢.g).minimiser Λ N.source N.kernel
  have m : (𝓢.w + 𝓢.g).IsMinimiser _ _ _ R := Weight.isMinimiser ..
  rw [n.rank_toSample, Space.toSample₂, Samp.hull_sampled .., ← m.eq, show (𝓢.w fun _ => N.rank) = N.rank by simp] at h
  change _ + _ * (𝓢.w.share N.kernel R + 𝓢.g.share N.kernel R) ≤ _ at h
  have s (v : Weight P) := mul_nonneg l.le (v.share_nonneg N.kernel R)
  refine ⟨R, m.le, fun v i => ⟨n, Weight.on_minimiser _ _ n.source_on n.kernel_on, by linarith [s 𝓢.w, s 𝓢.g, mul_le_mul_of_nonneg_right x r],
    le_of_mul_le_mul_left ?_ l⟩⟩
  obtain rfl | rfl := i <;> linarith [s 𝓢.w, s 𝓢.g, mul_le_mul_of_nonneg_right y r, exc_nonneg N.source R]

namespace Raw
variable (𝓡 : Raw 𝓢)

abbrev frames (a b : ℝ) : Filter (Frame K P) := copies (𝓡.late a b)

variable {𝓡} in
theorem Pad.dimLe (h : 𝓡.Pad Y) (a b : ℝ) (x : 0 < ξ) : ∃ A > 0, ∀ᶠ X in 𝓡.frames (A + a) (A + b), DimLe 𝓢 ξ (A * A * X.κ) (Y * X.toSample₂) := by
  obtain ⟨e, e0, l⟩ : ∃ e > 0, e ≤ min (ξ / 3) 1 := ⟨_, by positivity, le_rfl⟩
  obtain ⟨⟨l, o⟩, C, h⟩ := And.intro (le_min_iff.1 l) (h e e0)
  obtain ⟨A, ⟨p, k⟩, u, v⟩ := ((eventually_huge a b e0).and ((eventually_gt_atTop (max C 0 - a)).and (eventually_gt_atTop (max C 0 - b)))).exists
  rw [sub_lt_iff_lt_add, max_lt_iff] at u v
  refine ⟨A, p, ((tendsto_pair.eventually (h _ u.1.le _ v.1.le)).and eventually_valid).mono fun X ⟨h, x⟩ => ?_⟩
  have := x.κ_pos; have q := mul_pos u.2 v.2
  generalize (A + a) * (A + b) = M at h k q
  refine ⟨M / e * X.κ, by positivity, (1 + e) * M * X.κ, ?_, by field_simp; nlinarith, h.trans_eq (mul_assoc ..).symm⟩
  grw [k, show 1 + ξ ≥ (1 + e) * (1 + e) by nlinarith]; linarith

section
variable (pa : 0 < a) (pb : 0 < b) {p : Frame K P → Prop} {q : Samp K P → ℝ → Prop}
include pa pb

theorem exists_sees (h : ∀ᶠ X in 𝓡.frames a b, p X) (c : U.Countable) :
    ∃ X, X.Valid ∧ Disjoint U X.sites ∧ p X ∧ 𝓢.grids.RowBound X.toSample₂ (b + b) ∧ 𝓢.gauss.Sees X.toSample₂ (b + 1) := by
  obtain ⟨I, 𝒰, u, X, κ, t, _, s, f⟩ := 𝓡.isFrame pa pb
  have f := s.flat f
  obtain ⟨i, h, r, s⟩ := ((t.eventually (eventually_copies.1 h)).and ((f.rows b pb).and f.sees)).exists
  obtain ⟨N, n, d, -, e⟩ := Space.exists_off (f.rank_eq i) (f.rank_pos i) c
  have v : Frame.Valid ⟨N, κ i⟩ := ⟨n, f.unit_pos i⟩
  exact ⟨_, v, d, h _ (Prod.ext e rfl) v, e ▸ r _ (.refl _), e ▸ s⟩

theorem neBot_frames : (𝓡.frames a b).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => (𝓡.exists_sees pa pb h Set.countable_empty).imp fun _ h => h.2.2.1

theorem eventually_mul (pa' : 0 < a') (pb' : 0 < b') (q : Samp K P → ℝ → Prop) (h : ∀ᶠ Z in 𝓡.frames (a + a') (b + b'), q Z.toSample₂ Z.κ) :
    ∀ᶠ X in 𝓡.frames a b, ∀ᶠ T in 𝓡.frames a' b', q (X.toSample₂ * T.toSample₂) T.κ := by
  filter_upwards [tendsto_pair.eventually (eventually_curry_iff.1 ((𝓡.mul pa pb pa' pb').eventually (eventually_copies.1 h))), eventually_valid] with X h x
  filter_upwards [tendsto_pair.eventually h, eventually_valid] with T h t
  obtain ⟨N, n, d, e⟩ := exists_copy_iso x.1 (.refl _) t.countable
  have e := e ▸ Space.toSample_mul n t.1 d.symm
  exact e ▸ h (N • T) (Prod.ext e rfl) (t.smul n d.symm)

theorem eventually_base (q : Samp K P → ℝ → Prop) (h : ∀ᶠ Z in 𝓡.frames a b, q Z.toSample₂ Z.κ) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ X in 𝓡.frames a b, ∀ᶠ T in 𝓡.frames ζ ζ, q (X.toSample₂ * T.toSample₂) T.κ := by
  filter_upwards [eventually_bind.1 ((eventually_copies.1 h).filter_mono (𝓡.closed pa pb)), self_mem_nhdsWithin] with ζ h p
  exact 𝓡.eventually_mul pa pb p p q (eventually_copies.2 h)

theorem dimLe (x : 0 < ξ) (h : a * b < (1 + ξ) * μ) : ∀ᶠ X in 𝓡.frames a b, DimLe 𝓢 ξ (μ * X.κ) X.toSample₂ := by
  have l := div_pos ((mul_pos pa pb).trans h) x
  filter_upwards [tendsto_pair.eventually (𝓡.hull_le pa pb l (sub_pos.2 h)), eventually_valid] with X h v
  exact ⟨_, mul_pos l v.κ_pos, _, le_rfl, le_of_eq (by field_simp), h.trans_eq (by simp only [Frame.pair]; ring)⟩

theorem balanced (p : 0 < θ) (e : 0 < η) (l : 0 < μ) (h : μ ≤ a * b) : ∀ᶠ X in 𝓡.frames a b, X.toSample₂.BalancedAt 𝓢.w θ η (μ * X.κ) := by
  filter_upwards [tendsto_pair.eventually (𝓡.le_hull pa pb p (mul_pos e (mul_pos pa pb))), eventually_valid] with X k x
  have := x.κ_pos
  exact Samp.BalancedAt.of_le (μ := a * b * X.κ) (le_trans (by simp only [Frame.pair]; linarith) k) (by gcongr ?_ * _)

theorem spans (p : 0 < θ) (x : 0 < ξ) (o : 0 < e) : ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ X in 𝓡.frames a b, ∀ᶠ T in 𝓡.frames ζ ζ, Disjoint X.sites T.sites →
    letI N := X.toSpace * T.toSpace
    ∃ R, (∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), N.IsRel v R ξ (a * b * T.κ)) ∧ X.toSpace.Spans T.toSpace (N.zero θ R) (T.κ / X.κ) (e * X.κ) := by
  obtain ⟨ε, ε0, l⟩ : ∃ ε > 0, ε ≤ min (min 1 ξ) (e / (9 * θ * (a * b))) := ⟨_, by positivity, le_rfl⟩
  rw [le_min_iff, le_min_iff, le_div_iff₀ (by positivity)] at l
  have ε2 := pow_pos ε0 2; have ab := mul_pos pa pb
  obtain ⟨A, A0, big⟩ := (eventually_huge a b ε2).exists
  have bal {a b} (pa : 0 < a) (pb : 0 < b) := 𝓡.eventually_mul A0 A0 pa pb (fun Y κ => Y.BalancedAt 𝓢.w θ (ε ^ 2) (A * A * κ))
    (𝓡.balanced (add_pos A0 pa) (add_pos A0 pb) p ε2 (mul_pos A0 A0) (by gcongr <;> linarith))
  filter_upwards [𝓡.eventually_base pa pb (fun Y κ => DimLe 𝓢 (ε ^ 2) (a * b * κ) Y) (𝓡.dimLe pa pb ε2 (by nlinarith)), self_mem_nhdsWithin] with ζ h z
  obtain ⟨B₀, v, -, ⟨h₁, h₂, h₃⟩, -⟩ := 𝓡.exists_sees A0 A0 ((bal pa pb).and ((bal z z).and (𝓡.eventually_mul A0 A0 pa pb
    (fun Y κ => DimLe 𝓢 (ε ^ 2) (A * A * κ) Y) (𝓡.dimLe (add_pos A0 pa) (add_pos A0 pb) ε2 big)))) Set.countable_empty
  filter_upwards [h, h₁, h₃, 𝓡.balanced pa pb p ε2 ab le_rfl, eventually_valid] with X h h₁ h₃ h₄ x
  filter_upwards [h, h₂, eventually_valid] with T h h₂ t d
  have := x.κ_pos; have := t.κ_pos; have := x.rank_pos; have := t.rank_pos
  obtain ⟨B, v, d', eq⟩ := exists_copy_iso v.1 (.refl _) (x.countable.union t.countable)
  obtain ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 d'
  rw [← eq, mul_comm B.toSample₂] at h₁ h₂ h₃
  rw [← Space.toSample_mul x.1 v d₁] at h₁ h₃; rw [← Space.toSample_mul t.1 v d₂] at h₂; rw [← Space.toSample_mul x.1 t.1 d] at h
  obtain ⟨⟨R, -, r⟩, R', -, r'⟩ := And.intro (h.exists_isRel (x.mul t.1 d)) (h₃.exists_isRel (x.mul v d₁))
  have unit (c) : c * T.κ = T.κ / X.κ * (c * X.κ) := by field_simp
  have s := (unit (a * b) ▸ r 𝓢.w (.inl rfl)).spans x.1 t.1 d h₄ v d' ((r' 𝓢.w (.inl rfl)).sparse h₁) (unit _ ▸ h₂) l.1.1
  have : ε ^ 2 ≤ ξ := by nlinarith
  have := (x.mul t.1 d).rank_pos
  exact ⟨R, fun v i => ⟨(r v i).valid, (r v i).on_sites, (r v i).exc_le.trans (by gcongr), (r v i).share_le.trans (by gcongr)⟩,
    fun J i w j => (s J i w j).trans (by gcongr _ * (_ + ?_ * _); nlinarith [l.2])⟩

end

theorem balanced_gauss (e : 0 < η) : ∃ L > 0, ∀ a > 0, ∀ θ ≥ L * a, ∀ᶠ X in 𝓡.frames a a, X.toSample₂.BalancedAt 𝓢.g θ η (a * a * X.κ) := by
  obtain ⟨ξ, x, rfl⟩ : ∃ ξ > 0, 6 * ξ = η := ⟨η / 6, by positivity, by ring⟩
  obtain ⟨A, A0, big⟩ := (eventually_huge 1 1 x).exists
  refine ⟨4 * A / ξ, by positivity, fun a pa θ l => ?_⟩
  have p : 0 < θ := lt_of_lt_of_le (by positivity) l
  have q := mul_pos A0 pa; have aa := mul_pos pa pa
  filter_upwards [𝓡.eventually_mul pa pa q q (fun Y κ => DimLe 𝓢 ξ (A * a * (A * a) * κ) Y) (𝓡.dimLe (add_pos pa q) (add_pos pa q) x (by nlinarith)),
    𝓡.balanced pa pa p x aa le_rfl, eventually_valid] with X h k v
  obtain ⟨M, m, d, ⟨h, b⟩, row, sees⟩ := 𝓡.exists_sees q q (h.and (𝓡.balanced q q p (half_pos x) (mul_pos q q) le_rfl)) v.countable
  have := m.κ_pos; have := v.κ_pos; have := v.rank_pos
  obtain ⟨R, i, r⟩ := (Space.toSample_mul v.1 m.1 d ▸ h).exists_isRel (v.mul m.1 d)
  refine v.balancedAt_of_le_len fun J j o w => le_trans ?_ (v.le_len k (m := fun _ => θ) (fun _ => ⟨p.le, le_rfl⟩) j ⟨θ, w⟩)
  have := v.share_le_of_balanced (η := ξ) m.1 d (b.mono le_rfl (by linarith)) ((m.balancedAt_gauss row sees b p (by positivity)).mono le_rfl
    (by grw [l]; field_simp; norm_num)) i (r _ (.inl rfl)).exc_le (fun v i => (r v i).share_le) j (by sites) p (by positivity)
  gcongr _ * ?_; simp; linarith

end RankTwoForms.Heights.ExactFrameFilter.Raw
