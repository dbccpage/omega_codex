import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.HullInvariance.Basic
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Main

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology Heights.Complete Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {a b e t ξ μ ε H : ℝ} {v : Weight P} {m : P → ℝ}

theorem share_max (N : Space K P) {J} (i : J ≤ N.lat) : N.share v (fun z => max (m z) 0) J = N.share v m J := by
  refine congrArg (v · / _) (funext fun z => ?_)
  obtain h | h := le_total (m z) 0
  · have l {c : ℝ} (h : c ≤ 0) : J ≤ twist c N.lat ⊔ sub (N.kernel z) := le_sup_of_le_left (by simpa using twist_le_twist h i)
    exact (len_of_le (l (max_le h le_rfl))).trans (len_of_le (l h)).symm
  · simp only [Space.vanish, vanish_apply, max_eq_left h]

theorem keeps_of_balanced {𝓢 : Surface K P} {X T : Frame K P} {F D : Space K P} {C} (x : X.Valid) (y : T.Valid) (f : F.Valid) (iso : F.toSample₂.Iso C)
    (mem : v ∈ ({𝓢.w, 𝓢.g} : Set _)) (k : ∀ z, m z ≤ H)
    (exp : ∀ U : Set Site, U.Countable → ∃ N : Space K P, N.Valid ∧ Disjoint U N.sites ∧ N.toSample₂ = D.toSample₂ ∧ N.HasExponent v (fun z => max (m z) 0) e)
    (dim : DimLe 𝓢 ξ (μ * X.κ) (D.toSample₂ * (C * X.toSample₂))) (b : (C * X.toSample₂).BalancedAt v H ξ (μ * X.κ)) (b' : (C * T.toSample₂).BalancedAt v H ξ (μ * T.κ))
    (o : t ∈ Ioo 0 1) (l : 3 * e + 7 * (H * ξ) ≤ ε) (p : 0 < H) (q : 0 < μ) (z : 0 ≤ ξ) : T.Keeps X v m t ε := by
  intro d Y i off J' j w
  have : v.IsMean := by obtain rfl | rfl := mem <;> infer_instance
  have := x.κ_pos; have := y.κ_pos; have := x.rank_pos; have := y.rank_pos; have := o.1; have := sub_pos.2 o.2
  have k (z) : max (m z) 0 ∈ Icc 0 H := ⟨le_max_right .., max_le (k z) p.le⟩
  obtain ⟨U, u, lies⟩ := exists_lies J'
  let N : Space K P := { X with sites := X.sites ∪ U \ T.sites }
  have n : N.Valid := ⟨x.countable.union (u.mono sdiff_subset), On.inl x.source_on, fun z => On.inl (x.kernel_on z), x.rank_eq, x.rank_pos⟩
  have d₁ : Disjoint N.sites T.sites := disjoint_union_left.2 ⟨d, disjoint_sdiff_left⟩
  obtain ⟨C, c, d₂, rfl⟩ := exists_copy_iso f iso (n.countable.union y.countable)
  obtain ⟨E, s, d₃, eq, exp⟩ := exp _ ((n.countable.union y.countable).union c.countable)
  rw [disjoint_union_left] at d₂ d₃; rw [disjoint_union_left] at d₃
  have nc := n.mul c d₂.1
  have d₄ : Disjoint E.sites (N * C).sites := (disjoint_union_left.2 ⟨d₃.1.1, d₃.2⟩).symm
  rw [mul_comm C.toSample₂, show X.toSample₂ = N.toSample₂ from rfl, ← Space.toSample_mul n c d₂.1] at b dim
  rw [← eq, ← Space.toSample_mul s nc d₄] at dim
  obtain ⟨R, -, r⟩ := dim.exists_isRel (s.mul nc d₄)
  have sparse := exp.sparse s nc d₄ (r v mem) b k
  rw [mul_comm E, mul_assoc N] at sparse; rw [← Space.lat_mul x.1 y.1 d] at j w
  have pen := Space.isPencil n y.1 d₁ w
  obtain ⟨M, h⟩ := pen.exists_isHallMin (t * (T.κ / X.κ) * T.rank)
  have d₅ : Disjoint T.sites (C * E).sites := disjoint_union_right.2 ⟨d₂.2, d₃.1.2⟩
  have key := sparse.share_le (τ := 1 - t) (η := ξ) (ρ := T.κ / X.κ) (Y := M) n y.1 (c.mul s d₃.2) d₁
    (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨d₂.1, d₃.1.1⟩, d₅⟩) k j (Lies.mono lies fun a i => by simp [N]; tauto) (by
      rw [Space.toSample_mul y.1 (c.mul s d₃.2) d₅, Space.toSample_mul c s d₃.2, ← mul_assoc T.toSample₂, mul_comm T.toSample₂]
      convert b'.mul (s.hasRank v) (q := s.rank_pos.le) using 1; field_simp) (by rwa [sub_sub_cancel])
  rw [share_max N h.le, share_max (N * T.toSpace) j] at key
  have : X.lat ≲ M := h.within
  have le : M ≤ X.lat := h.le
  have := h.off; have := y.lies
  refine ⟨Y ⊓ M, inf_le_left, by within, by sites, ?_, ?_⟩
  · refine le_trans ?_ (key.trans (add_le_add le_rfl (by linarith)))
    rw [← share_max _ (inf_le_left.trans i), ← share_max N le]
    exact mul_le_mul_of_nonneg_left (x.share_mono v inf_le_right (fun _ => le_rfl) (b := .of_mem k)) (by linarith)
  have pen := pen.of_le (Y := Y) i
  have low := (h.mul_len_le (Z := Y) i).trans (len_mono_right _ (sup_le_sup_right (smul_le_right (inf_le_right (a := Y))) J') (by within [pen.within]))
  have split := pen.len_eq (inf_le_left (b := M))
  simp only [← mul_eq_smul, mul_comm T.lat] at low split
  change t * (len _ _ / _) + len _ _ / (T.κ * (X.rank * T.rank)) ≤ len _ _ / (T.κ * (X.rank * T.rank))
  grw [split, ← low, len_inf]; exact le_of_eq (by field_simp)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Points.Sample S f} {𝓢 : Surface K Q.P}

theorem Raw.points (𝓡 : Raw 𝓢) (fits : 𝓢.Fits Q) (pad : ∀ s, 𝓡.Pad (Q.plain s)) (m : Level) (pa : 0 < a) (pb : 0 < b) (o : t ∈ Ioo 0 1) (p : 0 < ε) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ X in copies (𝓡.late a b), ∀ᶠ T in copies (𝓡.late ζ ζ), T.Keeps X 𝓢.w (fun z => m (𝓢.plane z)) t ε := by
  obtain ⟨H, H0, k, -⟩ := exists_height m 0
  obtain ⟨ξ, x, l⟩ := exists_pos_mul_lt p (3 + 7 * H)
  obtain ⟨s, h⟩ := fits.exists_exponent (le_sup_right (a := m)) x
  have exp (U : Set Site) (c : U.Countable) : ∃ N : Space K Q.P, N.Valid ∧ Disjoint U N.sites ∧ N.toSample₂ = Q.plain s ∧
      N.HasExponent 𝓢.w (fun z => max (m (𝓢.plane z)) 0) ξ := by
    obtain ⟨A, G, _, T, c, d, a, g, eq, i, w, k⟩ := h.exists_off c
    have r : (0 : ℝ) < (1 / 2) ^ s.card := by positivity
    have b := Frames.bdd_miss (A := A) h.1 i w
    refine ⟨⟨T, ⊤, A, _⟩, ⟨c, Class.top _, a, fun z => by simpa [← eq] using Q.rank_plain (s := s) (z := z), r⟩, d, eq, G, by simpa [Space.lat], by simpa [Space.lat], g,
      (div_le_iff₀ r).2 (le_trans (𝓢.w.mono (fun z => ?_) (bdd_len _ _ (.vanish h.1 (.of_le (by simpa [Space.lat])))) b) k),
      le_trans (𝓢.w.mono (fun z => ?_) (bdd_len_of_le (M := lat ⊤) (fun _ => twist_le _ (le_max_right ..)) _) b) k⟩
    all_goals simp [Frames.miss, Space.vanish, Space.lat, vanish_apply]
  obtain ⟨D, -, -, eq, -⟩ := exp ∅ countable_empty
  obtain ⟨A, A0, dim⟩ := (pad s).dimLe a b x
  rw [← eq] at exp dim
  have bal {a b} (pa : 0 < a) (pb : 0 < b) := 𝓡.eventually_mul A0 A0 pa pb (fun Y κ => Y.BalancedAt 𝓢.w H ξ (A * A * κ))
    (𝓡.balanced (add_pos A0 pa) (add_pos A0 pb) H0 x (mul_pos A0 A0) (by gcongr <;> linarith))
  filter_upwards [self_mem_nhdsWithin] with ζ z
  obtain ⟨C, c, -, ⟨h₁, h₂, h₃⟩, -⟩ := 𝓡.exists_sees A0 A0 ((bal pa pb).and ((bal z z).and
    (𝓡.eventually_mul A0 A0 pa pb (fun Y κ => DimLe 𝓢 ξ (A * A * κ) (D.toSample₂ * Y)) dim))) countable_empty
  filter_upwards [h₁, h₃, eventually_valid] with X h₁ h₃ v
  filter_upwards [h₂, eventually_valid] with T h₂ w
  exact keeps_of_balanced v w c.1 (.refl _) (.inl rfl) (fun z => k _) exp h₃ h₁ h₂ o (by linarith) H0 (mul_pos A0 A0) x.le

end RankTwoForms.Heights.ExactFrameFilter
