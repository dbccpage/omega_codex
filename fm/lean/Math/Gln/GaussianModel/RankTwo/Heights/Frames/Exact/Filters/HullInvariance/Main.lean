import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.HullInvariance.Points
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.HullInvariance.GaussMultiplicities
import Gln.GaussianModel.RankTwo.Heights.Frames.Minimiser

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter.Raw
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology Heights.Complete Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓡 : Raw 𝓢) {a b t A ε θ η : ℝ}

theorem exists_flat (pa : 0 < A) (p : 0 < θ) (e : 0 < η) : ∀ᶠ ζ in 𝓝[>] 0, ∃ᶠ F in 𝓡.frames A A, ∃ C, F.toSample₂.Iso C ∧
    ∀ᶠ T in 𝓡.frames ζ ζ, (C * T.toSample₂).BalancedAt 𝓢.g θ η (A * A * T.κ) := by
  obtain ⟨L, L0, h⟩ := 𝓡.balanced_gauss (half_pos e)
  specialize h A pa _ le_rfl
  have q := mul_pos L0 pa
  generalize L * A = Θ at h q
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (mul_pos p (half_pos e)) (2 * Θ + θ + 1)
  let S := {d | d ≤ η / 2 ∧ ∀ᶠ F in 𝓡.frames A A, F.toSample₂.BalancedAt 𝓢.g Θ d (A * A * F.κ)}
  have bdd : BddBelow S := ⟨0, fun d h => by
    obtain ⟨F, f, -, h, -⟩ := 𝓡.exists_sees pa pa h.2 countable_empty
    have := f.κ_pos; have := f.rank_pos
    exact nonneg_of_mul_nonneg_left (b := Θ * (A * A * F.κ) * F.rank) (((Weight.lengthDeficit_nonneg ..).trans ((f.balancedAt_iff q).1 h)).trans_eq (by ring))
      (by positivity)⟩
  obtain ⟨d, ⟨le, all⟩, near⟩ := exists_lt_of_csInf_lt (s := S) ⟨_, le_rfl, h⟩ (lt_add_of_pos_right _ δ0)
  have top := not_eventually.1 fun h => (sub_lt_iff_lt_add.2 near).not_ge (csInf_le bdd ⟨by linarith, h⟩)
  filter_upwards [𝓡.eventually_base pa pa (fun Y κ => Y.BalancedAt 𝓢.g Θ d (A * A * κ)) all,
    𝓡.spans pa pa (add_pos q p) δ0 (mul_pos δ0 (mul_pos pa pa))] with ζ all spans
  refine (top.and_eventually (all.and (spans.and eventually_valid))).mono fun F ⟨top, all, spans, f⟩ => ?_
  have := f.κ_pos
  have top := mt (f.balancedAt_of_le_len (p := q) (l := by positivity)) top
  push Not at top
  obtain ⟨J, i, o, w, gain⟩ := top
  obtain ⟨C, U, iso, u, bal⟩ := f.exists_iso i ⟨Θ, w⟩
  refine ⟨C, iso, ((Complete.eventually_all (all.and spans)).and eventually_valid).mono fun T ⟨h, t⟩ => ?_⟩
  obtain ⟨N, n, off, eq⟩ := exists_copy_iso t.1 (.refl _) (f.countable.union u)
  have d₁ := (disjoint_union_left.1 off).1; have pos := t.κ_pos
  obtain ⟨all, spans⟩ := h ⟨N, T.κ⟩ (Prod.ext eq rfl) ⟨n, pos⟩
  obtain ⟨R, r, s⟩ := spans d₁
  dsimp only at all r s
  rw [show A * A * T.κ = T.κ / F.κ * (A * A * F.κ) by field_simp] at all r ⊢; rw [mul_assoc δ] at s
  exact eq ▸ bal N n off _ _ _ _ (s.balanced (r _ (.inr rfl)) f.1 n d₁ i w o gain.le (Space.toSample_mul f.1 n d₁ ▸ all) (by nlinarith))

theorem gauss (units : 𝓡.HasUnits) {V : Space K P} (k : ℝ) (pa : 0 < a) (pb : 0 < b) (o : t ∈ Ioo 0 1) (e : 0 < ε) (v : V.Valid) (pad : 𝓡.Pad V.toSample₂) :
    ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ X in copies (𝓡.late a b), ∀ᶠ T in copies (𝓡.late ζ ζ), Disjoint V.sites X.sites → T.Keeps (V • X) 𝓢.g (fun _ => k) t ε := by
  obtain ⟨H, p, l⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop k)).exists
  obtain ⟨τ, τ0, small⟩ := exists_pos_mul_lt e (91 * H)
  obtain ⟨A, A0, dim⟩ := pad.dimLe (ξ := τ + 12 * τ) a b (by positivity)
  obtain ⟨c, c0, thick⟩ := units.thick pa pb p τ0
  filter_upwards [𝓡.exists_flat A0 p τ0, 𝓡.spans pa pb p τ0 (e := 9 * τ ^ 2 * H * c) (by positivity), self_mem_nhdsWithin] with ζ h spans z
  obtain ⟨F, ⟨C, iso, flat⟩, f, dim⟩ := (h.and_eventually (eventually_valid.and
    (𝓡.eventually_mul A0 A0 pa pb (fun Y κ => DimLe 𝓢 _ (A * A * κ) (V.toSample₂ * Y)) dim))).exists
  filter_upwards [spans, thick, dim, eventually_valid] with X spans thick dim x
  have := x.κ_pos
  have bal : (C * X.toSample₂).BalancedAt 𝓢.g H (τ + 12 * τ) (A * A * X.κ) := by
    obtain ⟨T, t, d, ⟨spans, flat⟩, -⟩ := 𝓡.exists_sees z z (spans.and flat) x.countable
    obtain ⟨⟨R, r, s⟩, N, n, d', rfl⟩ := And.intro (spans d) (exists_copy_iso f.1 iso (x.countable.union t.countable))
    obtain ⟨d₁, d₂⟩ := disjoint_union_left.1 d'
    have := t.κ_pos
    rw [mul_comm N.toSample₂, ← Space.toSample_mul x.1 n d₁]; rw [mul_assoc _ c] at s
    refine s.balancedAt x.1 t.1 d (r _ (.inr rfl)) thick le_rfl n d' ?_
    rw [Space.toSample_mul t.1 n d₂, mul_comm T.toSample₂]; convert flat using 1; field_simp
  filter_upwards [flat, eventually_valid] with T flat y d
  have eq : C * (V • X).toSample₂ = C * X.toSample₂ * V.toSample₂ := by rw [toSpace_smul, Space.toSample_mul v x.1 d]; ac_rfl
  refine keeps_of_balanced (D := 1) (e := 0) (ξ := τ + 12 * τ) (x.smul v d) y f.1 iso (.inr rfl) (fun _ => l) (fun U _ => ⟨1, .one, by simp, rfl, ?_⟩) (dim.iso ?_)
    (eq ▸ bal.mul (v.hasRank _) (q := v.rank_pos.le)) (flat.mono le_rfl (by linarith) p (mul_pos (mul_pos A0 A0) y.κ_pos).le) o (by linarith) p (mul_pos A0 A0) (by positivity)
  · refine ⟨twist (max k 0) (1 : Space K P).lat, twist_le _ (by simp), by within, by simp, ?_, (𝓢.g.congr fun _ => len_of_le le_sup_left).trans_le (by simp)⟩
    rw [Space.share, 𝓢.g.lenShare_eq_zero fun _ => twist_le_vanish le_rfl, zero_div]
  · rw [eq, Space.samp_one_eq_one, one_mul, mul_comm V.toSample₂]; gcongr

end RankTwoForms.Heights.ExactFrameFilter.Raw
