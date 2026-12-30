import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.ExactPairContact
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.ReductionToExactPairs

namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {R : S.Laws} {T : Frame Ω G P} {ψ : Profile G}

namespace Var
variable (m : T ∈ v.frames) (fit : R.Fits T ψ)
include m fit

theorem eventually_of_share (Q : ℝ → (ℝ → Ω.Sub Unit → Ω.Sub Unit → ℝ) → Prop)
    (h : ∀ p : v.Pair, p.Shares T ψ → ∀ {I : Type} (l : Filter I) (c : I → ℝ) (f : I → ℝ → _ → _ → ℝ), Tendsto c l (𝓝 0) →
      (∀ s > 0, ∀ X ∈ v.regular, ∀ Y ∈ v.regular, Tendsto (f · s X Y) l (𝓝 (excMod s (p.x X) (p.y Y)))) → ∀ᶠ t in l, Q (c t) (f t)) :
    ∃ c > 0, ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : Ω.Sub Unit → L.Sub Unit), v.IsPair t x y → ∀ θ > 0,
      excMod θ (x (T.K v.pt ψ)) (y (T.K v.pt ψ)) ≤ T.unit * ψ.area / 2 → Q c fun s X Y => excMod (s * θ) (x X) (y Y) := by
  have r := regular_K m (fit.fits m)
  obtain ⟨t, k⟩ := eventually_of_exact (v := v) (fun t f => f 1 (T.K v.pt ψ) (T.K v.pt ψ) ≤ T.unit * ψ.area / 2 → Q (1 / (t.2 + 1)) f) fun p l _ f z k => by
    by_cases s : p.Shares T ψ
    · exact (h p s l _ f z k).mono fun _ q _ => q
    · exact ((k 1 one_pos _ r _ r).eventually_const_lt (not_le.1 s)).mono fun _ a b => (a.not_ge b).elim
  exact ⟨1 / (t.2 + 1), by positivity, k.mono fun _ k L _ _ x y p θ q e => k L x y p θ q (by simpa)⟩

theorem free_of_exact {O : Set G} (c : IsCompact O) (h : ∀ p : v.Pair, ∀ u ∈ O, ¬red (p.x (T.K v.pt ψ)) ≤ red (p.x (T.K (u • v.pt) ψ))) :
    ∃ δ > 0, ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x : Ω.Sub Unit → L.Sub Unit), v.IsValue x → v.Keeps t x →
      ∀ u ∈ O, δ ≤ exc (red (x (T.K v.pt ψ))) (red (x (T.K (u • v.pt) ψ))) := by
  have r := regular_K m (fit.fits m); have r' := regular_K_smul m (fit.fits m)
  let K (u : G) := T.K (u • v.pt) ψ
  obtain ⟨t, k⟩ := eventually_of_exact (v := v) (fun t f => (∀ u, f 1 (K u) (K u) = 0) →
      (∀ u w, f 1 (T.K v.pt ψ) (K u) ≤ f 1 (T.K v.pt ψ) (K w) + dist (K w) (K u)) → ∀ u ∈ O, 1 / (t.2 + 1) ≤ f 1 (T.K v.pt ψ) (K u)) fun p l _ f z k => by
    suffices ∀ᶠ q in l ×ˢ 𝓝ˢ O, ∃ u, 1 / (q.1.2 + 1) + f q.1 1 (K u) (K u) + dist (K q.2) (K u) < f q.1 1 (T.K v.pt ψ) (K u) ∨ 0 < f q.1 1 (K u) (K u) from
      this.curry.mono fun t h a b w i => by obtain ⟨u, e | e⟩ := h.self_of_nhdsSet w i <;> linarith [a u, b u w]
    refine c.mem_prod_nhdsSet_of_forall fun u i => ?_
    have same := (k 1 one_pos _ (r' u) _ (r' u)).comp (tendsto_fst (g := 𝓝 u))
    obtain e | e := (excMod_nonneg (θ := 1) (p.x (K u)) (p.y (K u))).lt_or_eq
    · exact (same.eventually_const_lt e).mono fun _ a => ⟨u, .inr a⟩
    refine ((((z.comp tendsto_fst).add same).add (tendsto_iff_dist_tendsto_zero.1 (((T.continuous_K_smul v.pt ψ).tendsto u).comp tendsto_snd))).eventually_lt
      ((k 1 one_pos _ r _ (r' u)).comp tendsto_fst) ?_).mono fun _ a => ⟨u, .inl a⟩
    have := ((exc_nonneg ..).lt_of_ne' (mt excess_eq_zero₂.1 (h p u i))).trans_le
      ((red_le_excMod (θ := 1) _ _).trans (excMod_triangle _ (p.y (K u)) _))
    linarith [excMod_swap (θ := 1) (p.x (K u)) (p.y (K u)), p.left.rk_eq (r' u), p.right.rk_eq (r' u)]
  refine ⟨1 / (t.2 + 1), by positivity, k.mono fun _ k L _ _ x a b u i =>
    ge_of_tendsto (tendsto_excMod_zero ..) (eventually_nhdsWithin_of_forall fun θ (q : 0 < θ) => ?_)⟩
  specialize k L x x ⟨a, a, fun _ => rfl, b⟩ θ q
  simp only [one_mul] at k
  exact k (by simp) (fun u w => (excMod_le_add _ _ (x (T.K v.pt ψ)) (x (K w))).trans (by simpa using (a.excess_value_le_of_regular (r' w) (r' u)).trans (excess_le_dist₂ ..))) u i

theorem contacts [IsRich Ω] {V : Set G} (n : ψ ≠ 0) (inner : V ⊆ R.V) (small : (tsupport ψ)⁻¹ * tsupport ψ ⊆ R.V)
    (moved : ∀ u ∈ V, tsupport (ψ.about u) ⊆ R.V ∧ (tsupport (ψ.about u))⁻¹ * tsupport ψ ⊆ R.V) : v.Contacts V T ψ where
  free c l h := free_of_exact m fit c fun p u i => p.not_red_le m fit (moved u (l i)).1 (moved u (l i)).2 (h u i)
  gap {𝒳 ε} compact slim e := by
    have wide := (le_div_iff₀ (peak_pos.2 n)).2 fit.wide
    replace slim : 𝒳 ⊆ v.slim R.V (T.width / ψ.peak) := fun X i => let ⟨T, m, g, A, s, k⟩ := slim i; ⟨T, m, g, A, s.trans inner, k⟩
    have r : 𝒳 ⊆ v.regular := fun X i => let ⟨T, m, g, A, s, w, k⟩ := slim i
      k ▸ regular_K_smul m (Laws.Fits.fits ⟨s, (mul_le_mul_of_nonneg_right wide A.peak_nonneg).trans w⟩ m) g
    obtain ⟨N, sub, finite, cover⟩ := compact.finite_cover_balls (half_pos e)
    obtain ⟨c, pos, k⟩ := eventually_of_share m fit (fun c f => ∃ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, ∃ s ≥ c, ∀ X ∈ N, f s (v.act u X) X ≤ ε / 2)
      fun p s _ l c f z k => by
        obtain ⟨u, i, touch⟩ := Pair.exists_touches m fit n small s
        obtain ⟨s, a, q⟩ := ((finite.eventually_all.2 fun X j => (tendsto_excMod_zero (p.x (v.act u X)) (p.y X)).eventually_lt_const
          ((excess_eq_zero₂.2 (touch.red_act_le wide (slim (sub j)))).trans_lt (half_pos e))).and self_mem_nhdsWithin).exists
        filter_upwards [z.eventually_le_const q, finite.eventually_all.2 fun X j =>
          (k s q _ (regular_act u (r (sub j))) _ (r (sub j))).eventually_le_const (a X j)] with t a b using ⟨u, i, s, a, b⟩
    refine ⟨c, pos, k.mono fun _ k L _ _ x y p θ q s => ?_⟩
    obtain ⟨u, i, s, l, k⟩ := k L x y p θ q s
    refine ⟨u, i, fun X a => ?_⟩
    obtain ⟨Y, b, d : exc X Y + exc Y X < ε / 2⟩ := Set.mem_iUnion₂.1 (cover a)
    linarith [excMod_le_add (θ := c * θ) (x (v.act u X)) (y X) (x (v.act u Y)) (y Y), (p.left.act u).excess_value_le_of_regular (r a) (r (sub b)), p.right.excess_value_le_of_regular (r (sub b)) (r a),
      (excMod_mono _ _ (mul_le_mul_of_nonneg_right l q.le)).trans (k Y b)]
  double {ε} e := by
    obtain ⟨η, pos, W, w, near⟩ := Pair.exists_near v R n (half_pos e)
    filter_upwards [(tendsto_id.atTop_mul_const pos).eventually (Pair.exists_double m fit n small w), eventually_gt_atTop 0] with s h q T' m' wide δ d
    have fit' : R.Fits T' (s • ψ) := ⟨(tsupport_smul_subset s ψ).trans fit.small, by
      rw [peak_smul, max_eq_left q.le]; linarith [mul_le_mul_of_nonneg_left fit.wide q.le]⟩
    obtain ⟨-, -, k⟩ := eventually_of_share m fit (fun _ f => ∃ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, (∃ c > 0, f c (T.K (u • v.pt) ψ) (T.K v.pt ψ) ≤ δ) ∧
        f 2 (T'.K (u • v.pt) (s • ψ)) (T'.K v.pt (s • ψ)) ≤ ε * (T'.unit * (s • ψ).area)) fun p share _ l _ f _ k => by
      obtain ⟨u, i, touch⟩ := Pair.exists_touches m fit n small share
      obtain ⟨χ, a, b, z⟩ := h p share u (small i) touch
      have x := (near s q T' m' fit' z two_pos a b).trans_lt (mul_lt_mul_of_pos_right (half_lt_self e)
        (mul_pos T'.unit_pos (by have := area_pos.2 n; rw [area_smul]; positivity)))
      have y := excess_eq_zero₂.2 ((touch.translate 1).red_le m fit)
      simp only [v.act_K _ m, v.act_K _ m', one_smul, one_mul] at x y
      obtain ⟨c, y, o⟩ := (((tendsto_excMod_zero _ _).eventually_lt_const (y.trans_lt d)).and self_mem_nhdsWithin).exists
      filter_upwards [(k c o _ (regular_K_smul m (fit.fits m) u) _ (regular_K m (fit.fits m))).eventually_le_const y,
        (k 2 two_pos _ (regular_K_smul m' (fit'.fits m') u) _ (regular_K m' (fit'.fits m'))).eventually_le_const x] with t a b using ⟨u, i, ⟨c, o, a⟩, b⟩
    exact k.mono fun _ k L _ _ x y p θ q s => let ⟨u, i, ⟨c, o, a⟩, b⟩ := k L x y p θ q s; ⟨u, i, (red_le_excMod _ _ (mul_pos o q)).trans a, b⟩

end Var

theorem Ideals.hasContacts [IsRich Ω] (h : S.Ideals) (v : S.Var) : v.HasContacts := by
  obtain ⟨R⟩ := h.nonempty_laws
  obtain ⟨U, n, u⟩ := exists_nhds_one_split4 R.nhds
  have one := mem_of_mem_nhds n
  have inner : U ∩ U⁻¹ ⊆ R.V := fun _ a => by simpa using u a.1 one one one
  refine ⟨U ∩ U⁻¹, inter_mem n (inv_mem_nhds_one G n), fun ψ z s => ⟨9 * R.C * ψ.peak, fun T m w => ?_⟩⟩
  have moved : ∀ g ∈ U ∩ U⁻¹, tsupport (ψ.about g) ⊆ R.V ∧ (tsupport (ψ.about g))⁻¹ * tsupport ψ ⊆ R.V := fun g i => by
    rw [tsupport_about_eq, Set.mul_subset_iff]
    exact ⟨fun x a => by simpa using u (s a).1 i.1 one one, fun x a y b => by simpa using u i.2 (s a).2 (s b).1 one⟩
  exact Var.contacts m ⟨s.trans inner, w⟩ z inner (by simpa using (moved 1 (by simpa)).2) moved

end SteinbergRankThree.Surface
