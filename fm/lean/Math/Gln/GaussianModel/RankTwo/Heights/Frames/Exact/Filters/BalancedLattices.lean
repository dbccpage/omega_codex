import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.FlatRectangles
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.FlatFibreLattices

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X Y T : Samp K Q.P} {a b : Fin 2 → ℝ} {θ ε ξ κ H : ℝ} {y y' : Fin 2 → ℝ}

theorem Absorbs.iso {t} (h : Absorbs 𝓢 y ξ t X κ) (i : X.Iso Y) : Absorbs 𝓢 y ξ t Y κ :=
  ⟨h.isAlg.iso i, h.pos, fun m o l p => by rw [← (i.mul_right _).hull_eq _ (mul_nonneg p h.pos.le), ← i.rank_eq]; exact h.hull m o l p⟩

theorem Adds.iso (h : Adds 𝓢 y y' ε X) (i : X.Iso Y) : Adds 𝓢 y y' ε Y := fun t => (h t).imp fun _ h _ _ _ k => (h k).iso (i.mul_right _)

theorem Rebases.cutsTo {N N' : Space K Q.P} {R U V g Z J} {B : Q.P → K.Sub Unit} [HasLim B] {t η : ℝ} (h : Rebases θ N N' R) (s : Copies U V g) (i : N'.sites ⊆ U)
    (z : On U Z) (b : ∀ z, On V (B z)) (j : On (U ∪ V) J) (l : J ≤ N.source) (e : 𝓢.w.share (fun z => N.kernel z ⊔ B z) J ≤ η) :
    (sampledSystem₂ (red (R.relImage Z)) fun z => red (N'.kernel z)).CutsTo 𝓢.w (sampledSystem₂ ⊤ fun z => red (B z)) t η
      (sampledSystem₂ (red (R.relImage (cut g J (.range ⌈t⌉₊) Z))) fun z => red (N'.kernel z)) 1 := by
  have := h.valid'.hasLim
  have r := On.mono h.on_sites i
  refine cutsTo_top s (red.on (Class.relImage _ r z)) (fun z => red.on (On.mono (h.valid'.kernel_on z) i)) (fun z => red.on (b z))
    (red.on (Class.relImage _ (On.inl r) j)) (Nat.le_ceil t) (le_trans (𝓢.w.mono fun z => ?_) e) (le_cut_iff.2 ⟨red.mono (by grw [cut_le]), fun k m => ?_⟩)
  · have k := Points.Balance.relImage_sup_indep h.graph (On.compl r s.disjoint.symm)
      (On.compl (On.mono (h.valid.kernel_on z) (h.sites.trans i)) s.disjoint.symm) (b z)
    dsimp only
    rw [← red.map_sup_of_indep (show Indep (N'.kernel z) (B z) by sites [h.valid'.kernel_on z, b z, s.disjoint])]
    grw [red.excess_spec_le, ← h.graph.excess_relImage l bot_le, k, h.kernel, inf_le_right]
  · rw [Moves.act_eq_perm, ← red.map_perm, Hom.map_relImage, On.fixed r (s.fix k)]
    exact red.mono (by gcongr; exact cut_le_act m)

theorem Rebases.exists_cut {N N' : Space K Q.P} {R U V V' g g'} {B B' : Q.P → K.Sub Unit} [HasLim B] [HasLim B'] {x v v' a b μ C γ d : ℝ}
    (r : Rebases d N N' R) (gen : IsRect 𝓢.w N.toSample₂ (sampledSystem₂ ⊤ B) (sampledSystem₂ ⊤ B') x v v' a b μ C ε γ)
    (fib : IsRect 𝓢.w (N'.toSample₂.map red) ((sampledSystem₂ ⊤ B).map red) ((sampledSystem₂ ⊤ B').map red) x v v' a b μ C ε γ) (t : 0 < θ) (t1 : θ ≤ 1) (p : 0 < H)
    (o : ∀ z, On V (B z)) (o' : ∀ z, On V' (B' z)) (s : Copies N'.sites V g) (s' : Copies (N'.sites ∪ U) V' g') (u : ∀ k, g k '' V ⊆ U) :
    ∃ J ≤ N.source, ∃ J' ≤ N.source, On (N.sites ∪ V) J ∧ On (N.sites ∪ U ∪ V') J' ∧ 𝓢.w.share (fun z => N.kernel z ⊔ B z) J ≤ γ * (x * v) ∧
      𝓢.w.share (fun z => N.kernel z ⊔ B' z) J' ≤ γ * (x * v') ∧ H * ((1 - 19 * γ / θ ^ 2) * x) ≤
        𝓢.w.lenShare (N.vanish fun _ => H + d) (lat (cut g' J' (.range ⌈(1 - θ) * b⌉₊) (cut g J (.range ⌈(1 - θ) * a⌉₊) N.source))) := by
  have := r.valid.hasLim; have := r.valid'.hasLim
  have n := r.valid.source_on
  have sub := Set.union_subset_union_left U r.sites
  obtain ⟨_, _, _, -⟩ := gen.pos
  rw [Space.toSample₂, Samp.map_sampled_of_le _ fun z => r.kernel z ▸ r.graph.relImage_le, Samp.map_sampled_of_le _ fun _ => le_top,
    Samp.map_sampled_of_le _ fun _ => le_top, show red (⊤ : K.Sub Unit) = ⊤ by simp, ← r.graph.relImage_source] at fib
  obtain ⟨J, i, J', i', j, j', e, e', size⟩ := gen.exists_cut t t1 n r.valid.kernel_on o o' (s.mono r.sites le_rfl) (s'.mono sub le_rfl) u
  have j₁ := On.mono j (Set.union_subset_union_left _ r.sites)
  have key := fib.generates t t1 (r.cutsTo s le_rfl (On.mono n r.sites) o j₁ i e)
    (r.cutsTo s' Set.subset_union_left (on_cut_of s (On.inl (On.mono n r.sites)) j₁ u _) o' (On.mono j' (Set.union_subset_union_left _ sub)) i' e')
    (by rwa [Samp.size_sampled, Samp.size_sampled, red.rk_eq, red.rk_eq, r.rk_eq le_rfl, r.rk_eq (cut_le.trans cut_le)])
  refine ⟨J, i, J', i', j, j', by grw [e, gen.le 2 6, gen.small], by grw [e', gen.le 4 6, gen.small], ?_⟩
  grw [key, Samp.mean_rank_sampled, r.le_share (cut_le.trans cut_le) p]

namespace Ready
variable (R : Ready 𝓢) (p : ∀ i, 0 < a i) {P : Samp K Q.P × ℝ → Prop}
include R p

theorem rebases (h : ∀ᶠ Y in flats 𝓢 a, P Y) (t : 0 < θ) : ∀ᶠ X in late 𝓢 a, ∀ {N : Space K Q.P} {U}, N.Valid → N.toSample₂ = X.1 → U.Countable →
    Disjoint U N.sites → ∃ N' R, Rebases θ N N' R ∧ Disjoint U N'.sites ∧ P (N'.toSample₂, X.2) := by
  let l := (late 𝓢 a).comap Prod.fst ⊓
    𝓟 {x : _ × Samp K Q.P | x.1.1.Iso x.2 ∧ x.1.1.hullAt 𝓢.w θ (a 0 * a 1 * x.1.2) ≤ (x.2.map red).hull 𝓢.w (a 0 * a 1 * x.1.2)}
  have k {P P' : _ → Prop} (h : ∀ᶠ X in late 𝓢 a, P X) (k : ∀ x, P x.1 → _ → P' x) : ∀ᶠ x in l, P' x := eventually_inf_principal.2 ((h.comap _).mono k)
  have : Tendsto (fun x => (x.2, x.1.2)) l (flats 𝓢 a) := tendsto_flats.2
    ⟨tendsto_pads.2 fun _ _ e t h => k (frameFilter_le_pads (eventually_absorbs t e h)) fun _ h i => Absorbs.iso h i.1,
      ExactFrameFilter.tendsto_under.2 ⟨k (tendsto_fst_under.eventually eventually_isAlg) fun _ h i => h.iso i.1,
        fun _ _ _ e h => k (tendsto_fst_under.eventually (eventually_adds e h)) fun _ h i => h.iso i.1⟩,
      fun _ e => k (eventually_balanced t e) fun _ h i => by rw [IsFlat, ← i.1.rank_eq]; exact h.trans i.2⟩
  filter_upwards [eventually_comap.1 (eventually_inf_principal.1 (this.eventually h)), frameFilter_le_pads eventually_pos] with X h ⟨x, z⟩ N U n e u d
  obtain ⟨N', _, r, d, flat⟩ := exists_rebases n (e ▸ x.steady R.steady) u d t (mul_pos (mul_pos (p 0) (p 1)) z).le
  exact ⟨N', _, r, d, h (X, _) rfl ⟨e ▸ r.iso, e ▸ flat⟩⟩

theorem exists_flat (h : ∀ᶠ Y in flats 𝓢 a, P Y) (t : 0 < θ) (e : 0 < ε) : ∀ᶠ X in late 𝓢 a, ∃ Y, P (Y, X.2) ∧
    ∀ {Z γ μ}, (Y * Z).BalancedAt 𝓢.w (θ / 2) γ μ → 0 ≤ γ → 0 ≤ μ → (X.1 * Z).BalancedAt 𝓢.w θ (γ + ε) μ := of_small <| by
  filter_upwards [small id (θ / 2) (half_pos t), small id (ε * θ) (mul_pos e t)] with d (l : d < _) (l' : d < _) z
  filter_upwards [R.rebases p h z, frameFilter_le_pads eventually_pos] with X h ⟨x, _⟩
  obtain ⟨N, n, o, -, eq⟩ := Space.exists_off x.rank x.pos Set.countable_empty
  obtain ⟨N', _, r, -, h⟩ := h n eq Set.countable_empty o
  refine ⟨_, h, fun {Z γ μ} b g m => le_of_mul_le_mul_left ?_ t⟩
  have pos : 0 < θ - d := by linarith
  have k := r.hullAt_le (w := 𝓢.w) (Z := Z) pos z.le m
  replace b := b.mono (θ' := θ - d) (by linarith) le_rfl
  rw [Samp.BalancedAt, ← (r.iso.mul_right Z).rank_eq, eq] at b
  rw [sub_add_cancel, eq] at k
  have := (X.1 * Z).mean_rank_nonneg 𝓢.w
  linear_combination k + (θ - d) * b + μ * 𝓢.w (X.1 * Z).rank * (l'.le + d * g)

theorem mul (q : ∀ i, 0 < b i) : Tendsto (fun p => (p.1.1 * p.2.1, p.2.2)) ((late 𝓢 a).curry (late 𝓢 b)) (late 𝓢 (a + b)) := by
  refine tendsto_limitFilter_iff.2 ⟨fun s m => tendsto_fst_under.eventually ((eventually_curry_iff.1 ((tendsto_mul_pads (q · |>.le)).eventually_mem m)).mono fun _ h => frameFilter_le_pads h),
    ((tendsto_mul_under (q · |>.le)).comp (tendsto_fst_under.prodMap tendsto_fst_under)).mono_left curry_le_prod, fun θ t ε e => eventually_curry_iff.2 ?_⟩
  have z : 0 < ε / 3 := by positivity
  obtain ⟨𝒴, m, h⟩ := R.le_hull_mul p q 0 z
  filter_upwards [R.exists_flat p (h.and (flats_le_pads eventually_pos)) t z] with X ⟨Y, ⟨h, y, _⟩, k⟩
  filter_upwards [R.exists_flat q (P := (· ∈ 𝒴)) m (half_pos t) z, frameFilter_le_pads eventually_pos] with X' ⟨Y', m, k'⟩ ⟨_, _⟩
  have pos : 0 ≤ (a 0 + b 0) * (a 1 + b 1) * X'.2 := by have := p 0; have := p 1; have := q 0; have := q 1; positivity
  have : IsFlat 𝓢 (ε / 3) ((a 0 + b 0) * (a 1 + b 1) * X'.2) (Y' * Y) := by
    rw [IsFlat, mul_comm Y', y.mean_mul]; simpa using h _ m _ (.refl _) (by simp)
  exact add_thirds ε ▸ k (mul_comm X'.1 Y ▸ k' (this.balancedAt (by positivity) pos) z.le pos) (by positivity) pos

theorem cuts (h : 0 < H) (e : 0 < ε) : ∀ᶠ V in cuttingBlockFilter 𝓢 0, ∀ᶠ V' in cuttingBlockFilter 𝓢 1, ∀ᶠ X in late 𝓢 a,
    Cuttable 𝓢 ![V, V'] (fun i => (1 - ε) * a i) H ε X.1 := of_small <| by
  obtain ⟨θ, t, t1, le⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ ε := ⟨min 1 ε, by positivity, by simp⟩
  filter_upwards [small (4 * ·) 1 (by simp), small (4 * ·) ε, small id H h, small (fun γ => (1 - ε) * H - (H - γ) * (1 - 19 * (4 * γ) / θ ^ 2)) 0 (by simp [h, e])]
    with γ g1 ge (lt : γ < H) near z
  refine (R.hasSides p z g1.le).mono fun V k => k.mono fun V' k => (R.rebases p k z).mono fun X k N M g n U v eq m u sub s s' => ?_
  have c (i) := (m i).1.countable.union (Set.countable_iUnion fun k => (m i).1.countable.image (g i k))
  have d {T U : Set Site} {g : ℕ → _} (s : Spare T U g) : Disjoint (U ∪ ⋃ k, g k '' U) T := by simp [s.disjoint.symm, (s.shared _).symm]
  obtain ⟨N', Γ, r, d, sides⟩ := k v eq ((c 0).union (c 1)) ((d s).union_left ((d s').mono_right Set.subset_union_left))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
  have gen := sides.isRect (.generic r.iso)
  have fib := sides.isRect .fibre
  have (i : Fin 2) := (m i).1.hasLim; have := v.rank_pos
  have top (i) (h : (![V, V'] i).1.size = 1) : (![V, V'] i).1 = sampledSystem₂ ⊤ (M i).kernel := by
    rw [← (m i).2.1, Space.toSample₂] at h ⊢; rw [eq_of_le_of_rk_le (le_top (a := (M i).source)) (by simpa using h.ge)]
  have rank (i) : 𝓢.w (![V, V'] i).1.rank = (M i).rank := by rw [← (m i).2.1, (m i).1.rank_toSample]; simp
  have count (i) (_ : 0 < (![V, V'] i).2) : n i ≤ ⌈(1 - θ) * ((1 + γ) * a i / ((M i).rank * (![V, V'] i).2))⌉₊ := by
    have := (m i).1.rank_pos; have := p i; have := sub_nonneg.2 t1
    refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact (m i).2.2.trans (by dsimp only; gcongr; nlinarith)
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at top rank count
  have x : 𝓢.w N'.toSample₂.rank = N.rank := by rw [← r.iso.rank_eq, v.rank_toSample]; simp
  simp only [MonoidHom.id_apply, MonoidHom.coe_mk, OneHom.coe_mk, rank, x] at gen fib
  rw [top.1 gen.size.1, top.2 gen.size.2] at fib gen
  obtain ⟨J, i, J', i', j, j', e, e', k⟩ := r.exists_cut gen fib t t1 (sub_pos.2 lt) (m 0).1.kernel_on (m 1).1.kernel_on
    (s.of_disjoint d.1.1.symm (d.1.2 · |>.symm)).toCopies (s'.of_disjoint (d.2.1.symm.union_left (s'.disjoint.mono_left Set.subset_union_right))
      fun k => (d.2.2 k).symm.union_left ((s'.shared k).mono_left Set.subset_union_right)).toCopies sub
  refine ⟨![J, J'], j, j', Fin.forall_fin_two.2 ⟨⟨i, e.trans ?_⟩, i', e'.trans ?_⟩, ?_⟩
  iterate 2 exact mul_le_mul_of_nonneg_right ge.le (mul_pos v.rank_pos (m _).1.rank_pos).le
  rw [sub_add_cancel, v.lenShare_eq, ← mul_assoc, mul_comm N.rank] at k
  exact (sub_neg.1 near).le.trans <| (le_of_mul_le_mul_right k v.rank_pos).trans <| v.share_mono _
    (lat_mono (cut_mono le_rfl (Finset.range_mono (count.2 sides.pos.2.1)) (cut_mono le_rfl (Finset.range_mono (count.1 sides.pos.1)) le_rfl)))
    (fun _ => le_rfl) (.of_le (lat_mono (cut_le.trans cut_le)))

omit p in
theorem exactFrameFilterProperties_of_flat : ExactFrameFilterProperties 𝓢 where
  fits := R.fits
  knives_neBot := R.knives_neBot
  obeys p e := ((R.tame p e).filter_mono (flats_le_frameFilter p)).mono fun _ => (·.toObeys)
  cuts := R.cuts
  mul := R.mul
  mul_cuttingBlock i a θ ε p t e := by
    filter_upwards [R.flat_knife p (half_pos e) i, eventually_large i 0] with V h _
    filter_upwards [R.exists_flat p h t (half_pos e), frameFilter_le_pads eventually_pos] with X ⟨Y, h, k⟩ ⟨_, _⟩
    have := p i.rev
    exact add_halves ε ▸ k (h.balancedAt (half_pos t)) (by positivity) (by positivity)
  mul_cuttingBlocks {a θ ε} p t e := by
    filter_upwards [R.flat_cuttingBlockFilter p (half_pos e), eventually_large 0 0] with V h _
    filter_upwards [h, eventually_large 1 0] with V' h _
    filter_upwards [R.exists_flat p h t (half_pos e), frameFilter_le_pads eventually_pos] with X ⟨Y, ⟨h, _⟩, k⟩ ⟨_, _⟩
    rw [mul_assoc _ V.1] at h ⊢
    exact add_halves ε ▸ k (h.balancedAt (half_pos t)) (by positivity) (by positivity)

end Ready
end RankTwoForms.Heights.ExactFrameFilter
