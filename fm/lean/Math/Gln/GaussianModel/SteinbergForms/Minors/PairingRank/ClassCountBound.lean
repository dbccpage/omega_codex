import Gln.GaussianModel.SteinbergForms.Minors.PairingRank.PairingRankBound
import Gln.GaussianModel.SteinbergForms.Minors.PairingRank.RescalingLimits
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.StarFrame
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Basic
import Gln.GaussianModel.MaassForms.RemoteFields.Conjugates.Basic

noncomputable section
namespace SteinbergForms.Variety.Ground
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Minors

variable {Ω N K : Lin} [Tensor Ω] [Complete Ω] [Tensor N] [Complete N] [IsRich N] [Tensor K] [Complete K] [IsRich K] {G : DimGroup} {P Q : Type} [MulAction G P]
  [MulAction G Q] {S : Variety Ω G P} {F : S.Ground} {V : Variety N G Q} {e : G → ℝ} {r : ℕ} {c : Equiv.Perm (Fin (r + 1)) → ℝ}

variable (F) in
def narrow : Variety Ω G P :=
  have f {T ψ} (h : (Frames.mk F.frames S.bound S.nhd).Fits T ψ) : S.Fits T ψ := { h with mem := F.subset h.mem }
  have s {ι} [Fintype ι] {T L} {α : ι → _} (h : (Frames.mk F.frames S.bound S.nhd).IsStar T L α) : S.IsStar T L α :=
    { h with mem := F.subset h.mem, fits i := f (h.fits i) }
  ⟨⟨F.frames, S.bound, S.nhd⟩, S.one_le_bound, S.nhd_mem, S.compact_nhd, F.exists_frame, F.translate_mem, F.move_mem, fun a => S.exc_K (f a),
    fun a b => S.le_layer (f a) (f b), fun a b => S.le_D_sup_of_cover (f a) (f b),
    fun h => let ⟨δ, p, w, k⟩ := S.grids h; ⟨δ, p, w, fun t q T m => k t q T (F.subset m)⟩, fun m => S.connected (F.subset m), fun h => S.star_le (s h),
    fun v w α p q ε e => let ⟨n, β, a, b, k⟩ := S.lists v w α p q ε e; ⟨n, β, a, b, fun t q T L h => k t q T L (s h)⟩,
    fun v w ψ ε e => let ⟨n, A, B, i, k⟩ := S.boxed v w ψ ε e; ⟨n, A, B, i, fun t q T U a b => k t q T U (f a) (f b)⟩⟩

theorem Hom.like_of_smooth [V.Smooth] (f : F.Hom V.ground) (b : V.bound = S.bound) (n : V.nhd = S.nhd) : V.Like S := by
  let W := (f.image b.ge).narrow
  let i : V.Ext W.full := { Ext.refl V with
    bound_eq := rfl, nhd_eq := rfl
    mem {T} m := let ⟨U, k, w⟩ := F.exists_frame T.width_pos; ⟨_, ⟨U, k, rfl⟩, Modules.isCopy (S := V) (f.mem k) m (by simp [f.width_eq k, w])⟩ }
  exact (i.source_like.trans W.full_like).trans (Hom.target_like (F' := W.ground) { f with mem m := ⟨_, m, rfl⟩ } b n le_rfl)

variable [IsRich Ω] [S.Smooth] {j : PartialFieldEmb F.const K} {i : SitedFieldEmbedding K N}

omit [IsRich K] in
theorem eventually_euler_eq {ι κ : Type} [Fintype ι] [Fintype κ] {R : F.Over j} {T : Cycle.Stop Ω G P ι} {m X v}
    (b : (T.sheaf R.hom m (R.emb X)).IsBundle R.ground v) (π : ι → κ) :
    ∀ᶠ c in Cyc.faithful j, (T.sheaf c.R.hom m (c.R.emb (c.σ X))).euler c.R.X π = (T.sheaf R.hom m (R.emb X)).euler R.X π := by
  obtain ⟨w, reach⟩ := Sheaf.exists_reach G ι κ (Cyc.size G ι v)
  obtain ⟨t, pos, l, l'⟩ : ∃ t, 0 < t ∧ w ≤ t ∧ v ≤ t := ⟨max 1 (max w v), by simp⟩
  obtain ⟨n, a, sum⟩ := Cycle.exists_weights (κ × Fin 2) G.m t
  obtain ⟨U, u, o⟩ := exists_on X
  choose M f using fun k : Fin n => F.exists_isFresh (u.union T.countable) (w := fun (_ : κ) _ => t + k.1) fun _ _ => by positivity
  have off (k) := Set.disjoint_union_left.1 (f k).off
  have key {L : Lin} [Tensor L] [Complete L] {j : PartialFieldEmb F.const L} (R : F.Over j) {X} (b : (T.sheaf R.hom m (R.emb X)).IsBundle R.ground (Cyc.size G ι v))
      (o : ∀ k, On (M k).sitesᶜ X) (g) : letI Y := T.sheaf R.hom m (R.emb X); Y.euler R.X π g = ∑ k, a k * Y.number ((M k).map R.hom (f k).mem) π g := by
    rw [Sheaf.euler, ← sum _ (reach b π g).2]; refine Finset.sum_congr rfl fun k _ => ?_
    have e (i) : (((M k).map R.hom (f k).mem).frame i).width = fun _ => t + k.1 := by simp [R.hom.width_eq ((f k).mem i), (f k).width]
    rw [(reach b π g).1 _ (fun _ => R.ground.subset (R.hom.mem ((f k).mem _))) (fun i _ => by rw [e]; exact le_add_of_le_of_nonneg l k.1.cast_nonneg) (by
      rw [Tuple.map_sites]; exact ⟨fun i => (R.hom.sites_eq (m i)).trans_subset ((T.subset_sites i).trans (off k).2.subset_compl_right), R.emb.on (o k)⟩)]
    simp only [e, Pi.zero_apply, zero_add]
  replace o (k) := On.mono o (off k).1.subset_compl_right
  have same (k g) : ∀ᶠ c in Cyc.faithful j, (T.sheaf c.R.hom m (c.R.emb (c.σ X))).number ((M k).map c.R.hom (f k).mem) π g =
      (T.sheaf R.hom m (R.emb X)).number ((M k).map R.hom (f k).mem) π g := by
    have s := (Cyc.Match.tuple (R := R) T.toTuple m).inf (.tuple (M k) (f k).mem)
    have fits (i) := (R.fits_iff (m i)).1 (b.fits i)
    have mem (i) := F.translate_mem ((f k).mem (π i)) (g i)⁻¹
    have z := (s.inf ⟨X, rfl, .of_forall fun _ => rfl⟩).sup (Cyc.Match.finset (fun i => s.inf (.D (mem i) (m i)
      ((off k).2.symm.mono ((M k).subset_sites _) (T.subset_sites i)) ⟨F.subset (mem i), (fits i).small, (fits i).wide.trans fun a => by
        have := (b.within.width i a).2
        simp [R.hom.width_eq (m i), (f k).width] at this ⊢; linarith [k.1.cast_nonneg (α := ℝ)]⟩ (fits i))) .univ).2
    filter_upwards [s.rk_eq, (s.inf z).rk_eq] with c p q
    simp only [Hom.frame_translate _ ((f k).mem _)] at q
    simp only [Sheaf.number, excess_eq_rank_sub_rank_inf₂, Tuple.map_unit]; exact congr(($p - $q) / _)
  obtain ⟨D, count, dense⟩ := TopologicalSpace.exists_countable_dense (ι → G)
  filter_upwards [Cyc.eventually_isBundle b, Filter.eventually_all.2 fun k =>
    (Cyc.eventually_keeps (M k).countable (o k)).and ((eventually_countable_ball count).2 fun g _ => same k g)] with c p q
  exact (p.continuous_euler π).ext_on dense (b.continuous_euler π) fun g d => by
    simp only [key c.R p (q · |>.1.2.1), key R (b.mono (.refl _) Cyc.le_size) o, (q _).2 g d]

theorem ObeysOver.exists_over {c : (Fin r ⊕ Fin r ≃ Fin r ⊕ Fin r) → ℝ} (h : F.ObeysOver e c (i.compPartialFieldEmb j)) : ∃ R : F.Over j, R.ground.Obeys e c := by
  obtain ⟨Q, _, V, f, _, b, n, h, eq⟩ := h
  exact ⟨⟨N, Q, V, (f.image b.ge).enlarge i.range (f.emb.range_le.2 fun _ _ _ m => eq m ▸ i.range_self _) i.rich_range, i,
    { f with const m := eq m ▸ i.range_self _, mem m := ⟨_, m, rfl⟩ }, f.like_of_smooth b n, rfl, eq⟩, fun Y v b => h.obeys Y v (b.mono (le_ground _) le_rfl)⟩

theorem ObeysOver.flat (h : F.ObeysOver e (crossing c) (i.compPartialFieldEmb j)) (int : Integrable e) {L : Lin} [Tensor L] [Complete L] {k : SitedFieldEmbedding K L}
    (flat : Nullstellensatz.FlatExt k) {R : F.Over (k.compPartialFieldEmb j)} {Y : Sheaf R.N G R.Q _} {v} (b : Y.IsBundle R.ground v)
    (mem : ∀ a, Y.frame a ∈ R.hom.frame '' F.frames) : ∑ᶠ σ, crossing c σ * Y.pair R.X σ (fun _ => e) = 0 := by
  obtain ⟨T, m, X, rfl⟩ : ∃ (T : Cycle.Stop Ω G P _) (m : _) (X : _), T.sheaf R.hom m (R.emb X) = Y := by
    choose T m e using mem
    obtain ⟨X, -, x⟩ := R.const_eq.le b.const
    exact ⟨⟨⟨T, fun a b n => (R.hom.disjoint (m a) (m b)).1 (by simpa only [e] using Y.disjoint n)⟩, Y.cell⟩, m, X, Sheaf.ext (funext e) rfl x⟩
  obtain ⟨p, keeps⟩ := Cyc.exists_marks ((Cyc.eventually_isBundle b).and (Filter.eventually_all.2 (eventually_euler_eq (κ := Fin (r + 1)) b)))
  choose U u o using fun n => exists_on (p n).sub
  obtain ⟨s, inj, new⟩ := Site.exists_new ℕ (Set.countable_iUnion fun n => (u n).union (p n).countable)
  obtain ⟨I, 𝒰, -, ⟨φ⟩⟩ := Remote.exists_imitation flat (Set.countable_range s) (Set.infinite_range_of_injective inj)
  obtain ⟨R', obeys⟩ := ObeysOver.exists_over (i := i.upow 𝒰) (j := (udiag 𝒰 K).compPartialFieldEmb j)
    ((h.limit int 𝒰 (fun _ => .refl F) fun _ => rfl).congr fun _ => (ulim_const_eq_ultrapowerDiagonal ..).trans (by simp))
  simp only [Set.mem_iUnion, Set.mem_union] at new
  obtain ⟨b, same⟩ := keeps ⟨R', φ.toPartialRankEmbedding⟩ fun n => have d : On (Set.range s)ᶜ (p n).sub := On.mono (o n) (by rintro _ m ⟨a, rfl⟩; exact new a ⟨n, .inl m⟩)
    ⟨d, On.mono (φ.on d (p n).on) (Set.union_subset (by rintro _ ⟨a, rfl⟩ m; exact new a ⟨n, .inr m⟩) le_rfl),
      fun A _ e => e ▸ φ.const (X := j A) (k.on_iff.1 (by rwa [← e] at d))⟩
  simpa only [Sheaf.pair, Sheaf.chi, ← same] using obeys _ _ b

theorem ObeysOver.flatRankLe (h : F.ObeysOver e (crossing c) (i.compPartialFieldEmb j)) (int : Integrable e) (ne : c ≠ 0) : Cyc.FlatRankLe j e r := by
  refine fun _ _ _ _ k flat y z v p q => det_eq_zero_of_relation ne fun a => ?_
  have R := Classical.arbitrary (F.Over (k.compPartialFieldEmb j))
  have bundle : ∀ n, (Sum.elim (y ∘ a) z n).IsBundle (k.compPartialFieldEmb j) v := Sum.rec (p <| a ·) q
  choose U count lies using fun k => (R.sheaf (Sum.elim (y ∘ a) z k)).exists_liesOn
  obtain ⟨s, apart, -⟩ := exists_copies (Fin (r + 1) ⊕ Fin (r + 1)) Set.countable_empty (Set.countable_iUnion count) Set.countable_empty (by simp)
  refine .trans (Finset.sum_congr rfl fun π _ => congrArg _ (Finset.prod_congr rfl fun k _ => ?_))
    (sum_prod_eq_zero apart.pairwise (fun k => ((lies k).mono (Set.subset_iUnion U k)).move (s k)) (fun k => ((bundle k).sheaf R).move _) r.succ_pos
      Function.injective_id fun _ _ t b => h.flat int flat b fun n => ⟨_, F.move_mem (Cyc.mem _) _, (R.hom.frame_move (Cyc.mem _) _).trans (t.frame n).symm⟩)
  rw [Cyc.gram, Matrix.of_apply, (p _).pair_eq_integral (q _) R, ← Cyc.sheaf_move, ← Cyc.sheaf_move]
  refine .trans (integral_congr_ae (.of_forall fun g => congrArg _ ?_)) (Cyc.sheaf_pair R).symm
  rw [Cyc.poly_move, ← Cyc.poly_comm (y := Cyc.move ..), Cyc.poly_move, Cyc.poly_comm]; rfl

end SteinbergForms.Variety.Ground
