import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Grids
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Restriction
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P ι : Type} [MulAction G P] [Fintype ι] {S : Surface Ω G P}
  {T T' : Frame Ω G P} {L : ι → Frame Ω G P} {α : ι → Profile G} {ψ : Profile G} {Q : SubMulAction G P} {ε : ℝ}

theorem eventually_rk_star (s : S.IsStar T L α) (f : S.Fits T ψ) (X y) (p : 0 < ε) : ∀ᶠ x in S.generic,
    rk (X ⊓ ((univ.sup fun i => T.D (L i) (α i)) ⊔ T.K x ψ)) ≤ rk (X ⊓ ((univ.sup fun i => T.D (L i) (α i)) ⊔ T.K y ψ)) + ε := by
  obtain ⟨_, _, _, _, _, _, S', e, v, c, a, -⟩ := S.exists_var
  have m := s.mem; have l (i) := (s.fits i).mem
  have r := v.rk_star_sup_K_le (L := fun i => e.frame (L i)) (α := α) ⟨e.mem m, by rw [e.bound_eq, e.width_eq m]; exact s.wide, fun i => e.fits (s.fits i),
    fun i => (e.disjoint m (l i)).2 (s.root i), fun i j n => (e.disjoint (l i) (l j)).2 (s.leaves n)⟩ (e.fits f) (a.ge (e.mem m))
    (fun i => a.ge (e.mem (l i))) (e.pt y)
  simp only [e.D_eq m (l _) (s.root _), ← Hom.map_finsetSup] at r
  generalize (univ.sup fun i => T.D (L i) (α i)) = Y at r ⊢
  have t := (v.tendsto_rk ((v.values_const (c.ge (e.emb.range_self Y))).sup (v.values_K (a.ge (e.mem m)) ψ))).comp e.tendsto_generic
  filter_upwards [t.eventually_lt_const (r.trans_lt (lt_add_of_pos_right _ (half_pos p))),
    (S.isMeet_pow f.toWide (X ⊔ Y)).eventually_le (half_pos p)] with x h k
  specialize k y
  simp only [Function.comp, e.K_eq m, ← Hom.map_sup, Emb.rk_eq, pow_unit] at h k
  have i (K) : rk (X ⊓ (Y ⊔ K)) = rk X + rk (Y ⊔ K) - rk K - rk (X ⊔ Y) + rk ((X ⊔ Y) ⊓ K) := by
    have := rk_sup_add_inf (X ⊔ Y) K; rw [sup_assoc] at this; linarith [rk_sup_add_inf X (Y ⊔ K)]
  rw [i, i, S.rk_K f, S.rk_K f]; linarith

variable (q : ∃ᶠ x in S.generic, x ∈ Q)
include q

theorem exists_move_star (s : S.IsStar T L α) {n} {β : Fin n → Profile G} (f : ∀ j, S.Fits T (β j)) (X) (y : Fin n → P) (p : 0 < ε) :
    ∃ x : Fin n → Q, rk (X ⊓ univ.inf fun j => (univ.sup fun i => T.D (L i) (α i)) ⊔ T.K (x j) (β j)) ≤
      rk (X ⊓ univ.inf fun j => (univ.sup fun i => T.D (L i) (α i)) ⊔ T.K (y j) (β j)) + ε := by
  induction n generalizing X ε with
  | zero => simp [p.le]
  | succ n ih =>
    have k (X) := q.and_eventually (eventually_rk_star s (f 0) X (y 0) (half_pos p))
    generalize (univ.sup fun i => T.D (L i) (α i)) = Y at *
    obtain ⟨x, a⟩ := ih (fun j => f j.succ) (X ⊓ (Y ⊔ T.K (y 0) (β 0))) (y ·.succ) (half_pos p)
    obtain ⟨z, m, b⟩ := (k (X ⊓ univ.inf fun j => Y ⊔ T.K (x j) (β j.succ))).exists
    use Fin.cons ⟨z, m⟩ x
    simp only [inf_right_comm X (univ.inf _)] at b
    simp only [Fin.univ_succ, inf_cons, inf_map, ← inf_assoc, Function.comp_def, Function.Embedding.coeFn_mk, Fin.cons_succ, Fin.cons_zero]
    linarith

theorem D_restrict (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) : (T.restrict Q).D (T'.restrict Q) ψ = T.D T' ψ := by
  refine le_antisymm (le_D_of_tendsto f f' d fun A B i => ?_) (Frame.le_D.2 ⟨T.D_le T' ψ, fun x _ _ => T.D_le_box T' x⟩)
  obtain ⟨_, _, _, _, _, _, S', e, v, c, a, -⟩ := S.exists_var
  have m := a.ge (e.mem f.mem); have m' := a.ge (e.mem f'.mem)
  have b : v.Values ((e.frame T).box (e.frame T') v.pt A B) ((e.frame T).box (e.frame T') · A B) :=
    ((v.values_K m A).inf (v.values_const (v.const_space m'))).sup ((v.values_const (v.const_space m)).inf (v.values_K m' B))
  have t := (v.tendsto_excess₂ (v.values_const (c.ge (e.emb.range_self ((T.restrict Q).D (T'.restrict Q) ψ)))) b).comp e.tendsto_generic
  simp only [Function.comp_def, e.box_eq f.mem f'.mem, Emb.excess_hom_eq] at t
  exact tendsto_nhds_unique_of_frequently_eq t tendsto_const_nhds
    (q.mono fun x m => excess_eq_zero₂.2 ((T.restrict Q).D_le_box (T'.restrict Q) ⟨x, m⟩ i)) ▸ t

theorem restrict_injOn : S.frames.InjOn (·.restrict Q) := fun T m T' m' (e : T.restrict Q = T'.restrict Q) => by
  obtain ⟨(a : T.space = T'.space), -, w, u, (s : T.sites = T'.sites)⟩ := Frame.ext_iff.1 e
  refine Frame.ext a (funext₂ fun x ψ => ?_) w u s
  have tiny (x) {ψ : Profile G} (small : tsupport ψ ⊆ S.nhd) (g) : (T.translate g).K x ψ = (T'.translate g).K x ψ := by
    obtain ⟨W, f, -, d⟩ := S.exists_fits_off T.countable small 0
    obtain ⟨c, k, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
    have n := S.translate_mem m g; have n' := S.translate_mem m' g
    refine eq_of_forall_dist_le fun ε p => ?_
    obtain ⟨α, ⟨h, h'⟩, i, i', j⟩ := (((Generation.dist_core n f k (half_pos p)).and
      (Generation.dist_core n' f (g := c) (by rwa [s] at k) (half_pos p))).and ((S.thin_fits n).and ((S.thin_fits n').and (S.thin_fits f.mem)))).exists
    obtain ⟨n, h, h'⟩ := (h.and h').exists
    have D : (T.translate g).D W α = (T'.translate g).D W α := by
      rw [← D_restrict q i j d.symm, ← D_restrict q i' j (s ▸ d.symm : Disjoint T'.sites _)]
      exact congr((($e).translate g).D (W.restrict Q) α)
    rw [D, Frame.translate_space, a] at h
    exact (dist_triangle_right ..).trans ((add_lt_add (h x) (h' x)).le.trans (add_halves ε).le)
  exact Generation.profile_induction (U := ⊥) (V := S.nhd) (p := fun ψ => T.K x ψ = T'.K x ψ) (nhdsSet_singleton.le S.nhd_mem)
    (fun _ _ a b => by simp only [Frame.K_sup, a, b]) (fun g _ _ s _ => tiny x s g) Level.bot_fixes

theorem Ground.exists_restrict (F : S.Ground) (c : IsConnected F.frames) (g : S.HasGrids ((↑) : Q → P)) :
    ∃ S₀ : Surface Ω G Q, S₀.bound = S.bound ∧ S₀.nhd = S.nhd ∧ S₀.frames = (·.restrict Q) '' F.frames := by
  let R : Frames Ω G Q := ⟨(·.restrict Q) '' F.frames, S.bound, S.nhd⟩
  have fits {U ψ} (f : R.Fits U ψ) : ∃ T : Frame Ω G P, T.restrict Q = U ∧ S.Fits T ψ := by
    obtain ⟨T, m, rfl⟩ := f.mem; exact ⟨T, rfl, F.subset m, f.small, f.wide⟩
  have star {ι} [Fintype ι] {U M} {α : ι → Profile G} (s : R.IsStar U M α) : ∃ (T : Frame Ω G P) (L : ι → Frame Ω G P), T.restrict Q = U ∧
      (fun i => (L i).restrict Q) = M ∧ S.IsStar T L α ∧ ∀ i, (T.restrict Q).D ((L i).restrict Q) (α i) = T.D (L i) (α i) := by
    obtain ⟨T, m, rfl⟩ := s.mem
    choose L r f using fun i => fits (s.fits i)
    obtain rfl := funext r
    exact ⟨T, L, rfl, rfl, ⟨F.subset m, s.wide, f, s.root, s.leaves⟩, fun i => D_restrict q ⟨F.subset m, (f i).small,
      (mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => (α k).peak_nonneg) (mem_univ i)) S.bound_pos.le).trans s.wide⟩ (f i) (s.root i)⟩
  refine ⟨{ R with
    one_le_bound := S.one_le_bound, nhd_mem := S.nhd_mem, compact_nhd := S.compact_nhd
    exists_frame p := have ⟨T, m, w⟩ := F.exists_frame p; ⟨_, ⟨T, m, rfl⟩, w⟩
    translate_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, F.translate_mem m g, rfl⟩
    move_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, F.move_mem m g, rfl⟩
    exc_K f x := by obtain ⟨T, rfl, u⟩ := fits f; exact S.exc_K u x
    le_layer f f' d x _ _ _ _ := by
      obtain ⟨T, rfl, u⟩ := fits f; obtain ⟨T', rfl, v⟩ := fits f'
      rw [D_restrict q u v d]; exact S.le_layer u v d x
    mul_le_of_cover s f f' d c w x _ _ := by
      obtain ⟨T, rfl, u⟩ := fits f; obtain ⟨T', rfl, v⟩ := fits f'
      rw [D_restrict q u v d]; exact S.mul_le_of_cover s u v d c w x
    connected n := (c n).imp fun _ H w p => have ⟨T, m, a, b⟩ := H w p; ⟨_, ⟨T, m, rfl⟩, a, fun x => b x⟩
    star_le s := by obtain ⟨T, L, rfl, rfl, a, D⟩ := star s; simp only [D]; exact S.star_le a
    grids s := have ⟨δ, p, w, H⟩ := g _ s; ⟨δ, p, w, fun t a => Set.forall_mem_image.2 fun T m => H t a T (F.subset m)⟩
    lists w₀ w α ε p := ?_ }, rfl, rfl, rfl⟩
  obtain n | o := le_or_gt w₀ 0
  · exact ⟨0, 0, by simp, by simp; positivity, fun t a T _ _ r => by nlinarith [T.width_pos]⟩
  obtain ⟨η, e, l⟩ := exists_between (lt_min p (div_pos o S.bound_pos))
  rw [lt_min_iff] at l
  obtain ⟨n, β, u, v, H⟩ := S.lists w₀ w α η e
  refine ⟨n, β, fun j => ⟨(u j).1, fun g => ((u j).2 g).trans l.1.le⟩, v.trans (by simp [R, l.1.le]), fun t t₀ U M s r r' => ?_⟩
  obtain ⟨T, L, rfl, rfl, a, D⟩ := star s
  obtain ⟨y, H⟩ := H t t₀ T L a r r'
  simp only [D, Frame.restrict_unit, Frame.restrict_space, Frame.restrict_K, Frame.restrict_width] at r ⊢
  obtain z | z := (prod_nonneg (s := univ) fun i _ => mul_nonneg (L i).unit_pos.le (Divisor.area_nonneg (t • α i))).eq_or_lt
  · obtain ⟨x, m⟩ := q.exists
    exact ⟨fun _ => ⟨x, m⟩, by rw [← z, mul_zero]; exact exc_nonneg ..⟩
  have k (j) : S.Fits T (t • β j) := ⟨a.mem, ((β j).tsupport_smul_subset t).trans (u j).1, by
    simpa [r, t₀.le, t₀, mul_left_comm S.bound, ← le_div_iff₀' S.bound_pos] using (Divisor.peak_le.2 (u j).2).trans l.2.le⟩
  refine (exists_move_star q a k (T.space ⊓ univ.inf fun i => (L i).space) y
    (mul_pos (mul_pos (mul_pos T.unit_pos (pow_pos t₀ 2)) (sub_pos.2 l.1)) z)).imp fun x h => ?_
  rw [excess_eq_rank_sub_rank_inf₂] at H ⊢; linarith

end SteinbergRankThree.Surface
