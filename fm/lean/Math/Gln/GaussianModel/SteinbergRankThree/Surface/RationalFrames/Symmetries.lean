import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.RationalityCriterion
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
noncomputable section
namespace SteinbergRankThree.Surface.Var.RationalField
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Generation

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.RationalField Φ} {F : S.full.Ground} {φ φ' : Φ} {T T' T'' W W' : Frame Ω G P}
  {ψ : Profile G}

omit [IsRich Ω] in
theorem scaling_mul : R.scaling (φ * φ') = R.scaling φ' * R.scaling φ := Scaling.ext ((R.scale_mul ..).trans (mul_comm ..)) (DFunLike.ext _ _ (R.aut_mul _ _))

variable (R) in
def Takes (φ : Φ) (T T' : Frame Ω G P) (ψ : Profile G) : Prop := R.act φ (T.K v.pt ψ) = T'.K v.pt ((R.scaling φ).app ψ)

variable (R) in
structure Pair (F : S.full.Ground) (φ : Φ) (T T' : Frame Ω G P) : Prop where
  mem : T ∈ F.frames
  mem' : T' ∈ F.frames
  width : T'.width = (R.scaling φ).scale * T.width
  sites : T'.sites = T.sites
  space : R.act φ T.space = T'.space

variable (R) in
structure Conj (F : S.full.Ground) (φ : Φ) (T T' : Frame Ω G P) : Prop extends Pair R F φ T T' where
  K (χ : Profile G) : R.Takes φ T T' χ

theorem Pair.fits (h : R.Pair F φ T T') (f : S.full.Fits T ψ) (s : tsupport ψ ⊆ (R.scaling φ).aut ⁻¹' S.nhd) :
    S.full.Fits T' ((R.scaling φ).app ψ) :=
  ⟨F.subset h.mem', by simpa [Scaling.tsupport_app], by simpa [h.width, mul_left_comm S.bound, Scaling.scale_pos] using f.wide⟩

theorem Conj.translate (h : R.Conj F φ T T') (g) : R.Conj F φ (T.translate g) (T'.translate ((R.scaling φ).aut g)) :=
  ⟨⟨F.translate_mem h.mem _, F.translate_mem h.mem' _, h.width, h.sites, h.space⟩, fun ψ => (h.K (g • ψ)).trans (by rw [Scaling.app_translate]; rfl)⟩

omit [IsRich Ω] in
variable (R φ) in
theorem nhd_inter_mem : S.nhd ∩ (R.scaling φ).aut ⁻¹' S.nhd ∈ 𝓝 1 :=
  inter_mem S.nhd_mem ((map_continuous (R.scaling φ).aut).tendsto' 1 1 (map_one _) S.nhd_mem)

namespace IsGround
variable (b : R.IsGround F)
include b

theorem field_const {X : Ω.Sub Unit} (c : F.const X) : R.field X := R.le (b.const_eq ▸ c)

theorem field_space (m : T ∈ F.frames) : R.field T.space := b.field_const (F.const_space m)

theorem pair_move (h : R.Pair F φ T T') (g) : R.Pair F φ (T.move g) (T'.move g) :=
  ⟨F.move_mem h.mem g, F.move_mem h.mem' g, h.width, congrArg (g '' ·) h.sites, ((R.act φ).map_perm g (b.field_space h.mem)).trans (congrArg _ h.space)⟩

theorem takes_move (m : T ∈ F.frames) (h : R.Takes φ T T' ψ) (g) : R.Takes φ (T.move g) (T'.move g) ψ :=
  ((R.act φ).map_perm g (b.field_K m ψ)).trans (congrArg _ h)

theorem act_D (h : R.Pair F φ T T') (k : R.Pair F φ W W') (d : Disjoint T.sites W.sites) (f : S.full.Fits T ψ) (f' : S.full.Fits W ψ)
    (s : tsupport ψ ⊆ (R.scaling φ).aut ⁻¹' S.nhd) (e : ∀ A B, InGraphs ψ A B → A = 0 ∨ B = 0 ∨ R.Takes φ T T' A ∧ R.Takes φ W W' B) :
    R.act φ (T.D W ψ) = T'.D W' ((R.scaling φ).app ψ) := by
  let u : S.full.Var := ⟨F, _, b.generic⟩
  have d' : Disjoint T'.sites W'.sites := by rwa [h.sites, k.sites]
  have c (φ) {X : Ω.Sub Unit} : F.const X → F.const (R.act φ X) := b.const_eq ▸ R.act_const φ
  have t := b.field_space h.mem; have w := b.field_space k.mem
  have x := F.const_D h.mem k.mem d f f'; have y := F.const_D h.mem' k.mem' d' (h.fits f s) (k.fits f' s)
  have key {X} (a : F.const X) : X ≤ T.D W ψ ↔ R.act φ X ≤ T'.D W' ((R.scaling φ).app ψ) := by
    rw [u.le_D_iff h.mem k.mem d f f' a, u.le_D_iff h.mem' k.mem' d' (h.fits f s) (k.fits f' s) (c φ a), iff_comm, (R.scaling φ).app_bijective.2.forall₂]
    simp only [Scaling.inGraphs_app]
    refine forall₃_congr fun A B i => ?_
    have p := R.field.inf (b.field_K h.mem A) w; have q := R.field.inf t (b.field_K k.mem B)
    convert (R.act φ).le_iff (Y := T.box W v.pt A B) (b.field_const a) (R.field.toClass.sup p q) using 2
    obtain rfl | rfl | e := e A B i
    iterate 2 simp [t, w, h.space, k.space]
    rw [Frame.box.eq_1 T, (R.act φ).map_sup p q, (R.act φ).map_inf (b.field_K h.mem A) w, (R.act φ).map_inf t (b.field_K k.mem B), e.1, e.2, h.space, k.space]; rfl
  have z := R.act.apply_inv_apply φ (b.field_const y)
  exact ((key x).1 le_rfl).antisymm (z.ge.trans ((R.act φ).mono (b.field_const (c _ y)) (b.field_const x) ((key (c _ y)).2 z.le)))

theorem conj_D (h : R.Conj F φ T T') (k : R.Conj F φ W W') (d : Disjoint T.sites W.sites) (f : S.full.Fits T ψ) (f' : S.full.Fits W ψ) :
    R.act φ (T.D W ψ) = T'.D W' ((R.scaling φ).app ψ) := by
  refine (profile_induction (U := ⊥) (p := fun ψ => R.field (T.D W ψ) ∧ R.act φ (T.D W ψ) = T'.D W' ((R.scaling φ).app ψ))
    ((nhdsSet_singleton (x := (1 : G))).le (R.nhd_inter_mem φ)) (fun _ _ x y => ?_) (fun g χ _ s l => ?_) Level.bot_fixes).2
  · rw [Scaling.app_sup, Frame.D_sup d, Frame.D_sup (by rwa [h.sites, k.sites]), ← x.2, ← y.2]
    exact ⟨R.field.inf x.1 y.1, (R.act φ).map_inf x.1 y.1⟩
  rw [Set.subset_inter_iff] at s
  have fits {T} (w : S.full.Fits T ψ) : S.full.Fits T χ :=
    ⟨w.mem, s.1, (mul_le_mul_of_nonneg_left (by simpa using Divisor.peak_mono l) S.bound_pos.le).trans w.wide⟩
  rw [Scaling.app_translate, ← Frame.D_translate_right, ← Frame.D_translate_right]
  exact ⟨b.field_const (F.const_D h.mem (k.translate g).mem d (fits f) ((fits f').translate g)),
    b.act_D h.1 (k.translate g).1 d (fits f) ((fits f').translate g) s.2 fun A B _ => .inr (.inr ⟨h.K A, (k.translate g).K B⟩)⟩

theorem takes_thick {u : G} (h : R.Pair F φ T T') (k : R.Pair F φ W W') (x : Cellwise (R.Takes φ T T')) (y : Cellwise (R.Takes φ W W'))
    (f : S.full.Fits W ψ) (s : tsupport ψ ⊆ (R.scaling φ).aut ⁻¹' S.nhd) (e : R.Takes φ W W' (ψ.about u)) : R.Takes φ T T' (ψ.about u) := by
  wlog d : Disjoint T.sites W.sites generalizing W W'
  · obtain ⟨j, d, -⟩ := Frame.exists_moves T.countable fun _ : Unit => W
    exact this (b.pair_move k _) (y.imp fun _ a => b.takes_move k.mem a _) (f.move _) (b.takes_move k.mem e _) (d ()).symm
  obtain ⟨g, c, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d
  simp only [Takes, Scaling.app_about, ← Frame.K_smul] at e ⊢
  refine eq_of_forall_dist_le fun ε p => ?_
  have near := (dist_core (F.subset h.mem) f c (half_pos p)).and <| (R.scaling φ).tendsto_app_thin.eventually <|
    dist_core (g := g) (F.subset h.mem') (k.fits f s) (by rwa [h.sites, k.sites]) (half_pos p)
  refine (eventually_const (f := thin G)).1 ?_
  filter_upwards [near, S.full.thin_fits (F.subset h.mem), S.full.thin_fits f.mem, thin_support (R.nhd_inter_mem φ), x.boxes y] with α near f f' s i
  obtain ⟨n, a, a'⟩ := (near.1.and near.2).exists
  have D := b.field_const (F.const_D h.mem k.mem d f f')
  have K : R.field (W.K (u • v.pt) ψ) := W.K_smul .. ▸ b.field_K k.mem _
  have t := b.field_space h.mem
  have z := R.field.toClass.sup D (R.field.inf t K)
  replace a := a (u • v.pt)
  rw [← (R.act φ).dist_eq (T.K_smul .. ▸ b.field_K h.mem _) (core_mem z n), map_core _ z, (R.act φ).map_sup D (R.field.inf t K), (R.act φ).map_inf t K,
    e, h.space, b.act_D h k d f f' (s.trans Set.inter_subset_right) i, ← (R.act φ).rk_eq (b.field_space k.mem), k.space] at a
  exact (dist_triangle_right ..).trans ((add_lt_add a (a' _)).le.trans_eq (add_halves ε))

theorem frame_ext (m : T ∈ F.frames) (m' : T' ∈ F.frames) (w : T.width = T'.width) (s : T.sites = T'.sites) (k : ∀ ψ, T.K v.pt ψ = T'.K v.pt ψ) :
    T = T' := by
  let u : S.full.Var := ⟨F, _, b.generic⟩
  have e : T.space = T'.space := by simpa only [Frame.K_zero] using k 0
  suffices ∀ ψ x, T.K x ψ = T'.K x ψ from
    Frame.ext e (funext₂ fun _ _ => this ..) w (by simpa [e, w, T'.rk_space, T'.width_pos.ne'] using T.rk_space.symm) s
  refine cell_induction univ_mem S.nhd_mem (by simp [Frame.K_zero, e]) (fun _ _ a c x => by simp [Frame.K_sup, a, c]) fun ψ j t _ x => ?_
  obtain ⟨W, n, f, -, d⟩ := F.exists_fits_off T.countable t 0
  obtain ⟨g, c, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
  simp only [← Frame.K_smul]
  refine eq_of_forall_dist_le fun ε p => (eventually_const (f := thin G)).1 ?_
  filter_upwards [dist_core (F.subset m) f c (half_pos p), dist_core (F.subset m') f (s ▸ c) (half_pos p), S.full.thin_fits (F.subset m),
    S.full.thin_fits (F.subset m'), S.full.thin_fits f.mem] with α a a' f f' o
  obtain ⟨_, a, a'⟩ := (a.and a').exists
  have key {X} (c : F.const X) : X ≤ T.D W α ↔ X ≤ T'.D W α := by
    simp only [u.le_D_iff m n d.symm f o c, u.le_D_iff m' n (s ▸ d.symm) f' o c, Frame.box, u, k, e]
  rw [((key (F.const_D m n d.symm f o)).1 le_rfl).antisymm ((key (F.const_D m' n (s ▸ d.symm) f' o)).2 le_rfl), e] at a
  exact (dist_triangle_right ..).trans ((add_lt_add (a _) (a' _)).le.trans_eq (add_halves ε))

theorem conj_unique (h : R.Conj F φ T T') (k : R.Conj F φ T T'') : T' = T'' :=
  b.frame_ext h.mem' k.mem' (h.width.trans k.width.symm) (h.sites.trans k.sites.symm) <|
    (R.scaling φ).app_bijective.2.forall.2 fun ψ => (h.K ψ).symm.trans (k.K ψ)

theorem pair_cancel (h : R.Pair F φ T T') (k : R.Pair F (φ * φ') T T'') : R.Pair F φ' T' T'' :=
  ⟨h.mem', k.mem', by rw [k.width, h.width, R.scale_mul]; ring, k.sites.trans h.sites.symm,
    by rw [← h.space, ← k.space, R.act.mul_apply _ _ (b.field_space h.mem)]⟩

theorem takes_cancel (m : T ∈ F.frames) (h : R.Takes φ T T' ψ) (k : R.Takes (φ * φ') T T'' ψ) : R.Takes φ' T' T'' ((R.scaling φ).app ψ) := by
  rwa [Takes, R.act.mul_apply _ _ (b.field_K m ψ), h, scaling_mul, Scaling.mul_app] at k

theorem exists_symmetric {U : Φ → Frame Ω G P} (h : ∀ φ, R.Conj F φ T (U φ)) (c : IsConnected (Set.range U)) : ∃ F, Nonempty (R.Symmetric F) := by
  let 𝒯 := {T | ∀ φ, ∃ T', R.Conj F φ T T'}
  have mem {T} (m : T ∈ 𝒯) : T ∈ F.frames := (m 1).elim fun _ a => a.mem
  have conj {φ T T'} (m : T ∈ 𝒯) (a : R.Conj F φ T T') : T' ∈ 𝒯 := fun φ' => (m (φ * φ')).imp fun _ k =>
    ⟨b.pair_cancel a.1 k.1, (R.scaling φ).app_bijective.2.forall.2 fun ψ => b.takes_cancel a.mem (a.K ψ) (k.K ψ)⟩
  have move {φ T T'} (a : R.Conj F φ T T') (g) : R.Conj F φ (T.move g) (T'.move g) := ⟨b.pair_move a.1 g, fun ψ => b.takes_move a.mem (a.K ψ) g⟩
  have u (φ) : U φ ∈ 𝒯 := conj (fun φ => ⟨_, h φ⟩) (h φ)
  let E : S.full.Ground := ⟨F.const, 𝒯, F.rich, fun _ m => F.subset (mem m),
    fun p => let ⟨φ, e, _⟩ := R.flow (div_pos p T.width_pos); ⟨_, u φ, by rw [(h φ).width, e, div_mul_cancel₀ _ T.width_pos.ne']⟩,
    fun m g φ => let ⟨_, a⟩ := m φ; ⟨_, a.translate g⟩, fun m g φ => let ⟨_, a⟩ := m φ; ⟨_, move a g⟩, fun m => F.const_space (mem m),
    fun m n => F.const_D (mem m) (mem n)⟩
  choose! f k using fun T (m : T ∈ 𝒯) => m
  exact ⟨E, ⟨{
    const_eq := b.const_eq
    generic := b.generic.anti ⟨le_rfl, fun _ => mem⟩
    field_K m := b.field_K (mem m)
    values m := b.values (mem m)
    connected n := (c n).imp fun _ a w p => (a w p).imp fun _ a => ⟨Set.range_subset_iff.2 u a.1, a.2⟩
    sym φ := {
      emb := (R.act φ).restrict (b.const_eq.trans_le R.le)
      frame T := f T φ
      const c := b.const_eq.ge (R.act_const φ (b.const_eq.le c))
      mem m := conj m (k _ m φ)
      width_eq m := (k _ m φ).width
      sites_eq m := (k _ m φ).sites
      frame_translate m g := b.conj_unique (k _ (E.translate_mem m g) φ) ((k _ m φ).translate g)
      frame_move m g := b.conj_unique (k _ (E.move_mem m g) φ) (move (k _ m φ) g)
      map_space m := (k _ m φ).space
      map_D m n := b.conj_D (k _ m φ) (k _ n φ) }
    sym_emb _ _ _ := rfl
    act_K φ m := (k _ m φ).K }⟩⟩

end IsGround

namespace IsOrbit
variable {U : Φ → Frame Ω G P} (h : R.IsOrbit U) (r : R.Regular)
include h r

theorem cellwise : Cellwise fun ψ => R.field ((U 1).K v.pt ψ) ∧ ∀ φ, R.Takes φ (U 1) (U φ) ψ := h.thin.mono fun α a g => by
  have e (φ) (ψ : Profile G) (g : G) : (U φ).K v.pt (ψ.about g) = v.act g ((U φ).K v.pt ψ) :=
    v.eq_of_values (h.values _ _) (by simpa only [Frame.K_smul] using v.values_act (h.values φ ψ) g)
  simp only [Takes, Scaling.app_about, e, r.act_act _ g a.1, a.2, r.act_mem g a.1, implies_true, and_self]

theorem exists_ground : ∃ F, R.IsGround F ∧ ∀ φ, U φ ∈ F.frames := by
  obtain ⟨l, le, _, n⟩ := r.points
  have e : S.full.generic = S.generic := comap_id.symm.trans (Ext.ofFull S).comap_generic
  let p (f : P → Ω.Sub Unit) := R.field (f v.pt) ∧ v.Values (f v.pt) f
  have s : Stable R.const p :=
    have a := stable_mem R.le v.pt; have b := stable_tracks v.const S.generic v.kernels v.pt
    ⟨fun c => ⟨a.const c, b.const (R.const_le c)⟩, fun x y => ⟨a.inf x.1 y.1, b.inf x.2 y.2⟩, fun x y => ⟨a.sup x.1 y.1, b.sup x.2 y.2⟩,
      fun g x => ⟨a.copy g x.1, b.copy g x.2⟩,
      fun x => ⟨a.limit fun ε e => (x ε e).imp fun _ y => ⟨y.1.1, y.2⟩, b.limit fun ε e => (x ε e).imp fun _ y => ⟨y.1.2, y.2⟩⟩⟩
  have k : ∀ᶠ α in Maass.thin G, ∀ (φ) (g : G), p fun x => (U φ).K (g • x) ((R.scaling φ).app α) := Eventually.mono (h.cellwise r) fun α a φ g => by
    obtain ⟨g, rfl⟩ := (R.scaling φ).aut.surjective g
    simp only [Frame.K_smul, ← Scaling.app_about]
    exact ⟨(congrArg (R.field ·) ((a g).2 φ)).mp (R.act.mem φ (a g).1), h.values _ _⟩
  have top (φ) : R.const (U φ).space := h.space φ ▸ R.const.top
  obtain ⟨F, c, a, m⟩ := S.full.exists_ground (w := (U 1).width) R.rich s (le.trans e.ge) (fun _ x => n x.1 x.2) k fun t q => by
    obtain ⟨φ, rfl, i⟩ := R.flow q
    refine ⟨_, h.mem φ, top φ, h.width φ, fun α a => ?_⟩
    exact (show (R.scaling φ).app α = (R.scaling φ).scale • α by ext u; simp [q.le, (R.scaling φ).aut.symm_apply_eq.2 (i u).symm]) ▸ a φ
  refine ⟨F, ⟨c, fun ι _ T ψ X m x => ?_, fun m ψ => (a _ m ψ).1, fun m ψ => (a _ m ψ).2⟩, fun φ => m _ (h.mem φ) (top φ) ?_⟩
  · exact e ▸ v.tendsto_excess₂ (tracks_pi fun i => (a _ (m i) (ψ i)).2) (v.values_const (R.const_le (c ▸ x)))
  exact ((R.scaling φ)⁻¹.tendsto_app_thin.eventually k).mono fun α a => by simpa [← Scaling.mul_app] using a φ

theorem exists_symmetric : ∃ F, Nonempty (R.Symmetric F) := by
  obtain ⟨F, b, m⟩ := h.exists_ground r
  have pair (φ) : R.Pair F φ (U 1) (U φ) := ⟨m 1, m φ, h.width φ, h.sites φ, by simp [h.space]⟩
  have c := h.cellwise r
  refine b.exists_symmetric (fun φ => ⟨pair φ, cell_induction c (R.nhd_inter_mem φ) ?_ (fun _ _ x y => ?_) fun ψ g s e => ?_⟩) h.connected
  · simp [Takes, Frame.K_zero, h.space]
  · rw [Takes, Scaling.app_sup, Frame.K_sup, Frame.K_sup, (R.act φ).map_inf (b.field_K (m 1) _) (b.field_K (m 1) _), x, y]
  rw [Set.subset_inter_iff] at s
  obtain ⟨t, ⟨β, i, e⟩, q, wide⟩ := (e.and ((eventually_gt_atTop 0).and (eventually_ge_atTop (S.bound * ψ.peak / (U 1).width)))).exists
  obtain ⟨χ, rfl, one⟩ := R.flow q
  replace e : (R.scaling χ).app β = ψ := by ext u; simp [← e, q.le, (R.scaling χ).aut.symm_apply_eq.2 (one u).symm]
  have k {α : Profile G} {g : G} (a : ∀ φ, R.Takes φ (U 1) (U φ) (α.about g)) : R.Takes φ (U χ) (U (χ * φ)) (((R.scaling χ).app α).about g) := by
    simpa only [Scaling.app_about, one] using b.takes_cancel (m 1) (a χ) (a (χ * φ))
  exact b.takes_thick (pair φ) (b.pair_cancel (pair χ) (pair _)) (c.imp fun _ a => a.2 φ)
    (((R.scaling χ)⁻¹.tendsto_app_thin.eventually c).mono fun α a g => by simpa [← Scaling.mul_app] using k (a g).2)
    ⟨h.mem χ, s.1, h.width χ ▸ (div_le_iff₀ (U 1).width_pos).1 wide⟩ s.2 (e ▸ k (i g).2)

end IsOrbit
end SteinbergRankThree.Surface.Var.RationalField
