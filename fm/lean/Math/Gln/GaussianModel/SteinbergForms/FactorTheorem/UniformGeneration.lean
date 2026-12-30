import Gln.GaussianModel.SteinbergForms.FactorTheorem.Main

noncomputable section

namespace SteinbergForms.Twin

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Frame SteinbergForms.Variety

variable {Ω : Lin} {G : DimGroup} {P I ι κ : Type} [MulAction G P] [Finite ι] [Finite κ]

theorem map_pi_of_injective {f : ι → κ} (i : f.Injective) (A : κ → Ω.Sub Unit) : (Lin.Sub.pi A).map (.pull (Prod.map f id)) = .pi fun a => A (f a) := by
  ext x
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_pi]
  refine ⟨by rintro ⟨y, h, rfl⟩ a; simpa using h (f a), fun h =>
    ⟨fun p => Function.extend f (fun a => x (a, ())) 0 p.1, fun k => ?_, by ext; simp [i.extend_apply]⟩⟩
  obtain ⟨a, rfl⟩ | n := em (∃ a, f a = k)
  · simpa [i.extend_apply] using h a
  · simp only [Function.extend_apply' _ _ _ n]; exact zero_mem (A k)

theorem exists_room {Z : Set Site} (z : Z.Countable) : ∃ R : Set Site, R.Countable ∧ ∀ A : Set Site, A.Countable →
    ∃ g : Equiv.Perm Site, (∀ s ∈ Z, g s = s) ∧ g '' A ⊆ R := by
  classical
  obtain ⟨π, d⟩ := Site.exists_disjoint (Set.countable_range (Infinite.natEmbedding Site)) z
  obtain ⟨e, d⟩ : ∃ e : ℕ ↪ Site, ∀ n, e n ∉ Z := ⟨(Infinite.natEmbedding Site).trans π, fun n => Set.disjoint_right.1 d ⟨_, ⟨n, rfl⟩, rfl⟩⟩
  refine ⟨_, z.union (Set.countable_range e), fun A a => ?_⟩
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 (z.union a)
  refine (Site.exists_extend (z.union a) (f := fun s => if s ∈ Z then s else e (f s)) fun s m s' m' h => ?_).imp fun g h =>
    ⟨fun s m => by simp [h s (.inl m), m], Set.image_subset_iff.2 fun s m => by by_cases k : s ∈ Z <;> simp [h s (.inr m), k]⟩
  dsimp only at h
  split_ifs at h with a b b
  exacts [h, (d _ (h ▸ a)).elim, (d _ (h ▸ b)).elim, i m m' (e.injective h)]

variable [Tensor Ω] [Complete Ω] {S : Variety Ω G P} (v : S.Var) (𝒰 : Ultrafilter I) (t : I → Width)

structure Limit where
  variety : Variety (FieldUltrapower 𝒰 Ω) G (I → P)
  var : variety.Var
  bound : variety.bound = S.bound
  nhd : variety.nhd = S.nhd
  const : var.const = v.const.upow 𝒰
  pt : var.pt = fun _ => v.pt
  frames {U} : U ∈ var.frames ↔ ∃ T, (∀ i, T i ∈ v.frames) ∧ IsLim t T U
  subset : variety.frames ⊆ limits 𝒰 t fun _ => S

variable {t}

theorem nonempty_limit [IsRich Ω] (top : ∀ w : Width, w.Pos → ∃ T ∈ v.frames, T.width = w ∧ T.space = ⊤) (p : ∀ i, (t i).Pos) : Nonempty (Limit v 𝒰 t) := by
  let s : Set (Frame (FieldUltrapower 𝒰 Ω) G (I → P)) := {U | ∃ T, (∀ i, T i ∈ v.frames) ∧ IsLim t T U}
  have l (_ : I) := (Ext.refl S).limitOf (all := False) fun T m => ⟨T, m, rfl⟩
  have sub : s ⊆ limits 𝒰 t fun _ => S := fun _ ⟨T, m, h⟩ => ⟨T, fun i => v.subset (m i), h⟩
  have frame {w : Width} (q : w.Pos) : ∃ U ∈ s, U.width = w := by
    choose T m e s using fun i => top _ ((p i).mul q)
    obtain ⟨R, r, room⟩ := exists_room Set.countable_empty
    choose g _ k using fun i => room _ (T i).countable
    obtain ⟨U, h, e, -⟩ := exists_isLim 𝒰 (T := fun i => (T i).move (g i)) q e r k one_pos (by simp [s])
    exact ⟨U, ⟨_, fun i => v.move_mem (m i) _, h⟩, e⟩
  have translate {U} : U ∈ s → ∀ g, U.translate g ∈ s := fun ⟨_, m, h⟩ g => ⟨_, fun i => v.translate_mem (m i) g, h.translate g⟩
  have move {U} : U ∈ s → ∀ g, U.move g ∈ s := fun ⟨_, m, h⟩ g => ⟨_, fun i => v.move_mem (m i) g, h.move g⟩
  obtain ⟨S', bound, nhd, fr⟩ := exists_of_limits l p sub frame translate move
  have fits {T : I → Frame Ω G P} {U ψ} (m : ∀ i, T i ∈ v.frames) (h : IsLim t T U) (f : S'.Fits U ψ) (i) : S.Fits (T i) (t i • ψ) :=
    h.fits (v.subset (m i)) (nhd ▸ f.small) (bound ▸ f.wide)
  refine ⟨S', ⟨⟨v.const.upow 𝒰, s, v.rich.upow 𝒰, fr.ge, frame, translate, move,
    fun ⟨_, m, h⟩ => ⟨_, h.hasLim_space, fun i => v.const_space (m i), h.space.symm⟩, fun ⟨_, m, h⟩ ⟨_, m', h'⟩ d f f' => ?_⟩,
    fun _ => v.pt, Ground.generic_iff.2 ?_⟩, bound, nhd, rfl, rfl, .rfl, fr ▸ sub⟩
  · exact ⟨_, h.hasLim_D h' _, fun i => v.const_D (m i) (m' i) (h.disjoint h' d i) (fits m h f i) (fits m' h' f' i),
      (h.D_eq l h' (fun i => v.subset (m i)) (fun i => v.subset (m' i)) d (bound ▸ f.wide) (bound ▸ f'.wide)).symm⟩
  · rintro n U ψ _ k ⟨X, _, c, rfl⟩ y
    choose T m h using fun a => (k a).1
    have lim a := (h a).hasLim_K
    have _ (y : I → P) : HasLim fun i => block (T · i) (t i • ψ ·) (y i) := by unfold block; infer_instance
    have e (y) : block U ψ y = ulim 𝒰 fun i => block (T · i) (t i • ψ ·) (y i) := by simp [block, (h _).K]
    rw [e, e]
    exact le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit ..) (tendsto_exc_ultralimit ..) fun i =>
      v.generic.excess_block_le (m · i) (fun a => fits (m a) (h a) (k a).2 i) (c i) _

namespace Limit

variable {v 𝒰} (Λ : Limit v 𝒰 t) {A : I → Ω.Sub ι} [HasLim A] {n : ℕ} {w : Fin n → Width} {ψ : Fin n → Cell G} {s : Width} {ε : ℝ}

theorem act_ultralimit₂ (a : ∀ i, v.field (A i)) (f : Λ.var.field (ulim 𝒰 A)) (g) :
    HasLim (fun i => v.act g (A i)) ∧ Λ.var.act g (ulim 𝒰 A) = ulim 𝒰 fun i => v.act g (A i) := by
  have k {ι : Type} [Finite ι] {A : I → Ω.Sub ι} [HasLim A] (a : ∀ i, v.field (A i)) {X} (e : X = ulim 𝒰 A) :
      (Λ.var.act g).equalizer ((v.act g).upow 𝒰) X ↔ Λ.var.field X ∧ Λ.var.act g X = ulim 𝒰 fun i => v.act g (A i) := by
    simp [e, a, SubField.uprod_ultralimit (.of_forall a)]
  obtain ⟨_, r, o⟩ := HasLim.exists_on A
  refine ⟨.of_on r fun i => (v.act g).on (a i) (o i), ((k a rfl).1 (Λ.var.field_le.2 ⟨fun _ _ X c => ?_, fun U u ψ => ?_⟩ f)).2⟩
  · obtain ⟨X, _, x, rfl⟩ := Λ.const.le c
    exact (k (fun i => v.const_le (x i)) rfl).2 ⟨Λ.var.const_le c, by simp only [Λ.var.act_const g c, v.act_const g (x _)]⟩
  · obtain ⟨T, m, h⟩ := Λ.frames.1 u
    have := h.hasLim_K
    refine (k (fun i => v.field_K (m i) (t i • ψ)) (by rw [h.K, Λ.pt])).2 ⟨Λ.var.field_K u ψ, ?_⟩
    rw [Λ.var.act_K g u, h.K, Λ.pt]; simp [v.act_K g (m _)]

theorem nearShape (p : ∀ i, (t i).Pos) (h : ∀ i, v.NearShape w ψ (t i * s) ε (A i)) :
    Λ.var.NearShape w ψ s ε (ulim 𝒰 A) := by
  obtain ⟨Z, z, o⟩ := HasLim.exists_on A
  obtain ⟨W, c, room⟩ := exists_room z
  replace h i : ∃ (T : Fin n → Frame Ω G P) (R : Ω.Sub _), (∀ a, T a ∈ v.frames ∧ S.Fits (T a) (t i • s • ψ a) ∧ (T a).width = t i * (s * w a) ∧
      (T a).sites ⊆ W) ∧ v.const R ∧ On W R ∧ dist (A i) (R.relImage (block T (t i • s • ψ ·) v.pt)) ≤ ε := by
    obtain ⟨T, R, h, r, near⟩ := h i
    obtain ⟨Y, y, on, sub⟩ := Site.exists_large ((eventually_on R).and (eventually_all.2 fun a => Site.eventually_subset (T a).countable))
    obtain ⟨g, fix, into⟩ := room Y y
    simp only [Cell.scale_scale (p i), ← mul_assoc]
    refine ⟨fun a => (T a).move g, perm g R, fun a => ⟨v.move_mem (h a).1 g, (h a).2.1.move g, (h a).2.2, (Set.image_mono (sub a)).trans into⟩,
      v.const.perm_mem g r, On.mono (On.image on g) into, ?_⟩
    rw [← (perm g).dist_eq, On.fixed (o i) fix] at near; simpa only [block, Hom.map_relImage, Lax.map_pi, move_K] using near
  choose T R h r on near using h
  choose m f e sub using h
  have := HasLim.of_on c on
  have _ a := HasLim.of_on c fun i => On.mono ((T i a).on_K v.pt (t i • s • ψ a)) (sub i a)
  obtain ⟨i⟩ := nonempty_of_neBot (𝒰 : Filter I)
  have frame a : ∃ U ∈ Λ.var.frames, U.width = s * w a ∧ ∃ C, Λ.var.const C ∧ U.K Λ.var.pt (s • ψ a) ⊓ C = ulim 𝒰 fun i => (T i a).K v.pt (t i • s • ψ a) := by
    have q : (s * w a).Pos := fun k => pos_of_mul_pos_right ((e i a ▸ (T i a).width_pos) k) (p i k).le
    by_cases z : (ulim 𝒰 fun i => (T i a).K v.pt (t i • s • ψ a)) = ⊥
    · exact (Λ.var.exists_frame q).imp fun U h => ⟨h.1, h.2, ⊥, Class.bot _, by rw [z, inf_bot_eq]⟩
    replace z := Copying.rk_pos.2 z
    obtain ⟨U, h, e, -⟩ := exists_isLim 𝒰 q (e · a) c (sub · a) (half_pos z)
      (((tendsto_rk_ultralimit ..).eventually_const_le (half_lt_self z)).mono fun _ l => l.trans (rk_mono (K_le ..)))
    exact ⟨U, Λ.frames.2 ⟨_, (m · a), h⟩, e, ⊤, Class.top _, by rw [inf_top_eq, h.K, Λ.pt]⟩
  choose U u width C const eq using frame
  refine ⟨U, (Lin.Sub.pi C).comap .fst ⊓ ulim 𝒰 R, fun a => ⟨u a, ⟨Λ.var.subset (u a), Λ.nhd ▸ Cell.supp_scale (p i) (s • ψ a) ▸ (f i a).small, ?_⟩, width a⟩,
    Class.inf _ (Class.comap _ (Class.pi _ const)) (Λ.const ▸ ⟨R, this, r, rfl⟩), ?_⟩
  · rw [Λ.bound, width, ← (p i).smul_mul_le, ← e, ← Cell.peak_scale (p i)]; exact (f i a).wide
  unfold block at near
  rw [relImage, ← inf_assoc, ← Lin.Sub.comap_inf, ← relImage, block, ← Lin.Sub.pi_inf]
  simpa only [eq, ultralimit_relImage, ultralimit_pi] using dist_ultralimit_le (𝒰 := 𝒰) (.of_forall near)

end Limit

end SteinbergForms.Twin

namespace SteinbergForms.Variety

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Twin

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [Complete K] {G : DimGroup} {P P₀ : Type} [MulAction G P] [MulAction G P₀] {S : Variety Ω G P}
  {v : S.Var} {H : Set G}

theorem Ext.exists_top [IsRich K] {S₀ : Variety K G P₀} (e : S₀.Ext S) (f : S₀.IsFull) (s : e.frame '' S₀.frames ⊆ v.frames) (w : Width) (p : w.Pos) :
    ∃ T ∈ v.frames, T.width = w ∧ T.space = ⊤ := by
  obtain ⟨T, m, rfl⟩ := S₀.exists_frame p
  obtain ⟨U, c, r, -⟩ := T.exists_copy_on (Set.infinite_univ (α := Site))
  have u := f T m U c
  exact ⟨_, s ⟨U, u, rfl⟩, (e.width_eq u).trans c.width, eq_of_le_of_rk_le le_top (by simp [e.space_eq u, r])⟩

theorem Ground.HasForms.generates [IsRich Ω] (h : v.HasForms H) (top : ∀ w : Width, w.Pos → ∃ T ∈ v.frames, T.width = w ∧ T.space = ⊤) {I : Type}
    {B : Width → I → Ω.Sub Unit} {G₀ Z : Subgroup G} (sub : H ⊆ G₀) (big : ¬G₀ ≤ Z) (mem : ∀ t i, t.Pos → v.field (B t i))
    (on : ∀ i, ∃ R : Set Site, R.Countable ∧ ∀ t, t.Pos → On R (B t i))
    (shape : ∀ i, ∀ ε > 0, ∃ (n : ℕ) (w : Fin n → Width) (ψ : _), ∀ t, t.Pos → v.NearShape w ψ t ε (B t i))
    (stable : ∀ g ∈ G₀, ∀ i, ∃ i', ∀ t, t.Pos → v.act g (B t i) = B t i')
    (moves : ∀ g ∈ G₀, g ∉ Z → ∃ i, ∃ c > 0, ∀ t, t.Pos → c ≤ dist (B t i) (v.act g (B t i)))
    (trivial : ∀ z ∈ Z, ∀ T ∈ S.frames, ∀ x ψ, T.K (z • x) ψ = T.K x ψ)
    (rigid : ∀ N : Subgroup G, Z ≤ N → (∀ g ∈ G₀, ∀ x ∈ N, g * x * g⁻¹ ∈ N) → N ⊓ G₀ ≤ Z → N ≤ Z) {w : Width} (pw : w.Pos) (ψ : Cell G) {ε : ℝ}
    (pε : 0 < ε) : ∃ (n : ℕ) (s : Fin n → Width) (a : Fin n → I), (∀ k, (s k).Pos) ∧ ∀ t : Width, t.Pos → ∃ T ∈ v.frames, T.width = t * w ∧
      ∃ X : Ω.Sub (Fin n × Unit ⊕ Unit), v.const X ∧
        NearIso v.const ε T.space (fun _ : Unit => T.K v.pt (t • ψ)) ⊤ fun _ => X.relImage (.pi fun k => B (t * s k) (a k)) := by
  classical
  by_contra! bad
  let J := {s : Width // s.Pos} × I
  choose t p bad using fun j : Finset (J × ℕ) => bad j.card (fun k => (j.equivFin.symm k).1.1.1) (fun k => (j.equivFin.symm k).1.1.2) fun _ => Subtype.prop _
  obtain ⟨𝒰, large⟩ := exists_ultrafilter_le (atTop : Filter (Finset (J × ℕ)))
  obtain ⟨Λ⟩ := nonempty_limit v 𝒰 top p
  have _ (a : J) : HasLim fun j => B (t j * a.1) a.2 := have ⟨_, r, o⟩ := on a.2; .of_on r fun j => o _ ((p j).mul a.1.2)
  let A (a : J) := ulim 𝒰 fun j => B (t j * a.1) a.2
  replace shape i ε (e : ε > 0) : ∃ (n : ℕ) (w : Fin n → Width) (ψ : _), ∀ s, Λ.var.NearShape w ψ s.1 ε (A (s, i)) :=
    (shape i ε e).imp fun _ => .imp fun _ => .imp fun _ h s => Λ.nearShape (A := fun j => B (t j * ((s, i) : J).1) ((s, i) : J).2) p fun j => h _ ((p j).mul s.2)
  have field a : Λ.var.field (A a) := Λ.var.field.closed.of_dist fun ε e =>
    have ⟨_, _, _, h⟩ := shape a.2 _ (half_pos e); have ⟨_, _, m, r, d⟩ := h a.1
    ⟨_, Class.relImage _ (Λ.var.const_le r) (Λ.var.field_block (m · |>.1) _), d.trans_lt (half_lt_self e)⟩
  have act (a : J) := Λ.act_ultralimit₂ (fun j => mem _ a.2 ((p j).mul a.1.2)) (field a)
  replace moves g m n : ∃ i, ∃ c > 0, ∀ s, c ≤ dist (A (s, i)) (Λ.var.act g (A (s, i))) := (moves g m n).imp fun i => .imp fun c => .imp_right fun h s => by
    obtain ⟨_, e⟩ := act (s, i) g
    rw [e]; exact le_dist_ultralimit (.of_forall fun j => h _ ((p j).mul s.2))
  replace stable g m (a : J) : ∃ i, Λ.var.act g (A a) = A (a.1, i) := (stable g m a.2).imp fun i h =>
    (act a g).2.trans (congrArg _ (funext fun j => h _ ((p j).mul a.1.2)))
  replace trivial {z} (m : z ∈ Z) {X : Lin.Sub _ Unit} (x : Λ.var.field X) : Λ.var.act z X = X := by
    have := Λ.var.field_le (N := (Λ.var.act z).equalizer (.refl Λ.var.field)) |>.2 ⟨fun _ _ _ c => by simp [Λ.var.const_le c, Λ.var.act_const z c],
      fun U u ψ => by
        obtain ⟨T, k, h⟩ := Λ.frames.1 u
        have : U.K (z • Λ.var.pt) ψ = U.K Λ.var.pt ψ := by simp only [h.K, Pi.smul_apply, trivial z m _ (v.subset (k _))]
        simp [Λ.var.field_K u, Λ.var.act_K z u, this]⟩ x
    simp at this; exact this.2
  have undo g a : Λ.var.act g⁻¹ (Λ.var.act g (A a)) = A a := by rw [← Λ.var.act.mul_apply _ _ (field a), mul_inv_cancel, Λ.var.act.one_apply (field a)]
  let N : Subgroup G :=
    { carrier := {g | ∀ a, Λ.var.act g (A a) = A a}
      one_mem' a := Λ.var.act.one_apply (field a)
      mul_mem' x y a := by rw [Λ.var.act.mul_apply _ _ (field a), x, y]
      inv_mem' {g} x a := by simpa only [x a] using undo g a }
  replace rigid := rigid N (fun z m a => trivial m (field a))
    (fun g m x n a => have ⟨i, e⟩ := stable g m a; by rw [Λ.var.act.mul_apply _ _ (field a), Λ.var.act.mul_apply _ _ (field a), e, n, ← e, undo])
    fun g m => by_contra fun n => have ⟨i, c, p, h⟩ := moves g m.2 n; p.not_ge (by simpa only [m.1 _, dist_self] using h ⟨1, Width.pos_one⟩)
  have varies : Λ.var.Varies (Λ.var.const.adjoin A) H := by
    obtain ⟨g, m, n⟩ := SetLike.not_le_iff_exists.1 big
    obtain ⟨i, c, pc, far⟩ := moves g m n
    refine ⟨Unit, inferInstance, c, pc, fun ε e => (shape i ε e).imp fun _ => .imp fun _ => .imp fun _ h => ?_⟩
    refine (Continuous.tendsto' (f := fun (x : ℝ) _ => x) (by fun_prop) 0 (0 : Width) rfl).frequently ((frequently_gt_nhds 0).mono fun x p => ?_)
    exact ⟨fun _ => p, _, field _, fun u m => (stable u (sub m) _).elim fun _ e => e ▸ Λ.var.const.adjoin_self A _, h ⟨_, fun _ => p⟩, g, far _⟩
  have span : (Λ.var.const.adjoin A).toClass ≤ Λ.var.const.span A :=
    SubField.adjoin_le_class (Class.closed_span _ _) (Class.le_span _ _) fun q a => (Class.closed_span _ _).of_dist fun ε p => by
      obtain ⟨Θ, c, -, d⟩ := Λ.var.rich.constantElement_iff_exists_packing.1 (Λ.var.field_le_overfield_const (field a)) q ε p
      refine ⟨Θ.relImage (A a), Class.relImage _ (Class.le_span _ _ c) (Class.span_self _ A a), ?_⟩
      rw [dist_comm]; convert d using 2; generalize A a = Y; ext; simp [mem_turn, Lin.Sub.Rel, Unique.forall_iff]
  obtain ⟨R, r, room⟩ := exists_room Set.countable_empty
  have frame j : ∃ T ∈ v.frames, T.width = t j * w ∧ T.space = ⊤ ∧ T.sites ⊆ R :=
    have ⟨T, m, e, s⟩ := top _ ((p j).mul pw); have ⟨g, _, k⟩ := room _ T.countable; ⟨_, v.move_mem m g, e, by simp [s], k⟩
  choose T m wd sp sites using frame
  obtain ⟨U, u, -⟩ := Frame.exists_isLim 𝒰 pw wd r sites one_pos (by simp [sp])
  have x := Λ.var.field_K (Λ.frames.2 ⟨_, m, u⟩) ψ
  obtain ⟨_, y, d⟩ := Class.closure_iff.1 (span <| (h.of_limits p Λ.const.ge (fun T _ m h => Λ.frames.2 ⟨T, m, h⟩) Λ.subset).mem_of_fixed
    (Λ.var.const.le_adjoin A) (SubField.adjoin_le.2 ⟨Λ.var.const_le, field⟩) varies x fun g f =>
      trivial (rigid fun a => f _ (Λ.var.const.adjoin_self A a)) x) ε pε
  obtain ⟨k, a, _, c, rfl⟩ := Class.adjoin_iff_pi.1 y
  obtain ⟨X, _, x, rfl⟩ := Λ.const.le c
  have := u.hasLim_K
  rw [u.K, Λ.pt, ← ultralimit_pi fun j e => B (t j * (a e).1) (a e).2, ← ultralimit_relImage] at d
  obtain ⟨j, d, sub⟩ := (((tendsto_dist_ultralimit ..).eventually_lt_const d).and (large (eventually_all.2 fun e => eventually_finset_mem_atTop (a e, e.1)))).exists
  let f e := j.equivFin ⟨_, sub e⟩
  have ne := sp j ▸ (T j).space_ne_bot
  refine bad j _ (m j) (wd j) ((X j).relComp (relOfMat (.pull (Prod.map f id)))) (Class.relComp _ (x j) (Class.relOfMat _)) fun _ _ =>
    ⟨⊤, ⊤, relOfMat 1, Class.top _, Class.top _, Class.relOfMat _, Class.top _, Class.top _, ne, ne, ?_, fun _ => ?_⟩
  · constructor <;> simp [sp, ← relPreimage_top, ← relImage_top, ← relImage_bot, ← relPreimage_bot]
  simp only [relImage_relComp, relImage_relOfMat, map_pi_of_injective (f := f) fun _ _ e => Fin.ext congr($(j.equivFin.injective e).1.2)]
  simpa [sp, f] using d.le

end SteinbergForms.Variety
