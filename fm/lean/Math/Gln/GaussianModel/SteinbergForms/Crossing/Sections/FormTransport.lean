import Gln.GaussianModel.SteinbergForms.Crossing.Sections.LineBundleSplitting
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Twigs Stage
open GaussianFoundations.Laurent (Op)
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor K] [Complete K] [IsRich K] {G : DimGroup} {P Q ι : Type} [MulAction G P] [MulAction G Q] [Finite ι]
  {S : Variety Ω G P} {V : Variety K G Q} {v : S.Var} {v' : V.Var} (f : v.toGround.Hom v'.toGround) {𝒱 : Ultrafilter ℕ} {X : Ω.Sub ι}

omit [IsRich Ω] in
theorem exists_op (g : Ω.Map Unit Unit) : ∃ x : Op Ω, x.graph = g.graph := by
  obtain ⟨x, rfl, -⟩ := exists_mat (P := ⊤) (g := g) trivial
  exact ⟨x () (), rel_ext (by simp [Laurent.unit_fun_eq])⟩

def onField : PartialFieldEmb v.field K := (v.exists_hom v' f).choose

theorem onField_const (c : v.const X) : onField f X = f.emb X := (v.exists_hom v' f).choose_spec.1 c
theorem onField_K {T} (m : T ∈ v.frames) (ψ) : onField f (T.K v.pt ψ) = (f.frame T).K v'.pt ψ := ((v.exists_hom v' f).choose_spec.2 T m ψ).trans (by simp)

theorem onField_mem (h : v.field X) : v'.field (onField f X) ∧ ∀ g, onField f (v.act g X) = v'.act g (onField f X) := by
  have mem {ι : Type} [Finite ι] {X : Ω.Sub ι} (h : v.field X) : v'.field (onField f X) := by
    let N := ((onField f).symm.restrict (inf_le_left (b := v'.field))).range
    have of {ι : Type} [Finite ι] {X : Ω.Sub ι} (h : v.field X) (k : v'.field (onField f X)) : N X := ⟨_, ⟨⟨X, h, rfl⟩, k⟩, (onField f).symm_apply_apply h⟩
    obtain ⟨_, ⟨⟨X, m, rfl⟩, k⟩, e⟩ := (v.field_le (N := N)).2 ⟨fun _ _ _ c => of (v.const_le c) (onField_const f c ▸ v'.const_le (f.const c)),
      fun T m ψ => of (v.field_K m ψ) (onField_K f m ψ ▸ v'.field_K (f.mem m) ψ)⟩ h
    exact ((onField f).symm_apply_apply m).symm.trans e ▸ k
  refine ⟨mem h, fun g => ?_⟩
  let σ : PartialFieldEmb v.field K := (onField f).comp (v.act g) fun _ _ _ => v.act.mem g
  let τ : PartialFieldEmb v.field K := (v'.act g).comp (onField f) fun _ _ _ => mem
  refine (PartialFieldEmb.equalizer_apply.1 ((v.field_le (N := σ.equalizer τ)).2 ⟨fun _ _ X c => PartialFieldEmb.equalizer_apply.2 ⟨⟨v.const_le c, v.const_le c⟩, ?_⟩,
    fun T m ψ => PartialFieldEmb.equalizer_apply.2 ⟨⟨v.field_K m ψ, v.field_K m ψ⟩, ?_⟩⟩ h)).2
  all_goals change onField f (v.act g _) = v'.act g (onField f _)
  · rw [v.act_const g c, onField_const f c, v'.act_const g (f.const c)]
  · rw [v.act_K g m, onField_K f m, v'.act_K g (f.mem m), T.K_smul, onField_K f m, Frame.K_smul]

variable (fits : ∀ {T ψ}, T ∈ v.frames → S.Fits T ψ → V.Fits (f.frame T) ψ)

include fits in
theorem formulas_map {J : Type} [Fintype J] {w} {s : J → Op (FieldUltrapower 𝒱 Ω)} {t : J → Op (FieldUltrapower 𝒱 K)} (m : ∀ l, v.field.upow 𝒱 (s l).graph)
    (e : ∀ l, (t l).graph = PartialFieldEmb.uprod 𝒱 (fun _ => onField f) (s l).graph) : v.Formulas 𝒱 w s → v'.Formulas 𝒱 w t := by
  rintro ⟨X, eq, h⟩
  choose x ex mx using fun l => exists_limOp (fun _ => (Vars.single v).rich_field) (m l) Set.countable_empty (by simp)
  replace mx (l i) : v.field (x l i).graph := (mx l i).1
  refine ⟨fun i l => onField f (x l i).graph, fun l => by rw [e, ← ex, graph_limOp, PartialFieldEmb.uprod_ultralimit _ (mx l)], fun ε p => ?_⟩
  filter_upwards [h _ (half_pos p), eventually_all.2 fun l => (ultralimit_eq_iff.1 ((eq l).symm.trans (ex l ▸ graph_limOp (x l)))).eventually_le_const (half_pos p)]
  rintro i ⟨T, m, T', m', α, β, κ, _, d, a, b, a₀, b₀, wide, size, q, c, mq, ker, h⟩ near
  have unit {T} (m : T ∈ v.frames) : (f.frame T).unit = T.unit := by simpa using f.unit_eq m
  have space {T} (m : T ∈ v.frames) := And.intro (v.const_le (v.const_space m)) ((onField_const f (v.const_space m)).trans (f.map_space m))
  have pow {A : Ω.Sub Unit} (m : v.field A) : onField f (A.pow κ) = (onField f A).pow κ := (onField f).map_pow m
  have box : v.field (T.box T' v.pt α β) := Class.sup _ (Class.inf _ (v.field_K m α) (space m').1) (Class.inf _ (space m).1 (v.field_K m' β))
  have both := Class.inf _ (space m).1 (space m').1
  refine ⟨_, f.mem m, _, f.mem m', α, β, κ, inferInstance, by rwa [f.sites_eq m, f.sites_eq m'], fits m a, fits m' b, a₀, b₀, by simpa [f.width_eq m, f.width_eq m'] using wide,
    by rw [unit m, unit m']; linarith, (onField f).onMap q, fun l => (onField f).onMap (c l), (onField f).graph_onMap mq ▸ (onField_mem f mq).1, ?_, fun l => ?_⟩
  · convert (onField f).mono (Class.pow _ box) (Class.HasMap.preimage mq (Class.bot _)) ker using 1
    · rw [pow box, Frame.box, Frame.box, (onField f).map_sup (Class.inf _ (v.field_K m α) (space m').1) (Class.inf _ (space m).1 (v.field_K m' β)),
        (onField f).map_inf (v.field_K m α) (space m').1, (onField f).map_inf (space m).1 (v.field_K m' β), onField_K f m, onField_K f m', (space m).2, (space m').2]
    · rw [(onField f).map_preimage mq (Class.bot _), (onField f).map_bot]
  have mc : v.field.HasMap (c l) := v.const_le (h l).1
  refine ⟨by rw [(onField f).graph_onMap mc, onField_const f (h l).1]; exact f.const (h l).1, ?_, ?_⟩
  · have := (onField f).mono (mc.image (Class.top _)) (Class.pow _ both) (h l).2.1
    rwa [(onField f).map_image mc (Class.top _), (onField f).map_top, pow both, (onField f).map_inf (space m).1 (space m').1, (space m).2, (space m').2] at this
  rw [← (onField f).onMap_comp mq mc, (onField f).graph_onMap (Class.HasMap.comp mq mc), (onField f).dist_eq (Class.HasMap.comp mq mc) (mx l i)]
  linarith [dist_triangle (q.comp (c l)).graph (X i l) (x l i).graph, near l, (h l).2.2]

variable [S.Smooth] (free : (𝒱 : Filter ℕ) ≤ atTop)

def onStage : SitedFieldEmbedding (stageOf v free).K (FieldUltrapower 𝒱 K) := (PartialFieldEmb.uprod 𝒱 fun _ => onField f).after (stageOf v free).field.incl fun _ _ => (stageOf v free).field.incl_mem

theorem onStage_eq {x : Op (stageOf v free).K} {a : ℕ → _} (m : ∀ i, v.field (a i)) (e : ((stageOf v free).up x).graph = ulim 𝒱 a) :
    (push (onStage f free) x).graph = ulim 𝒱 fun i => onField f (a i) := by
  rw [← PartialFieldEmb.uprod_ultralimit _ m, ← e, graph_push]; exact congrArg (PartialFieldEmb.uprod 𝒱 (fun _ => onField f) ·) (graph_push (stageOf v free).field.incl).symm

theorem exists_terms (x : Op (stageOf v free).K) : ∃ a : ℕ → _, (∀ i, v.field (a i)) ∧ ((stageOf v free).up x).graph = ulim 𝒱 a :=
  have ⟨y, e, m⟩ := exists_limOp (fun _ => (Vars.single v).rich_field) (field_up x) Set.countable_empty (by simp)
  ⟨_, (m · |>.1), e ▸ graph_limOp y⟩

include fits in
theorem isForms_push (onto : v'.const = f.emb.range) (frames : v'.frames ⊆ f.frame '' v.frames)
    {R : (stageOf v free).Roots} (𝒜 : R.base.Forms) : v'.IsForms 𝒱 (pushForms (onStage f free) 𝒜.toForms) where
  const := by
    have c := (isForms 𝒜).const
    refine le_antisymm ?_ fun κ fin A h => ?_
    · rintro _ _ _ ⟨A, m, rfl⟩
      obtain ⟨a, -, k, e⟩ := c.le ⟨A, m, rfl⟩
      exact ⟨_, inferInstance, fun i => onField_const f (k i) ▸ f.const (k i), (PartialFieldEmb.uprod_ultralimit _ fun i => v.const_le (k i)).symm.trans (congrArg _ e)⟩
    have : Finite κ := fin
    obtain ⟨b, _, m, rfl⟩ := h
    rw [onto] at m
    choose a k e using m
    obtain ⟨A, m, eq⟩ := c.ge ⟨a, inferInstance, k, rfl⟩
    exact ⟨A, m, (congrArg (PartialFieldEmb.uprod 𝒱 (fun _ => onField f) ·) eq).trans ((PartialFieldEmb.uprod_ultralimit _ fun i => v.const_le (k i)).trans
      (congrArg _ (funext fun i => (onField_const f (k i)).trans (e i))))⟩
  field := by
    rintro _ _ _ ⟨x, -, rfl⟩
    obtain ⟨a, m, e⟩ := exists_terms free x
    exact ⟨_, inferInstance, fun i => (onField_mem f (m i)).1, (onStage_eq f free m e).symm⟩
  translate := by
    obtain ⟨t, one, mul, h⟩ := (isForms 𝒜).translate
    refine ⟨t, one, mul, fun g => ⟨(h g).1, ?_⟩⟩
    rintro L L' _ ⟨x, hom, rfl⟩ y ⟨b, mb, eb, ey⟩
    obtain ⟨a, m, e⟩ := exists_terms free x
    have e' : ((stageOf v free).up (push (shift v free g) x)).graph = ulim 𝒱 fun i => v.act (g i) (a i) := by
      rw [incl_shift g m (e.symm.trans (graph_push ..)), ← graph_push, ← graph_push]; rfl
    obtain ⟨z, hom, ez⟩ := (h g).2 L L' _ ⟨x, hom, rfl⟩ _ ⟨a, m, e, e'⟩
    refine ⟨z, hom, Op.graph_inj.1 ((onStage_eq f free (fun i => v.act.mem _ (m i)) (ez ▸ e')).trans ?_)⟩
    rw [ey, ← PartialFieldEmb.uprod_ultralimit (v'.act <| g ·) mb, ← eb.symm.trans (onStage_eq f free m e) |>.symm, PartialFieldEmb.uprod_ultralimit _ fun i => (onField_mem f (m i)).1]
    exact congrArg _ (funext fun i => (onField_mem f (m i)).2 _)
  charts {w T'} h := by
    choose T m e using fun i => frames (h i).1
    obtain rfl := funext e
    obtain ⟨t, thin, h⟩ := (isForms 𝒜).charts (w := w) fun i => ⟨m i, by simpa [f.width_eq (m i)] using (h i).2⟩
    refine ⟨t, thin, fun α a => ?_⟩
    obtain ⟨L, n, q, l, wide, lim, hq, sub, gen⟩ := h α a
    have mq (i) : v.field.HasMap (q i) := (hq i).1
    have ms (i) := Class.pow (κ := Fin (n i)) _ (v.const_le (v.const_space (m i)))
    have space (i) : onField f ((T i).space.pow (Fin (n i))) = (f.frame (T i)).space.pow _ := by
      rw [(onField f).map_pow (v.const_le (v.const_space (m i))), onField_const f (v.const_space (m i)), f.map_space (m i)]
    have range {i} {c : Ω.Map Unit (Fin (n i))} (k : v.field.HasMap c) : ((onField f).onMap c).range ≤ (f.frame (T i)).space.pow _ ↔ c.range ≤ (T i).space.pow _ := by
      rw [← (onField f).le_iff (k.image (Class.top _)) (ms i), (onField f).map_image k (Class.top _), (onField f).map_top, space]
    have graph {z} {c : ∀ i, Ω.Map Unit (Fin (n i))} (k : ∀ i, v.field.HasMap (c i)) (e : ((stageOf v free).up z).graph = ulim 𝒱 fun i => ((q i).comp (c i)).graph) :
        (push (onStage f free) z).graph = ulim 𝒱 fun i => (((onField f).onMap (q i)).comp ((onField f).onMap (c i))).graph := by
      simp only [onStage_eq f free (fun i => (mq i).comp (k i)) e, ← (onField f).onMap_comp (mq _) (k _), (onField f).graph_onMap ((mq _).comp (k _))]
    refine ⟨L, n, fun i => (onField f).onMap (q i), l, wide, lim.congr fun i => by simp [← f.unit_eq (m i)],
      fun i => ⟨(onField f).graph_onMap (mq i) ▸ (onField_mem f (mq i)).1, ?_⟩, ?_, fun δ p => ?_⟩
    · have := congrArg (onField f ·) (hq i).2
      rwa [(onField f).map_inf (ms i) ((mq i).preimage (Class.bot _)), space, (onField f).map_preimage (mq i) (Class.bot _), (onField f).map_bot,
        (onField f).map_pow (v.field_K (m i) _), onField_K f (m i)] at this
    · rintro y ⟨c', h, e⟩
      have back (i) : ∃ c : Ω.Map _ _, v.const c.graph ∧ (onField f).onMap c = c' i := by
        obtain ⟨A, k, e⟩ := onto.le (h i).1
        have g := (f.emb.symm.graph_onMap (onto.le (h i).1)).trans (e ▸ f.emb.symm_apply_apply k)
        exact ⟨_, g ▸ k, Lin.Map.graph_injective (by rw [(onField f).graph_onMap (v.const_le (g ▸ k)), g, onField_const f k, e])⟩
      choose c k eq using back
      obtain rfl := funext eq
      choose x ex using fun i => exists_op ((q i).comp (c i))
      have g := (graph_limOp (𝒰 := 𝒱) x).trans (congrArg _ (funext ex))
      obtain ⟨z, hom, ez⟩ := sub ⟨c, fun i => ⟨k i, (range (v.const_le (k i))).1 (h i).2⟩, g⟩
      exact ⟨z, hom, Op.graph_inj.1 ((graph (fun i => v.const_le (k i)) ((congrArg _ ez).trans g)).trans e.symm)⟩
    obtain ⟨r, y, h, len⟩ := gen δ p
    choose z _ ez using fun i => sub (h i).1
    obtain rfl : (fun i => (stageOf v free).up (z i)) = y := funext ez
    refine ⟨r, fun i => push (onStage f free) (z i), fun i => ⟨(h i).1.elim fun c k => ⟨_, fun i => ⟨?_, (range (v.const_le (k.1 i).1)).2 (k.1 i).2⟩,
      graph (fun i => v.const_le (k.1 i).1) k.2⟩, by simpa using! (h i).2⟩, fun E l w => (len_push _ _ _ (.of fun _ => z)).trans ((len_push (stageOf v free).field.incl _ _ _).symm.trans (len E l w))⟩
    rw [(onField f).graph_onMap (v.const_le (k.1 i).1), onField_const f (k.1 i).1]; exact f.const (k.1 i).1
  twigs p := by
    obtain ⟨L, l, w, h⟩ := (isForms 𝒜).twigs p
    refine ⟨L, l, w, fun s m w' le => ?_⟩
    choose x m e using m
    obtain ⟨u, mu, unit, a, b⟩ := h _ (fun l => ⟨x l, m l, rfl⟩) w' le
    obtain ⟨u, rfl⟩ := exists_up (X := stageOf v free) mu
    have map {J : Type} [Fintype J] {w} (x : J → Op (stageOf v free).K) := formulas_map f fits (w := w) (t := (push (onStage f free) <| x ·)) (field_up <| x ·)
      fun _ => by rw [graph_push]; exact congrArg (PartialFieldEmb.uprod 𝒱 (fun _ => onField f) ·) (graph_push (stageOf v free).field.incl).symm
    obtain ⟨c, mc, ec⟩ := exists_terms free u
    refine ⟨push (onStage f free) u, ⟨_, inferInstance, fun i => (onField_mem f (mc i)).1, (onStage_eq f free mc ec).symm⟩,
      isUnit_of_norm (by
        rw [norm_push, ← norm_push (stageOf v free).field.incl, ← Op.rk_range]
        exact le_of_eq_of_le (by simp) (rk_mono (a := ⊤) fun z _ => Op.mem_range.2 ⟨_, congr($unit.mul_val_inv (z ()))⟩)), ?_, ?_⟩
    · simpa only [map_mul, ← e] using! map (x · * u) (by simpa only [map_mul] using! a)
    · convert map ![1, u] (by convert b with i; fin_cases i <;> simp) with i; fin_cases i <;> simp

end SteinbergForms.Sections
