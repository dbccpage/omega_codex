import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.RightFractions

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Stage
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ a b : Type} [MulAction G P] [Fintype ι] [DecidableEq ι] [Finite κ] [Fintype a] [Fintype b]

set_option linter.unusedSectionVars false

theorem Stage.Roots.len_eq {X : Stage G ι} [X.Rooted] (R : X.Roots) {M : X.Root} {n} (w : M.width = root n) (f : Matrix a b (Op X.K)) :
    M.len (f.map X.up) = (R n).len (f.map X.up) := by
  let R' : X.Roots := ⟨Function.update R n M, fun m => by by_cases e : m = n <;> simp [e, w, R.width]⟩
  obtain ⟨U, u, o⟩ := exists_on_family fun p : a × b => (f p.1 p.2).graph
  obtain ⟨t, w, d⟩ := X.exists_wide (fun j => (root_pos n j).le) u
  obtain ⟨Y, s, e⟩ := t.exists_isStar
  rw [w] at s; rw [Star.sites_eq e] at d
  choose κ _ y m l using (R.base.vols_le · s)
  have eq {a b} [Fintype a] [Fintype b] (R : X.Roots) (m) (f : Matrix a b _) : R.base.len m f = (R m).len (f.map X.up) := rfl
  have ev : ∀ᶠ m in atTop, R' m = R m := (eventually_ne_atTop n).mono fun _ h => Function.update_of_ne h ..
  have := tendsto_nhds_unique_of_eventuallyEq
    (R'.base.tendsto_len (f := f) s (fun p q => On.compl (o (p, q)) d.symm) m (ev.mono fun k h => by rw [eq, h, ← eq]; exact l k))
    (R.base.tendsto_len (f := f) s (fun p q => On.compl (o (p, q)) d.symm) m (.of_forall l)) (ev.mono fun _ h => by simp only [eq, h])
  rwa [eq, eq, show R' n = M from Function.update_self ..] at this

section
variable {F k : SubField Ω} (σ : PartialFieldEmb F Ω) {x : Op Ω} {Y : Gen Ω} {N K : Ω.Sub Unit} {n : ℕ}

def actOp (x : Op Ω) : Op Ω := push (σ.after F.incl fun _ _ => F.incl_mem) (Function.invFun (push F.incl) x)

theorem actOp_push (y) : actOp σ (push F.incl y) = push (σ.after F.incl fun _ _ => F.incl_mem) y := congrArg _ (Function.leftInverse_invFun (push_injective _) y)

theorem exists_incl (h : F x.graph) : ∃ y, push F.incl y = x := (exists_push _ (F.incl_toLin h)).imp fun _ => And.right

theorem graph_actOp (h : F x.graph) : (actOp σ x).graph = σ x.graph := by obtain ⟨y, rfl⟩ := exists_incl h; simp [actOp_push]

theorem IsChart.exists_act (h : IsChart F Y N K n) (c : k N) (f : F K) (l : k ≤ F) (mem : ∀ {A : Ω.Sub (Unit ⊕ Unit)}, F A → F (σ A))
    (fix : ∀ {κ : Type} [Finite κ] {A : Ω.Sub κ}, k A → σ A = A) :
    ∃ Z, IsChart F Z N (σ K) n ∧ Z.sites = Y.sites ∧ ∀ x ∈ sec k Y N, F x.graph ∧ actOp σ x ∈ sec k Z N := by
  obtain ⟨I, _, e, card, r, le⟩ := h.out
  choose y eq using fun q => exists_incl (h.field _ (r.le ⟨q, rfl⟩))
  obtain rfl := funext eq
  let τ := σ.after F.incl fun _ _ => F.incl_mem
  have m (q) := r.le ⟨q, rfl⟩
  refine ⟨⟨Y.sites, .range (push τ ∘ y), Y.countable, by rintro _ ⟨q, rfl⟩; simpa using Y.on (m q)⟩, ⟨⟨h.on.1, σ.on f h.on.2⟩,
    Set.forall_mem_range.2 fun q => by simpa [τ] using mem (F.incl_mem _), Set.forall_mem_range.2 fun q => ?_, I, ‹_›, _, card, rfl, 
    (congrArg (n * · : ℝ → ℝ) (fix c ▸ σ.exc_apply_apply (l c) f :)).trans_le (le.trans_eq ?_)⟩, rfl, fun x i => ?_⟩
  · simpa [push, τ] using σ.mono f (ker_mem (h.field _ (m q))) (h.kills _ (m q))
  · have e := (F.incl.rk_eq ((mat (row y)).image ((F.toLin N).pow I))).trans (τ.rk_eq _).symm
    rwa [Hom.map_image, Hom.map_image, onMap_mat, onMap_mat, Lax.map_pow, Lax.map_pow, show τ (F.toLin N) = σ (F.incl _) from rfl, F.incl_toLin (l c), fix c] at e
  obtain ⟨ξ, hξ, rfl⟩ := (mem_sec r).1 i
  choose z e using fun q => exists_incl (l (hξ q).1)
  have same (q) : push τ (z q) = ξ q := Op.graph_inj.1 (by rw [← actOp_push, e, graph_actOp σ (l (hξ q).1), fix (hξ q).1])
  refine ⟨op_sum fun q => op_mul (h.field _ (m q)) (l (hξ q).1), (mem_sec rfl).2 ⟨ξ, hξ, ?_⟩⟩
  simpa [e, same, τ] using (actOp_push σ (∑ q, y q * z q)).symm

end

def conj (g : G) (ψ : Cell G) : Cell G := g⁻¹ • ψ.about g

theorem conj_conj (g : G) (ψ : Cell G) : conj g (conj g⁻¹ ψ) = ψ := by ext; simp [conj, mul_assoc]

theorem tendsto_conj (g : G) : Tendsto (conj g) G.thin G.thin :=
  (Cell.tendsto_comap_thin (e := (Homeomorph.mulLeft g).trans (.mulRight g⁻¹)) (by simp) 1 Width.pos_one).congr fun _ => by ext; simp [conj]

variable [IsRich Ω] {S : Variety Ω G P} [S.Smooth] (v : S.Var) {𝒰 : Ultrafilter ℕ} (free : (𝒰 : Filter ℕ) ≤ atTop) (g : ℕ → G)

abbrev stageOf : Stage G Unit := (Vars.single v).stage free

theorem act_K {T} (m : T ∈ v.frames) (g ψ) : v.act g (T.K v.pt ψ) = (T.translate g).K v.pt (conj g ψ) := by simp [v.act_K g m, conj, T.K_smul]

def shift : SitedFieldEmbedding (stageOf v free).K (stageOf v free).K := ((PartialFieldEmb.uprod 𝒰 (v.act <| g ·)).after (stageOf v free).field.incl fun _ _ => (stageOf v free).field.incl_mem).codRestrict _ fun _ _ A => by
  obtain ⟨a, _, m, e⟩ := SubField.uprod_apply.1 ((stageOf v free).field.incl_mem A)
  exact SubField.uprod_apply.2 ⟨_, inferInstance, fun i => v.act.mem (g i) (m i), (PartialFieldEmb.uprod_ultralimit (v.act <| g ·) m).symm.trans (congrArg _ e)⟩

variable {v free}

theorem incl_shift {A : (stageOf v free).K.Sub κ} {a : ℕ → Ω.Sub κ} (m : ∀ i, v.field (a i)) (e : ulim 𝒰 a = (stageOf v free).field.incl A) :
    ulim 𝒰 (fun i => v.act (g i) (a i)) = (stageOf v free).field.incl (shift v free g A) :=
  (PartialFieldEmb.uprod_ultralimit (v.act <| g ·) m).symm.trans ((congrArg _ e).trans (by rw [shift, SitedFieldEmbedding.incl_codRestrict]; rfl))

theorem shift_one : shift v free 1 = .id _ := by
  ext1 _ _ A
  obtain ⟨a, _, m, e⟩ := SubField.uprod_apply.1 ((stageOf v free).field.incl_mem A)
  exact (stageOf v free).field.incl.toEmb.eq_iff.1 ((incl_shift 1 m e).symm.trans (.trans (congrArg _ (funext fun i => v.act.one_apply (m i))) e))

theorem shift_mul (h) : shift v free (g * h) = (shift v free h).comp (shift v free g) := by
  ext1 _ _ A
  obtain ⟨a, _, m, e⟩ := SubField.uprod_apply.1 ((stageOf v free).field.incl_mem A)
  exact (stageOf v free).field.incl.toEmb.eq_iff.1 ((incl_shift _ m e).symm.trans (.trans (congrArg _ (funext fun i => v.act.mul_apply _ _ (m i)))
    (incl_shift h (fun i => v.act.mem _ (m i)) (incl_shift g m e))))

theorem shift_inv (x) : push (shift v free g⁻¹) (push (shift v free g) x) = x :=
  Op.graph_inj.1 (by simpa [shift_one] using congr($((shift_mul (v := v) (free := free) g g⁻¹).symm) x.graph))

theorem len_shift_le (R : (stageOf v free).Roots) (n) (f : Matrix a b (Op (stageOf v free).K)) : (R n).len ((f.map (push (shift v free g))).map (stageOf v free).up) ≤ (R n).len (f.map (stageOf v free).up) := by
  obtain ⟨s, o⟩ := (R n).exists_off fun _ : Unit => (stageOf v free).field.incl (mat f).ker
  obtain ⟨a, _, m, o, e⟩ := exists_ultralimit_mem_on ((stageOf v free).field.incl_mem _) (o ())
  have w : ((R n).move s).width = _ := R.width n
  rw [← (R n).len_move s (f.map _)]
  generalize (R n).move s = T at o w
  let M : (stageOf v free).Root := { T with tuple i := ⟨fun j => ((T.tuple i).frame j).translate (g i), (T.tuple i).disjoint⟩, mem i j := v.translate_mem (T.mem i j) _ }
  have ker {K K' : Lin} [Tensor K] [Tensor K'] (j : SitedFieldEmbedding K K') {a} [Fintype a] (f : Matrix a b (Op K)) : (mat (f.map (push j))).ker = j (mat f).ker := by
    rw [Hom.map_preimage, onMap_mat, Lax.map_bot]; rfl
  have q (i) : On M.sitesᶜ (v.act (g i) (a i)) := (v.act _).on (m i) (o i)
  rw [← R.len_eq (M := M) w, Root.len, Root.len, show (stageOf v free).up = push _ from rfl, ker, ker, ker, ← incl_shift g m e, ← e, M.size_eq (on_ultralimit (.of_forall q)),
    T.size_eq (on_ultralimit (.of_forall o))]
  obtain ⟨y, _, h⟩ := exists_ultralimit_eq (T.Γ (ulim 𝒰 a))
  refine sub_le_sub_left (div_le_div_of_nonneg_right (rk_mono (h.ge.trans ((M.le_sections q).2 fun ε p => ((T.le_sections o).1 h.le ε p).mono fun i h => ?_))) T.unit_pos.le) _
  filter_upwards [(tendsto_pi.2 fun j => (tendsto_conj (g i)⁻¹).comp (tendsto_eval_pi _ j)).eventually h] with β ⟨B, c, l, h⟩
  refine ⟨B, c, l, h.trans_eq' (congrArg _ (congrArg₂ (· / ·) ?_ (by simp [areas, conj])))⟩
  have k := v.field_K (T.mem i ()) (conj (g i)⁻¹ (β ()))
  have := (v.act (g i)).exc_apply_apply (v.const_le c) (Class.sup _ (m i) (Class.pow _ k))
  rw [v.act_const _ c, (v.act _).map_sup (m i) (Class.pow _ k), (v.act _).map_pow k, act_K v (T.mem i ()), conj_conj] at this
  simpa [Vars.K, Vars.kernels] using! this.symm

theorem exists_colouredForest {w : Width} (p : 0 ≤ w) : ∃ s ∈ (stageOf v free).twigs, ∃ t ∈ (stageOf v free).twigs, s.width = w ∧ t.width = w ∧ s.gen.ops.MapsTo (push (shift v free g)) t.gen.ops := by
  choose T m e using fun i : ℕ => v.exists_frame ((Width.pos_const.2 (Nat.one_div_pos_of_nat (n := i))).add p)
  choose ψ f f' using fun i => (((stageOf v free).eventually_fine i (T i).width_pos).and ((tendsto_conj (g i)).eventually ((stageOf v free).eventually_fine i (T i).width_pos))).exists
  have lim : Tendsto (fun i => (T i).width) 𝒰 (𝓝 w) := tendsto_pi_nhds.2 fun a => by simpa [e] using (stageOf v free).tendsto_inv.add_const (w a)
  obtain ⟨t, -, wt, h⟩ := (stageOf v free).exists_leaf () m f lim
  choose Z c st sec using fun i => (t.chart i).exists_act (v.act (g i)) (t.const i) (t.field i) v.const_le (v.act.mem _) (v.act_const _)
  have size (i) : (t.twig i).size = (T i).unit * (conj (g i) (ψ i)).area := by simp [FrameWithGenericSections.size, h, conj]
  obtain ⟨t', ⟨-, wt', h'⟩, ev⟩ := (stageOf v free).exists_of_charts () (T := fun i => (T i).translate (g i)) (fun i => v.translate_mem (m i) _) f' lim (E := Z) (n := t.n)
    (fun i => by have := c i; rwa [t.space_eq, t.ker_eq, (h i).1, (h i).2, 
      show v.act (g i) ((T i).K (((stageOf v free).vars i).var t.factor).pt _) = _ from act_K v (m i) ..] at this)
    (fun i => size i ▸ t.le_one i) (by simpa only [size] using! t.tendsto_size)
  obtain ⟨⟨s, a⟩, s', b⟩ := And.intro t.exists_stem t'.exists_stem
  refine ⟨s, ⟨t, a⟩, s', ⟨t', b⟩, a.width ▸ wt, b.width ▸ wt', fun x i => up_injective.mem_set_image.1 (show _ ∈ ((stageOf v free).upGen s'.gen).ops from b.gen ▸ ?_)⟩
  obtain ⟨i, o⟩ : (stageOf v free).up x ∈ t.gen.ops := a.gen ▸ ⟨x, i, rfl⟩
  obtain ⟨y, i, e⟩ := mem_forms.1 i
  replace sec (k) := sec k _ (i k)
  refine ⟨mem_forms.2 ⟨fun i => actOp (v.act (g i)) (y i), fun i => ?_, Op.graph_inj.1 ?_⟩,
    On.mono (S := t.sites) (by simpa using o) (Set.iUnion_mono fun i => (st i).ge.trans (ev i).2 : t.sites ⊆ t'.sites)⟩
  · simpa only [Twigs.sec, ev, Leaf.space_eq, h, h'] using! (sec i).2
  simp only [graph_limOp, graph_actOp _ (sec _).1, graph_up, graph_push]
  exact incl_shift g (sec · |>.1) (by rw [← graph_limOp, ← graph_up, ← e])

theorem isSymmetry (R : (stageOf v free).Roots) : R.base.IsSymmetry (shift v free g) :=
  ⟨fun x => ⟨_, inv_inv g ▸ shift_inv g⁻¹ x⟩,
    fun n f => (len_shift_le g R n f).antisymm ((len_shift_le g⁻¹ R n _).trans_eq' (by simp only [Matrix.map_map, Function.comp_def, shift_inv])),
    fun _ _ p => by simpa using! exists_colouredForest g p⟩

theorem isForms {R : (stageOf v free).Roots} (𝒜 : R.base.Forms) : v.IsForms 𝒰 (Roots.forms 𝒜).toForms where
  const := (Roots.forms 𝒜).const_eq
  field := (Roots.forms 𝒜).field
  twigs := (Roots.forms 𝒜).twigs
  charts {w T} h := ⟨_, fun i => (stageOf v free).eventually_fine i (T i).width_pos, fun α f => by
    obtain ⟨t, -, wt, e⟩ := (stageOf v free).exists_leaf (w := w) () (h · |>.1) f (by simp [h])
    generalize Roots.forms 𝒜 = 𝒜
    choose q r k using fun i => (t.chart i).exists_index
    have space (i) : t.space i = (T i).space := by rw [t.space_eq, (e i).1]
    have ker (i) : t.ker i = (T i).K v.pt (α i) := by rw [t.ker_eq, (e i).1, (e i).2]; rfl
    have comp (i) (ξ : Matrix _ Unit _) : ((mat (row (q i))).comp (mat ξ)).graph = (∑ c, q i c * ξ c ()).graph := rel_ext (by simp [Laurent.unit_fun_eq])
    refine ⟨_, t.n, fun i => mat (row (q i)), 𝒜.isLine t.star, by simp [𝒜.width_of, Star.width, wt], by simpa only [FrameWithGenericSections.size, e] using t.tendsto_size,
      fun i => ⟨hasMap_mat fun _ c => (t.chart i).field _ ((r i).le ⟨c, rfl⟩), Lin.Sub.ext fun z => ?_⟩, fun f ⟨c, m, e⟩ => 𝒜.forms_le _ ?_, fun δ p => ?_⟩
    · simp only [space, ker] at k
      exact (and_congr_right fun m => .trans (by simp [Laurent.unit_fun_eq]) (k i z m)).trans (and_iff_right_of_imp (pow_mono (Frame.K_le ..) ·))
    · choose ξ eq c using fun i => exists_mat (m i).1
      obtain rfl := funext eq
      exact t.pad_star ▸ mem_forms.2 ⟨_, fun i => (mem_sec (r i)).2 ⟨_, fun a => ⟨c i a (), space i ▸ range_le_pow.1 (m i).2 a ()⟩, rfl⟩,
        Op.graph_inj.1 (by simp only [graph_limOp, e, comp])⟩
    obtain ⟨n, y, m, l⟩ := 𝒜.exists_sum t.star p
    refine ⟨n, y, fun a => ⟨?_, 𝒜.sites_of t.star ▸ Star.on (m a)⟩, fun E i w => by rw [← 𝒜.width_mul, mul_comm]; exact (l E (mul_comm E _ ▸ i) w).1⟩
    obtain ⟨x, m, e⟩ := mem_forms.1 (t.pad_star ▸ t.star.mem_forms (m a) :)
    choose ξ c s using fun i => (mem_sec (r i)).1 (m i)
    exact ⟨fun i => mat (.of fun c _ => ξ i c), fun i => ⟨hasMap_mat fun a _ => (c i a).1, range_le_pow.2 fun a _ => space i ▸ (c i a).2⟩,
      by simp only [comp, Matrix.of_apply, s, ← e, graph_limOp]⟩⟩
  translate := ⟨fun g => 𝒜.act (isSymmetry g R), fun L => 𝒜.act_id _ L shift_one, fun g h L => 𝒜.act_comp _ _ _ L (shift_mul g h), fun g => ⟨𝒜.act_spec _, by
    rintro L L' _ ⟨f, m, rfl⟩ f' ⟨a, k, e, e'⟩
    exact ⟨_, 𝒜.act_hom _ m, Op.graph_inj.1 (((graph_push _).trans (congrArg _ (graph_push _))).trans (e'.trans (incl_shift g k (e.symm.trans (graph_push _)))).symm)⟩⟩⟩

end SteinbergForms.Twigs
