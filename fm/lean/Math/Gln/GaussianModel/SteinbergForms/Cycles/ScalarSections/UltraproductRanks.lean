import Gln.GaussianModel.SteinbergForms.Cycles.PointAxioms.TreeRanks
import Gln.GaussianModel.SteinbergForms.Cycles.Ultrapowers
import Gln.GaussianModel.SteinbergForms.Variety.Limit

noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Cycle SteinbergForms.Cycle.Listed
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P V W E : Type} [MulAction G P] [Fintype V] [Fintype W] [Fintype E] {S : Variety Ω G P} {U : V → Frame Ω G P}

def graphRank (U : V → Frame Ω G P) (a b : E → V) (ψ : E → Cell G) : ℝ := exc (Frame.joint U) (univ.sup fun e => (U (a e)).D (U (b e)) (ψ e)) / ∏ v, (U v).unit

theorem graphRank_comp [DecidableEq V] (h : S.IsFamily U) (f : W ↪ V) (a b : E → W) (ψ) :
    graphRank U (f ∘ a) (f ∘ b) ψ = graphRank (U ∘ f) a b ψ * ∏ v ∈ (univ.map f)ᶜ, G.vol (U v).width := by
  have s (w) : (U (f w)).sites ⊆ ⋃ w, (U (f w)).sites := Set.subset_iUnion (fun w => (U (f w)).sites) w
  rw [graphRank, Frame.joint, ← prod_mul_prod_compl (univ.map f), ← union_compl (univ.map f), inf_union, inf_map]; simp only [Function.comp_def]
  rw [Cycle.excess_inf_eq_mul_rank (Class.finsetInf _ fun w _ => On.mono (Frame.on_space _) (s w)) (Class.finsetSup _ fun e _ => Minors.Modules.on_D (s (a e)) (s (b e)))
    (Class.finsetInf _ fun v m => On.mono (U v).on_space (Set.disjoint_iUnion_right.2 fun w => h.sites (by rintro rfl; simp at m)).subset_compl_right),
    Tuple.rk_finsetInf ⟨U, h.sites⟩ (U · |>.on_space), mul_div_mul_comm, Finset.prod_map]
  congr 1; simp [Frame.rk_space, prod_mul_distrib, (prod_pos fun v _ => (U v).unit_pos).ne']

theorem exists_twin [s : S.Smooth] (h : S.IsFamily U) : ∃ (N N' : Lin) (_ : Tensor N) (_ : Complete N) (_ : Tensor N') (_ : Complete N') (_ : IsRich N') (Q Q' : Type)
    (_ : MulAction G Q) (_ : MulAction G Q') (S₀ : Variety N G Q) (S' : Variety N' G Q') (pt : _) (U' : V → _), S₀.Listed ∧ S.Like S₀ ∧ S'.LimitOf S₀ pt True ∧ S'.Smooth ∧
      S'.IsFamily U' ∧ (∀ v, (U' v).width = (U v).width) ∧ ∀ {W E : Type} [Fintype W] [Fintype E] (f : W ↪ V) (a b : E → W) (ψ : E → Cell G),
        (∀ e, a e ≠ b e ∧ S.bound • (ψ e).peak ≤ (U (f (a e))).width ∧ S.bound • (ψ e).peak ≤ (U (f (b e))).width) → graphRank (U' ∘ f) a b ψ = graphRank (U ∘ f) a b ψ := by
  classical
  obtain ⟨N, _, _, _, Q, _, S₀, like, o⟩ := s.out; obtain ⟨I, M, -⟩ := like.exists_mirror h
  have := Smooth.of_scalars o
  obtain ⟨S', lim, e⟩ := Variety.exists_limit (Ultrafilter.of M.filter) (t := M.scale) (fun _ => S₀.full_limitOf (all := True)) (fun _ => S₀.isFull_full) M.pos
  obtain ⟨U', m, w, -⟩ := S'.exists_tuple Set.countable_empty (U · |>.width_pos)
  refine ⟨N, _, _, _, _, _, inferInstance, Q, _, _, _, S₀, S', _, U'.frame, o.listed, like, lim, lim.like.smooth, ⟨m, U'.disjoint⟩, w, fun {_ _ _ _} f a b ψ c => ?_⟩
  suffices graphRank U'.frame (f ∘ a) (f ∘ b) ψ = graphRank U (f ∘ a) (f ∘ b) ψ by
    simpa only [graphRank_comp h, graphRank_comp ⟨m, U'.disjoint⟩, w, mul_left_inj' (prod_pos fun v _ => G.vol_pos (U v).width_pos).ne'] using this
  choose T k t using fun v => e.le (m v)
  have ne (e) := f.injective.ne (c e).1
  have x := (((Lim.finsetInf (fun v => ⟨(t v).hasLim_space, (t v).space.symm⟩) univ).exc (.finsetSup (fun e => ⟨(t (f (a e))).hasLim_D (t (f (b e))) _,
    ((t _).D_eq (fun _ => S₀.full_limitOf (all := True)) (t _) (k _) (k _) (U'.disjoint (ne e)) (w _ ▸ like.bound_eq ▸ (c e).2.1) (w _ ▸ like.bound_eq ▸ (c e).2.2)).symm⟩) univ)).div
    (tendsto_finsetProd univ fun v _ => (t v).tendsto_unit) U'.unit_pos.ne')
  have y := (M.tendsto_rk_inf (M.top (ι := Unit))).sub (M.tendsto_rk_inf (M.finsetSup (s := univ) fun e _ => M.D (ne e) (c e).2.1 (c e).2.2))
  simp only [← sub_div, inf_top_eq, pow_unit, inf_comm _ (Frame.joint _), ← excess_eq_rank_sub_rank_inf₂] at y
  refine tendsto_nhds_unique (x.congr fun i => ?_) (y.mono_left (Ultrafilter.of_le _))
  have copies : Frame.AreCopies (M.frame i) (T · i) ∅ := ⟨fun v => have ⟨_, n, c⟩ := k v i
    (Minors.Modules.isCopy (M.mem i v) n (by rw [← c.width, (t v).width, w, M.width])).trans c, M.sites i, fun u v n => (t u).disjoint (t v) (U'.disjoint n) i, by simp, by simp⟩
  have := copies.excess_inf_joint_div_eq (.const (Class.top _)) (.finsetSup (s := univ) fun e _ => .D ⟨f (a e), rfl, rfl⟩ ⟨f (b e), rfl, rfl⟩ (M.scale i • ψ e))
  simp only [top_inf_eq, pow_unit] at this
  simp only [Pi.div_apply, prod_mul_distrib, ← div_div]; exact congrArg (· / _) this

instance tight [IsRich Ω] (S : Variety Ω G P) [s : S.Smooth] : Minors.Modules.Tight S where
  upper {T Z ψ} a b d lt ε e := by
    obtain ⟨N, _, _, _, Q, _, S₀, like, o⟩ := s.out; obtain ⟨I, M, -⟩ := like.exists_mirror (.pair a.mem b.mem d)
    have u := prod_pos (s := univ) fun v _ => (![T, Z] v).unit_pos
    obtain ⟨χ, i, h⟩ := o.listed.upper (ψ := ψ) (w := (![T, Z] · |>.width)) ((small like).1 ⟨1, 1, .inl fun _ m => by simpa using a.small m⟩)
      (by simp [Frame.width_pos, ← like.bound_eq, a.wide, b.wide]) _ (div_pos e u)
    obtain ⟨η, p, room⟩ := (eventually_all.2 fun j => (Continuous.tendsto' (f := fun η => S.bound * (ψ.peak j + η)) (by fun_prop) 0 _ (by simp)).eventually_le_const (lt j)).exists_gt
    obtain ⟨φ, j, -, peak, -⟩ := ψ.exists_outside univ_mem p
    have w (k) : S.bound * (χ ⊓ φ).peak k ≤ _ := (mul_le_mul_of_nonneg_left ((Cell.peak_mono inf_le_right k).trans (peak k)) S.bound_pos.le).trans (room k)
    have k (i) := (excess_mono₃ le_rfl (Frame.D_anti _ _ (show M.scale i • (χ ⊓ φ) ≤ M.scale i • χ by gcongr; exact inf_le_left))).trans (h _ _ (mirror_at M i))
    obtain ⟨δ, q, i⟩ := i; obtain ⟨δ', q', j⟩ := j
    refine ⟨χ ⊓ φ, ⟨_, lt_min q q', Cell.le_def.2 fun _ _ m => ?_⟩, ?_⟩
    · have x := (show χ.lower δ ≤ χ.lower (min δ δ') by gcongr; simp) (i m); have y := (show φ.lower δ' ≤ φ.lower (min δ δ') by gcongr; simp) (j m)
      exact ⟨x.1, x.2, y.2⟩
    exact M.excess_le_of_parallel k (by simp [Frame.joint])
      (fun i => by rw [mul_right_comm, div_mul_cancel₀ _ u.ne']) (M.D (i := 0) (k := 1) (by simp) a.wide b.wide)
      (M.D (i := 0) (k := 1) (ψ := χ ⊓ φ) (by simp) (fun k => (w k).trans inf_le_left) fun k => (w k).trans inf_le_right)
  tree {J _ T Z L ψ} j f sm a b := by
    obtain ⟨M, m, w, d⟩ := S.exists_frame_off (Set.countable_iUnion fun v => (Option.elim' Z (Option.elim' T L) v).countable)
      (T.width_pos.add (sum_nonneg (s := univ) fun j _ => (L j).width_pos.le))
    rw [Set.disjoint_iUnion_right] at d
    refine ⟨M, m, w, (d none).symm, fun ε e => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, S₀, S', _, U, h₀, like, lim, _, fam, width, same⟩ := exists_twin (f.cons m d)
    obtain ⟨M', Z', T', L', rfl⟩ : ∃ M Z T L, Option.elim' M (Option.elim' Z (Option.elim' T L)) = U :=
      ⟨U none, U (some none), U (some (some none)), (U <| some <| some <| some ·), by funext v; rcases v with _ | _ | _ | _ <;> rfl⟩
    have bound := lim.like.bound_eq.trans like.bound_eq.symm
    have t := Listed.tree (Z := Z') (M := M') (T := T') (L := L') (j := j) h₀ lim (fam.mem (some none)) ((small lim.like).2 ((small like).1 sm))
      (bound ▸ b.trans (width (some none)).ge) ⟨(fam.mem <| some <| some ·), fun u v n => fam.sites (i := some (some u)) (j := some (some v)) (by simpa)⟩
      (fun v => fam.sites (i := some none) (j := some (some v)) (by simp)) (fam.sites (i := some none) (j := none) (by simp)) (bound ▸ a.trans (width (some (some j))).ge)
      (mul_pos (div_pos e Z.unit_pos) Z'.unit_pos) (fam.mem none) ((width none).trans (w.trans (congrArg₂ _ (width (some (some none)))
        (sum_congr rfl fun i _ => width (some (some (some i))))).symm))
    have nonneg (j) (_ : j ∈ univ) := (L j).width_pos.le
    have big : ∀ j, (Option.elim' T L j).width ≤ M.width := w ▸ Option.rec (le_add_of_nonneg_right (sum_nonneg nonneg)) fun j =>
      le_add_of_nonneg_of_le T.width_pos.le (single_le_sum nonneg (mem_univ j))
    have x := same (E := Unit) ⟨(cond · (some none) none), by simp [Bool.injective_iff]⟩ (fun _ => false) (fun _ => true) (fun _ => ψ) fun _ => ⟨by simp, a.trans (big j), b⟩
    replace x : exc (Z'.space ⊓ M'.space) (M'.D Z' ψ) / (Z'.unit * M'.unit) = exc (Z.space ⊓ M.space) (M.D Z ψ) / (Z.unit * M.unit) := by
      simpa [graphRank, Frame.joint] using x
    filter_upwards [t, eventually_pi fun i => (S.thin_fits (f.mem (some none))).and (S.thin_fits (f.mem (some (some i))))] with α t k
    have y := same .some (fun k : Option J => some (k.elim j fun _ => none)) (Option.map some) (Option.elim' ψ α)
      (Option.forall.2 ⟨⟨by simp, a, b⟩, fun i => ⟨by simp, (k i).1.wide, (k i).2.wide⟩⟩)
    have form {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] (M Z T : Frame Ω G P) (L : J → _) :
        graphRank (Option.elim' M (Option.elim' Z (Option.elim' T L)) ∘ Function.Embedding.some) (fun k : Option J => some (k.elim j fun _ => none)) (Option.map some)
          (Option.elim' ψ α) = exc (Z.space ⊓ (T.space ⊓ Stars.spaces L)) ((Option.elim' T L j).D Z ψ ⊔ Stars.starRelations T L α) / (Z.unit * (T.unit * ∏ i, (L i).unit)) := by
      rw [graphRank, Fintype.prod_option, Fintype.prod_option, sup_univ_eq_iSup, iSup_option, ← sup_univ_eq_iSup, ← joint_tree]; rfl
    have := T.unit_pos; have := T'.unit_pos; have := Z.unit_pos; have := Z'.unit_pos; have := M.unit_pos; have := M'.unit_pos
    have := prod_pos (s := univ) fun i _ => (L i).unit_pos; have := prod_pos (s := univ) fun i _ => (L' i).unit_pos
    rw [form, form] at y; rw [div_eq_iff (by positivity)] at x y; rw [x, y] at t; rw [Stars.jets, prod_mul_distrib] at t ⊢
    field_simp at t ⊢; exact t

end SteinbergForms.Variety
