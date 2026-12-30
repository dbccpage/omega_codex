import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Kernels
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology Lam Surface.Var

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω]

omit [Datum] in
private theorem sub_mem_emb (j : SitedFieldEmbedding K Ω) {a b c d : Bop K} {A B} (h : (Bop.val (a * b - c * d)).image A ≤ B) {f} (m : f ∈ j A) :
    j.onMap (Bop.val a) (j.onMap (Bop.val b) f) - j.onMap (Bop.val c) (j.onMap (Bop.val d) f) ∈ j B :=
  j.le_iff.2 h (by rw [Hom.map_image]; exact Lin.Map.mem_image.2 ⟨f, m, by simp⟩)

private theorem exists_steps (j : SitedFieldEmbedding K Ω) {Y W} (T : Ladder K Y W) {q : Terms σ Hs G} {x : ℕ → W} {n}
    (h : ∀ i, i < n → q.HasWidth (x (i + 1) - x i)) (u i) : ∀ a, i + a ≤ n → ∃ m, (T.pair (x i) u).Gives (T.pair (x (i + a)) u) (((q.pow a).eval 0).op _) m ∧
      steps (fun i => j.onMap (Bop.val (T.map q (x i) (x (i + 1))))) i a = j.onMap (Bop.val m)
  | 0, _ => ⟨1, .of_eq ((Terms.op_one _ _).trans (Label.mem_sections.1 (T.pair _ _).sec_mem).1), by simp [steps]⟩
  | a + 1, l => by
    obtain ⟨m, g, e⟩ := exists_steps j T h u i a (by omega)
    refine ⟨T.map q (x (i + a)) (x (i + a + 1)) * m, ?_, by simp [steps, e]⟩
    rw [show ((q.pow (a + 1)).eval 0).op T.square.toCuts = (q.eval 0).op _ * ((q.pow a).eval 0).op _ from
      LinearMap.ext ((q.eval 0).op_mul ((q.pow a).eval 0) _)]
    exact g.comp (T.gives_eval (h _ l) u)

theorem Surface.AtGeneric.hasCarriers {S₀ : Surface K 𝔾 Lam.Point} (X : S₀.AtGeneric) (lam : S₀.frames = Lam.frames K) (L : Lam.Label K Hs Γ G)
    (low : L.Lower) (one : 1 ∈ L.window) : X.v.HasCarriers := by
  obtain ⟨c⟩ := nonempty_cutoff (σ := σ) (L.isOpen_window.mem_nhds one)
  obtain ⟨C, gen⟩ := Terms.exists_monomials (σ := σ) K
  have rp := rate_pos; have cp := c.cutoffConstantCostPos
  refine ⟨rate * c.cost ⊔ C, by positivity, c.V, c.isOpen.mem_nhds c.one_mem, fun ψ w u a n small up thin wide => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ t, rate * t = u := ⟨_, mul_div_cancel₀ _ rp.ne'⟩
  obtain ⟨w, rfl⟩ : ∃ t, rate * t = w := ⟨_, mul_div_cancel₀ _ rp.ne'⟩
  obtain ⟨t, tu⟩ : ∃ t, c.cost * t = u := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  rw [mul_pos_iff_of_pos_left rp] at up; rw [mul_left_comm, mul_le_mul_iff_right₀ rp] at wide
  have tp : 0 < t := pos_of_mul_pos_right (tu ▸ up) (by simp)
  have wp : 0 < w := wide.trans_lt' (by positivity)
  replace thin : ⇑ψ ≤ c.V.indicator fun _ => t := Set.le_indicator (fun g _ => (ψ.le_peak g).trans <|
    le_of_mul_le_mul_left (thin.trans (by rw [← tu, ← mul_assoc]; gcongr; simp)) (by positivity)) fun g m => (image_eq_zero_of_notMem_tsupport (m <| small ·)).le
  obtain ⟨W, f, p, x, src, leaf, xe, se, le⟩ : ∃ W : Set ℝ, W.Finite ∧ (∀ w ∈ W, 0 < w) ∧ ∃ (x : ℕ → W) (src leaf : W),
      (∀ i ≤ n, x i = w + i * u) ∧ src = u ∧ leaf.1 = (a + 2) * u :=
    ⟨{u, (a + 2) * u} ∪ (fun i : ℕ => w + i * u) '' .Iic n, Set.toFinite _, by rintro _ ((rfl | rfl) | ⟨i, -, rfl⟩) <;> positivity,
      fun i => ⟨_, .inr ⟨i ⊓ n, by simp, rfl⟩⟩, ⟨u, by simp⟩, ⟨(a + 2) * u, by simp⟩, by simp +contextual⟩
  obtain ⟨T⟩ := L.nonempty_ladder low f p
  obtain ⟨q, qw, ql⟩ := c.exists_scalar up
  obtain ⟨ι, _, ξ, ξw, gen⟩ := gen u up a
  have step {i} (d : ℕ) (l : i + d ≤ n) : (x (i + d)).1 = d * u + x i := by rw [xe _ l, xe i (by omega)]; push_cast; ring
  have has {Q : Terms σ Hs G} {i} {d : ℕ} (h : Q.HasWidth (d * u)) (l : i + d ≤ n) : Q.HasWidth (x (i + d) - x i) := by simpa [step d l]
  have q₁ : q.HasWidth ((1 : ℕ) * u) := by simpa
  have takes {Q : Terms σ Hs G} {i} (h : Q.HasWidth (a * u)) (l : i < n) : (c.moved tp h).Takes (x i) src (x (i + 1)) leaf := by
    rw [step 1 l, se, le]
    exact ⟨by simp [up.le], by linarith [h.1], by convert c.moved_in tp h using 2 <;> rw [tu] <;> ring⟩
  have mem {b w} : T.frame b w ∈ S₀.full.frames := S₀.subset_full (lam ▸ Framing.frame_mem _)
  have mem' {U} (m : U ∈ S₀.full.frames) : X.e.frame U ∈ X.v.frames := X.frames_eq ▸ X.e.mem m
  have fits {b} {v w : W} {β} (f : X.S.Fits (X.e.frame (T.frame b v)) β) (l : v.1 ≤ w) : S₀.full.Fits (T.frame b w) β :=
    have f := (X.e.fits_iff mem).1 f; ⟨mem, f.small, f.wide.trans (mul_le_mul_of_nonneg_left l rp.le)⟩
  have apart {v w} : Disjoint (T.frame 0 v).sites (T.frame 1 w).sites := T.disjoint_sites.mono (T.subset _ _) (T.subset _ _)
  have pair {v w} : (X.e.frame (T.frame 0 v)).space ⊓ (X.e.frame (T.frame 1 w)).space = X.e.emb (T.pair v w).space := by
    rw [T.pair_space, Hom.map_inf, X.e.space_eq mem, X.e.space_eq mem]
  let map (d : ℕ) (Q i) := X.e.emb.onMap (Bop.val (T.map Q (x i) (x (i + d))))
  let form {Q : Terms σ Hs G} (h : Q.HasWidth (a * u)) (i) := X.e.emb.onMap (Bop.val (T.form (c.moved tp h) (x i) src (x (i + 1)) leaf))
  refine ⟨{
    T i := X.e.frame (T.frame 0 (x i)), src := X.e.frame (T.frame 1 src), leaf := X.e.frame (T.frame 1 leaf), R := T.sites 0, R' := T.sites 1
    Scalar d y := ∃ Q : Terms σ Hs G, Q.HasWidth (d * u) ∧ map d Q = y
    Form y := ∃ Q h, @form Q h = y
    q := map 1 q, Λ := form (qw.pow a), ι, finite := ‹_›, ξ b := map a (ξ b), M b := form (ξw b)
    scalar_q := ⟨q, q₁, rfl⟩, scalar_ξ b := ⟨_, ξw b, rfl⟩, form_Λ := ⟨_, _, rfl⟩, form_M _ := ⟨_, _, rfl⟩
    mem _ := mem' mem, mem_src := mem' mem, mem_leaf := mem' mem
    width_eq {i} l := by rw [X.e.width_eq mem]; change rate * (x i).1 = _; rw [xe i l]; ring
    width_src := (X.e.width_eq mem).trans (congrArg _ se)
    width_leaf := (X.e.width_eq mem).trans ((congrArg _ le).trans (mul_left_comm ..))
    unit_eq _ := by rw [X.e.unit_eq mem, X.e.unit_eq mem]; rfl
    unit_src := by rw [X.e.unit_eq mem, X.e.unit_eq mem]; rfl
    countable := (T.countable 0).union (T.countable 1)
    disjoint := T.disjoint_sites
    sites _ := (X.e.sites_eq mem).trans_subset (T.subset _ _)
    sites_src := (X.e.sites_eq mem).trans_subset (T.subset _ _)
    sites_leaf := (X.e.sites_eq mem).trans_subset (T.subset _ _)
    const_scalar := fun ⟨_, _, e⟩ _ => e ▸ X.e.const_onMap X.const_eq.ge _
    const_form := fun ⟨_, _, e⟩ _ => e ▸ X.e.const_onMap X.const_eq.ge _
    on_scalar := by rintro _ _ ⟨_, _, rfl⟩ _; rw [← Hom.map_graph]; exact X.e.emb.on (T.on_map _ _ _)
    on_form := by rintro _ ⟨_, _, rfl⟩ _; rw [← Hom.map_graph]; exact X.e.emb.on (T.on_form _ _ _ _ _)
    scalar_K := by rintro d _ i ⟨Q, h, rfl⟩ l β; exact X.e.image_K X.const_eq.ge mem' mem mem (T.map_K (has h l) · β)
    form_K := by rintro _ i ⟨Q, h, rfl⟩ l β α; exact X.e.image_K_inf X.const_eq.ge mem' mem mem mem mem (T.form_K (takes h l) · β α)
    comm_scalar := ?_, comm_form := ?_, comm_Λ := ?_, spans := ?_, divides := ?_
    q_onto l b f := X.e.onto_K X.const_eq.ge mem' (fits f le_rfl) (fits f (takes (qw.pow a) l).1) rfl
      (by simpa only [Frame.K_zero] using T.map_K (has q₁ l) (point c.pt) 0) (T.map_cancel c (has q₁ l) ql b)
    Λ_onto l b b' f f' _ := have h := takes (qw.pow a) l
      X.e.onto_box X.const_eq.ge mem' (fits f le_rfl) (fits f' le_rfl) (fits f h.1) (fits f' h.2.1) rfl rfl apart apart
        (by simpa only [Frame.K_zero] using T.form_K h (point c.pt) 0 0) (T.form_cancel c h (c.moved_leads _ _ (ql.pow a)) b b') }⟩
  · rintro d e _ _ i ⟨Q, h, rfl⟩ ⟨Q', k, rfl⟩ l f m
    have g := (T.gives_map (has (i := i) k (by omega))).comp (T.gives_map (has h (by omega)))
    simp only [map]; rw [add_right_comm i e] at g ⊢
    simpa [sub_eq_zero] using sub_mem_emb X.e.emb
      (((T.gives_map (has h (by omega))).comp (T.gives_map (has k l))).image_sub g (Terms.commute ..)) ((X.e.space_eq mem).le m)
  · rintro d _ _ i ⟨Q, h, rfl⟩ ⟨Q', k, rfl⟩ l f m
    have g := (T.gives_form (takes (i := i) k (by omega))).comp (T.gives_eval (has h (by omega)) _)
    simp only [map, form]; rw [add_right_comm i 1] at g ⊢
    simpa [sub_eq_zero] using sub_mem_emb X.e.emb
      (((T.gives_eval (has h l.le) _).comp (T.gives_form (takes k l))).image_sub g (Terms.commute ..)) (pair.le m)
  · intro i g Λ' l e d h f _
    have k (j) : Λ' j = X.e.emb.onMap (Bop.val (g • T.form (c.moved tp (qw.pow a)) (x j) src (x (j + 1)) leaf)) :=
      Lin.Map.graph_injective (by simp [h, form, -Hom.map_graph, ← Hom.map_graph])
    have := congr(X.e.emb.onMap (Bop.val $(T.form_comm (c.onBoxes_moved _ _) (takes (qw.pow a) (Nat.lt_of_succ_lt l)) (takes _ l) e d)) f)
    simp only [map_mul, Hom.onMap_mul] at this
    rw [k, k]; simpa [form] using this
  · intro i l
    have k := T.space_le_iSup (fun b => has (ξw b) l) (step a l ▸ gen (T.label 0) (x i) (by
      rw [xe i (by omega)]; exact le_add_of_le_of_nonneg (le_trans (by gcongr; simp) wide) (by positivity)))
    rw [← X.e.emb.le_iff] at k
    simpa [X.e.space_eq mem, map] using k
  · intro i b l f m
    obtain ⟨s, g, e⟩ := exists_steps X.e.emb T (x := x) (fun _ => has q₁) leaf (i + 1) a (by omega)
    rw [add_right_comm] at g
    rw [e, X.e.D_eq mem mem apart]
    have k := (((T.gives_eval (has (ξw b) l.le) _).comp (T.gives_form (takes (qw.pow a) l))).sub ((T.gives_form (takes (ξw b) (by omega))).comp g)).image_space_le
      (Cuts.graphKer_anti thin (c.moved_sub_mem tp (qw.pow a) (ξw b) (T.pair (x i) src).sec_mem (Set.pi_mono fun a _ => T.window a)))
    exact sub_mem_emb X.e.emb (k.trans (((T.framings _ leaf).sub_graphKer_le_D zero_ne_one ψ).trans inf_le_right)) (pair.le m)

end SteinbergRankThree
