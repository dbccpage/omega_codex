import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.MiddleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.MonomialNets
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.PiecewiseFunctions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.TameFibres
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.Main

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)
open Cover (Mapped Framed)
open Lin.Sub
open Lin.Map (mem_image mem_preimage image_le_iff)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {k k₀ : SubField K} {P J ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J] {ε c e : ℝ} {U : Set Site}
  {G : DimGroup} [MulAction G P] {V : Variety K G P}
set_option linter.unusedSectionVars false

theorem bezout {w : Width} (p : w.Pos) (e : 0 < ε) : ∀ᶠ β in G.thin, ∀ M ∈ V.frames, M.width = w → V.Fits M β ∧
    ∀ X ≤ M.space, ∀ᶠ x in V.generic, M.unit * β.area * (rk X / rk M.space - ε) ≤ exc X (M.K x β) := by
  have v₀ := G.vol_pos p
  obtain ⟨N, m, eq⟩ := V.exists_frame p
  have lim : Tendsto (fun β : Cell G => V.bound • β.peak) G.thin (𝓝 0) := by simpa using Cell.tendsto_peak_thin.const_smul V.bound
  filter_upwards [V.thin_fits m, Cell.thin_ne_zero, Cell.tendsto_star_thin.eventually (Cell.thin_support V.nhd_mem),
    ((Continuous.tendsto' (f := fun p => 2 * (G.vol (w + 2 * p) - G.vol w) + (G.vol w - G.vol (w - p))) (by fun_prop) 0 0
      (by simp)).comp lim).eventually_lt_const (mul_pos e v₀)] with β f ne star small M m h
  subst h
  replace f : V.Fits M β := ⟨m, f.small, eq ▸ f.wide⟩
  have u₀ := M.unit_pos
  refine ⟨f, fun X l => ?_⟩
  have rank (x) : exc X (M.K x β) = exc (Frame.block (fun _ : Unit => M) (fun _ => β) x) (X.right Unit) + (rk X - rk M.space + M.unit * β.area) := by
    rw [← V.exc_K f x, excess_of_ge₂ (M.K_le ..), excess_swap₂, Frame.block, ← Lin.Sub.right]; simp; ring
  obtain ⟨c, t, top⟩ : ∃ c, Tendsto (fun x => exc X (M.K x β)) V.generic (𝓝 c) ∧ ∀ x, exc X (M.K x β) ≤ c := by
    simp only [rank]
    exact ⟨_, (V.tendsto_excess₂ (fun _ : Unit => f) (X.right Unit)).add_const _, fun x => add_le_add (le_ciSup (f := fun x => exc (Frame.block _ _ x) _)
      ⟨_, Set.forall_mem_range.2 fun _ => (excess_le_rk₂ ..).trans (rk_le_card _)⟩ x) le_rfl⟩
  refine t.eventually_const_le (not_le.1 fun no => ?_)
  have s : V.IsStar M (ι := Empty) nofun nofun := ⟨m, fun i => by simpa using (M.width_pos i).le, nofun, nofun, nofun⟩
  have key := Stars.transfer s (w := M.width) (p := V.bound • β.peak) (φ := nofun) (Y := X) (c := c) (by simp) (by simp) f.wide f ne star nofun nofun
    (by simpa [Stars.spaces]) (by simpa [Stars.kernels])
  simp only [Stars.jets, Stars.spaces, Finset.univ_eq_empty, Finset.prod_empty, Finset.inf_empty, inf_top_eq, excess_of_ge₂ l, mul_one, Function.comp] at key small
  obtain ⟨x, x₁, eq⟩ : ∃ x ≤ 1, rk X = x * rk M.space := ⟨_, div_le_one_of_le₀ (rk_mono l) (rk_nonneg _), (div_mul_cancel₀ _ (by rw [M.rk_space]; positivity)).symm⟩
  rw [eq, M.rk_space] at key no
  rw [mul_div_cancel_right₀ _ (by positivity)] at no
  have mono : G.vol M.width ≤ G.vol (M.width + 2 * V.bound • β.peak) := G.vol_mono (M.width_pos · |>.le) fun i => by
    simpa using mul_nonneg (zero_le_one.trans V.one_le_bound) (mul_nonneg two_pos.le (β.peak_nonneg i))
  have μ₀ := mul_pos u₀ (Cell.area_pos.2 ne)
  nlinarith [mul_le_mul_of_nonneg_left no (v₀.le.trans mono), mul_lt_mul_of_pos_left small μ₀,
    mul_nonneg μ₀.le (mul_nonneg (sub_nonneg.2 mono) (by linarith : 0 ≤ 1 - x + ε))]

theorem exists_sample {P : Type} (X : K.Sub κ) (Z : P → K.Sub κ) (p : 0 < e) : ∃ s : Finset P, s.card * e ≤ rk X ∧ ∀ y, exc (X ⊓ s.inf Z) (Z y) ≤ e := by
  classical
  by_contra! h
  have (N : ℕ) : ∃ s : Finset P, s.card ≤ N ∧ N * e + rk (X ⊓ s.inf Z) ≤ rk X := by
    induction N with
    | zero => exact ⟨∅, by simp⟩
    | succ N ih =>
      obtain ⟨s, c, l⟩ := ih
      obtain ⟨y, big⟩ := h s (by grw [c]; linarith [rk_nonneg (X ⊓ s.inf Z)])
      exact ⟨insert y s, (s.card_insert_le y).trans (by omega), by rw [Finset.inf_insert, inf_comm (Z y), ← inf_assoc]; rw [excess_eq_rank_sub_rank_inf₂] at big; push_cast; linarith⟩
  obtain ⟨N, l⟩ := exists_lt_nsmul p (rk X)
  obtain ⟨s, -, k⟩ := this N
  simp at l; linarith [rk_nonneg (X ⊓ s.inf Z)]

theorem exists_graph_le {R : K.Sub (ι ⊕ κ)} (h : ∀ x, ∃ z, Sum.elim x z ∈ R) : ∃ g : K.Map ι κ, ∀ x, Sum.elim x (g x) ∈ R := by
  obtain ⟨g, l⟩ := exists_graph_inf R
  rw [show R.map .fst = ⊤ from top_unique fun x _ => let ⟨_, m⟩ := h x; ⟨_, m, by simp⟩] at l
  exact ⟨g, fun x => excess_eq_zero₂.1 ((exc_nonneg g.graph R).antisymm' (by simpa [excess_eq_rank_sub_rank_inf₂] using l)) (Lin.Map.mem_graph.2 rfl)⟩

theorem exists_factor {a : K.Map ι κ} {b : K.Map μ κ} {X} (h : a.range ≤ b.image X) : ∃ c : K.Map ι μ, ∀ x, c x ∈ X ∧ b (c x) = a x := by
  exact (exists_graph_le (R := X.comap .snd ⊓ (b.comp (.ofMat .snd) - a.comp (.ofMat .fst)).ker)
    fun x => by simpa [sub_eq_zero] using h (mem_image.2 ⟨x, trivial, rfl⟩)).imp fun _ h x => by simpa [sub_eq_zero] using mem_inf.1 (h x)

theorem exists_moved {X : K.Sub μ} (o : On Uᶜ X) (u : U.Countable) (f : K.Map ι κ) : ∃ g, perm g X = X ∧ On Uᶜ ((perm g).onMap f).graph := by
  obtain ⟨⟨S, l, s, o⟩, T, t, on⟩ := And.intro (On.exists_countable o) (GaussianFoundations.exists_on f.graph)
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint s t u (Set.subset_compl_iff_disjoint_left.1 l)
  exact ⟨g, On.fixed o fix, by rw [← Hom.map_graph]; exact On.mono (On.image on g) d.subset_compl_left⟩

theorem exists_quotient {X : K.Sub κ} (o : On Uᶜ X) (u : U.Countable) : ∃ p : K.Map κ κ, On Uᶜ p.graph ∧ p.act (ball 0) ≤ ball 0 ∧ X ≤ p.ker ∧ (1 - p).range ≤ X := by
  obtain ⟨e, m, f, i⟩ := exists_proj_act (ball 0) X
  obtain ⟨g, fix, off⟩ := exists_moved o u (1 - e)
  have a : (1 - e).act (ball 0) ≤ ball 0 := by grw [sub_eq_add_neg, act_add_le]; simp [i]
  have b : X ≤ (1 - e).ker := fun x m => by simp [f x m]
  have c : e.range ≤ X := image_le_iff.2 fun x _ => mem_preimage.2 (m x)
  exact ⟨_, off, by simpa only [move_act, move_ball] using (move g).mono a, by simpa only [fix, Lin.Map.ker, Hom.map_preimage, Lax.map_bot] using (perm g).mono b,
    by simpa [fix] using (perm g).mono c⟩

theorem exists_uncarry {M : Frame K G P} {R : K.Sub μ} {f} (h : Cover.Carries U R M f) (u : U.Countable) : ∃ (ι : Type) (_ : Fintype ι) (ψ : K.Map μ ι), On Uᶜ ψ.graph ∧
    (∀ X, ψ.image (f X) ≤ X.pow ι) ∧ ∀ Z ≤ R, ∀ X, On (U ∪ M.sites) X → (rk Z - exc (ψ.image Z) (Lin.Sub.pow ι X)) * rk M.space ≤ rk X * rk R := by
  obtain ⟨ι, _, W, Θ, oW, o, iso, rfl⟩ := h.out
  have := Fintype.ofFinite ι
  obtain ⟨ψ, l⟩ := exists_graph_inf Θ.relSymm
  have inj {a b x} (p : Sum.elim a x ∈ Θ) (q : Sum.elim b x ∈ Θ) : a = b := sub_eq_zero.1 <| mem_bot.1 <| iso.kernel.le <| mem_comap.2 <| by
    convert sub_mem p q using 1; ext (_ | _) <;> simp
  have rank : rk R = rk Θ := iso.target ▸ rk_map_eq fun x m z => by
    simp only [Mat.pull_app] at z
    have := inj (a := x ∘ .inl) (b := 0) (x := 0) (by convert m; ext (_ | i); exacts [rfl, (congrFun z i).symm]) (by simp)
    ext (i | i); exacts [congrFun this i, congrFun z i]
  replace l : Θ.relSymm ≤ ψ.graph := excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (by rw [excess_eq_rank_sub_rank_inf₂, inf_comm, rk_relSymm, ← rank]; simpa [iso.symm.source] using l))
  obtain ⟨g, fix, off⟩ := exists_moved (Class.relSymm _ o) u ψ
  replace l := (perm g).mono l
  rw [fix, Hom.map_graph] at l
  generalize (perm g).onMap ψ = ψ at l off
  have eq {a x} (m : Sum.elim a x ∈ Θ) : ψ x = a := Lin.Map.mem_graph.1 (@l (Sum.elim x a) (by simpa [relSymm] using m))
  have image X : ψ.image (Θ.relImage X) ≤ X := image_le_iff.2 fun x m => let ⟨a, m, r⟩ := mem_relImage.1 m; mem_preimage.2 (eq r ▸ m)
  refine ⟨ι, ‹_›, ψ, off, fun X => (image _).trans inf_le_right, fun Z le X on => ?_⟩
  have ker : Z ⊓ ψ.ker = ⊥ := bot_unique fun x m => by
    obtain ⟨a, -, r⟩ := mem_relImage.1 (h.space.ge (le m.1))
    exact iso.slack.le (mem_comap.2 (by simpa [← eq r, show ψ x = 0 by simpa using (mem_inf.1 m).2, Lin.Sub.Rel] using r))
  have size : rk R = rk W * rk M.space := by 
    rw [← rk_inf_pow (On.indep_compl (On.inr M.on_space) oW).symm, rank, ← iso.source, rk_map_eq fun x m z => ?_]
    simp only [Mat.pull_app] at z
    have := mem_bot.1 (iso.slack.le (x := x ∘ .inr) (mem_comap.2 (by convert m; ext (i | _) <;> simp; exact (congrFun z i).symm)))
    ext (i | i); exacts [congrFun z i, congrFun this i]
  rw [excess_eq_rank_sub_rank_inf₂, ψ.rk_image, excess_eq_rank_sub_rank_inf₂, ker, size, ← mul_assoc, mul_comm (rk X), ← rk_inf_pow (On.indep_compl on oW).symm, rk_bot, sub_zero, sub_sub_cancel]
  have := rk_nonneg M.space
  grw [le, ← h.space, image, inf_le_left (a := W)]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {Γ : Type} [Group Γ] {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v} {A : Y.Pt → K.Sub κ} {D E : Filling.Divisor n}

theorem exists_expr (a : φ.Formula k A) (u : U.Countable) (d : Disjoint Y.sites U) (o : ∀ y, On U (A y)) (p : 0 < ε) : ∃ (μ : Type) (_ : Fintype μ) (N : μ → Frame K G P) (ψ R : _),
    (∀ i, V.Fits (N i) (ψ i)) ∧ (∀ i, Disjoint Y.sites (N i).sites) ∧ On Y.sitesᶜ R ∧ ∀ y, dist (A y) (relImage R (Frame.block N ψ (φ.pt y))) ≤ ε := by
  let 𝓐 := FunctionFieldWithConstants.span {A | ∃ N ψ, V.Fits N ψ ∧ (fun y => N.K (φ.pt y) ψ) = A} (by rintro g _ ⟨N, ψ, f, rfl⟩; exact ⟨N.move g, ψ, f.move g, rfl⟩)
    (by rintro _ ⟨N, ψ, -, rfl⟩; exact ⟨_, N.countable, fun _ => N.on_K ..⟩)
  have key {κ : Type} [Finite κ] {A : Y.Pt → K.Sub κ} (a : φ.Formula k A) : ∀ ε > 0, ∃ B, 𝓐.Mem B ∧ ∀ y, dist (A y) (B y) ≤ ε := by
    induction a with
    | const => exact fun _ p => ⟨_, 𝓐.const _, fun _ => (dist_self _).trans_le p.le⟩
    | @emb ι _ X m =>
      intro ε p
      have := Fintype.ofFinite ι
      obtain ⟨_, N, ψ, R, f, -, -, l⟩ := φ.exists_expr m Set.countable_empty (by simpa using on_univ X) p
      exact ⟨_, ⟨_, inferInstance, fun i => ⟨_, _, _, f i, rfl⟩, R, rfl⟩, l⟩
    | inf _ _ a b => exact fun ε p => let ⟨_, m, x⟩ := a _ (half_pos p); let ⟨_, k, y⟩ := b _ (half_pos p); ⟨_, 𝓐.inf m k, fun _ => by grw [dist_inf_inf, x, y, add_halves]⟩
    | map f _ a => exact fun ε p => let ⟨_, m, x⟩ := a ε p; ⟨_, 𝓐.map f m, fun _ => (dist_map_le ..).trans (x _)⟩
    | comap f _ a => exact fun ε p => let ⟨_, m, x⟩ := a ε p; ⟨_, 𝓐.comap f m, fun _ => (dist_comap_le ..).trans (x _)⟩
  obtain ⟨_, ⟨μ, _, B, R, rfl⟩, l⟩ := key a ε p
  choose N ψ f eq using fun i => (B i).2
  obtain ⟨S, s, on⟩ := GaussianFoundations.exists_on R
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint u (s.union (Set.countable_iUnion (N · |>.countable))) Y.countable d
  refine ⟨μ, .ofFinite μ, (N · |>.move g), ψ, perm g R, (f · |>.move g), fun i => off.mono_right (Set.image_mono fun _ m => .inr (Set.mem_iUnion_of_mem i m)),
    On.mono (On.image (On.inl on) g) off.subset_compl_left, fun y => (l y).trans_eq' ?_⟩
  rw [← (perm g).dist_eq, On.fixed (o y) fix]; simp [Frame.block, ← eq]

variable (Φ : Framed Y V φ.pt) (aD : D.Ample) (aE : E.Ample) (u : U.Countable) (d : Disjoint Y.sites U)
include aD aE u d

theorem thin_column {z : κ → _} (a : φ.Formula k A) (o : ∀ y, On U (A y)) (acts : ∀ l, Y.Acts D E (z l))
    (lt : (Y.gauss.mean fun y => exc (HodgeMetricFramesVote.ev (.of fun i (_ : Unit) => z i) y).range (A y)) < c) : ∀ᶠ β : Cell G in G.thin, ∀ᶠ y in Y.gauss.mean.ae,
      exc (Lin.Map.tuple fun l => Y.act D E (z l)).range ((A y).left _ ⊔ (Φ.Z E (φ.pt y) β).right κ) ≤ Fintype.card κ * (3 * c * (Φ.degree * β.area)) := by
  obtain ⟨μ, _, N, ψ, R, fit, off, oR, near⟩ := exists_expr a u d o ((Y.gauss.mean.nonneg fun _ => exc_nonneg ..).trans_lt lt)
  refine (Φ.thin_excess_column_le (c := c + c) aD aE acts fit off oR (lt_of_le_of_lt (Y.gauss.mean.mono fun y =>
    (excess_triangle₄ _ (A y) _).trans (add_le_add_right ((excess_le_dist₂ ..).trans (near y)) _)) (by simpa))).mono fun β h => (Φ.generic.eventually h).mono fun y h => ?_
  classical
  obtain ⟨p, on, int, ker, range⟩ := exists_quotient (On.mono (o y) d.subset_compl_left) Y.countable
  let f (j i : κ) : Bop K := .mk ((Lin.Map.ofMat (.pull fun _ => j)).comp (p.comp (.ofMat (.ofEntries fun j _ => if j = i then 1 else 0))))
    ⟨0, by grw [SteinbergRankThree.Divisible, act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, int, map_ball_le]⟩
  have of j i : (f j i).On Y.sitesᶜ := Class.HasMap.comp (P := On _) (.ofMat _) (Class.HasMap.comp on (.ofMat _))
  have eq j x : (∑ i, Bop.val (f j i) fun _ => x i) = fun _ => p x j := by
    ext; nth_rw 2 [← Finset.univ_sum_single x]; simp only [_root_.map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [f]; exact congrArg (p · j) (by ext; simp [Pi.single_apply])
  have small j : exc (Y.act D E (∑ i, (fun _ => f j i) * z i)).range (Φ.Z E (φ.pt y) β) ≤ 3 * c * (Φ.degree * β.area) := (h _ (of j)).trans <| by
    have le : A y ≤ (Cover.rowOf (f j)).ker := fun x m => by simp [eq, show p x = 0 by simpa using ker m, Pi.zero_def]
    have := Φ.degree_pos; have := β.area_nonneg
    grw [Lin.Map.rk_image, ← le, excess_le_dist₂, dist_comm, near]; linarith
  have le : (Lin.Map.tuple fun l => Y.act D E (z l)).range ≤ (A y).left _ ⊔ .pi fun j => (Y.act D E (∑ i, (fun _ => f j i) * z i)).range :=
    image_le_iff.2 fun x _ => mem_preimage.2 <| mem_sup.2 ⟨fun q => (1 - p) (fun l => Y.act D E (z l) x q.2) q.1, mem_left.2 fun _ => range (mem_image.2 ⟨_, trivial, rfl⟩),
      fun q => p (fun l => Y.act D E (z l) x q.2) q.1, Lin.Sub.mem_pi.2 fun j => mem_image.2 ⟨x, trivial, funext fun t => by
        rw [Frames.Acts.act_sum fun i _ => (Frames.Acts.const (of j i)).mul (acts i)]
        simp only [fun i => (Frames.Acts.const (of j i)).act_mul (acts i), fun i => Y.act_const E (of j i), Lin.Map.comp_assoc, fun i => (acts i).one_comp]
        simpa [diag_apply] using congrFun (eq j fun l => Y.act D E (z l) x t) ()⟩, by ext; simp⟩
  grw [le, excess_sup_sup, excess_self₃, zero_add, Lin.Sub.right, excess_pi₂, Finset.sum_le_sum fun j _ => small j]; simp

theorem exists_domain_off (h : φ.Contains k k₀) (all : v.frames = V.frames) {A : J → _} {z : J → κ → _} (a : ∀ j, φ.Formula k (A j)) (on : ∀ j y, On U (A j y))
    (acts : ∀ j l, Y.Acts D E (z j l)) (lt : ∀ j, (Y.gauss.mean fun y => exc (HodgeMetricFramesVote.ev (.of fun i (_ : Unit) => z j i) y).range (A j y)) < c * e) (c₀ : 0 < c) (e₀ : 0 < e) (o : κ) :
    ∀ᶠ β : Cell G in G.thin, ∃ M ∈ V.frames, M.width = Φ.width (Divisor.deg E) ∧ Disjoint U M.sites ∧ ∀ j, ∃ Θ ≤ M.space.pow κ, k Θ ∧
      (∀ᶠ y in Y.gauss.mean.ae, exc Θ (A j y ⊔ (M.K (φ.pt y) β).pow κ) ≤ e * (M.unit * β.area)) ∧
        (rk (Y.act D E (z j o)).range - 4 * c * Fintype.card κ ^ 2 * rk (Y.frame E)) * rk M.space ≤ rk (Θ.map (.pull fun _ : Unit => o)) * rk (Y.frame E) := by
  filter_upwards [eventually_all.2 fun j => thin_column Φ aD aE u d (a j) (on j) (acts j) (lt j), Cell.thin_ne_zero] with β thin ne
  have := Cell.area_pos.2 ne; have := Φ.degree_pos
  obtain ⟨M, m, w, f, carries, near⟩ := Φ.near aE u d {β} (c * e * (Φ.degree * β.area)) (by positivity)
  obtain ⟨ι, _, ψ, oψ, image, size⟩ := exists_uncarry carries u
  refine ⟨M, m, w, carries.disjoint, fun j => ?_⟩
  have u₀ := M.unit_pos
  obtain ⟨S, good, thin⟩ := (thin j).exists_mem
  obtain ⟨s, few, cut⟩ := exists_sample (M.space.pow κ) (fun y : S => A j y ⊔ (M.K (φ.pt y) β).pow κ) (e := e * (M.unit * β.area)) (by positivity)
  have mem : (k.toClass ⊓ On (U ∪ M.sites)) (M.space.pow κ ⊓ s.inf fun y : S => A j y ⊔ (M.K (φ.pt y) β).pow κ) :=
    Class.inf _ (Class.pow _ ⟨h.const (v.const_space (all ▸ m)), On.inr M.on_space⟩) (Class.finsetInf _ fun y _ =>
      Class.sup _ ⟨(a j).mem h _, On.inl (on ..)⟩ (Class.pow _ ⟨h.kernel _ _ (all ▸ m), On.inr (M.on_K ..)⟩))
  let C := Lin.Map.tuple fun l => Y.act D E (z j l)
  have loss : exc ((ψ.right κ).image C.range) ((M.space.pow κ ⊓ s.inf fun y : S => A j y ⊔ (M.K (φ.pt y) β).pow κ).left ι) ≤ 4 * c * Fintype.card κ ^ 2 * rk (Y.frame E) := by
    have into X : (ψ.right κ).image ((f X).right κ) ≤ (X.pow κ).left ι := image_le_iff.2 fun x m => mem_preimage.2 <| mem_left.2 fun i => mem_pow.2 fun l => by
      simpa using mem_pow.1 (image X (mem_image.2 ⟨_, mem_right.1 m l, rfl⟩)) i
    have inside : C.range ≤ (f M.space).right κ := image_le_iff.2 fun x _ => mem_preimage.2 <| mem_right.2 fun l =>
      carries.space.ge ((acts j l).image_le ⊤ (mem_image.2 ⟨x, trivial, by simp [C]⟩))
    have split : (M.space.pow κ).left ι ⊓ (s.inf fun y : S => (A j y ⊔ (M.K (φ.pt y) β).pow κ).left ι) ≤ (M.space.pow κ ⊓ s.inf fun y : S => A j y ⊔ (M.K (φ.pt y) β).pow κ).left ι :=
      fun x m => mem_left.2 fun i => ⟨mem_left.1 m.1 i, mem_finsetInf.2 fun y k => mem_left.1 (mem_finsetInf.1 m.2 y k) i⟩
    grw [← split, excess_inf_le₂, excess_eq_zero₂.2 ((Lin.Map.image_mono _ inside).trans (into _)), zero_add, Cover.Rational.excess_finsetInf_le₉,
      Finset.sum_le_card_nsmul _ _ (Fintype.card κ * (4 * (c * e) * (Φ.degree * β.area))) fun y _ => ?_]
    · rw [rk_pow, M.rk_space, w, Nat.card_eq_fintype_card] at few
      rw [Φ.rk_frame aE, nsmul_eq_mul]; exact le_of_mul_le_mul_left (by linear_combination 4 * c * Fintype.card κ * Φ.degree * few) u₀
    have le : (A j y).left _ ⊔ (f (M.K (φ.pt y) β)).right κ ≤ (ψ.right κ).preimage ((A j y ⊔ (M.K (φ.pt y) β).pow κ).left ι) :=
      sup_le (fun x m => mem_preimage.2 (mem_left.2 fun i => le_sup_left (a := A j y) (mem_left.1 (Cover.Rational.right_mem_left (by simpa using on j y) oψ m) i)))
        (image_le_iff.1 ((into _).trans fun x m => mem_left.2 fun i => le_sup_right (a := A j y) (mem_left.1 m i)))
    grw [← HodgeMetricFramesVote.excess_preimage_eq_excess_image₂, ← le, excess_triangle₄ _ ((A j y).left _ ⊔ (Φ.Z E (φ.pt y) β).right κ), thin _ y.2, excess_sup_sup, excess_self₃, excess_right₃, excess_le_dist₂, dist_comm, near β (by simp)]
    simp; linarith
  have le : (M.space.pow κ ⊓ s.inf fun y : S => A j y ⊔ (M.K (φ.pt y) β).pow κ) ≤ _ := inf_le_left
  generalize (M.space.pow κ ⊓ s.inf fun y : S => A j y ⊔ (M.K (φ.pt y) β).pow κ) = Θ at cut mem loss le
  refine ⟨Θ, le, mem.1, mem_of_superset good fun y m => cut ⟨y, m⟩, le_trans ?_ (size _ ((acts j o).image_le ⊤) _ (Class.map _ mem.2))⟩
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left (loss.trans' ?_) _) (rk_nonneg _)
  rw [Lin.Map.range, ← HodgeMetricFramesVote.excess_preimage_eq_excess_image₂, ← HodgeMetricFramesVote.excess_preimage_eq_excess_image₂, ← HodgeMetricFramesVote.excess_preimage_eq_excess_image₂, ← HodgeMetricFramesVote.excess_preimage_eq_excess_image₂]; gcongr exc _ ?_
  exact fun x m => mem_preimage.2 <| mem_preimage.2 <| mem_pow.2 fun i => ⟨_, mem_left.1 (mem_preimage.1 (mem_preimage.1 m)) i, by simp [C]⟩

omit d in
theorem exists_domain (h : φ.Contains k k₀) (all : v.frames = V.frames) {A : J → _} {z : J → κ → _} (a : ∀ j, φ.Formula k (A j)) (on : ∀ j y, On U (A j y))
    (mem : ∀ j l, z j l ∈ Y.forms (E - D)) (lt : ∀ j, (Y.gauss.mean fun y => exc (HodgeMetricFramesVote.ev (.of fun i (_ : Unit) => z j i) y).range (A j y)) < c * e) (c₀ : 0 < c) (e₀ : 0 < e) (o : κ) :
    ∀ᶠ β : Cell G in G.thin, ∃ M ∈ V.frames, M.width = Φ.width (Divisor.deg E) ∧ Disjoint U M.sites ∧ ∀ j, ∃ Θ ≤ M.space.pow κ, k Θ ∧
      (∀ᶠ y in Y.gauss.mean.ae, exc Θ (A j y ⊔ (M.K (φ.pt y) β).pow κ) ≤ e * (M.unit * β.area)) ∧
        (rk (Y.frame D) * Y.gauss.rank (z j o) - 4 * c * Fintype.card κ ^ 2 * rk (Y.frame E)) * rk M.space ≤ rk (Θ.map (.pull fun _ : Unit => o)) * rk (Y.frame E) := by
  obtain ⟨S, s, oz⟩ := Y.exists_sites fun p : J × κ => ⟨_, mem p.1 p.2⟩
  obtain ⟨g, d⟩ := Site.exists_disjoint (u.union s) Y.countable
  rw [Set.image_union, Set.disjoint_union_right] at d
  have acts j l : Y.Acts D E (g • z j l) := ⟨Y.perm_mem g (mem j l), fun y => ((oz (j, l) y).perm g).mono d.2.subset_compl_left⟩
  refine (exists_domain_off Φ aD aE (u.image g) d.1 h all (a · |>.perm g) (fun j y => On.image (on j y) g) acts
    (fun j => (lt j).trans_eq' (Y.gauss.mean.congr fun y => ?_)) c₀ e₀ o).mono fun β ⟨M, m, w, d, H⟩ =>
      ⟨M.move g⁻¹, V.move_mem m _, w, by rw [← Set.disjoint_image_iff g.injective]; simpa using d, fun j => ?_⟩
  · rw [← HodgeMetricFramesVote.excess_perm₃ g]; congr 1; exact .trans (by simp) (congrArg Lin.Map.range (Cover.Lengths.ev_smul (s := g) (.of fun i (_ : Unit) => z j i) y).symm)
  obtain ⟨Θ, le, m, near, big⟩ := H j
  refine ⟨perm g⁻¹ Θ, by simpa using (perm g⁻¹).mono le, k.perm_mem _ m, near.mono fun y l => l.trans_eq' (by rw [← HodgeMetricFramesVote.excess_perm₃ g⁻¹]; simp), ?_⟩
  have := rk_nonneg M.space
  grw [← Y.gauss.le_rk_act (acts j o)] at big
  simpa [← Hom.map_map] using big

end SteinbergForms.Canonical.Model.Const
