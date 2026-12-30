import Gln.GaussianModel.RationalPoints.Construction.Peeling.RiemannRoch
import Gln.GaussianModel.RationalPoints.Construction.Peeling.Subbundles

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Lin.Sub Rules Filter Topology Peel Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {σ : Type*} [Fintype σ]
  {V : Vars c} {F : Axis c} {x v : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {P : Peel.Mixture c σ} {A S Y Y' : L.Sub ι} {a w δ : ℝ}

theorem exists_pole {T : Set Site} (h : T.Infinite) (p : 0 < a) : ∃ b : Pole c, b.order = a ∧ On T b.B := by
  obtain ⟨R, s, r, m, n⟩ := c.spectrum.exists_principal one_pos p
  obtain ⟨G, w, l⟩ : ∃ G : Axis c, G.width = 2 ∧ G.sites ⊆ T := by
    obtain ⟨F, w, -⟩ := Axis.exists_eq (c := c) Set.countable_empty two_pos
    obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 F.countable
    obtain ⟨g, e⟩ := Site.exists_extend F.countable ((Subtype.val_injective.comp h.natEmbedding.injective).comp_injOn i)
    exact ⟨F.copy g, by simpa using w, F.copy_sites g ▸ Set.image_subset_iff.2 fun s m => by simp [e s m]⟩
  refine ⟨⟨G.K R, a, by in_class, G.bundle_kernel s, ?_, fun t => ?_⟩, rfl, G.on_K l⟩
  · have := G.rk_K s.profile; norm_num [w, m] at this; linarith
  · have := G.h0_principal s r le_rfl t; rw [G.T_width] at this; norm_num [w, m, n] at this; linarith

instance : (Pole.large c).NeBot := by
  have : Nonempty {S : Set Site // S.Countable} := ⟨∅, Set.countable_empty⟩
  have dir : Directed (· ≥ ·) fun S : {S : Set Site // S.Countable} => {b : Pole c | On S.1ᶜ b.B} := fun S T =>
    ⟨⟨_, S.2.union T.2⟩, fun _ o => On.mono o (by simp), fun _ o => On.mono o (by simp)⟩
  refine ((atTop_basis.comap _).inf (hasBasis_iInf_principal dir)).neBot_iff.2 fun {i} _ => ?_
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ i.2.2
  exact (exists_pole (a := max i.1 1) (Set.infinite_of_injective_forall_mem inj new) (by simp)).imp fun _ h => ⟨by simp [h.1], h.2⟩

namespace Lifts
variable (d : V.Lifts x D) (h : V.IsFiniteDegreeSubquotient x Y Y') {b : Pole c} {s : ℕ → ℝ} {B χ χ' : ℝ}
include d h

theorem moving (o : b.Off V Y Y') : ∃ S, Moving (.single ι c) V S Y Y' x D b.B :=
  ((Fibres.single_off b).2 o).moving d (.of_forall fun _ => ⟨h.left, h.le.trans h.le_ambient_pow⟩) (.of_forall fun _ => ⟨h.right, h.le_ambient_pow⟩) h.le

theorem moving_off (o : b.Off V Y Y') (n : d.fits.wide.New F w) (o₁ : On F.sitesᶜ Y) (o₂ : On F.sitesᶜ Y') (o₃ : On F.sitesᶜ b.B) :
    ∃ S, Disjoint S F.sites ∧ Moving (.single ι c) V S Y Y' x D b.B := (d.moving h o).elim fun S M => ⟨S \ F.sites, Set.disjoint_sdiff_left,
  { M with countable := M.countable.mono Set.sdiff_subset, sites := Set.subset_inter M.sites n.disjoint.subset_compl_right
           on_left := M.on_left.mono fun _ o => On.inter o o₁, on_right := M.on_right.mono fun _ o => On.inter o o₂, on := On.inter M.on o₃ }⟩

theorem moving_and_subquotient_poleSheaf (o : b.Off V Y Y') : d.fits.wide.Mov (b.sheaf (V.ev D Y) (V.ev D Y')) ∧ GaussianFoundations.IsSubbundlePair (V.ev D Y) (b.sheaf (V.ev D Y) (V.ev D Y')) := by
  obtain ⟨S, M⟩ := d.moving h o
  have m := Fibres.one M.moving_grid
  rw [Fibres.single_moving] at m; exact ⟨m.1, (d.isFiniteDegreeSubquotient_eval h).left, m.2.1, le_sup_left⟩

theorem h0_pole (o : b.Off V Y Y') (a : ℝ) : 2 * GaussianFoundations.h0 (V.ev D Y) (b.sheaf (V.ev D Y) (V.ev D Y')) (a + b.order + V.ν D) = V.h0 x Y Y' a := by
  obtain ⟨S, M⟩ := d.moving h o
  simp [Pole.sheaf, Fibres.one (((Fibres.single_off b).2 o).h0_eq M)]

theorem h0_pole_mem (o : b.Off V Y Y') (a : ℝ) : 2 * (GaussianFoundations.h0 ⊥ (b.sheaf (V.ev D Y) (V.ev D Y')) (a + b.order + V.ν D) - V.h0 x ⊥ Y (a + b.order)) ∈
    Set.Icc (V.h0 x Y Y' a - 2 * V.h1 x ⊥ Y (a + b.order)) (V.h0 x Y Y' a) := by
  have e := d.h0_pole h o a
  have q := (d.moving_and_subquotient_poleSheaf h o).2
  have y : V.IsFiniteDegreeSubquotient x ⊥ Y := ⟨Class.bot _, h.left, bot_le, h.le.trans h.le_ambient_pow⟩
  rw [d.h0_eq y, d.h1_eq y, (V.ev D).map_bot]
  generalize a + b.order + V.ν D = w at e
  have l := GaussianFoundations.h0_le (w := w) (C := GaussianFoundations.h0 ⊥ _ w - (GaussianFoundations.h0 ⊥ (V.ev D Y) w - GaussianFoundations.h1 ⊥ (V.ev D Y) w)) q fun X x _ l =>
    le_sub_iff_add_le.2 (le_of_eq_of_le (by rw [GaussianFoundations.h0_sub_h1]; ring) (GaussianFoundations.le_h0 (isSubbundlePair_bot q.right) x bot_le l w))
  exact ⟨by linarith, by linarith [h0_subadd (isSubbundlePair_bot q.left) q w]⟩

theorem finite_pole {r} (y : V.Moderate x P Y r) (y' : V.Moderate x P Y' r) (φ) (b : Pole c) (z : 0 ≤ b.order) (o : (Fibres.single ι c).Off b V Y Y') (w) :
    (P.dir ι V.axes φ).Finite d.fits.wide ((Fibres.single ι c).moving V D b.B Y Y') w := fun _ n k =>
  have t {Y} (y : V.Moderate (ι := ι) x P Y r) := (y.tendsto_chi d).congr' (y.q_dir d 0).symm
  let ⟨_, M⟩ := d.moving h ((Fibres.single_off b).1 o)
  ⟨Fibres.sh_sec n M.moving_grid k, fun i =>
    Direction.Finite.twist (fun w => (Direction.finite_moving le_rfl d (y.dir 0) (y'.dir 0) h.le (t y) (t y') z o w).of_mix i) rfl M.moving_grid _ w n k⟩

theorem fin_pole {r} (y : V.Moderate x P Y r) (y' : V.Moderate x P Y' r) (z : 0 ≤ b.order) (o : b.Off V Y Y') (n : d.fits.wide.New F w)
    (o₁ : On F.sitesᶜ Y) (o₂ : On F.sitesᶜ Y') (o₃ : On F.sitesᶜ b.B) (i φ) :
    n.vars.Fin (Function.update (P.v i) F φ) (F.Γ (b.sheaf (V.ev D Y) (V.ev D Y')) ⊓ (F.T w).pow ι) := by
  obtain ⟨S, M⟩ := d.moving h o
  have := d.finite_pole h y y' (fun _ => φ) b z ((Fibres.single_off b).2 o) w n <| .of_forall fun _ => by
    have := d.fits.on_ev (moving_of_subsheaf (sh_of_fin h.left)) n.disjoint.subset_compl_right o₁
    have := d.fits.on_ev (moving_of_subsheaf (sh_of_fin h.right)) n.disjoint.subset_compl_right o₂
    simp only [Fibres.single_moving, Pole.sheaf]; in_class
  rw [P.dir_new (s := V.axes) _ n rfl, Fibres.single_sec, Fibres.single_moving] at this; exact (this.2 i).1

theorem quot_probe_single_eq {r} (y : V.Moderate x P Y r) (y' : V.Moderate x P Y' r) (z : 0 ≤ b.order) (o : b.Off V Y Y') (l : 0 < a + b.order) (i φ) :
    (Direction.probe (.single ι c) V.axes (P.v i) φ).quot d.fits b Y Y' a = d.fits.quot b Y Y' a (P.v i) φ := by
  obtain ⟨S, M⟩ := d.moving h o
  have := (Fibres.one (((d.finite_pole h y y' (fun _ => φ) b z ((Fibres.single_off b).2 o) (a + b.order + V.ν D)).of_mix i).general
    rfl M.moving_grid (by linarith [ν_nonneg d.fits]))).2
  rw [Direction.quot, y.q_probe_single_eq d i φ l, ← this, Fibres.single_moving]; rfl

theorem quot_sub_le {r} (y : V.Moderate x P Y r) (y' : V.Moderate x P Y' r) {p : σ → ℝ} (hp : ∀ i, 0 < p i) (φ : σ → c.spectrum.N) {μ s : ℝ} (m : 0 ≤ μ)
    (t : ∀ i, Tendsto (fun a => d.fits.q Y a (P.v i) (φ i) - d.fits.q Y (a - μ) (P.v i) (φ i)) atTop (𝓝 (μ * V.deg (P.v i) Y)))
    (k : ∀ S, (V.mix ι P).C S → Y ≤ S → S ≤ Y' → ∑ i, p i * (V.deg (P.v i) S - V.deg (P.v i) Y) + s * (rk S - rk Y) ≤ B) (a : ℝ) (pos : 0 < δ) :
    ∀ᶠ b : Pole c in comap Pole.order atTop, b.Off V Y Y' → ∑ i, p i * (d.fits.quot b Y Y' a (P.v i) (φ i) - d.fits.quot b Y Y' (a - μ) (P.v i) (φ i)) +
      s * (V.h0 x Y Y' a - V.h0 x Y Y' (a - μ)) ≤ μ * B + δ := by
  filter_upwards [tendsto_comap.eventually_ge_atTop 0, tendsto_comap.eventually_gt_atTop (μ - a),
    Direction.sum_quot_sub_le (t := s) (B := B) le_rfl d (y.dir φ) (y'.dir φ) h.le (d.finite_pole h y y' φ) hp m (fun i => by
      rw [Direction.probe_D_eq_of_axes_subset le_rfl, Fibres.singleFibre_probe_eq]
      exact (t i).congr' ((eventually_gt_atTop μ).mono fun a l => congrArg₂ _ (y.q_probe_single_eq d _ _ (m.trans_lt l)).symm (y.q_probe_single_eq d _ _ (sub_pos.2 l)).symm))
      (by simpa only [P.dir_base φ le_rfl, Direction.probe_D_eq_of_axes_subset le_rfl, Fibres.singleFibre_probe_eq, single_d] using k) a pos] with b z l H o
  simpa only [d.quot_probe_single_eq h y y' z o (show 0 < a + b.order by linarith), d.quot_probe_single_eq h y y' z o (show 0 < a - μ + b.order by linarith), Fibres.single_h0]
    using H ((Fibres.single_off b).2 o)

theorem le_quot {r} (y : V.Moderate x P Y r) (y' : V.Moderate x P Y' r) (φ : σ → c.spectrum.N)
    (t : Tendsto (fun a => ∑ i, P.p i * d.fits.q Y a (P.v i) (φ i) - a * (V.mix ι P).d Y) atTop (𝓝 χ))
    (t' : Tendsto (fun a => ∑ i, P.p i * d.fits.q Y' a (P.v i) (φ i) - a * (V.mix ι P).d Y') atTop (𝓝 χ'))
    (k : Series s ((V.mix ι P).h1 Y Y') (fun i => V.h1 x Y Y' (a + i)) B) (pos : 0 < δ) :
    ∀ᶠ b : Pole c in comap Pole.order atTop, b.Off V Y Y' → a * ((V.mix ι P).d Y' - (V.mix ι P).d Y) + (χ' - χ) - (s 0 * V.h1 x Y Y' a + B) - δ ≤
      ∑ i, P.p i * d.fits.quot b Y Y' a (P.v i) (φ i) := by
  have e := Fibres.single_h1 x (sh_of_fin h.left) (sh_of_fin h.right)
  filter_upwards [tendsto_comap.eventually_ge_atTop 0, tendsto_comap.eventually_gt_atTop (-a), Direction.le_quot (σ := s) (a := a) (B := B) le_rfl d (y.dir φ) (y'.dir φ) h.le
    (t.congr' (y.q_dir d φ).symm) (t'.congr' (y'.q_dir d φ).symm) (by rwa [P.dir_base φ le_rfl, e]) pos] with b z l H o
  have o' := (Fibres.single_off b).2 o
  replace l := neg_lt_iff_pos_add'.1 l
  simpa only [Direction.quot_mix le_rfl d (y.dir φ) (y'.dir φ) h.le (d.finite_pole h y y' φ) z o' l, d.quot_probe_single_eq h y y' z o l, P.dir_base φ le_rfl, e] using H o'

variable (o : b.Off V Y Y') (n : d.fits.wide.New F w) (e : w = a + b.order + V.ν D) (o₁ : On F.sitesᶜ Y) (o₂ : On F.sitesᶜ Y') (o₃ : On F.sitesᶜ b.B)
include o e o₁ o₂ o₃

theorem deg_pole_le (y : (V.mix ι P).C Y) (y' : (V.mix ι P).C Y') (φ : σ → c.spectrum.N)
    (k : Series s (fun s => (V.mix ι P).h0 Y Y' (-s)) (fun i => V.h0 x Y Y' (a - i)) B)
    (sh : n.vars.SubsheafClass S) (fin : ∀ i, n.vars.Fin (Function.update (P.v i) F (φ i)) S)
    (l : F.Γ (V.ev D Y) ⊓ (F.T w).pow ι ≤ S) (l' : S ≤ F.Γ (b.sheaf (V.ev D Y) (V.ev D Y')) ⊓ (F.T w).pow ι) :
    2 * ∑ i, P.p i * (F.width * n.vars.deg (Function.update (P.v i) F (φ i)) S - n.q (V.ev D Y) (P.v i) (φ i)) ≤
      s 0 * (2 * F.width * (rk S - rk (F.Γ (V.ev D Y) ⊓ (F.T w).pow ι))) + B := by
  obtain ⟨U, dis, M⟩ := d.moving_off h o n o₁ o₂ o₃
  have le := l'.trans (n.Γ_le_ambient_pow (by simpa using (Fibres.one M.moving_grid).2.2))
  have := (Direction.deg_le (R := P.dir ι V.axes φ) (σ := s) (B := B) (T := S) le_rfl M ((Fibres.single_off b).2 o) dis n e)
  simp only [P.dir_base φ le_rfl, P.dir_new φ n (s := V.axes) rfl, Fibres.single_sec, Fibres.single_ev, Fibres.single_moving, Fibres.single_h0] at this
  refine le_of_eq_of_le ?_ (this y y' k (mix_C.2 ⟨sh, le, fin⟩) l l').2
  simp only [mix_d, New.q, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem h0_pole_le (y : V.IsFiniteDegreeSubquotient v Y Y') (φ : c.spectrum.N) (k : Series s (fun s => V.h0 v Y Y' (-s)) (fun i => V.h0 x Y Y' (a - i)) B)
    (fin : n.vars.Fin (Function.update v F φ) (F.Γ (b.sheaf (V.ev D Y) (V.ev D Y')) ⊓ (F.T w).pow ι)) :
    2 * F.width * n.vars.h0 (Function.update v F φ) (F.Γ (V.ev D Y) ⊓ (F.T w).pow ι) (F.Γ (b.sheaf (V.ev D Y) (V.ev D Y')) ⊓ (F.T w).pow ι) (-s 0) ≤ B := by
  obtain ⟨U, dis, M⟩ := d.moving_off h o n o₁ o₂ o₃
  have o' := (Fibres.single_off b).2 o
  obtain ⟨R, s₁, s₂, s₃, s₄⟩ := o
  have z := F.width_pos
  have E := n.vars.lifts (Function.update v F φ)
  have lo := Fibres.one (Fibres.sh_sec n (Fibres.moving_ev d M.left) (M.off_ev dis))
  have hi := Fibres.one (Fibres.sh_sec n M.moving_grid (M.off dis))
  have le := M.sec_le (w := w) dis
  have grid {δ} := M.frequently_grid (δ := δ) o' dis n e
  simp only [Fibres.single_sec, Fibres.single_ev, Fibres.single_moving, Fibres.single_h0, Fibres.value, Fibres.single_tr, Fibres.single_const, Fibres.single_atPoint]
    at lo hi le grid
  generalize F.Γ (V.ev D Y) ⊓ _ = Lo at lo le grid; generalize F.Γ (b.sheaf (V.ev D Y) _) ⊓ _ = Hi at hi le grid fin
  rw [Vars.h0]; generalize n.vars.lift _ = D' at E
  have m := moving_of_subsheaf lo.1; have m' := moving_of_subsheaf hi.1
  have H {T} := Series.blocks (T := T) (E := Deg.bundles L ι) (Y := n.vars.ev D' Lo) (Y' := n.vars.ev D' Hi) (σ := fun i => s i - n.vars.ν D') (B := B) (u := 2 * F.width)
    (h := fun t => V.h0 v Y Y' (-(t + n.vars.ν D'))) (n := fun i => V.h0 x Y Y' (a - i)) ⟨fun _ _ l => sub_le_sub_right (k.mono l) _, by simpa using k.le⟩ (by positivity)
    (by simpa [Function.comp_def, sub_eq_add_neg] using (Fibres.tendsto_h0 M.left M.right M.le).comp (tendsto_atBot_add_const_left _ a tendsto_neg_atTop_atBot)) <| .of_points fun N δ p => by
      have J := tendsto_atBot_add_const_right _ (V.ν (V.lift v)) tendsto_id
      obtain ⟨K, small, K0, Ks⟩ := ((((((tendsto_h0 ((V.lifts v).isFiniteDegreeSubquotient_eval y)).div_const 2).add (tendsto_h0 ((V.lifts v).isFiniteDegreeSubquotient_eval ⟨y.right, Class.pow _ Vars.finite_ambient, y.le_ambient_pow, le_rfl⟩))).comp
        J).eventually_le_const (u := F.width * δ / 2) (by simp; positivity)).and ((eventually_le_atBot 0).and ((range N).eventually_all.2 fun i _ => eventually_le_atBot (-s i)))).exists
      obtain ⟨η, q, e₁, e₂⟩ := exists_pos ((eventually_mul_le 1 p).and ((range N).eventually_all.2 fun i _ => eventually_mul_le (-s i - K) (half_pos p)))
      obtain ⟨g, ⟨j, j0, ε, good, thin, X, X', H⟩, v₁, v₂⟩ := ((grid N q).and_eventually ((eventually_val b.alg s₄).and (eventually_val b.alg o₃))).exists
      have A (k) := y.at_point s₁ s₂ s₃ (v₁ k).1 (v₁ k).2.1 ((v₁ k).2.2.trans b.rk_eq) (d.fits.list k) (d.fits.wide_shift _) n o₁ o₂ (v₂ k).2.1 good thin k φ
      have ml (k) := moving_of_subsheaf (sh_of_fin (A k).1.left)
      refine ⟨j, fun k => n.vars.ev D' ((Spectator.point n good thin k).times _ (V.tr g.y (Grid.list k D) Y)), j0, fun k l => ⟨?_,
        ((n.vars.ev D').exc_apply_apply m (ml k)).trans_le ((X k).trans (by gcongr; linarith))⟩, fun i l T t u => ?_⟩
      · have i := mem_range.2 ((Nat.div_lt_iff_lt_mul j0).2 l)
        obtain ⟨r₁, r₂, l₁, l₂⟩ := A k
        rw [neg_sub', sub_neg_eq_add]
        refine (drops_bundles (K := K + n.vars.ν D') (E.isFiniteDegreeSubquotient_eval r₁) (E.isFiniteDegreeSubquotient_eval r₂) ((n.vars.ev D').mono m' (moving_of_subsheaf (sh_of_fin r₂.right)) hi.2) (add_le_add_left (Ks _ i) _)).mono le_rfl ?_
        have := mul_le_mul_of_nonneg_left (((n.vars.ev D').exc_apply_apply m' (moving_of_subsheaf (sh_of_fin r₁.right))).trans_le (X' k)) (sub_nonneg.2 (Ks _ i))
        grw [← E.h0_eq r₁, ← E.h0_eq r₂, l₁, l₂ K K0, add_sub_add_right_eq_sub, this, ε, show V.h0 v Y Y' K / 2 + V.h0 v Y' _ K ≤ _ from small, ← mul_div_assoc (_ - K), e₂ _ i, sub_add_cancel]
        exact le_of_eq (by field)
      · have f := Class.finsetInf (s := range (i * j)) _ fun k _ => ml k
        refine (rk_mono (le_inf t (Finset.le_inf fun k l => u k (mem_range.1 l)))).trans ?_
        rw [← (n.vars.ev D').map_finsetInf fun k _ => ml k, ← (n.vars.ev D').map_inf m' f, PartialRankEmbedding.rk_eq _ (Class.inf _ m' f), PartialRankEmbedding.rk_eq _ m]
        exact (H i l _ inf_le_left fun k l => inf_le_right.trans (inf_le (mem_range.2 l))).trans (by linarith)
  have f := (E.fin_iff hi.1 hi.2).1 fin
  have l := (n.vars.ev D').mono m m' le
  rw [← le_div_iff₀' (by positivity)]
  exact GaussianFoundations.h0_le ⟨(H f l le_rfl).1, f, l⟩ fun T t l u => (le_div_iff₀' (by positivity)).2 (by have := (H t l u).2; simp only [Deg.bundles_d] at this; linarith)

end Lifts
end GaussianFoundations.Points.Construction.Vars
