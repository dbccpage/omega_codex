import Gln.GaussianModel.SteinbergForms.Descent.Classes.SymmetryPairing
import Gln.GaussianModel.SteinbergForms.Descent.Classes.FlatConjugates
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety
import Gln.GaussianModel.SteinbergForms.Variety.Dense
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField.Types

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cyc

set_option linter.unusedSectionVars false

variable {E Ω K : Lin} [Tensor E] [Complete E] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {Φ P I : Type} [Group Φ] [TopologicalSpace Φ]
  [IsTopologicalGroup Φ] [MulAction G P] [Tensor K] [Complete K] [IsRich K] {e : G → ℝ} {v : ℝ} {ψ A B : Cell G}

theorem Variety.Var.excess_box_le {S : Variety Ω G P} (u : S.Var) {M T X} (m : M ∈ u.frames) (t : T ∈ u.frames) (f : S.Fits M ψ) (f' : S.Fits T ψ)
    (d : Disjoint M.sites T.sites) (i : InGraphs ψ A B) (c : u.const X) (y) : exc X (M.box T y A B) ≤ exc X (M.box T u.pt A B) := by
  let a : Mat (Bool × Unit) Unit := .pull (true, ·) + .pull (false, ·)
  have sum (x) : (Frame.block (cond · M T) (cond · A B) x).map a = M.K x A ⊔ T.K x B := by
    ext v; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup, Frame.block, Lin.Sub.mem_pi]
    exact ⟨fun ⟨w, m, e⟩ => ⟨_, m true, _, m false, by simpa [a] using e⟩,
      fun ⟨p, x, q, y, e⟩ => ⟨fun k => cond k.1 p q k.2, Bool.forall_bool.2 ⟨y, x⟩, by simpa [a] using e⟩⟩
  have lim {X : Ω.Sub Unit} (c : u.const X) : Tendsto (fun x => exc (M.K x A ⊔ T.K x B) X) S.generic (𝓝 (exc (M.K u.pt A ⊔ T.K u.pt B) X)) := by
    have := u.generic _ (cond · M T) (cond · A B) (X.comap a) (Bool.forall_bool.2 ⟨t, m⟩) (u.const.comap c)
    simpa only [SteinbergForms.Generation.excess_comap₅, sum] using this
  have box (x) : M.box T x A B = M.space ⊓ T.space ⊓ (M.K x A ⊔ T.K x B) := by
    rw [inf_comm, ← inf_assoc, sup_inf_assoc_of_le _ (M.K_le ..), sup_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (T.K_le ..)), sup_comm,
      inf_comm _ M.space, Frame.box]
  have := (lim u.const.bot).sub (lim (u.const.inf c (u.const.inf (u.const_space m) (u.const_space t))))
  simp only [excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left, bot_inf_eq, rk_bot, sub_zero, sub_sub_cancel, inf_comm (M.K _ A ⊔ _), inf_assoc X, ← box] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr _ - ?_
  exact le_of_forall_pos_le_add fun ε p => le_of_tendsto this (S.eventually_rk_inf_box f.toWide f'.toWide d i X y p)

namespace Functions
variable (𝓕 : Functions G Φ E Ω)

theorem scaling_unit : 𝓕.scaling 1 = 1 :=
  Scaling.ext ((𝓕.scaling 1).scale_pos.isUnit.mul_left_cancel (by simpa using (𝓕.scale_mul 1 1).symm))
    (DFunLike.ext _ _ fun g => (𝓕.scaling 1).aut.injective (by simpa using (𝓕.aut_mul 1 1 g).symm))

theorem scaling_mul_eq (s t : Φ) : 𝓕.scaling (s * t) = 𝓕.scaling t * 𝓕.scaling s :=
  Scaling.ext ((𝓕.scale_mul ..).trans (mul_comm ..)) (DFunLike.ext _ _ (𝓕.aut_mul _ _))

theorem eventually_le_app (i : A.Inside B) : ∀ᶠ s in 𝓝 1, A ≤ (𝓕.scaling s).app B := by
  obtain ⟨δ, d, h⟩ := Cell.inside_iff.1 i
  obtain ⟨K, k, l⟩ := A.bounded'
  have c : ∀ p, ContinuousAt (fun x : Φ × G × Width => ((𝓕.scaling x.1⁻¹).aut x.2.1, fun i => x.2.2 i / (𝓕.scaling x.1).scale i + δ / 2)) p := fun p =>
    ((𝓕.continuous_aut.comp (f := fun x : Φ × G × Width => (x.1⁻¹, x.2.1)) (by fun_prop)).prodMk (continuous_pi fun i => (Continuous.div (by fun_prop)
      (((continuous_apply i).comp 𝓕.continuous_scale).comp continuous_fst) fun _ => (Scaling.scale_pos _ i).ne').add continuous_const)).continuousAt
  refine ((k.closure_of_subset l).eventually_forall_of_forall_eventually (x₀ := (1 : Φ))
    (P := fun s p => ((𝓕.scaling s⁻¹).aut p.1, fun i => p.2 i / (𝓕.scaling s).scale i + δ / 2) ∈ B.carrier) fun p m =>
      (c _).eventually_mem (B.isOpen'.mem_nhds ?_)).mono fun s q p m => ?_
  · have z : 0 ≤ p.2 := closure_minimal (t := {p : G × Width | 0 ≤ p.2}) (fun _ m i => (A.pos' m i).le) (isClosed_le continuous_const continuous_snd) m
    simp only [inv_one, scaling_unit, Scaling.one_aut, Scaling.one_scale, Pi.one_apply, div_one]
    exact B.lower' (map_mem_closure (f := fun p : G × Width => (p.1, fun i => p.2 i + δ)) (by fun_prop) m fun _ => h _ _)
      (fun i => add_pos_of_nonneg_of_pos (z i) (half_pos d)) (by simp [d])
  have : ((𝓕.scaling s⁻¹).aut p.1, p.2 / (𝓕.scaling s).scale) ∈ B :=
    B.lower' (subset_closure (q p (subset_closure m))) ((A.pos' m).div (Scaling.scale_pos _)) (by simp [d])
  rw [(𝓕.scaling s).aut.eq_symm_apply.2 (show (𝓕.scaling s).aut ((𝓕.scaling s⁻¹).aut p.1) = p.1 by simp [← aut_mul, scaling_unit])] at this
  obtain ⟨u, a⟩ := p; simpa [div_eq_inv_mul, mul_comm] using this

namespace Framed
variable {𝓕} (𝓜 : 𝓕.Framed) {l : Filter I} {φ : I → Φ}

theorem tendsto_excess_diagonal (t : Tendsto φ l (𝓝 1)) {M T} (m : M ∈ 𝓜.v.frames) (n : T ∈ 𝓜.v.frames) (f : 𝓜.S.Fits M ψ) (f' : 𝓜.S.Fits T ψ) (d : Disjoint M.sites T.sites)
    {X : I → Ω.Sub Unit} (c : ∀ i, 𝓜.v.const (X i)) (h : ∀ i, X i ≤ M.D ((𝓜.sym (φ i)).frame T) ((𝓕.scaling (φ i)).app ψ)) :
    Tendsto (fun i => exc (X i) (M.D T ψ)) l (𝓝 0) := by
  let s := {Y | Tendsto (fun i => exc (X i) Y) l (𝓝 0)}
  have closed : IsClosed s := isClosed_of_closure_subset fun Y m => tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le (exc_nonneg ..), fun ε p => by
    obtain ⟨Z, z, near⟩ := Metric.mem_closure_iff.1 m _ (half_pos p)
    filter_upwards [Tendsto.eventually_lt_const (half_pos p) z] with i l
    linarith [excess_triangle₄ (X i) Z Y, excess_le_dist₂ Z Y, dist_comm Y Z]⟩
  have box {A B} (i : InGraphs ψ A B) : M.box T 𝓜.v.pt A B ∈ s := by
    have k : Tendsto (fun δ => M.K 𝓜.v.pt (A.lower δ)) (𝓝 0) (𝓝 (M.K 𝓜.v.pt A)) := tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun _ => M.dist_K_le ..) (by simpa using A.tendsto_areaDist_lower.const_mul M.unit))
    refine closed.mem_of_tendsto (((show Continuous (· ⊓ T.space ⊔ M.space ⊓ T.K 𝓜.v.pt B) by fun_prop).tendsto _).comp (k.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))))
      (eventually_mem_nhdsWithin.mono fun δ p => ?_)
    let Y (s : Φ) := M.K 𝓜.v.pt (A.lower δ) ⊓ 𝓕.act s T.space ⊔ M.space ⊓ 𝓕.act s (T.K 𝓜.v.pt B)
    have y : Continuous Y := (continuous_const.inf (𝓕.act.continuous _)).sup (continuous_const.inf (𝓕.act.continuous _))
    refine squeeze_zero' (.of_forall fun _ => exc_nonneg ..) ((t.eventually (𝓕.eventually_le_app (A.inside_lower p))).mono fun k le => ?_)
      (tendsto_iff_dist_tendsto_zero.1 ((y.tendsto 1).comp t))
    have : X k ≤ Y (φ k) := (h k).trans <| (Frame.le_D.1 le_rfl |>.2 𝓜.v.pt _ _ ((Scaling.inGraphs_app _).2 i)).trans <| by
      rw [Frame.box, ← (𝓜.sym _).map_space n, 𝓜.sym_emb _ (𝓜.v.const_space n), ← 𝓜.act_K _ f'.mem]
      exact sup_le_sup_right (inf_le_inf_right _ (inf_eq_right.1 (by rw [← Frame.K_sup, sup_eq_right.2 le]))) _
    grw [this, excess_le_dist₂]; simp [Y]
  let Y (p : {p : 𝓜.P × Cell G × Cell G // InGraphs ψ p.2.1 p.2.2}) := M.box T p.1.1 p.1.2.1 p.1.2.2
  have le : ⨅ p, Y p ≤ M.D T ψ :=
    Frame.le_D.2 ⟨(iInf_le Y ⟨(𝓜.v.pt, 0, 0), by simp [InGraphs]⟩).trans (M.box_le ..), fun x A B i => iInf_le Y ⟨(x, A, B), i⟩⟩
  classical
  refine squeeze_zero (g := fun i => exc (X i) (⨅ p, Y p)) (fun _ => exc_nonneg ..) (fun _ => by gcongr exc _ ?_)
    (closed.mem_of_tendsto (tendsto_finsetInf Y) (.of_forall fun u => ?_))
  refine Finset.inf_induction (p := (· ∈ s)) (by simpa [s, excess_eq_rank_sub_rank_inf₂] using tendsto_const_nhds) (fun A a B b => ?_) fun p _ =>
    squeeze_zero (fun _ => exc_nonneg ..) (fun i => 𝓜.v.excess_box_le m n f f' d p.2 (c i) _) (box p.2)
  exact squeeze_zero (fun _ => exc_nonneg ..) (fun _ => excess_inf_le₂ ..) (by simpa using Tendsto.add a b)

variable [𝓜.S.Smooth] {j : PartialFieldEmb 𝓜.v.const K} {y z : Cyc K 𝓜.v.toGround}

theorem pair_of_translate {s g} (act : 𝓕.act s = 𝓕.translate g) (sc : (𝓕.scaling s).scale = 1) (aut : ∀ u, (𝓕.scaling s).aut u = g⁻¹ * u * g)
    (symm : ∀ u, e u⁻¹ = e u) (inv : ∀ u, e (g * u) = e u) (a : (y.sym (𝓜.sym s) (.id K)).IsBundle j v) (b : y.IsBundle j v) (c : z.IsBundle j v) :
    pair j e (y.sym (𝓜.sym s) (.id K)) z = pair j e y z := by
  have (u : G) : (𝓕.scaling s).aut.symm u = g * u * g⁻¹ := (𝓕.scaling s).aut.symm_apply_eq.2 (by simp [aut, mul_assoc])
  have cell (ψ) : g • (𝓕.scaling s).app ψ = ψ.about g := Cell.ext fun _ _ => by simp [sc, this]
  have m := 𝓜.v.subset y.mem
  exact pair_translate (g := g) a b c (fun u => by rw [← symm, ← inv, ← symm]; simp) ((𝓕.scaling s).app_bijective.2.forall.2 fun ψ =>
    (𝓜.act_K _ m ψ).symm.trans (by rw [act, 𝓜.translate_K g m, cell]; exact Frame.K_smul ..)) (cell _) rfl
    (((𝓜.sym _).width_eq y.mem).trans (by rw [sc, one_mul])) ((𝓜.sym _).sites_eq y.mem)

theorem pair_of_mul {s t u} {σ τ ρ : SitedFieldEmbedding K K} (eq : u = s * t) (h : ρ y.rel = τ (σ y.rel)) (a : (y.sym (𝓜.sym u) ρ).IsBundle j v)
    (b : ((y.sym (𝓜.sym s) σ).sym (𝓜.sym t) τ).IsBundle j v) (c : z.IsBundle j v) :
    pair j e (y.sym (𝓜.sym u) ρ) z = pair j e ((y.sym (𝓜.sym s) σ).sym (𝓜.sym t) τ) z := by
  subst eq
  have m := y.mem; have m' := (𝓜.sym s).mem m
  refine pair_translate (g := 1) a b c (by simp) ((𝓕.scaling (s * t)).app_bijective.2.forall.2 fun ψ => ?_) ?_ h ?_ ?_ <;>
    simp only [sym_frame, sym_cell, one_smul, Cell.about_one]
  · rw [← 𝓜.act_K _ (𝓜.v.subset m), scaling_mul_eq, Scaling.mul_app, ← 𝓜.act_K _ (𝓜.v.subset m'), ← 𝓜.act_K _ (𝓜.v.subset m), Galois.Action.mul_apply]
  · rw [scaling_mul_eq, Scaling.mul_app]
  · rw [(𝓜.sym _).width_eq m, (𝓜.sym _).width_eq m', (𝓜.sym _).width_eq m, scaling_mul_eq, Scaling.mul_scale, mul_assoc]
  · rw [(𝓜.sym _).sites_eq m, (𝓜.sym _).sites_eq m', (𝓜.sym _).sites_eq m]

variable {σ : I → SitedFieldEmbedding K K} {𝒰 : Ultrafilter I} (t : Tendsto φ 𝒰 (𝓝 1))
  (h : ∀ i, Twists j j (𝓜.sym (φ i)) (σ i)) (a : Agrees j (.ulim 𝒰 σ) ((udiag 𝒰 K).compPartialFieldEmb j)) (b : y.IsBundle j v)
  (s : ∀ i, (y.sym (𝓜.sym (φ i)) (σ i)).IsBundle j v)
include t h a b s

theorem lim_null {U M} (u : U.Countable) (p : y.Valid U) (w : Wide 𝓜.v.toGround M (width₁ G v + 1) U) :
    Cycle.Lim (𝒰 := 𝒰) (fun i => ((y.sym (𝓜.sym (φ i)) (σ i)).term j).null j M) (((y.map (.ulim 𝒰 σ)).term ((udiag 𝒰 K).compPartialFieldEmb j)).null ((udiag 𝒰 K).compPartialFieldEmb j) M) := by
  have w₁ : Wide 𝓜.v.toGround M (width₁ G v) U := ⟨w.mem, fun a => by linarith [w.le a], w.off⟩
  have w₀ : Wide 𝓜.v.toGround M (width G v) U := ⟨w.mem, fun a => le_of_max_le_left (w₁.le a), w.off⟩
  have r := b.root w₀ le_rfl
  have c (i) := (p.sym (s i)).const_D ((s i).root w₀ le_rfl)
  have := HasLim.of_on (u.union M.countable) fun i => j.on (c i) (p.sym (s i)).on_D
  have sp (i) : j ((𝓜.sym (φ i)).frame y.frame).space = σ i (j y.frame.space) := by rw [h i (𝓜.v.const_space y.mem), (𝓜.sym _).map_space y.mem]
  have lim : HasLim fun i => ((y.sym (𝓜.sym (φ i)) (σ i)).term j).null j M := .of_on (u.union M.countable) fun i => (p.sym (s i)).term.on_null ((s i).root w₀ le_rfl)
  refine ⟨lim, eq_of_le_of_rk_le ?_ ?_⟩
  · have le := (ultralimit_le_iff (𝒰 := 𝒰) (X := fun i => j (M.D (y.sym (𝓜.sym (φ i)) (σ i)).frame (y.sym (𝓜.sym (φ i)) (σ i)).cell)) (Y := fun _ => j (M.D y.frame y.cell))).2
      ((𝓜.tendsto_excess_diagonal t w.mem y.mem r.fits p.fits (r.off.mono_left p.sites).symm c fun _ => le_rfl).congr fun i => (j.exc_apply_apply (c i) (p.const_D r)).symm)
    have e := a (𝓜.v.const_space y.mem)
    simp only [Term.null, Term.top, Cyc.term, at'_frame, at'_cell, at'_rel, sym_frame, sym_cell, sym_rel, sp, top_inf_eq, SitedFieldEmbedding.ultralimit_apply] at this le e ⊢
    simp only [ultralimit_sup, ultralimit_inf, e]; exact sup_le_sup_left (inf_le_inf_left _ le) _
  obtain ⟨f, cont, rank⟩ := b.exists_rk_null p
  have scale : Tendsto (fun i => (𝓕.scaling (φ i)).scale) 𝒰 (𝓝 1) := (𝓕.continuous_scale.tendsto' 1 1 (by simp [scaling_unit])).comp t
  have div (k) : Tendsto (fun i => M.width k / (𝓕.scaling (φ i)).scale k) 𝒰 (𝓝 (M.width k)) := by
    simpa using! (tendsto_const_nhds (x := M.width k)).div (tendsto_pi_nhds.1 scale k) one_ne_zero
  have e := p.term.null_map (a.local .univ) r (Set.subset_univ _); rw [(p.mono U.subset_univ).term_map] at e
  refine ((congrArg rk e).trans ((SitedFieldEmbedding.ulim 𝒰 σ).rk_eq _)).trans_le (rk_ultralimit_eq (Tendsto.congr' (f₁ := fun i =>
    M.unit * (G.vol (𝓕.scaling (φ i)).scale * f (M.width / (𝓕.scaling (φ i)).scale))) ?_ ?_)).ge
  · filter_upwards [eventually_all.2 fun k => (div k).eventually_const_le ((lt_add_one _).trans_le (w.le k))] with i l
    obtain ⟨N, m, e, d⟩ := 𝓜.v.exists_frame_off u (M.width_pos.div (𝓕.scaling (φ i)).scale_pos)
    obtain ⟨f', -, k⟩ := (s i).exists_rk_null (p.sym (s i))
    have n : Wide 𝓜.v.toGround N (width₁ G v) U := ⟨m, e ▸ l, d.symm⟩
    have same : ((𝓜.sym (φ i)).frame N).width = M.width := by rw [(𝓜.sym _).width_eq m, e, (Scaling.scale_pos _).isUnit.mul_div_cancel]
    have := k _ ⟨(𝓜.sym _).mem m, same ▸ w₁.le, (𝓜.sym (φ i)).sites_eq m ▸ d.symm⟩
    rw [(h i).null p (b.root ⟨m, fun a => le_of_max_le_left (n.le a), n.off⟩ le_rfl), Emb.rk_eq, rank N n, same, ← (𝓜.sym (φ i)).unit_eq m, mul_assoc, e] at this
    rw [k M w₁, mul_left_cancel₀ (Frame.unit_pos _).ne' this]
  rw [rank M w₁]; refine .const_mul _ ?_
  simpa using! (((show Continuous G.vol by unfold DimGroup.vol; fun_prop).tendsto 1).comp scale).mul ((cont.tendsto _).comp (tendsto_pi_nhds.2 div))

theorem tendsto_pair (n : Integrable e) (c : z.IsBundle j v) :
    Tendsto (fun i => pair j e (y.sym (𝓜.sym (φ i)) (σ i)) z) 𝒰 (𝓝 (pair ((udiag 𝒰 K).compPartialFieldEmb j) e (y.map (.ulim 𝒰 σ)) (z.map (udiag 𝒰 K)))) := by
  obtain ⟨U, u, p⟩ := b.exists_valid; obtain ⟨π, V, k, d, q⟩ := c.exists_apart u
  obtain ⟨T⟩ := exists_test 𝓜.v.toGround (width₁ G v + 1) (u.union k)
  let T' := T.mono (v := width G v) le_rfl (le_add_of_le_of_nonneg (le_max_left ..) zero_le_one)
  rw [← pair_move π, show (z.map (udiag 𝒰 K)).move π = (z.move π).map (udiag 𝒰 K) by simp [Cyc.move, Cyc.map],
    (b.map a).pair_eq_test ((c.move π).map (agrees ..)) (p.map _) (q.map _) d T']
  refine Tendsto.congr (fun i => ((s i).pair_eq_test (c.move π) (p.sym (s i)) q d T').symm.trans (pair_move π)) ?_
  have unit : Tendsto (fun i => ((𝓜.sym (φ i)).frame y.frame).unit) 𝒰 (𝓝 y.frame.unit) := by
    have v : Continuous G.vol := by unfold DimGroup.vol; fun_prop
    simpa using ((tendsto_const_nhds (x := y.frame.unit)).div (((v.comp 𝓕.continuous_scale).tendsto' 1 1 (by simp [scaling_unit])).comp t) one_ne_zero).congr fun i =>
      div_eq_of_eq_mul (G.vol_pos (Scaling.scale_pos _)).ne' ((𝓜.sym (φ i)).unit_eq y.mem).symm
  refine T'.tendsto_of_euler n q (fun i => (c.move π).root (T'.wide i) Set.subset_union_right) (j := fun _ => j) (y := fun i => y.sym (𝓜.sym (φ i)) (σ i))
    (y' := y.map (.ulim 𝒰 σ)) unit (fun _ => q.on) ((udiag 𝒰 K).on q.on) fun g => tendsto_finsetSum _ fun i _ => .const_mul _ ?_
  refine Tendsto.div ?_ ((unit.mul_const _).mul_const _) (mul_pos (mul_pos (Frame.unit_pos _) (Frame.unit_pos _)) (Frame.unit_pos _)).ne'
  have null := 𝓜.lim_null t h a b s u p ⟨(T.wide i).mem, (T.wide i).le, (T.wide i).off.mono_left Set.subset_union_left⟩
  have top : Cycle.Lim (𝒰 := 𝒰) (fun i => ((y.sym (𝓜.sym (φ i)) (σ i)).term j).top j) (⊤ ⊓ udiag 𝒰 K (j y.frame.space)) := by
    simp only [(h _).top]; exact ⟨inferInstance, by simpa [Term.top, Cyc.term] using a (𝓜.v.const_space y.mem)⟩
  have x {A : K.Sub Unit} : Cycle.Lim (𝒰 := 𝒰) (fun _ => A) (udiag 𝒰 K A) := ⟨inferInstance, rfl⟩
  exact ((top.inf x).inf (Cycle.Lim.top.inf x)).exc ((null.inf (Cycle.Lim.top.inf x)).sup ((((x.inf x).inf x).sup ((Cycle.Lim.top.inf x).inf x)).inf top))

omit t h a b s in
theorem tendsto_pair_one {k : Lin} [Tensor k] [Complete k] [IsRich k] {j : PartialFieldEmb 𝓜.v.const k} {r} (rank : FlatRankLe j e r) (symm : ∀ g, e g⁻¹ = e g) (n : Integrable e)
    (cl : Nullstellensatz.SeparablyClosed k) {u : SitedFieldEmbedding k K} (flat : Nullstellensatz.FlatExt u) (t : Tendsto φ l (𝓝 1))
    (h : ∀ i, Twists (u.compPartialFieldEmb j) (u.compPartialFieldEmb j) (𝓜.sym (φ i)) (σ i)) (fix : ∀ (ι : Type) [Finite ι] (X : k.Sub ι), Tendsto (σ · (u X)) l (𝓝 (u X)))
    (small : ∀ i, ((𝓕.scaling (φ i)).app y.cell).supp ⊆ 𝓜.S.nhd) (b : y.IsBundle (u.compPartialFieldEmb j) v) (c : z.IsBundle (u.compPartialFieldEmb j) v) :
    Tendsto (fun i => pair (u.compPartialFieldEmb j) e (y.sym (𝓜.sym (φ i)) (σ i)) z) l (𝓝 (pair (u.compPartialFieldEmb j) e y z)) := by
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒱 le => ?_
  have cs := 𝓕.continuous_scale
  obtain ⟨w, big, near⟩ : ∃ w ≥ v, ∀ᶠ i in 𝒱, (y.sym (𝓜.sym (φ i)) (σ i)).IsBundle (u.compPartialFieldEmb j) w := by
    obtain ⟨w, l⟩ := ((((cs.norm.max (continuous_pi fun i => ((continuous_apply i).comp cs).inv₀ fun _ => (Scaling.scale_pos _ i).ne').norm).const_mul
      (size G Unit v)).tendsto 1).comp (t.mono_left le)).isBoundedUnder_le
    exact ⟨max w _, le_max_right .., (eventually_map.1 l).mono fun i l => (b.sym 𝓜.flatExt_incl (h i) (small i)).mono (le_max_of_le_left l)⟩
  classical
  obtain ⟨i₀, good⟩ := near.exists
  obtain ⟨f, same, all⟩ : ∃ f : I → I, (∀ᶠ i in 𝒱, i = f i) ∧ ∀ i, (y.sym (𝓜.sym (φ (f i))) (σ (f i))).IsBundle (u.compPartialFieldEmb j) w :=
    ⟨fun i => if (y.sym (𝓜.sym (φ i)) (σ i)).IsBundle (u.compPartialFieldEmb j) w then i else i₀, near.mono fun _ h => by simp [h],
      fun i => iteInduction (motive := fun i => (y.sym (𝓜.sym (φ i)) (σ i)).IsBundle (u.compPartialFieldEmb j) w) id fun _ => good⟩
  have tf : Tendsto f 𝒱 l := Tendsto.congr' same le
  have ext : (SitedFieldEmbedding.ulim 𝒱 (σ <| f ·)).comp u = (udiag 𝒱 K).comp u := SitedFieldEmbedding.ext fun _ _ X => ultralimit_eq_diagonal_iff.2 ((fix _ X).comp tf)
  have lim := 𝓜.tendsto_pair (t.comp tf) (σ := (σ <| f ·)) (h <| f ·) (agrees_of_eq j ext) (b.mono big) all n (c.mono big)
  have eq := (pair_comm symm).trans ((rank.pair_conj symm n cl (flat.trans (SteinbergRankThree.Descent.flatExt_udiag K 𝒱)) ext rfl (c.map (agrees _ (udiag 𝒱 K))) b).trans
    ((c.pair_map b (agrees _ (udiag 𝒱 K))).trans (pair_comm symm)))
  rw [← eq]; exact lim.congr' (same.mono fun i h => congrArg (fun i => pair (u.compPartialFieldEmb j) e (y.sym (𝓜.sym (φ i)) (σ i)) z) h.symm)

end Framed
end Functions
end SteinbergForms
