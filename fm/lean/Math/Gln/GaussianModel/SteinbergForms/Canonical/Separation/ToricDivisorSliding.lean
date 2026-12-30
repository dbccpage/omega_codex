import Gln.GaussianModel.SteinbergForms.Canonical.Separation.FrameProductReading
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.TwinTheorems
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.GenericMaps

noncomputable section
namespace SteinbergForms.Canonical.Labels.Side
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {κ P : Type} [Finite κ] {T : Set Site} {θ c δ : ℝ} {M N : K.Mod κ} [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K}
  {w : Fin 2 → ℝ} {C D E : Filling.Divisor n} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {F : Framed Y V pt} {𝓐 : FunctionFieldWithConstants K Y.Pt} (σ : Side F w T)
set_option linter.unusedSectionVars false

include σ in
theorem one_le : 1 ≤ w + 1 := by simpa using σ.ample.nonneg

include σ in
theorem lies (o : Lies Y.sites M) : Lies Tᶜ M := Lies.compl o σ.apart.symm

def copy (M : K.Mod κ) := move σ.g M ⊡ img Y (std n 1) (std n (w + 1)) 1

theorem apart_copy (o : Lies Tᶜ M) : ValuedField.Apart (move σ.g M) (img Y (std n 1) (std n (w + 1)) 1) := .symm ⟨_, lies_img (std_le σ.one_le), σ.lies_move o⟩

theorem copy_mono (l : M ≤ N) (o : Lies Tᶜ M) (u : Lies Tᶜ N) : σ.copy M ≤ σ.copy N := product_mono_left ((move _).mono l) (σ.apart_copy o) (σ.apart_copy u)

theorem copy_le (l : M ≤ ball c) (o : Lies Tᶜ M) : σ.copy M ≤ ball c :=
  product_le_ball (move_le_ball.2 l) (ToricFrameIntegralForm.one (std_toric _) (std_toric _) (std_le σ.one_le)).le_ball (σ.apart_copy o)

theorem copy_le_lift (o : Lies Tᶜ M) : σ.copy M ≤ lift Y (w + 1) (move σ.g M) :=
  product_le_lift (ToricFrameIntegralForm.one (std_toric _) (std_toric _) (std_le σ.one_le)).le_ball le_rfl (lies_img (std_le σ.one_le)) (σ.lies_move o)

theorem _root_.SteinbergForms.Canonical.Labels.jet_mem {A x} (m : x ∈ Cover.Lengths.sections Y D A) (E j) : (fun _ => Y.gauss.jet D E x j) ∈ value Y A :=
  mem_pow.1 (Lin.Map.mem_preimage.1 ((show Cover.Lengths.sections Y D A ≤ (Y.gauss.jet D E).preimage ((value Y A).pow _) from inf_le_of_right_le (iInf_le _ E)) m)) j

theorem count (t : D ∈ toric n) (a : D.Ample) (l : D ≤ std n w) (p : 0 ≤ θ) (lt : rk (Y.frame (D + std n 1)) < c) :
    ∀ᶠ ψ in G.thin, dep θ (σ.copy (img Y D _ 1)) (σ.null θ ψ) ≤ θ * (c * ν F ψ) := by
  obtain ⟨q, R, φ, is, -, off, -, oφ, onto, compl, back, -⟩ := exists_unpack F a Set.countable_empty σ.countable (by simp)
  have sites := is.sites; have := σ.apart; have := σ.subset; have := q.disjoint
  have fix (s) (m : s ∈ q.sites) : σ.g s = s := σ.fix s (by grind)
  have d : Disjoint Y.sites (σ.g '' R.sites) := by rw [sites, Set.image_union, Set.EqOn.image_eq_self (s := q.sites) fix]; grind
  have alg := (is.algebraic a).copy σ.g
  have u := Filling.Divisor.ample_std (n := n)
  have lu := std_le (n := n) σ.one_le
  let ρ := (perm σ.g).onMap ((Y.act D (std n w) 1).comp φ)
  have oρ : On Y.sitesᶜ ρ.graph := by rw [← Hom.map_graph]; exact On.compl (On.image (Class.HasMap.comp (P := On R.sites) (On.mono (on_one l) (by simp [sites])) oφ) _) d
  let f (α : Type) [Finite α] : K.Map α _ := (ρ.left α).comp (.ofMat (.pull Prod.snd))
  let Ψ := ((Y.act (std n 1) (std n (w + 1)) 1).right _).comp (f _)
  have eq : Ψ.act (ball 0) = σ.copy (img Y D (std n w) 1) ⊓ (sub q.Q).pow _ := by
    have := q.on_Q; have := Y.on_frame D; have := lies_img (Y := Y) l; have := lies_img (Y := Y) lu
    have e : ρ.act (ball 0) = lat q.Q • move σ.g (img Y D (std n w) 1) := by
      rw [← move_ball σ.g, ← move_act, act_comp, onto, ← lat_smul_lat, act_times (U := Y.sitesᶜ) _ _ _ (by sites) (by simpa using on_one l), ← img_eq (.one l),
        move_smul, move_lat, On.fixed q.on_Q fix]
    rw [act_comp, act_comp, act_pull_snd, act_left, e, ← twist_zero (lat _ • _), ← product_ball, right_product _ _ (on_one lu), lat_smul_product _ _ _ q.on_Q, lat_smul]; rfl
  have i := eq.trans_le (inf_le_left.trans (σ.copy_le (ToricFrameIntegralForm.one t (std_toric w) l).le_ball (σ.lies (lies_img l))))
  rw [F.rk_frame (u.add_left a.nonneg), ← lt_div_iff₀' F.degree_pos, add_comm, map_add, map_add, ← is.width] at lt
  filter_upwards [F.thin_fits u, F.thin_fits a, ((by fun_prop : Continuous fun x => G.vol (F.width (deg (std n 1)) + R.width + V.bound • x)).tendsto 0).comp
    Cell.tendsto_peak_thin |>.eventually_le_const (u := c / F.degree) (by simpa using lt)] with ψ fit fit' small
  have rank := (F.excess_mixed_mem_volume_interval alg d fit ((is.fits fit').move σ.g)).2
  have r := alg.reads d ψ
  have ker : sub (Cover.mixed Y pt (std n 1) (R.move σ.g) ψ ⊔ Ψ.ker) ≤ Ψ.submodulePreimage (σ.null θ ψ) := by
    have v := ((Reads.const oρ).relImage r).mono (σ.reads ψ) fun y => by
      change ρ.image (perm σ.g (R.K _ _)) ≤ _
      grw [← Hom.map_image, Lin.Map.image_comp, is.K, back _ (F.le ..), Z, ← image_kern F (.one l) a σ.ample, le_kern]
    have k (E) : sub (Cover.mixed Y pt (std n 1) (R.move σ.g) ψ) ≤ Ψ.submodulePreimage (upon Y _ E (ball θ ⊔ sub (value Y (σ.Z ψ)))) := by
      grw [upon, ← preact_comp, ← le_sup_right, ← v, show ∀ X : K.Sub (Fin (Y.dim (std n w))), (sub X).left (Fin (Y.dim E)) = sub (X.left _) by simp, preact_sub]
      refine sub.mono fun x m => Lin.Map.mem_preimage.2 (mem_left.2 fun j => Lin.Map.mem_image.2 ⟨_, jet_mem m E j, funext fun k => ?_⟩)
      simpa [Ψ, f, diag_apply, ← Y.gauss.jet_one lu E] using
        congr($(diag_comm (On.indep_compl (Y.gauss.on_jet (std n 1) E) (Class.HasMap.comp (.ofMat (.pull fun _ : Unit => k)) oρ))) x j).symm
    rw [Hom.map_sup]
    exact sup_le (act_le_iff.1 (le_inf (act_le_iff.2 (k _)) (act_le_iff.2 (k _)))) (by grw [← bot_le (a := σ.null θ ψ), show (⊥ : K.Mod _) = sub ⊥ by simp, preact_sub])
  have all : ⊤ ≤ Y.frame (std n 1) ⊓ (R.move σ.g).space.pow _ ⊔ Ψ.ker := fun x _ => by
    obtain ⟨s, m, k, z, rfl⟩ := Lin.Sub.mem_sup.1 (show x ∈ (perm σ.g R.space).pow _ ⊔ (perm σ.g φ.ker).pow _ by rw [← pow_sup, ← Hom.map_sup, compl.sup_eq_top]; simp)
    have z (j) : ρ (fun _ => k j) = 0 := by have := mem_pow.1 z j; simp_all [ρ, Lin.Map.ker]
    refine Lin.Sub.mem_sup.2 ⟨Y.act _ _ 1 s, ⟨Lin.Map.mem_image.2 ⟨s, trivial, rfl⟩, SteinbergForms.Twigs.image_pow_le (On.indep (on_one le_rfl) (R.move σ.g).on_space d)
      (Lin.Map.mem_image.2 ⟨s, m, rfl⟩)⟩, _, Lin.Map.mem_preimage.2 (Lin.Sub.mem_bot.2 (funext fun j => ?_)), add_sub_cancel ..⟩
    have e (x) := congr($(diag_comm (On.indep_compl (on_one (Y := Y) lu) (Class.HasMap.comp (.ofMat (.pull fun _ : Unit => j.1)) oρ))) x j.2)
    simp [diag_apply] at e
    rw [map_sub, map_add Ψ]; simp [Ψ, f, z, ← Pi.zero_def]
    simp only [e, ← Lin.Map.comp_apply (Y.act ..), (Frames.Acts.one lu).comp_one, sub_self]
  refine le_of_mul_le_mul_left ?_ q.pos
  rw [← dep_inf_pow q.on_Q (by have := lies_img (Y := Y) l; have := lies_img (Y := Y) lu; unfold copy; sites) (Lies.compl σ.lies_null (by grind)), ← eq, dep_act i le_rfl]
  grw [← le_sup_right (a := ball θ), ← ker, dep_ball p, excess_mono₃ all le_rfl, excess_sup_sup, rank, excess_self₃]
  have := mul_le_mul_of_nonneg_left ((le_div_iff₀' F.degree_pos).1 small) (mul_nonneg p (mul_nonneg q.pos.le (ν_nonneg F ψ)))
  simp only [Function.comp, ν, Frame.move_width, Frame.move_unit, is.unit] at this ⊢; linarith

structure Good (l : Filter σ.View) : Prop where
  thin : Tendsto View.ψ l G.thin
  basis : ∀ θ, Small l (ν F ·.ψ) (·.err θ)
  narrow : ∀ δ > (0 : ℝ), δ • std n 1 ≤ std n w → ∀ᶠ v in l, lat v.m ≤ move σ.g (img Y (δ • std n 1) _ 1)

include σ in
theorem eventually_narrow : ∀ᶠ δ : ℝ in 𝓝 0, δ • std n 1 ≤ std n w :=
  (eventually_all.2 fun k => eventually_le_nhds (σ.ample k)).mono fun δ h => map_smul (std n) δ 1 ▸ std_le (by simpa [Pi.le_def] using h)

theorem narrow_toric (δ : ℝ) : δ • std n 1 ∈ toric n := Submodule.smul_mem _ _ (std_toric _)

theorem narrow_mono (l : c ≤ δ) : c • std n 1 ≤ δ • std n 1 := smul_le_smul_of_nonneg_right l (Filling.Divisor.std_nonneg zero_le_one)

theorem tendsto_rk (D E : Filling.Divisor n) : Tendsto (fun δ : ℝ => rk (Y.frame (δ • E + D))) (𝓝 0) (𝓝 (rk (Y.frame D))) := by
  simp only [Y.rk_frame]; exact ((Filling.Divisor.continuous_volume E D).tendsto' 0 _ (by simp)).const_mul _

theorem ratio_le {a : Bool → Y.Pt → Bop K} (op : ∀ b, ToricFrameIntegralForm Y C (std n (w + 1)) (a b)) {M : K.Mod (Bool × κ)} (o : Lies Tᶜ M) :
    letI f b := (Y.act C (std n (w + 1)) (a b)).right κ
    ball 0 ⊓ (f false).submodulePreimage (σ.copy (M.map (pr false)) ⊔ lift Y (w + 1) N) ≤
      (f true).submodulePreimage (σ.copy (M.map (pr true)) ⊔ lift Y (w + 1) (along (move σ.g M ⊔ ratio (Y.gauss.value <| a ·)) N)) := by
  have e (b) : σ.copy (M.map (pr b)) = (σ.copy M).map ((pr b).left _) := by rw [copy, Hom.map_map, map_product _ (σ.apart_copy o)]; rfl
  intro x m
  simp only [Lin.Sub.mem_inf, mem_preact, e, Lin.Sub.mem_sup, Lin.Sub.mem_map] at m ⊢
  obtain ⟨i, _, ⟨y, m, rfl⟩, z, k, e⟩ := m
  obtain rfl := eq_sub_of_add_eq' e
  refine ⟨_, ⟨y, m, rfl⟩, _, mem_lift.2 fun E l j => ?_, add_sub_cancel ..⟩
  let u := fun k => sub.onMap (Y.gauss.jet C E) (fun i => x (k, i)) j
  have e (b) : (pr b).app (sub.onMap (col fun b => diag κ (Bop.val (Y.gauss.value (a b)))) u - fun k => sub.onMap (Y.gauss.jet _ E) (fun i => y (k, i)) j) =
      fun k => sub.onMap (Y.gauss.jet _ E) (fun i => (sub.onMap ((Y.act C (std n (w + 1)) (a b)).right κ) x - ((pr b).left _).app y :) (k, i)) j := by
    ext k
    have := congr(sub.onMap $(Y.gauss.jet_act E (op b).mem (op b).off) (fun i => x (k, i)) j)
    simp only [Maass.Reduction.ValuationRanks.Valuations.diag_eq, col] at this ⊢
    simp [-Pi.sub_apply, Pi.sub_def] at this ⊢
    rw [← Pi.sub_def, map_sub, Pi.sub_apply, this]
  refine ⟨_, Lin.Sub.mem_inf.2 ⟨sub_mem (mem_right_sup ((mem_act _).2 ⟨u, ?_, rfl⟩)) (SetLike.le_def.1 le_sup_left (mem_lift.1 (σ.copy_le_lift o m) E l j)),
    Lin.Sub.mem_comap.2 (e _ ▸ mem_lift.1 k E l j)⟩, e _⟩
  exact (mem_right_preact _).1 (act_le_iff.1 (by grw [← ball_right, act_right, jet_le_lat (op true).source, lat_le_ball]; simp) i) j

variable (h : Untrapped F 𝓐)
include h

theorem exists_good {𝓣 : Filter (Cell G)} [𝓣.NeBot] (t : 𝓣 ≤ G.thin) : ∃ l, l.NeBot ∧ σ.Good l ∧ Tendsto View.ψ l 𝓣 := by
  have ex : ∀ᶠ p in (𝓝[>] (0 : ℝ)).curry 𝓣, ∃ v : σ.View, v.ψ = p.2 ∧ v.err p.1⁻¹ ≤ p.1 * ν F v.ψ ∧ lat v.m ≤ move σ.g (img Y (p.1 • std n 1) _ 1) := by
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds σ.eventually_narrow, Ioc_mem_nhdsGT one_pos] with δ (p : 0 < δ) l u
    filter_upwards [t (eventually_excess_top_kernel_eq F σ.ample), t Cell.thin_ne_zero,
      t (h.spans (narrow_toric δ) (Filling.Divisor.ample_std.smul p) l (one_le_inv_iff₀.2 u) _ (half_pos p))] with ψ e z s
    have r (y) : exc ⊤ (σ.Z ψ y) = ν F ψ := by simpa [Z, excess_of_ge₂] using e y
    have := (Fam.mk (σ.reads ψ) (σ.on_Z ψ)).old
    have i := move_le_ball (g := σ.g).2 (ToricFrameIntegralForm.one (Y := Y) (narrow_toric δ) (std_toric _) l).le_ball
    have o := Lies.image (lies_img (Y := Y) l) σ.g
    have oZ (y) := On.image (on_kern F (std n w) ψ y) σ.g
    obtain ⟨W, le, -, rk, gen⟩ := exists_general Y.gauss.mean (σ.Z ψ) (inv_pos.2 p) (mul_pos (half_pos p) (show 0 < ν F ψ from mul_pos F.degree_pos (Cell.area_pos.2 z)))
      (Y.countable.image σ.g) Set.countable_empty (by simp) oZ o i (r · |>.le)
    obtain ⟨k, fix, on⟩ := Nullstellensatz.exists_perm_on_union (Y.countable.image σ.g) σ.spare Set.disjoint_sdiff_right (ValuedField.span W)
    rw [frk_eq_rk_of_within_ball _ (le.trans i).within] at rk
    refine ⟨⟨ψ, _, Set.union_sdiff_cancel σ.subset ▸ on, by simpa, r⟩, rfl, ((Y.gauss.mean.mono fun y => ?_).trans_eq
      (Y.gauss.mean.map_add (fun y => dep δ⁻¹ (ball 0) (img Y (δ • std n 1) _ 1 ⊔ sub (kern F (std n w) ψ y)))
        fun y => dep δ⁻¹ (move σ.g (img Y (δ • std n 1) _ 1)) (W ⊔ sub (σ.Z ψ y)))).trans (by linarith [show Y.gauss.mean _ ≤ _ from s]), ?_⟩
    · rw [← dep_move σ.g (ball 0) (img .. ⊔ _), Hom.map_sup, move_ball, move_sub]
      refine le_trans ?_ ((dep_le_sup i (W ⊔ sub (σ.Z ψ y))).trans (by gcongr; exact le_sup_right))
      rw [← dep_move k _ (W ⊔ _), Hom.map_sup, move_ball, move_sub, On.fixed (X := σ.Z ψ y) (oZ y) fix, ← move_lat]
      gcongr; exact le_inf (le_sub_span W) (le.trans i)
    rw [← Lies.fixed o fix, ← move_lat]; gcongr
    rw [img_one (narrow_toric δ) (std_toric w) l, move_lat] at le ⊢; grw [le, span_lat]
  have : ((𝓝[>] (0 : ℝ)).curry 𝓣).NeBot := by rw [← frequently_true_iff_neBot, frequently_curry_iff]; exact .of_forall fun _ => .of_forall fun _ => trivial
  have := ex.exists.choose_spec.nonempty
  obtain ⟨f, s⟩ := Filter.skolem.1 ex
  have k : Tendsto View.ψ (map f ((𝓝[>] 0).curry 𝓣)) 𝓣 := tendsto_map' ((tendsto_snd.mono_left curry_le_prod).congr' (s.mono fun _ h => h.1.symm))
  have z := (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓣)).mono_left curry_le_prod
  refine ⟨_, inferInstance, ⟨k.mono_right t, fun θ ε p => eventually_map.2 ?_, fun δ p l => eventually_map.2 ?_⟩, k⟩
  · filter_upwards [s, z (Ioc_mem_nhdsGT p), z.inv_tendsto_nhdsGT_zero.eventually_ge_atTop θ] with p s a b
    exact (Y.gauss.mean.mono fun y => len_mono_right _ (sup_le_sup_right (ball_le_ball b) _) (torsion inf_le_right le_sup_left) : (f p).err θ ≤ (f p).err _).trans
      (s.2.1.trans (mul_le_mul_of_nonneg_right a.2 (ν_nonneg ..)))
  filter_upwards [s, z (Ioc_mem_nhdsGT p)] with p s a using s.2.2.trans ((move _).mono ((ToricFrameIntegralForm.one (narrow_toric _) (narrow_toric δ) (narrow_mono a.2)).le_img l))

variable {σ} {l : Filter σ.View} (g : σ.Good l) (one : 1 ≤ θ)
include g one

theorem Good.piece (t : E ∈ toric n) (d : deg E = 1) (s : D ∈ toric n) (big : D ≤ std n w) (pos : 0 < c) (le : c • std n 1 + (E - std n 1) ≤ D) :
    Small l (ν F ·.ψ) fun v => dep θ (v.times (img Y E _ 1)) (σ.copy (img Y D _ 1) ⊔ σ.null θ v.ψ) := fun ε₀ p₀ => by
  have θ₀ := one_pos.trans_le one
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p₀ (1 + θ + 2 * rk (Y.frame (std n 1)) + bound Y (w + 1))
  obtain ⟨δ, z, nar, lc, wide⟩ := (σ.eventually_narrow.and ((eventually_le_nhds pos).and
    ((tendsto_rk (Y := Y) (std n 1) (std n 1)).eventually_lt_const (lt_add_of_pos_right _ p)))).exists_gt
  have amp := (Filling.Divisor.ample_std (n := n)).smul z
  have top : E ≤ std n (w + 1) := by have := (add_le_add_left (narrow_mono pos.le) _).trans (le.trans big); simpa
  replace le := (add_le_add_left (narrow_mono lc) _).trans le
  obtain ⟨η, q, B⟩ := map_smul (std n) δ 1 ▸ h.generates (w := δ • 1) (by simpa) θ one ε p
  obtain ⟨C, C', a, k, S⟩ := h.exists_slide (D := (cond · (δ • std n 1 + (E - std n 1)) (δ • std n 1))) (D' := (cond · E (std n 1))) (sub_mem t (std_toric 1))
    (by simp [d]) σ.ample one (Y.countable.union σ.countable) (by simp) (narrow_toric δ) (std_toric 1) rfl (by simp) (Bool.rec nar (le.trans big)) (lt_min q p)
  choose op op' off onto onto' using k
  have R (b) := (op b).mono (std_toric w) (b.rec nar (le.trans big))
  have L (b) := (op' b).mono (std_toric (w + 1)) (b.rec (std_le σ.one_le) top)
  have on {D E b} (h : ToricFrameIntegralForm Y D E (a b)) : On Tᶜ (Y.act D E (a b)).graph := On.mono (h.on (off b)) (by have := σ.apart; grind)
  have oR (b) : Lies Tᶜ (img Y C (std n w) (a b)) := Lies.act (by simp) (on (R b))
  set M := (col fun b => Y.act C (std n w) (a b)).act (ball 0)
  have oM : Lies Tᶜ M := Lies.act (by simp) (.comp (.pi fun b => on (R b)) (.ofMat _))
  have W : Weighs Y (fun y => ratio (a · y)) (ratio (ι := Fin (Y.dim (std n w))) (Y.gauss.value <| a ·)) := weighs_ratio R
  filter_upwards [g.thin.eventually S, g.narrow δ z nar, g.thin.eventually (σ.count (narrow_toric δ) amp nar θ₀.le wide),
    g.thin.eventually (h.spans (narrow_toric δ) amp nar one ε p), g.thin.eventually (B _ (op false).le_lat ((onto false).trans inf_le_left))] with v S m count spans B
  have f (b) : ((Y.act C' (std n (w + 1)) (a b)).right _).act (v.times (ball 0)) = v.times (img Y C' _ (a b)) := by
    have := v.on; rw [v.times_eq (by simp), v.times_eq (Lies.act (by simp) (on (L b))), right_product _ _ (on (L b))]
  have int (b) : ((Y.act C' (std n (w + 1)) (a b)).right (Fin (Y.dim (std n w)))).act (ball 0) ≤ ball 0 := by grw [← ball_right, act_right, show Lin.Map.act .. ≤ _ from (L b).le_ball]; simp
  have i := v.times_le (le_refl (ball 0 : K.Mod (Fin (Y.dim C'))))
  have b (X) : ball θ ⊔ (X ⊔ σ.null θ v.ψ) = X ⊔ σ.null θ v.ψ := sup_eq_right.2 (le_sup_of_le_right ball_le_lift)
  have first : dep θ (v.times (img Y C' _ (a false))) (σ.copy (img Y C _ (a false)) ⊔ σ.null θ v.ψ) ≤ (θ + 2 * rk (Y.frame (std n 1))) * (ε * ν F v.ψ) := by
    have x := dep_split (θ := θ) (σ.copy_mono ((op false).le_img nar) (oR _) (σ.lies (lies_img nar))) (σ.copy_le (R _).le_ball (oR _)) (σ.null θ v.ψ)
    have y := (dep_thin (σ.reads v.ψ).weighs θ₀ σ.one_le (move_le_ball.2 (R false).le_ball) (σ.lies_move (oR _))).ge.trans (dep_mono le_rfl (show σ.null θ v.ψ ≤ _ from inf_le_left))
    simp only [v.split θ₀.le (move_le_ball.2 (R false).le_ball)] at y
    dsimp only [Bool.cond_false] at B
    grw [Weight.map_sub, mean_const, Y.gauss.mean.mono (g := fun y => dep θ (ball 0) (img Y (δ • std n 1) _ 1 ⊔ sub (kern F (std n w) v.ψ y)) +
      dep θ (ball 0) (img Y C (δ • std n 1) (a false) ⊔ sub (kern F _ v.ψ y))) fun y => ?_, Weight.map_add, spans, B] at y
    · refine (dep_mono (M' := σ.copy (img Y (δ • std n 1) _ 1)) ?_ le_rfl).trans (by unfold copy cond at *; linarith)
      have o := σ.lies (lies_img (Y := Y) (std_le σ.one_le)); have := v.on
      exact (v.times_mono ((op' false).le_img (std_le σ.one_le))).trans ((v.times_eq o).trans_le (product_mono_left m (by sites) (σ.apart_copy (σ.lies (lies_img nar)))))
    any_goals exact rk_nonneg _
    rw [Z, ← move_sub, ← Hom.map_sup]; nth_rw 1 [← move_ball σ.g]
    have o := (ToricFrameIntegralForm.one (Y := Y) (narrow_toric δ) (std_toric w) nar).le_ball
    grw [dep_move, dep_le_sup o, ← dep_image_le o le_rfl, act_sup, act_sub, act_img (.one nar) (op false).1, one_mul]
    gcongr; exacts [le_sup_right, image_kern F (.one nar) amp σ.ample ..]
  have null := (Weighs.ball θ).sup (σ.reads v.ψ).weighs
  have second := dep_lift_le (w := w + 1) ((((Weighs.const (σ.lies_move oM)).sup W).inf (null.comap (pr false))).map (pr true)) (σ.reads v.ψ).weighs θ₀ inf_le_right inf_le_left
  replace second := second.trans (mul_le_mul_of_nonneg_left ((Y.gauss.mean.congr fun y => by
    have : move σ.g (ratio (a · y)) = ratio (ι := Fin (Y.dim (std n w))) (a · y) := Lies.fixed (lies_ratio (off · y)) σ.fix
    rw [← dep_move σ.g (along ..)]; simp [along, this, Z]).trans_le ((S ⊥ (by simp)).trans (mul_le_mul_of_nonneg_right inf_le_right (ν_nonneg ..)))) bound_pos.le)
  have third : dep θ (v.times (img Y E (std n (w + 1)) 1)) (v.times (img Y C' _ (a true))) ≤ ν F v.ψ * ε :=
    (v.dep_times (σ.lies (lies_img top)) (Lies.act (by simp) (on (L true)))).trans_le
      (mul_le_mul v.rk_le (((op' true).dep_img (std_toric _) top).trans ((onto' true).trans inf_le_right)) (dep_nonneg ..) (ν_nonneg ..))
  rw [← f, dep_act (int _) i, b] at first
  refine (dep_triangle θ₀.le ..).trans ((add_le_add third (le_trans ?_ (add_le_add first second))).trans (by nlinarith [ν_nonneg F v.ψ]))
  rw [← f, dep_act (int _) i]; refine (dep_le_add ..).trans (add_le_add_right ?_ _)
  have key := σ.ratio_le (N := ball θ ⊔ sub (value Y (σ.Z v.ψ))) L oM
  simp only [M, map_col] at key
  rw [← dep_act (int _) (inf_le_left.trans i), sup_eq_right.2 (act_le_iff.1 ((act_ball_le (int _) θ).trans (sup_eq_right.1 (b _))))]
  refine le_trans (dep_le_of_le ?_ inf_le_right) (dep_mono le_rfl le_sup_right)
  refine (le_inf (act_le_iff.2 ((inf_le_inf_right _ i).trans key)) ((act_mono _ (inf_le_left.trans i)).trans (int _))).trans ?_
  rw [sup_inf_assoc_of_le _ (σ.copy_le (R _).le_ball (oR _)), sup_comm, b]
  exact sup_le_sup_left (le_sup_of_le_left (σ.copy_mono (((op true).mono s le).le_img big) (oR _) (σ.lies (lies_img big)))) _

theorem Good.frame (t : D ∈ toric n) (amp : D.Ample) (big : D ≤ std n w) :
    Small l (ν F ·.ψ) fun v => dep θ (σ.copy (img Y D _ 1)) (v.times (img Y (D + std n 1) _ 1) ⊔ σ.null θ v.ψ) := fun ε₀ p₀ => by
  have θ₀ := one_pos.trans_le one
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p₀ (1 + 2 * θ + rk (Y.frame (D + std n 1)) + rk (Y.frame (std n (w + 1))))
  obtain ⟨δ, z, d, wide⟩ := ((eventually_all.2 fun k => eventually_le_nhds (amp k)).and
    ((tendsto_rk (Y := Y) (D + std n 1) (-std n 1)).eventually_const_le (sub_lt_self _ p))).exists_gt
  have top : D + std n 1 ≤ std n (w + 1) := by simpa
  have le : δ • -std n 1 + (D + std n 1) ≤ D + std n 1 := by simpa using narrow_mono z.le
  have e := add_mem (Submodule.smul_mem _ δ (neg_mem (std_toric 1))) (add_mem t (std_toric 1))
  obtain ⟨i, o, key⟩ := pieces (η := 1) (Q := fun M => M ≤ ball 0 ∧ Lies Tᶜ M ∧ Small l (ν F ·.ψ) fun v => dep θ (v.times M) (σ.copy (img Y D _ 1) ⊔ σ.null θ v.ψ)) Y.graded
    ⟨bot_le, by simp, (g.basis θ).mono fun v => (dep_of_le (by simp [View.times, tens])).trans_le (Y.gauss.mean.nonneg fun _ => dep_nonneg ..)⟩
    (fun _ ⟨i, o, a⟩ _ ⟨j, u, b⟩ => ⟨sup_le i j, Class.sup _ o u, (a.add b).mono fun v => v.times_sup o u ▸ dep_sup_le (v.times_le i) (v.times_le j) _⟩) (by simp)
    (fun E e k d => by
      have top := k.trans (le.trans top)
      rw [above_gauss e, twist_zero, ← img_eq (.one top)]
      exact ⟨(ToricFrameIntegralForm.one e (std_toric _) top).le_ball, σ.lies (lies_img top), g.piece h one e d t big z (by grw [k, smul_neg]; apply le_of_eq; abel)⟩)
    e (le.trans top) fun k => by simpa using d k
  rw [above_gauss e, twist_zero, ← img_eq (.one (le.trans top))] at i o key
  have size := dep_img_one (Y := Y) e (std_toric _) (le.trans top) θ₀.le
  have less := rk_frame_mono (Y := Y) le
  filter_upwards [key ε p, g.basis θ ε p, g.thin.eventually (σ.count t amp big θ₀.le (lt_add_of_pos_right _ p))] with v key err count
  grw [← (ToricFrameIntegralForm.one e (add_mem t (std_toric 1)) le).le_img top]
  have j := σ.copy_le (ToricFrameIntegralForm.one (Y := Y) t (std_toric _) big).le_ball (σ.lies (lies_img big))
  have A := dep_swap (θ := θ) j (v.times_le i) (σ.null θ v.ψ)
  have B := dep_le_add (θ := θ) (v.times (img Y (δ • -std n 1 + (D + std n 1)) _ 1)) (v.times ⊥) (σ.null θ v.ψ)
  rw [v.dep_times o (by simp), size, sup_eq_right.2 (show _ ≤ σ.null θ v.ψ from ball_le_lift)] at B
  have C := (dep_mono (inf_le_inf_right _ (v.times_mono (ToricFrameIntegralForm.one e (std_toric _) (le.trans top)).le_lat)) (bot_le (a := v.times ⊥))).trans (v.faithful_null θ₀)
  have x := ν_nonneg F v.ψ
  have := mul_le_mul_of_nonneg_right ((v.le_rk θ₀.le).trans err) (rk_nonneg (Y.frame (δ • -std n 1 + (D + std n 1))))
  have := mul_le_mul_of_nonneg_right err (rk_nonneg (Y.frame (std n (w + 1))))
  linarith [mul_le_mul_of_nonneg_right small.le x, mul_le_mul_of_nonneg_right wide (mul_nonneg θ₀.le x), mul_le_mul_of_nonneg_right less (mul_nonneg p.le x)]

end SteinbergForms.Canonical.Labels.Side
