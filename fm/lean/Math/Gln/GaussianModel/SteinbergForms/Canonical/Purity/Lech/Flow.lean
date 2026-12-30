import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.Order
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.LimitSymmetry

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Folding SteinbergForms.Canonical.Types SteinbergForms.Crossing SteinbergForms.Crossing.Fibres
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [IsRich E'] [IsRich Fn] {α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {θ ε : ℝ} {s : Φ}

theorem Base.flow_cm {x} (h : 𝔰.HasValues x) (r : ℝ) (g l) :
    𝓕.base (𝓕.Fr fun _ => r) ((X.change h).cm g l) = (X.change h).cm g (l.1, Crossing.Fibres.relabel (X.L.proj (𝓕.Fr fun _ => r)) l.2) := by
  refine (SitedFieldEmbedding.map_perm ..).trans (congrArg _ ((X.base_incl ..).trans (congrArg _ (𝔰.incl.eq_iff.1 ?_))))
  have spec {B : (LegField C.N).Sub Unit} (p : ∃ A, 𝔰.incl A = B) := p.choose_spec
  rw [𝔰.incl_base, spec, spec, X.proj_Fr]
  have := TrueCover.act_cmValue (C := C) (x := x) (p := l.2.1.1) (z := 1) (u := 1) (by simp [Prod.mk_one_one]) r (g.1 * l.2.2.1) l.2.2.2
  simp only [one_mul, map_one, inv_one] at this
  refine this.trans (congrArg _ ?_); simp [show CM.dilate 0 = 1 by simpa using Model.dilate_add 0 0]

namespace Approach.Limit
variable [SteinbergRankThree.Datum] {A : Approach X 𝒱} (L : A.Limit)

omit [IsRich E'] [IsRich Fn] in
theorem excMod_const (aims : A.Aims s) (p : 0 < θ) (r) (B R : E'.Sub ι) : letI e := L.gauss.emb.comp (𝓕.base s); letI b := 𝓕.base (𝓕.Fr fun _ => r)
    excMod (θ * Real.exp r) (e (b B)) (e (b R)) = excMod θ (e B) (e R) := by
  refine excMod_of_test (x := (L.gauss.emb.comp (𝓕.base s)).comp (𝓕.base (𝓕.Fr fun _ => r))) (by positivity) p (fun ι κ _ _ f B => ?_) ..
  obtain ⟨⟨g, d, -, e⟩, a, flow, k⟩ := And.intro aims.exists_emb (X.exists_flow r)
  simp only [gauss_emb, SitedFieldEmbedding.comp_apply]
  rw [e, e, k, L.test_emb _ _ (by positivity), L.test_emb _ _ p, mul_right_comm]
  exact A.test_flow A.swift d flow (mul_pos p L.c_pos) f _

theorem _root_.SteinbergForms.Canonical.Base.Imitates.excMod_coord {K : Lin} [Tensor K] [ValuedField K] {P x t} {𝒢 : Gauss K Position P 𝓕.const} {h : 𝔰.HasValues x} (H : X.Imitates h t 𝒢)
    (p : 0 < θ) (z : 0 < ε) (r) (l : α → _) (R) (const : ∀ B, letI b := 𝓕.base (𝓕.Fr fun _ => r); excMod (θ * Real.exp r) (𝒢.emb (b B)) (𝒢.emb (b R)) = excMod θ (𝒢.emb B) (𝒢.emb R)) :
    ∀ᶠ y in 𝒢.mean.ae, excMod θ (𝒢.val y (.pi (X.coord <| l ·))) (𝒢.emb R) ≤
      excMod (θ * Real.exp r) (𝒢.val y (𝓕.act (𝓕.Fr fun _ => r) (.pi (X.coord <| l ·)))) (𝒢.emb (𝓕.base (𝓕.Fr fun _ => r) R)) + ε := by
  refine eventually_of_local 𝒢.pos (Position.isOpenQuotientMap.surjective.forall.2 fun g => ?_)
  obtain ⟨U, H, m⟩ := ((H g).and_frequently (frequently_smallSets_mem _)).exists
  obtain ⟨N, a, b, big⟩ := ((H l _ (half_pos z)).and ((H (fun a => ((l a).1, Crossing.Fibres.relabel (X.L.proj (𝓕.Fr fun _ => r)) (l a).2)) _ (half_pos z)).and
    (eventually_ne_atTop 0))).exists
  have := lists_neBot (C := C) (sp := x) t g m N; have : NeZero N := ⟨big⟩
  obtain ⟨γ, ⟨V, v, a⟩, W, w, b⟩ := ((a θ p).and (b (θ * Real.exp r) (by positivity))).exists
  refine ⟨_, inter_mem v w, ?_⟩
  filter_upwards [a _ le_rfl (sub (𝒢.emb R)), b _ le_rfl (sub (𝒢.emb (𝓕.base (𝓕.Fr fun _ => r) R)))] with y a b m
  have mk {K : Lin} [Tensor K] [ValuedField K] (θ) (B R : K.Sub (α × Unit)) : mark θ B (sub R) = excMod θ B R := rfl
  have co : (X.change h).coord = X.coord := rfl
  replace a := (abs_le.1 (abs_expect_sub (a m.1))).1; replace b := (abs_le.1 (abs_expect_sub (b m.2))).2
  simp only [co, mk, ← X.flow_cm h, ← X.act_coord', ← Lax.map_pi, const] at a b
  linarith

theorem _root_.SteinbergForms.Canonical.Base.Imitates.test_flow {K : Lin} [Tensor K] [ValuedField K] {P x t} {𝒢 : Gauss K Position P 𝓕.const} {h : 𝔰.HasValues x} (H : X.Imitates h t 𝒢)
    (sam : Sampled X.coord fun _ : Unit => 𝒢) (const : ∀ {ι : Type} [Finite ι] {θ : ℝ}, 0 < θ → ∀ (r) (B R : E'.Sub ι), letI b := 𝓕.base (𝓕.Fr fun _ => r)
      excMod (θ * Real.exp r) (𝒢.emb (b B)) (𝒢.emb (b R)) = excMod θ (𝒢.emb B) (𝒢.emb R)) (f : GaussianFoundations.Mat ι κ) (B : Fn.Sub ι) (p : 0 < ε) :
    ∃ t > 0, ∀ r, ∀ᶠ y in 𝒢.mean.ae, rk (B.map f) - ε ≤ test (t * Real.exp r) f (𝒢.val y (𝓕.act (𝓕.Fr fun _ => r) B)) := by
  refine (exists_test (l := (⊤ : Filter ℝ).curry 𝒢.mean.ae) (m := fun j => Real.exp j.1) (y := fun j => (𝒢.val j.2).comp (𝓕.act (𝓕.Fr fun _ => j.1)).toPoint)
    (fun _ => Real.exp_pos _) sam.generates sam.perm (fun B R ε p => ?_) (fun _ l R ε p => ?_) f B p).imp fun _ => .imp_right fun h => eventually_top.1 (eventually_curry_iff.1 h)
  · obtain ⟨θ, z, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_excMod_atTop (𝒢.emb B) (𝒢.emb R)).eventually_const_le (sub_lt_self _ p))).exists
    exact ⟨θ, z, .of_forall fun j => by simpa only [Point.comp_apply, SitedFieldEmbedding.toPoint_apply, 𝓕.act_const, Gauss.val_const, const z, Emb.excess_hom_eq] using l⟩
  obtain ⟨θ, z, h⟩ := Folding.exists_depth sam l R (half_pos p)
  refine ⟨θ, z, eventually_curry_iff.2 (.of_forall fun r => ?_)⟩
  filter_upwards [h, H.excMod_coord z (half_pos p) r l R (const z r · R)] with y a b
  simp only [Point.comp_apply, SitedFieldEmbedding.toPoint_apply, 𝓕.act_const, Gauss.val_const]; linarith

theorem test_flow (s : Φ) (f : GaussianFoundations.Mat ι κ) (B : Fn.Sub ι) (p : 0 < ε) : ∃ t > 0, ∀ r, ∀ᶠ y in L.fibre.gauss.mean.ae,
    rk (B.map f) - ε ≤ test (t * Real.exp r) f (L.gauss.val y (𝓕.act s (𝓕.act (𝓕.Fr fun _ => r) B))) := by
  obtain ⟨u, (plain : A.IsPlain u)⟩ := X.onto (hecke 𝔰 A.G A.kind * A.sym)
  obtain ⟨t, fix⟩ := A.G.c.exists_fixes_sl (CM.splits_torus (Finset.mem_singleton_self _) A.large) 0
  have H := (L.imitates plain (X.hasSpecialPoints _) (t := (Types.unlift A.G.c).symm (1, t)) (by rwa [ContinuousMulEquiv.apply_symm_apply])).1
  have h := H.test_flow (L.sampled u _) (fun z => by rw [Gauss.twist_emb]; exact L.excMod_const plain.aims z) f (𝓕.act (s * u⁻¹) B) p
  rw [← Hom.map_map, Emb.rk_eq] at h
  simp only [Gauss.twist_val, Gauss.twist_mean, gauss_mean, Point.comp_apply, SitedFieldEmbedding.toPoint_apply, ← Action.mul_apply] at h ⊢
  simpa only [𝓕.Fr_comm, mul_assoc, inv_mul_cancel_left] using h

theorem flows [𝓜.S.Generating] (s : Φ) : Map.Flows 𝓜 L.𝒰 (L.coverings s).map fun i => L.c * A.M (L.π i) := fun f B ε p => by
  obtain ⟨t, z, h⟩ := L.test_flow s f B (half_pos p)
  refine ⟨t, z, fun r => by_contra fun bad => ?_⟩
  replace z := mul_pos z (Real.exp_pos r)
  have bdd : Bdd fun y => test (t * Real.exp r) f ((L.coverings s).val L.fibre y (𝓕.act (𝓕.Fr fun _ => r) B)) := ⟨_, fun _ => Map.abs_test_le z ..⟩
  have a := L.fibre.mean_le (fun _ _ => Map.abs_test_le (mul_pos z (L.scaled.pos _)) ..) (.of_forall fun y _ k => (tendsto_nhds_unique (L.V.tendsto_test f _ z) k).le)
    ((Ultrafilter.eventually_not.2 bad).mono fun _ => le_of_not_ge) bdd
  have b := L.fibre.gauss.mean.mono_ae (f := fun _ => rk (B.map f) - ε / 2) (by simpa only [val_coverings] using h r) (by fun_prop) bdd
  rw [PairedFactors.mean_const] at b; linarith [b.trans a]

theorem tail_flow [𝓜.S.Generating] [𝓜.S.Smooth] (s : Φ) (x : Map.Fn 𝓜.v) (p : 0 < ε) : ∃ t > 0, ∀ r, ∀ᶠ i in L.𝒰,
    ((L.sequence.Y i).gauss.mean fun y => Map.tail (t * Real.exp r * (L.c * A.M (L.π i))) (Map.op ((L.coverings (s * 𝓕.Fr fun _ => r)).map i) x y)) ≤ ε := by
  refine (Map.Flows.tail (L.flows s) L.scaled.pos x.1 p).imp fun t => .imp_right fun h r => ?_
  have at' (s i y) (B : Fn.Sub (Unit ⊕ Unit)) : Map.point ((L.coverings s).map i) y B = (A.fibre (L.π i)).map y (𝓕.act s B) :=
    (Mapping.emb_onField ..).trans congr($(A.map_mapping ..) B)
  exact h r _ fun i y => by rw [Map.graph_op, at', at', ← Action.mul_apply, 𝓕.Fr_comm]

end SteinbergForms.Canonical.Approach.Limit
