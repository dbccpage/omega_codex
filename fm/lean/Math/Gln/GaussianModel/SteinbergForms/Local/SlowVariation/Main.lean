import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.CoordinateVariation
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.ProportionalDepths
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Covering

noncomputable section
namespace SteinbergForms.Local.Slow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Filling
open SteinbergRankThree (Bop)
open scoped Topology MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K}
  {out : I → O} {z : O → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl} {Γ : Subgroup (G × SL(n, ℚ_[SteinbergRankThree.Datum.ℓ]))} {Y : Filled Γ V out z} {κ ε : ℝ}

theorem Approach.Holds.isSlow {A} : (contacts Y).Holds κ ε A → Atom.IsSlow Y κ ε A
  | ⟨μ, _, w, f, ⟨a, m, e⟩, r, i⟩ => by
    classical
    obtain ⟨U, u, i⟩ := eventually_contacts.1 i
    refine ⟨w, Finset.univ.image (a ()), by simpa using m (), ?_, U, u, (i U le_rfl).exists.imp fun l i g _ =>
      (eventually_iSup.1 i g).mono fun y i => i.mono fun c i => i.mono fun x i meets flat => ?_⟩
    · simpa only [← e, Finset.sup_image, Function.comp_def, HodgeMetricFramesVote.toMap_eq, HodgeMetricFramesVote.range_row] using r
    refine (len_mono_left (Finset.sup_le (Finset.forall_mem_image.2 fun k _ => ?_)) _ (within_sup (i meets flat).1)).trans (i meets flat).2
    rw [Bop.lattice, show (a () k x).val = Bop.toMap (a.map (· x) * Matrix.of fun j (_ : Unit) => if j = k then (1 : Bop V.K) else 0) by ext; simp [Matrix.mul_apply],
      Bop.toMap_mul, e, act_comp]
    exact act_mono _ (Bop.act_toMap_le fun j _ => by rw [Matrix.of_apply]; split; exacts [Bop.Deep.one, Bop.Deep.zero])

variable {H : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] {𝓕 : Functions H Φ E Fn}
  {𝓜 : 𝓕.Framed} {j : SitedFieldEmbedding E V.K} (φ : Cover.ToModel Y.toric 𝓜 j)

def Kernels : Prop := ∀ σ : 𝓕.Point j, Atom.SlowKernels Y (𝓜.ground σ) (φ.mapped σ).pt

theorem kernels (h : ∀ F ∈ 𝓜.S.frames, ∀ ψ, (contacts Y).Scales fun s y => (φ.pt y).emb (𝓕.act (𝓕.Fr fun _ => s) (F.K 𝓜.v.pt ψ))) :
    Kernels φ := fun σ ψ _ => (eventually_gt_atTop 0).frequently.mono fun w p ε e => by
  obtain ⟨F, m, width⟩ := 𝓜.v.exists_frame (Width.pos_const.2 p)
  obtain ⟨κ, h, κ0⟩ := ((h F (𝓜.v.subset m) ψ _ (mul_pos e F.rk_pos)).and self_mem_nhdsWithin).exists
  refine ⟨κ, κ0, Eventually.frequently (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun t ⟨p, l⟩ => ?_)⟩
  let f := 𝓜.sym (𝓕.Fr fun _ => Real.log t)
  have k := 𝓜.v.subset (f.mem m)
  have scale : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).scale = fun _ => t := funext fun _ => by rw [𝓕.scale_Fr, Real.exp_log p]
  have aut (u) : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).aut.symm u = u := (ContinuousMulEquiv.symm_apply_eq _).2 (𝓕.aut_Fr ..).symm
  have cell : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).app ψ = t • ψ := by ext; simp [scale, aut, p, Pi.div_def]
  have rank : rk (𝓜.frame σ (f.frame F)).space = rk F.space := by simp [← f.map_space m, f.emb.rk_eq (𝓜.v.const_space m)]
  refine ⟨_, ⟨_, k, rfl⟩, (f.width_eq m).trans (by rw [scale, width]; rfl), ?_⟩
  simpa only [φ.mapped_pt, rank, 𝓜.frame_K σ k, Real.exp_log p, 𝓜.act_K _ (𝓜.v.subset m), cell, Sum.elim_inr, id] using (h _ (Real.log_neg p l).le).isSlow

end SteinbergForms.Local.Slow

namespace SteinbergForms.Filling.Map.Input
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology
open SteinbergForms.Theta (Pattern)
open Cover.Points (leafLattice)
open Local.Slow (centres contacts)
variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {σ : Scale} [SteinbergRankThree.AdicField σ K] {𝔰 : Scope C E} {c : Local.Choice} {I R Φ : Type}
  [Group Φ] [TopologicalSpace Φ] {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → R} {y : R → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl}
  {Y : Filled (leafLattice c.𝔭) V out y} {𝔪 : 𝔰.Marks} {j : SitedFieldEmbedding (constants O.L).lin K} {𝓕 : Functions 𝔾c Φ E' Fn} {β : SitedFieldEmbedding 𝔰.Far Fn} {u : SitedFieldEmbedding E' V.K}
  (h : Input Y 𝔪 j 𝓕 β u) [IsScaled V] [i : Unbounded (𝒰 : Filter I)] (dense : ∀ a, (𝔪.generic c j a).IsDense (c.tame σ) c.𝔭.G.subtype)
  (cheap : ∀ a b, ∀ r > 0, Y.HasFormOfSmallImage (Chow.Marked.problems K (c.tame σ) c.𝔭.G.subtype a b r))
include dense cheap

theorem slow {ι : Type} [Fintype ι] (X : 𝔰.Far.Sub ι) : (contacts Y).Scales fun s x => h.map x (β (𝔰.act (𝔰.Fr fun _ => s) X)) := by
  have : Local.Unbounded 𝒰 := ⟨_, tendsto_natCast_atTop_atTop.comp i.out.choose_spec⟩
  have := 𝔪.rich
  refine (contacts Y).scales_of_adjoin (fun s x => (h.map x).comp (β.comp (𝔰.act (𝔰.Fr fun _ => s)))) 𝔰.generates ?_ (fun ⟨p, a, t⟩ ε e => ?_) X
  · rintro _ _ _ ⟨X, -, rfl⟩ s
    simpa using h.exists_const (h.const (𝔰.base (𝔰.Fr fun _ => s).1.1 X))
  have takes : ∀ᶠ x in centres Y, Takes Y 𝔪 j 𝓕 β u x (h.map x) := eventually_iSup.2 fun g => h.gauss_takes.mono fun _ t => t g
  have input : Local.Slow.Input Y (c.tame σ) c.𝔭.G.subtype (𝔪.generic c j a) :=
    ⟨cheap _ _ _ (Real.exp_pos _), takes.mono fun _ t => ⟨t.1.1, Scope.Marks.good t.1.2 _⟩⟩
  obtain ⟨d, b, r⟩ := 𝔪.exists_regular
  have M0 := add_pos (𝔪.pat p).degree_pos (𝔪.pat p).slack_pos
  have B0 := mul_pos t.exp_pos M0
  have H := Local.Slow.Input.value (Γ := leafLattice c.𝔭) (dense a) continuous_subtype_val d (r (𝔪.pat p) (1, 0)).pos (t.exp * ((𝔪.pat p).degree + (𝔪.pat p).slack)) (div_pos (𝔪.pat p).slack_pos M0) e
  obtain ⟨κ₀, z, H⟩ := (nhdsGT_basis 0).eventually_iff.1 H
  filter_upwards [Ioo_mem_nhdsGT (mul_pos z B0)] with κ k s l
  replace H := H ⟨div_pos k.1 B0, (div_lt_iff₀ B0).2 k.2⟩ input ((𝔪.pat p).rescale (t + s)) ((t + s).exp * ((𝔪.pat p).degree + (𝔪.pat p).slack)) (r ..)
    (Eq.le (by rw [Pattern.rescale_slack]; field_simp)) (mul_add ..).ge (by grw [l, add_zero])
  rw [show κ / (t.exp * ((𝔪.pat p).degree + (𝔪.pat p).slack)) * ((t + s).exp * ((𝔪.pat p).degree + (𝔪.pat p).slack)) = s.exp * κ from by
    rw [Real.exp_add, mul_right_comm t.exp, ← mul_assoc, div_mul_cancel₀ κ B0.ne', mul_comm]] at H
  have eq : 𝔰.act (𝔰.Fr fun _ => s) (𝔰.coord (p, a, t)) = 𝔰.coord (p, a, t + s) :=
    𝔰.emb.eq_iff.1 (by simp [show CM.dilate 0 = 1 by simpa using (Model.dilate_add 0 0).symm])
  simp only [SitedFieldEmbedding.comp_apply, eq]
  replace takes := takes.mono fun x k => ((k.eq (p, a, t + s)).trans ((values_eq x _).symm.trans (𝔪.values_eq c j V (Y.pt x) _))).symm
  exact H.congr (Local.Slow.ae_le_centres Y takes) (Local.Slow.eventually_contacts.2
    ⟨_, univ_mem, fun _ _ => .of_forall fun _ => takes.mono fun _ e => .of_forall fun _ => .of_forall fun _ _ _ => e⟩)

theorem slowKernels [IsRich E] {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {L} (e : 𝓜₀.Extends 𝓜 L) (eq : e.emb = β) :
    Local.Slow.Kernels (Y := Y) (h.model e eq) := Local.Slow.kernels _ fun F m ψ => by
  subst eq
  obtain ⟨F, k, rfl⟩ := e.frames_eq.le m
  have pt (x) : ((h.model e rfl).pt x).emb = h.map x := by rw [model_pt]; exact Functions.Point.emb_of _ fun X => congr($(h.map_const x) X)
  simpa only [pt, ← e.pt_generic, e.K_eq k, ← e.emb_act, e.Fr_eq, L.proj_Fr] using! h.slow dense cheap (F.K 𝓜₀.v.pt ψ)

end SteinbergForms.Filling.Map.Input
