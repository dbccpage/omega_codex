import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.KernelEstimates.Scales
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.KernelEstimates.UniformTile
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Limit
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.Main

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open Local.Slow (centres contacts)
open SteinbergForms.Theta (Pattern)
open scoped MatrixGroups

theorem Steady.isSlow [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G I O Φ : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K E Fn : Lin} [Tensor K] [ValuedField K]
    {V : ValuedPow 𝒰 1 K} {out : I → O} {z} {Γ : Subgroup (G × SL(n, ℚ_[SteinbergRankThree.Datum.ℓ]))} {Y : Filled Γ V out z} {κ ε t w : ℝ} {H : DimGroup} [Group Φ]
    [TopologicalSpace Φ] [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] {𝓕 : Functions H Φ E Fn} {𝓜 : 𝓕.Framed} {j : SitedFieldEmbedding E V.K} (φ : Cover.ToModel Y.toric 𝓜 j)
    (σ : 𝓕.Point j) {F ψ} (m : F ∈ 𝓜.v.frames) (width : F.width = fun _ => w) (p : 0 < t)
    (h : (contacts Y).Holds (t * κ) (ε * rk F.space) fun y => (φ.pt y).emb (𝓕.act (𝓕.Fr fun _ => t.log) (F.K 𝓜.v.pt ψ))) :
    ∃ T ∈ (𝓜.variety σ).frames, T.width = (fun _ => t * w) ∧ Atom.IsSlow Y (t * κ) (ε * rk T.space) fun y => T.K ((φ.mapped σ).pt y) (t • ψ) := by
  let f := 𝓜.sym (𝓕.Fr fun _ => Real.log t)
  have k := 𝓜.v.subset (f.mem m)
  have scale : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).scale = fun _ => t := funext fun _ => by rw [𝓕.scale_Fr, Real.exp_log p]
  have aut (u) : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).aut.symm u = u := (ContinuousMulEquiv.symm_apply_eq _).2 (𝓕.aut_Fr ..).symm
  have cell : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).app ψ = t • ψ := by ext; simp [scale, aut, p, Pi.div_def]
  have rank : rk (𝓜.frame σ (f.frame F)).space = rk F.space := by simp [← f.map_space m, f.emb.rk_eq (𝓜.v.const_space m)]
  refine ⟨_, ⟨_, k, rfl⟩, (f.width_eq m).trans (by rw [scale, width]; rfl), ?_⟩
  simpa only [φ.mapped_pt, rank, 𝓜.frame_K σ k, 𝓜.act_K _ (𝓜.v.subset m), cell, Sum.elim_inr, id] using h.isSlow

abbrev Steady.action {H : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {K E Fn : Lin} [Tensor K] [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
    {𝓕 : Functions H Φ E Fn} (𝓜 : 𝓕.Framed) (j : SitedFieldEmbedding E K) : MulAction H (𝓜.Points j) := inferInstance

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [SteinbergRankThree.Datum] (A : Approach X 𝒱)

namespace Approach

scoped instance {K : Lin} [Tensor K] (j : SitedFieldEmbedding E' K) : MulAction 𝔾c (𝓜.Points j) := Steady.action 𝓜 j

theorem slow (B : 𝔰.Far.Sub Unit) : Steady.Scales (fun i => contacts (A.fibre i).Y) fun i s y => (A.fibre i).map y (X.ext.emb (𝔰.act (𝔰.Fr fun _ => s) B)) := by
  have (i : ℕ) : Local.Unbounded (uiter (hyperfilter ℕ) (A.fibre i).P.inner) :=
    ⟨_, tendsto_natCast_atTop_atTop.comp (tendsto_fst_uiter.mono_right (A.fibre i).P.free)⟩
  have := A.𝔪.rich
  refine Steady.scales_of_adjoin _ (fun i s y => ((A.fibre i).map y).comp (X.ext.emb.comp (𝔰.act (𝔰.Fr fun _ => s)))) 𝔰.generates ?_ (fun ⟨p, a₀, t₀⟩ ε e => ?_) B
  · rintro _ _ _ ⟨B, -, rfl⟩ i s
    exact (A.fibre i).input.exists_const (𝓕.const.range_apply.2 ⟨_, ((congrArg (X.ext.emb ·) (𝔰.act_const _ B)).trans (X.ext.emb_const _)).symm⟩)
  obtain ⟨a, t, eq⟩ : ∃ a t, ∀ i s, 𝔰.act (𝔰.Fr fun _ => s) (𝔰.coord (p, a₀, t₀)) = 𝔰.act (A.fibre i).σ (𝔰.coord (p, a, t + s)) :=
    ⟨⟨A.z, (A.fibre 0).σ_eq.2 ▸ Scope.Sym.unit _⟩ * a₀, t₀ - C.Z.pos A.γ⁻¹, fun i s => 𝔰.emb.eq_iff.1 (by
      simp [show CM.dilate 0 = 1 by simpa using (Model.dilate_add 0 0).symm, (A.fibre i).σ_eq, add_right_comm _ s])⟩
  have takes (i) := (eventually_iSup.2 fun g => (A.fibre i).input.gauss_takes.mono fun _ t => t g : ∀ᶠ x in centres (A.fibre i).Y, x ∈ (A.fibre i).input.actual)
  obtain ⟨d, b, r⟩ := A.𝔪.exists_regular
  have M0 := add_pos (A.𝔪.pat p).degree_pos (A.𝔪.pat p).slack_pos
  have B0 := mul_pos t.exp_pos M0
  obtain ⟨κ₀, z, H⟩ := (nhdsGT_basis 0).eventually_iff.1 (Local.Slow.Input.value (Γ := Cover.Points.leafLattice A.G.c.𝔭) ((A.fibre 0).dense a) continuous_subtype_val d
    (r (A.𝔪.pat p) (1, 0)).pos (t.exp * ((A.𝔪.pat p).degree + (A.𝔪.pat p).slack)) (div_pos (A.𝔪.pat p).slack_pos M0) e)
  filter_upwards [Ioo_mem_nhdsGT (mul_pos z B0)] with κ k i s l
  replace H := H ⟨div_pos k.1 B0, (div_lt_iff₀ B0).2 k.2⟩ (Y := (A.fibre i).Y) ⟨(A.fibre i).cheap _ _ _ (Real.exp_pos _), (takes i).mono fun _ t => ⟨t.1.1, Scope.Marks.good t.1.2 _⟩⟩
    ((A.𝔪.pat p).rescale (t + s)) ((t + s).exp * ((A.𝔪.pat p).degree + (A.𝔪.pat p).slack)) (r ..)
    (Eq.le (by rw [Pattern.rescale_slack]; field_simp)) (mul_add ..).ge (by grw [l, add_zero])
  rw [show κ / (t.exp * ((A.𝔪.pat p).degree + (A.𝔪.pat p).slack)) * ((t + s).exp * ((A.𝔪.pat p).degree + (A.𝔪.pat p).slack)) = s.exp * κ from by
    rw [Real.exp_add, mul_right_comm t.exp, ← mul_assoc, div_mul_cancel₀ κ B0.ne', mul_comm]] at H
  simp only [SitedFieldEmbedding.comp_apply, eq i]
  replace takes := (takes i).mono fun x k =>
    ((Filling.Map.Takes.eq k (p, a, t + s)).trans ((Filling.Map.values_eq x _).symm.trans (A.𝔪.values_eq A.G.c _ _ ((A.fibre i).Y.pt x) _))).symm
  exact H.congr (Local.Slow.ae_le_centres _ takes) (Local.Slow.eventually_contacts.2
    ⟨_, univ_mem, fun _ _ => .of_forall fun _ => takes.mono fun _ e => .of_forall fun _ => .of_forall fun _ _ _ => e⟩)

variable [𝓜.S.Generating] [IsRich Fn] (s : Φ)

theorem alike {I : Type} (π : I → ℕ) (F : ∀ i, letI f := A.mapping s (π i); Cover.Framed (A.fibre (π i)).Y.toFibre (𝓜.variety f.σ) (f.φ.mapped f.σ).pt)
    (w : ∀ i j, (F i).width = (F j).width) : Steady.Alike (Y := fun i => (A.fibre (π i)).Y) F 𝓜.S.bound 𝓜.S.nhd := by
  refine ⟨𝓜.S.nhd_mem, fun _ => rfl, fun _ => rfl, w, fun ψ w p ε e => ?_⟩
  obtain ⟨N, m, width⟩ := 𝓜.v.exists_frame (Width.pos_const.2 p)
  obtain ⟨N', k, eq⟩ := X.ext.frames_eq.le (𝓜.v.subset ((𝓜.sym s).mem m))
  obtain ⟨κ, H, pκ⟩ := ((A.slow (N'.K 𝓜₀.v.pt ((𝓕.scaling s).app ψ)) _ (mul_pos e N.rk_pos)).and self_mem_nhdsWithin).exists
  refine ⟨κ, pκ, fun i t ⟨p, l⟩ => Steady.isSlow (A.mapping s (π i)).φ _ m width p ?_⟩
  convert H (π i) _ (Real.log_neg p l).le using 2 with y
  · rw [Real.exp_log p]
  refine congr($(A.map_mapping s (π i) y) _).trans (congrArg ((A.fibre (π i)).map y ·) ?_)
  have c (B : Fn.Sub Unit) (t) : 𝓕.act s (𝓕.act (𝓕.Fr t) B) = 𝓕.act (𝓕.Fr t) (𝓕.act s B) := by simp only [← Action.mul_apply, 𝓕.Fr_comm]
  refine (c ..).trans ?_
  rw [𝓜.act_K s (𝓜.v.subset m), ← eq]
  simp only [← X.ext.pt_generic, X.ext.K_eq k, ← X.ext.emb_act, X.ext.Fr_eq, X.L.proj_Fr]; rfl

end SteinbergForms.Canonical.Approach
