import Gln.GaussianModel.SteinbergForms.Canonical.Separation.AtomsInFibre
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.EquivariantLimitTypes
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.LimitKernels

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology MeasureTheory Canonical.Types

theorem Sampled.val_mem {E F K : Lin} [Tensor E] [Tensor F] [Complete E] [Complete F] [IsRich E] [Tensor K] [ValuedField K] {Λ P Q ι : Type} [Finite ι] [TopologicalSpace Q]
    [CompactSpace Q] [Nonempty Q] {c : SitedFieldEmbedding E F} {coord : Λ → F.Sub Unit} {𝒢 : Gauss K Q P c} [𝒢.mean.IsMean] (s : Sampled coord fun _ : Unit => 𝒢) {𝓐 : FunctionFieldWithConstants K P} {X : F.Sub ι}
    (h : ∀ ε > 0, ∃ (k : ℕ) (A : Fin k → F.Sub Unit) (R : _), (∀ i, (𝓐.closure 𝒢.mean).Mem (𝒢.val · (A i))) ∧ dist X ((c R).relImage (.pi A)) ≤ ε) :
    (𝓐.closure 𝒢.mean).Mem (𝒢.val · X) := by
  obtain ⟨S, u, o⟩ := exists_on X
  refine FunctionFieldWithConstants.mem_closure u (fun y => (𝒢.val y).on o) fun ε p => ?_
  obtain ⟨_, A, R, m, d⟩ := h ε p
  obtain ⟨Ω, _, _, a, b, free⟩ := s.exists_free (Classical.arbitrary Q) 𝒢.emb
  have t (C) := s.excess_le_gaussMean_excess (p := ()) a b (fun X => free.agree X) (.pi A) (𝒢.emb C)
  simp only [← free.agree, Emb.excess_hom_eq] at t
  let f (C y) := exc (c C) (.pi A) - exc (𝒢.emb C) (𝒢.val y (.pi A))
  refine ⟨_, (FunctionFieldWithConstants.Mem.pi m).relImage (𝒢.emb R), (𝒢.mean.mono (g := fun y => f (R.map .fst) y + f ((R ⊓ .ker .snd).map .fst) y + ε) fun y => ?_).trans ?_⟩
  · have e {L : Lin} (R : L.Sub (_ ⊕ ι)) (A : L.Sub (Fin ‹ℕ› × Unit)) : R.relImage A = pack R A := by ext; simp [mem_pack, Lin.Sub.Rel]
    have k := dist_pack_le (c R) (.pi A) (𝒢.val y)
    rw [Gauss.val_const, dist_comm, ranks_eq, ranks_eq, ← e, ← e] at k
    grw [dist_triangle _ (𝒢.val y ((c R).relImage (.pi A))), (𝒢.val y).dist_le, dist_comm _ X, d]
    have r := (𝒢.emb.rk_eq (R ⊓ .ker .snd)).trans (c.rk_eq _).symm
    simp only [Hom.map_inf] at r
    simp [f] at k r ⊢; linarith
  simp only [f]; rw [Weight.map_add, Weight.map_add, Weight.map_sub, Weight.map_sub]
  simp only [PairedFactors.mean_const]; linarith [t (R.map .fst), t ((R ⊓ .ker .snd).map .fst)]

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {sp : CM.Special} {B : Change E' Fn 𝔰 sp} {G : DimGroup} {P : Type} [MulAction G P]
  {S : Variety Fn G P} {v : S.Var} [SteinbergRankThree.Datum] {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M}
  {𝒴 : Sequence n V} {Φ : Width →L[ℝ] Width} {c : 𝒴.Coverings v Φ} {L : 𝒴.Limit} {𝒢 : Gauss V.K Position L.Pt B.const} {j : PartialFieldEmb v.const V.K}

instance : Position.haar.IsOpenPosMeasure := by
  refine ⟨fun U o ne z => (o.preimage Position.continuous_of).measure_ne_zero volume (ne.preimage Position.isOpenQuotientMap.surjective) ?_⟩
  rw [Position.haar, Measure.map_apply Position.continuous_of.measurable o.measurableSet] at z
  refine (IsLattice.isFundamentalDomain (NormOneGroup.of (B := D) FullAdeleRing)).measure_zero_of_invariant _ (fun ⟨_, γ, e⟩ => ?_) ?_
  · ext g; simp [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, ← e, ← _root_.map_inv]
  have := IsProbabilityMeasure.ne_zero (IsLattice.prob (NormOneGroup.of (B := D) FullAdeleRing))
  rw [IsLattice.prob] at z this
  rw [Measure.smul_apply, Measure.restrict_apply (o.preimage Position.continuous_of).measurableSet] at z
  exact (mul_eq_zero.1 z).resolve_left fun e => this (by rw [e, zero_smul])

variable (B c 𝒢 j) in
structure Matches : Prop where
  frames : v.frames = S.frames
  field : v.field = ⊤
  const : v.const = B.const.range
  mean : 𝒢.mean = L.gauss.mean
  val (x) (A : Fn.Sub Unit) : 𝒢.val x A = c.val L x A
  sampled : Sampled B.coord fun _ : Unit => 𝒢
  space : ∀ T ∈ v.frames, j T.space = V.lim fun i => (c.map i).hom.emb T.space
  dominates : Map.Dominates v j L.gauss.mean (c.val L)

namespace Matches
variable (h : Matches B c 𝒢 j)
include h

theorem exists_stalk {T} (m : T ∈ v.frames) : ∃ N ∈ (c.maps.target L).V.frames, N.width = T.width ∧ N.sites = T.sites ∧ N.space = j T.space ∧
    ∀ x β, N.K x β = 𝒢.val x (T.K v.pt β) := by
  have mem (i) := (c.map i).var.subset ((c.map i).hom.mem m)
  obtain ⟨N, l, width, -, sites⟩ := c.maps.exists_isLim L (T := fun i => (c.map i).hom.frame T) (w := T.width) (r := T.unit) T.countable fun i =>
    ⟨(c.map i).V.subset_full (mem i), (c.pulls i).framed.choose.algebraic (mem i), by simpa using (c.map i).hom.width_eq m, by simpa using (c.map i).hom.unit_eq m,
      ((c.map i).hom.sites_eq m).le⟩
  refine ⟨N, ⟨_, l⟩, width, sites, by simp only [h.space T m, ← l.space, (c.map _).hom.map_space m], fun x β => (l.K x β).symm.trans ?_⟩
  simp only [h.val, Sequence.Coverings.val, Sections.onField_K _ m, (c.map _).φ.emb_K ((c.map _).φ.generic _) ((c.map _).hom.mem m)]

theorem val_mem {ι : Type} [Finite ι] (X : Fn.Sub ι) : (c.maps.target L).funs.Mem (𝒢.val · X) := by
  have : 𝒢.mean.IsMean := h.mean ▸ inferInstance
  rw [Target.funs, ← h.mean]
  refine h.sampled.val_mem fun ε p => ?_
  obtain ⟨k, T, ψ, _, m, r, d⟩ := v.exists_expr_fits (show v.field X from h.field ▸ trivial) univ_mem p
  obtain ⟨R, rfl⟩ := B.const.range_apply.1 (h.const ▸ r)
  refine ⟨k, _, R, fun i => (FunctionFieldWithConstants.mem_span ?_).closure _, d.le⟩
  obtain ⟨N, mem, width, -, -, e⟩ := h.exists_stalk (m i).1
  exact ⟨N, ψ i, ⟨mem, (m i).2.1.small, width ▸ (m i).2.1.wide⟩, funext (e · _)⟩

theorem standard : FunctionFieldWithConstants.Standard (c.maps.target L) (B.funs 𝒢) := fun w p U u => by
  have : 𝒢.mean.IsMean := h.mean ▸ inferInstance
  obtain ⟨T, m, rfl, d⟩ := S.exists_frame_off u p
  rw [← h.frames] at m
  obtain ⟨N, mem, width, sites, space, e⟩ := h.exists_stalk m
  refine ⟨N, mem, width, sites ▸ d.symm, fun _ q => ((Map.Dominates.thin h.dominates m q).mono fun β k => ⟨?_, by simpa only [space, e, h.val] using k⟩).frequently⟩
  simp only [e, ← h.mean]
  refine h.sampled.val_mem fun ε p => ?_
  obtain ⟨k, l, R, d, -⟩ := h.sampled.exists_expr (T.K v.pt β) p
  exact ⟨k, (B.coord <| l ·), R, fun i => (FunctionFieldWithConstants.mem_span (Set.mem_range_self (l i))).closure _, by convert d; ext; simp [mem_pack, Lin.Sub.Rel]⟩

theorem separates {𝔭 : SplitPrime D SteinbergRankThree.Datum.ℓ} {π : Cover.Points.Pos 𝔭 → _} (hom : (B.funs 𝒢).Homogeneous 𝒢.mean 𝒢.pos Position.haar π) {F}
    (atoms : 𝒴.Atoms c.maps F) (inv : ∀ i w, (F i).width (Φ w) = w) {A} (null : Position.haar (frontier A) = 0)
    (twin : ∀ z z', Cover.Points.Twin 𝔭 z z' → π z ∈ A → π z' ∈ A) : (c.maps.target L).funs.Separates L.gauss.mean (𝒢.pos ⁻¹' A) :=
  ((h.mean ▸ hom).separates (Labels.not_constant c.maps L atoms inv h.standard.mem) null twin).mono
    (FunctionFieldWithConstants.span_le fun _ ⟨_, e⟩ => e ▸ h.val_mem _)

end SteinbergForms.Canonical.Matches
