import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.PartialModel
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.ConjugateBasis
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.WidthPullback
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.PositiveWidth
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.RealTranslation
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.IntegralProjections

noncomputable section
namespace SteinbergForms.Canonical.FilledFibreOverMultiple
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology SteinbergForms.Filling Crossing Crossing.Fibres SteinbergForms.Base
section
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {Φ Γ : Type} [Group Φ] [TopologicalSpace Φ] [Group Γ] {E Fn K : Lin} [Tensor E] [Complete E] [Tensor Fn]
  [Complete Fn] [IsRich Fn] [Tensor K] [ValuedField K] {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed} [𝓜.S.Generating] {Y : Filling.Fibre n K} {T : Y.Toric Γ} {j : SitedFieldEmbedding E K}
  (φ : Cover.ToModel T 𝓜 j) (e : T.Ergodic) (σ : 𝓕.Point j)

theorem covering_K {B} (m : B ∈ 𝓜.v.frames) (y ψ) : ((covering φ e σ).hom.frame B).K ((covering φ e σ).φ.pt y) ψ = (φ.pt y).emb (B.K 𝓜.v.pt ψ) :=
  𝓜.frame_K σ (𝓜.v.subset m) ..

theorem covering_covers {κ} (h : (covering φ e σ).Stretch κ) : Covers 𝓜 κ Y (φ.pt · |>.emb) :=
  ⟨_, h, fun y => ⟨fun _ => 𝓜.agree _ σ, fun _ m ψ => (covering_K φ e σ m y ψ).symm⟩⟩

theorem covering_pulls [𝓜.S.Smooth] (flags : T.Flags) (dim : G.m + 1 = n) (dense : ∃ᶠ x in 𝓜.S.generic, ∃ g : G, g • 𝓜.v.pt = x) (w : (covering φ e σ).Wide) :
    ∃ f, (covering φ e σ).Pulls f :=
  have : (covering φ e σ).V.Smooth := (𝓜.like σ).smooth
  (covering φ e σ).exists_pulls flags dim rfl (𝓜.dense_inr σ σ dense) w

end

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E']
  [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰}
  {𝓜 : 𝓕.Framed} {T : SteinbergForms.Legs.Tower C.N} {X : Base 𝓜₀ 𝓜 T} {q : Quot C} {S : O.Stretch} {𝒲 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒲} {G : AtPrime T q 𝔊} {γ : C.Z}
  {z : (Full D)ˣ} {j : ℕ} {𝔪 : 𝔰.Marks} (A : FilledFibreOverMultiple X G γ z j 𝔪)

def toModel : Cover.ToModel A.Y.toric 𝓜 A.emb where
  pt x := .of (A.map x) fun B => congr($(A.input.map_const x) B)
  act := Map.toModel G.c
  onto := Map.toModel_surjective
  isMap := by simpa using A.input.isMap
  scales m ψ := by
    simpa using Fibre.Toric.Scales.kernels (T := A.Y.toric) (φ := A.map) X.ext (fun B => by
      have e (s) : A.σ⁻¹ * 𝔰.Fr s * A.σ = 𝔰.Fr s := mul_eq_of_eq_mul_inv (𝔰.functions.Fr_comm s _).symm
      have := A.input.scales (𝔰.act A.σ⁻¹ B)
      simp only [SitedFieldEmbedding.comp_apply, ← Action.mul_apply, ← mul_assoc, e] at this; exact this) m ψ
  kills := ⟨_, Map.kills A.Y.toric⟩

def point : 𝓕.Point A.emb := A.toModel.pt (Cover.Points.fixed A.Y 1)

def cover : Sections.Covering 𝓜.v A.Y.toFibre := haveI := X.generating; covering A.toModel A.input.ergodic A.point

@[simp] theorem emb_toModel (y) : (A.toModel.pt y).emb = A.map y := Functions.Point.emb_of _ fun B => congr($(A.input.map_const y) B)

theorem gives_cover : A.Gives A.cover := ⟨A.toModel, A.point, A.emb_toModel, rfl, rfl⟩

theorem covers {κ} (h : A.cover.Stretch κ) : Covers 𝓜 κ A.Y.toFibre A.map := by
  have := X.generating
  simpa only [emb_toModel] using covering_covers A.toModel _ _ h

theorem isRational {k : SubField A.P.V.K} (le : (A.whole.comp T.scalars).range ≤ k) {y} (m : (A.map y).range ≤ k) : Cover.Points.IsRational k (A.map y) := by
  have map {L N : Lin} [Tensor L] [Complete L] [IsRich L] [Tensor N] [Complete N] {c : SitedFieldEmbedding L N} (o : ⊤ ≤ old c.range) (σ : SitedFieldEmbedding N A.P.V.K) {ι : Type} [Finite ι]
      (B : N.Sub ι) : old (σ.comp c).range (σ B) := (show (σ.comp c).range = c.range.image σ by ext; simp) ▸ (c.rich_range.exchangeable_image_iff σ).2 (o trivial)
  have e : A.whole.comp T.scalars = A.P.diag.comp (G.j.comp T.first.const) := SitedFieldEmbedding.ext fun _ _ B => by simpa using A.b.const (T.first.const B)
  exact IsTrivialValuationOn.isRational (by rw [e]; intro θ p _ _ _ _ f B; exact ((A.P.V.isScalingEmbedding₂ one_pos).test_eq f _ p).trans (by simpa using G.trivialValuation p f B)) le m ((SitedFieldEmbedding.range_le _).2 fun _ _ B =>
    Nullstellensatz.Constants.auxiliary_comparison (A.map_const y ▸ (SitedFieldEmbedding.range_le _).2 fun _ _ B => map T.top_le_fieldPart_scalars A.whole (X.u B))
      (map (𝓕.const.rich_range.swaps_iff_le_exchangeable.1 𝓕.swaps) (A.map y) B))

theorem wide : A.cover.Wide := fun k => have := X.generating; A.toModel.not_collapses _ (by
  obtain ⟨-, c, p, off⟩ := off_smul A.anchor.off j
  simpa using (A.input.covering (k := ⊤) (.of_forall fun _ => A.isRational le_top le_top) (𝓜.moves G.c)).not_degenerate A.tubular
    ⟨⟨c, p.le⟩, p, A.pt_out.mono fun i e => off _ ⟨i, e.symm⟩⟩ k)

theorem exists_pulls : ∃ f, A.cover.Pulls f :=
  have := X.smooth; have := X.generating; covering_pulls _ _ _ A.flags rfl X.dense A.wide

variable {k : Fin 2 → ℕ} {A : ∀ i, FilledFibreOverMultiple X G γ z (k i) 𝔪} {𝒜 : Annulus (A · |>.Y.toFibre)} {R : Set Site} (h : Joins A 𝒜 R) (sym : ((γ⁻¹, γ⁻¹), z) ∈ 𝔰.Sym)
include h sym

theorem Joins.joined {w : Width} (p : w.Pos) : Sections.Covering.Joined 𝒜 (A · |>.cover) w := by
  have r := h.countable.union (Set.countable_iUnion (A · |>.Y.countable))
  obtain ⟨B, m, rfl, off⟩ : ∃ B ∈ 𝓜.v.frames, B.width = w ∧ Disjoint B.sites (R ∪ ⋃ i, (A i).Y.sites) := by
    obtain ⟨B, m, e⟩ := 𝓜.v.exists_frame p
    obtain ⟨g, -, d⟩ := exists_clear r Set.countable_empty B.countable (by simp)
    exact ⟨_, 𝓜.v.move_mem m g, e, d⟩
  refine .of_forall fun ψ => ⟨B.unit, fun η p => ?_⟩
  obtain ⟨α, _, Q, τ, on, inert, mix⟩ := X.exists_mixes q (A := fun _ : Unit => B.K 𝓜.v.pt ψ) (r.union B.countable) h.countable
    (fun _ => On.mono (B.on_K ..) (Set.disjoint_union_right.1 off).1.subset_compl_right) p
  choose t e using fun k => X.onto ⟨_, (inert k).2⟩
  have one (k) : 𝓕.scaling (t k) = 1 := by rw [X.ext.scaling_eq, e]; exact scaling_inert ⟨_, (inert k).2⟩
  refine ⟨α, ‹_›, fun _ k => (𝓜.sym (t k)).frame B, fun i => Q.image ((A i).whole.comp (T.second.act (X.L.proj 1).1.1.2)).toEmb,
    fun i k => ⟨(𝓜.sym _).mem m, ((𝓜.sym _).width_eq m).trans (by simp [one]), .trans (by simp [one]) ((𝓜.sym (t k)).unit_eq m), ?_⟩, ?_⟩
  · have l := (Set.subset_iUnion (A · |>.Y.sites) i).trans (Set.subset_union_right (s := R))
    simp only [(𝓜.sym _).sites_eq m]
    exact ⟨off.symm.mono_left l, SitedFieldEmbedding.on ((A i).whole.comp _) (On.mono (on k) (Set.compl_subset_compl.2 (Set.union_subset_union l (by simp))))⟩
  convert mix (t := t) (s := 1) (congrArg Subtype.val <| e ·) (by simp) (h.link sym) (A · |>.map_const) () using 5 with i y k
  have := X.generating
  refine (covering_K _ _ _ ((𝓜.sym _).mem m) ..).trans ?_
  rw [emb_toModel, Action.one_apply, 𝓜.act_K _ (𝓜.v.subset m)]; congr 2; simp [one]

theorem Joins.pulls_eq (stokes : 𝒜.DeepStokes) (rich : 𝒜.Rich) {f : Fin 2 → _} (p : ∀ i, (A i).cover.Pulls (f i)) : f 0 = f 1 := by
  have := X.smooth
  have e {w : Width} (l : 1 ≤ w) := (h.joined sym fun k => one_pos.trans_le (l k)).eq (Nat.lt_succ_of_le two_le_m) stokes rich p l
  ext1 w
  obtain ⟨v, a, b⟩ := exists_ge_ge (1 : Width) (1 + w)
  simpa [e a] using e (le_sub_iff_add_le.2 b)

end SteinbergForms.Canonical.FilledFibreOverMultiple
