import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.Skoda
import Gln.GaussianModel.SteinbergForms.Lamination.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.TorsionFree

namespace SteinbergForms

open GaussianFoundations Maass RankTwoForms Filter Topology
open SteinbergRankThree (AdicField)

theorem Frames.Scalars.mono {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Frames Ω G P} (s : S.Scalars) {U} (l : U ⊆ S.nhd) :
    { S with nhd := U }.Scalars :=
  have small {ψ} (h : { S with nhd := U }.Small ψ) : S.Small ψ := h.imp fun _ => .imp fun _ => .imp (fun h u m => l (h u m)) fun h u m => l (h u m)
  have wide {V E} [Fintype E] {F : Forest G V E} {T} (h : F.Wide { S with nhd := U } T) : F.Wide S T := ⟨⟨h.mem, h.sites⟩, fun e => small (h.small e), h.wide⟩
  have fits {V E I} [Fintype E] {F : Twigs G V E I} {T η t} (h : F.Fits { S with nhd := U } T η t) : F.Fits S T η t :=
    ⟨wide h.1, h.width_le, fun m => (h.supp m).trans l, h.peak_le⟩
  { torsionFree := s.torsionFree
    distrib w := s.distrib (wide w)
    slide f a b := s.slide ⟨f.1, f.2⟩ (small a) (small b)
    mul_le f a b c := s.mul_le ⟨f.1, f.2⟩ (small a) (small b) (small c)
    regular n ε e := (s.regular n ε e).mono fun _ k V E I _ _ _ _ F T t a b f => k V E I F T t a b (fits f)
    positive n v z ε e := (s.positive n v z ε e).mono fun _ k V E I _ _ _ _ _ F T t o b δ c f => k V E I F T t o b δ c (fits f) ∘ forall_imp fun _ => .imp_right (·.trans l)
    negative n c l := (s.negative n c l).imp fun _ k ε e => (k ε e).mono fun _ k => k.mono fun _ k V E _ _ F T t o c f => k V E F T t o c (fits f)
    skoda O o := (s.skoda O o).imp fun _ => .imp_right fun k I _ _ n ε e => (k I n ε e).mono fun _ k => k.mono fun _ k => k.mono
      fun _ k V E _ _ F D T τ a b c f d => k V E F D T τ a b c (fits f) { d with } }

variable [SteinbergForms.Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem Scalar.eventually_scalars [HasLabels K] : ∀ᶠ U in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (Lam.frames K) b U).Scalars := by
  obtain ⟨Z, o, z, c⟩ := exists_isOpen_mem_isCompact_closure (1 : LeafGroup)
  obtain ⟨L, -⟩ := Lam.exists_label K o c ⟨1, z⟩
  obtain ⟨V, ⟨v, c⟩, k⟩ := (compact_basis_nhds (1 : 𝔾)).smallSets.eventually_iff.1 <|
    (Lam.eventually_variety L).and ((eventually_slides K).and ((eventually_noTorsion K).and (Lam.Graphs.eventually_small K)))
  obtain ⟨ex, slides, pure, sparse⟩ := k (Set.mem_powerset le_rfl)
  filter_upwards [eventually_smallSets_subset.2 v] with U l
  filter_upwards [ex, slides, pure, eventually_gt_atTop (Lam.rate * (cost ⊔ Lam.unitThicknessEdgeWidthCost : ℕ)), eventually_ge_atTop (cost : ℝ)] with b ex slides pure lt le
  obtain ⟨S, e⟩ := ex v c
  have h : IsLam S := by constructor <;> rw [e] <;> first | assumption | (rw [reach, sup_idem]; exact sparse)
  rw [← e] at slides
  exact (e ▸ Frames.Scalars.mk slides (SteinbergRankThree.Picard.Modules.torsionFree_of_adic K) h.regular h.positive h.negative (h.skoda slides)).mono l

end SteinbergForms
