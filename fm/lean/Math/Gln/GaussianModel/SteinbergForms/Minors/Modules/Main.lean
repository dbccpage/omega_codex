import Gln.GaussianModel.SteinbergForms.Minors.Modules.Relation
import Gln.GaussianModel.SteinbergForms.Minors.Modules.LaminationExtensions
import Gln.GaussianModel.SteinbergForms.Minors.Modules.AdicField
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.HilbertPolynomials

namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms MeasureTheory Filter
open SteinbergRankThree (AdicField)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type}

theorem exists_splits {G : DimGroup} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {ι : Type} [Fintype ι] {Y : Sheaf Ω G P ι} {v} (b : Y.IsBundle S.ground v) :
    ∃ d : ℕ+, Splits S Y fun _ _ => d / 2 := by
  obtain ⟨w, h⟩ := Sheaf.exists_splitting G ι v
  obtain ⟨d, one, big, wide⟩ := (tendsto_natCast_atTop_atTop.eventually <| (eventually_ge_atTop 1).and ((eventually_ge_atTop w).and
    (eventually_all.2 fun i => eventually_all.2 fun a => eventually_ge_atTop ((Y.frame i).width a)))).exists
  suffices Splits S Y fun _ _ => d from ⟨⟨d * 2, by simpa using! one⟩, by simpa⟩
  refine ⟨b.fits, fun _ _ => one, wide, fun {M M'} off lies k => ?_⟩
  obtain ⟨t, le⟩ := (eventually_all.2 fun i => eventually_all.2 fun a => eventually_ge_atTop ((M'.frame i).width a)).exists
  obtain ⟨u, h⟩ := h t
  refine ⟨u ⊔ 1, by simp, fun ε p cells => ?_⟩
  obtain ⟨s, x, y, -⟩ := h b M M' off lies (fun i => ⟨(k i).1, (k i).2.1, fun a => ⟨big.trans ((k i).2.2 a).1, by linarith [((k i).2.2 a).2], le i a⟩⟩) ε p cells
  exact ⟨s.mono (.refl _) le_sup_left, x, y⟩

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [MulAction 𝔾c P] {S : Variety Ω 𝔾c P} [S.Smooth] {r : ℕ} {e : LeafGroup → ℝ}
  {c : Equiv.Perm (Fin r) → ℝ}

theorem Over.obeys (O : Over K S) (adic : SteinbergRankThree.Picard.Adic O.ext.emb) {α m} (f : O.f = 𝔾c.incl.twist α m) (i : Integrable e) (h : Relates e c)
    {Y : Sheaf Ω 𝔾c P (Fin r ⊕ Fin r)} {v} (b : Y.IsBundle S.ground v) : ∑ π, c π * Y.pair S (.sumCongr (.refl _) π) (fun _ g => e (α g)) = 0 := by
  have := O.tight
  obtain ⟨d, s⟩ := exists_splits b
  obtain ⟨U, u, y⟩ := Y.exists_liesOn
  obtain ⟨w, poly⟩ := Sheaf.exists_reach 𝔾c (Fin r ⊕ Fin r) (Fin r) v
  obtain ⟨W, large⟩ := ((O.eventually_relationSolutions adic (lift := α.symm) (fun u => f ▸ congrArg LeafGroup.toTranslationGroup (α.apply_symm_apply u)) i h s y u).and
    (eventually_ge_atTop (w ⊔ 1))).exists_forall_of_atTop
  obtain ⟨t, a, big, eq⟩ := exists_weights (Fin r × Fin 2) 𝔾c.m W
  have mem : (fun π u => Y.chi S (.sumCongr (.refl _) π) (α.symm <| u ·)) ∈ relationSolutions e c := by
    have one (x) (m : x ∈ t) : (fun π u => (Y.poly S ((pairs π).symm · |>.2) (turn (α.symm <| u ·) <| (pairs π).symm ·)).eval fun _ => x) ∈ relationSolutions e c := by
      obtain ⟨k, l⟩ := large x (big x m).le
      obtain ⟨T, n⟩ := exists_fresh S (w := fun (_ : Fin r) _ => x) u fun _ _ => one_pos.trans_le (le_sup_right.trans l)
      convert k T n using 3 with π g
      rw [(poly b _ _).1 T n.mem (fun k _ => n.width k ▸ le_sup_left.trans l) (y.mono n.off.subset_compl_right)]; simp only [n.width]
    convert sum_mem fun x m => Submodule.smul_mem _ (a x) (one x m) using 1
    ext π g
    simp only [Finset.sum_apply]
    refine .trans (congrArg₂ (Y.euler S) ?_ ?_) (eq _ (poly b _ _).2) <;> ext1 (_ | _) <;> rfl
  refine .trans (Finset.sum_congr rfl fun π _ => congrArg _ ?_) mem.2
  refine .trans ?_ ((volume_preserving_pi fun _ : Fin r => m).integral_comp (Homeomorph.piCongrRight fun _ => α.toHomeomorph).measurableEmbedding _)
  simp only [α.symm_apply_apply]; rfl

end SteinbergForms.Minors.Modules
