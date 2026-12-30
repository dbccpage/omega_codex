import Gln.GaussianModel.RankTwo.Descent.DirectImage.StageSequence
import Gln.GaussianModel.RankTwo.Descent.DirectImage.TwistedDiagonal.Main
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.Existence
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.CostBound
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.TestKernels

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S}
  {P : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop} {d : ℝ}

theorem exists_model (h : HasDiagonals S) (d0 : 0 ≤ d) (deg : Y.HasDegree f d) (sound : Y.Sound f) (supply : Y.Supplies P) :
    ∃ X, (∀ M : Y.Meaning f, M.IsModel d X) ∧ Y.IsLinear f P d X := by
  obtain ⟨A, a, enough⟩ := exists_kernels deg Y.countable
  refine exists_model_of (Twist.hasFats h) (hasPads (S := S)) (boxesAreEven (S := S)) (heightCostBoundsDegree_holds (S := S)) a (fun N B δ p => ?_) d0 deg sound supply
  obtain ⟨i, e, e0, h⟩ := enough N B δ p
  exact ⟨i, e, e0, fun C a b c l o => h C a b c l o _⟩

theorem supplies (Y : Presented k S) : Y.Supplies fun _ _ _ _ => True := by
  intro R T X J _ u ε c d s x j u0 e
  have w := Y.on_source
  obtain ⟨X', U, l, o, -, -, lU, oU, r, b, span⟩ := exists_span (N := Y.source) (J := J) rich_top (c.mono s) trivial (by sites) x auxiliaryOperator_top auxiliaryOperator_top u0.le e
  obtain ⟨T₁, _, c₁, _⟩ := On.exists_countable j
  obtain ⟨g, T₂, fix, -, _, _, _⟩ := exists_perm_fresh ((c.mono s).union (Y.countable.union c₁)) c U
  have fixed (Z : k.Sub Unit) (o : On (T ∪ (Y.sites ∪ T₁)) Z) : perm g Z = Z := On.fixed o fix
  have : On Tᶜ (perm g U) := by simpa [Set.image_compl_eq g.bijective, Site.image_of_fix fun s m => fix s (.inl m)] using On.image oU g
  refine ⟨X', perm g U, l, o, fixed Y.source (by sites) ▸ (perm g).le_iff.2 lU, by sites, by simpa, by linarith [exc_nonneg (X' ⊓ Y.source) J], ?_, trivial⟩
  simpa only [Hom.map_inf, Hom.map_sup, fixed X (by sites), fixed X' (by sites), fixed J (by sites), fixed Y.source (by sites)] using (perm g).le_iff.2 span

theorem hasImages (h : HasDiagonals S) : HasImages S := fun _ _ _ _ _ Y _ d0 deg sound => (exists_model h d0 deg sound (supplies Y)).imp fun _ => And.left

end RankTwoForms.Descent.Image
