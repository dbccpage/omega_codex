import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.MeanOverPrimes
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.RandomCentre
import Gln.GaussianModel.RankTwo.Points.RandomPoints.LiouvilleInequality.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.FixedRatioExcess
import Gln.GaussianModel.RankTwo.Points.Rows.Algebraic
import Gln.GaussianModel.RankTwo.Points.Rows.Bezout
import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw

namespace RankTwoForms.Mass
open GaussianFoundations Maass Planes Points Stable Finset
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}

theorem Discs.hasRows (R : S.Realises Y) (F : Far W) : HasRows F Y.toRules := by
  refine ⟨F.isRandomRow, fun {α} _ p m d => ?_⟩
  let e := (Fintype.equivFin α).symm
  obtain ⟨g, h⟩ := Site.exists_glue (fun i => S.countable.image (place S i)) (fun i => p (e i) * (place S i)⁻¹)
    (fun _ _ n => (exists_places S).choose_spec (Fin.val_injective.ne n)) fun _ _ n => by simpa [Set.image_image, R.sites_eq] using d (e.injective.ne n)
  have o z u : On S.sites (F.value Y.toRules z u) := R.sites_eq ▸ F.on_member ..
  have _ u := HasLim.of_on S.countable (o · u)
  have : HasLim fun z => kernel p m (F.value Y.toRules z) := by unfold kernel; infer_instance
  refine ((((F.algebraic_prodKer R (m ∘ e)).perm g).congr (.of_forall fun z => ?_)).mono le_rfl ?_).bezout
  · rw [prodKer, Hom.map_finsetSup, kernel, ← map_univ_equiv e, Finset.sup_map]
    exact sup_congr rfl fun i _ => (On.congr (On.image (o ..) _) (h i)).trans (by simp [← perm_mul])
  · simp [Member.degree, ← e.sum_comp, List.sum_ofFn]

theorem hasClusters [HasCopies L] {R : S.Realises Y} (s : SameMeans Y.toRules) (h : Symmetries R)
    (good : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f ∧ (F.sample R f).IsGeneric F.w) : HasClusters S := by
  obtain ⟨C, pos, loss⟩ := RandomLegLoss.second s h (good.mono fun _ => .imp fun _ => And.left)
  have ν := isFarLaw_farLaw (W := W) (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  refine Discs.hasClusters_of (B := C + 3) R ν (good.mono fun F h => ⟨Discs.hasRows R F, h.imp fun _ => And.right⟩) (limitEx_rate_leg Y)
    ⟨inferInstance, RandomLegLoss.ae_secondLeg.mono fun μ ⟨g, a, b, c⟩ => ⟨g, Fin.forall_fin_two.2 (by and_intros <;> nlinarith)⟩,
      fun i m _ _ _ _ t w o l => (loss ν i m ⟨t, w, l⟩ o).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by gcongr; linarith) (sum_nonneg fun a _ => mul_nonneg (w a) (RandomLegLoss.legSize_pos ..).le)

end RankTwoForms.Mass
