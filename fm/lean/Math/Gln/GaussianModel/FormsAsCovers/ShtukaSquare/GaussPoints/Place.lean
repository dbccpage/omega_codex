import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.ResidueField
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.ValuedFieldComparison
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Constants

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations.Galois Maass Filter Topology
open GaussianFoundations hiding Spot red
open GaussianFoundations.Laurent (lin)
open QuaternionForms (VField)
open FormsAsCovers.Blur.Contact (red)

theorem exists_vField (K : Lin) [Tensor K] [RankTwoForms.ValuedField K] : ∃ (E : Type) (_ : VField E) (i : SitedFieldEmbedding K (lin E)),
    ∀ (θ) {ι : Type} [Finite ι] (X Y : K.Sub ι), exc (red θ (i X)) (red θ (i Y)) = RankTwoForms.ValuedField.excMod θ X Y := by
  obtain ⟨K', _, _, _, σ, E, _, ψ, scales, onto, const⟩ := exists_ops K
  obtain ⟨v, h, sends⟩ := Bridge.exists_valuation onto const
  let _ : VField E := ⟨v, h⟩
  obtain ⟨χ, inv⟩ := Laurent.OpHom.exists_comp_eq (.id (Laurent.Op K')) (⟨ψ.toRingHom, ψ.map_smul', ψ.rank_map'⟩ : Laurent.OpHom E _) fun a => onto a
  have e a : χ (ψ a) = a := QuaternionForms.SpecialPoints.injective ψ congr($inv (ψ a))
  refine ⟨E, _, ((Laurent.toOp E).comp χ).toSitedFieldEmbedding.comp σ, fun θ ι _ X Y => ?_⟩
  have := Fintype.ofFinite ι
  exact (Bridge.excess_reduction_eq_excMod (ψ := ψ) sends (fun a => by simp [e]) θ (σ X) (σ Y)).trans ((scales.excMod_eq X Y θ.2).trans (by rw [mul_one]))

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {I F : Type} [VField F] {𝒰 : Ultrafilter I} {p : I → Nat.Primes}

structure IsLimit (s : ∀ i, Spot W (p i)) (π : Point (FieldUltrapower 𝒰 L) (lin F)) : Prop where
  tendsto (θ) {ι : Type} [Finite ι] (X Y : I → L.Sub ι) [HasLim X] [HasLim Y] :
    Tendsto (fun i => exc (((s i).depth θ).red (X i)) (((s i).depth θ).red (Y i))) 𝒰 (𝓝 (exc (red θ (π (ulim 𝒰 X))) (red θ (π (ulim 𝒰 Y)))))
  deep {ι : Type} [Finite ι] {X Y : (FieldUltrapower 𝒰 L).Sub ι} {c : ℝ} : (∀ θ, exc (red θ (π X)) (red θ (π Y)) = c) → exc (π X) (π Y) = c

variable (𝒰) in
theorem exists_isLimit [HasCopies L] [Unbounded (𝒰 : Filter I)] (s : ∀ i, Spot W (p i)) : ∃ (F : Type) (_ : VField F) (π : Point (FieldUltrapower 𝒰 L) (lin F)), IsLimit s π := by
  obtain ⟨A, -⟩ := RankTwoForms.ValuedLimits.of_places 𝒰 (fun _ => L) (V := fun i => W.splitting.div (p i)) (fun i => Reduction.ValuationRanks.Valuations.numbers (p i) W.rat)
    (s · |>.v) (θ := (s · |>.unit)) (.of_forall fun i => ⟨(s i).lies, (s i).unit_pos⟩)
  obtain ⟨E, _, j, e⟩ := exists_vField A.K
  refine ⟨E, _, j.toPoint.comp A.point, fun θ _ _ X Y _ _ => ?_, fun {_ _ X Y c} h => (j.excess_hom_eq ..).trans (tendsto_nhds_unique (RankTwoForms.ValuedField.tendsto_excMod_atTop ..)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun θ z => (h ⟨θ, z⟩).symm.trans (e ..))))⟩
  convert A.tendsto_excMod X Y θ.2 using 2
  exacts [((s _).excess_eq_excess_reduction ..).symm, e ..]

end FormsAsCovers.Blur.Gauss
