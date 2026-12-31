import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Existence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.Unconditional

open NumberField Filter RamanujanSelberg Polynomial Matrix
namespace GeneralLinearForms.Reciprocity
open FiniteCoverTheory.Statement (polynomial)
variable {F : Type} [Field F] [NumberField F]

theorem existenceAt (t : Fields.GlobalAt F) : ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F := by
  intro f x s i ℓ _ σ
  obtain ⟨α, s⟩ := s.choice
  obtain ⟨a, -, w, -⟩ := Fields.SingleFieldReciprocity.weightAt t f x i
  obtain ⟨⟨_, -, weil⟩, E, P, _, hP, hr⟩ := ((Fields.SingleFieldReciprocity.weakAt t).onePrime α f.n a ℓ).1 (algebraic_one f s w)
  obtain ⟨r, hr⟩ := hr (σ.symm.toRingHom.comp E.subtype)
  have H := s.and (weil.and (hP.and hr))
  have c : Continuous fun g => (r g).val := Units.continuous_val.comp r.continuous
  refine ⟨E, inferInstance, inferInstance, σ.symm.toRingHom.comp E.subtype, a, dual r.1, H.toFinset, P, ?_, fun v m 𝔓 _ o => ?_, fun v m n => ?_, fun v m e z hz => ?_, fun v m => ?_⟩
  · exact Units.continuous_iff.2 ⟨(c.comp continuous_inv).matrix_transpose, c.matrix_transpose⟩
  all_goals obtain ⟨s, weil, hP, hr⟩ := not_not.1 (mt (Set.Finite.mem_toFinset H).2 m)
  · refine ⟨fun g i => Units.ext ?_, fun g h => ?_⟩
    · have : r g = 1 := (hr 𝔓 inferInstance o g).1 i
      show (r g⁻¹).valᵀ = _
      rw [map_inv, this]; simp
    · show ((r g⁻¹⁻¹).valᵀ).charpoly = _
      rw [inv_inv, charpoly_transpose]; exact (hr 𝔓 inferInstance o g).2 h
  · refine (isIntegral_algHom_iff E.subtype.toIntAlgHom E.subtype.injective).1 ?_
    show IsIntegral ℤ (E.subtype _)
    rw [← coeff_map, hP]
    have : polynomial α a v ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
      rw [(IsAlgClosed.splits (polynomial α a v)).eq_prod_roots_of_monic (FiniteCoverTheory.Join.monic_polynomial v)]
      refine Subsemiring.multiset_prod_mem _ _ fun p hp => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hp
      exact ⟨X - C ⟨z, (weil.2 z hz).1⟩, by simp⟩
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 this n
    exact hy ▸ y.2
  · obtain ⟨τ, hτ⟩ := GaussianFoundations.SlidingFunctions.Relations.exists_automorphism e
    have : (P v).map e = (polynomial α a v).map τ.toRingHom := by
      rw [← hP, Polynomial.map_map]; congr 1; exact RingHom.ext fun y => (hτ y).symm
    rw [this, (IsAlgClosed.splits _).roots_map] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [(weil.2 y hy).2 _ (FiniteCoverTheory.Join.mem_conjugates _ (weil.2 y hy).1), ← FiniteCoverTheory.Join.rpow_half]; simp
  · have : σ.toRingHom.comp (σ.symm.toRingHom.comp E.subtype) = E.subtype := RingHom.ext fun y => σ.apply_symm_apply _
    rw [this, hP, FiniteCoverTheory.Join.roots_polynomial, Multiset.map_map]
    convert s
    refine (Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id _)
    have e : (((Ideal.absNorm v.asIdeal : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ) = FiniteCoverTheory.Join.scale a v := by
      have := FiniteCoverTheory.Join.rpow_half (Ideal.absNorm v.asIdeal) a
      simp only [Int.cast_natCast] at this
      rw [this, FiniteCoverTheory.Join.scale]; push_cast; rfl
    simp only [Function.comp, e, id]
    exact mul_div_cancel_left₀ _ FiniteCoverTheory.Join.scale_ne_zero

theorem goodField (i : AdelicTransferComparison.AlmostEverywhereInductionTransfer ℚ F) (b : AdelicTransferComparison.UnramifiedBaseChangeTransfer ℚ F) : GoodFieldModel.GoodField F := by
  refine ⟨fun f S a ha => (i f).imp fun Y hY => ?_, fun f _ => (b f).imp fun _ => Eventually.of_forall⟩
  filter_upwards [hY, (S.finite_toSet.image fun w : Pl F => w.under (𝓞 ℚ)).compl_mem_cofinite] with v p hv
  exact p a fun w hw => ha w fun q => hv ⟨w, q, hw⟩

theorem existence_one (F : Type) [Field F] [NumberField F] :
    AdelicTransferComparison.AlmostEverywhereInductionTransfer ℚ F → AdelicTransferComparison.UnramifiedBaseChangeTransfer ℚ F → ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  fun i b => existenceAt (Fields.globalAt Fields.s_add NoTransfers.end_core F (goodField i b))

end GeneralLinearForms.Reciprocity
