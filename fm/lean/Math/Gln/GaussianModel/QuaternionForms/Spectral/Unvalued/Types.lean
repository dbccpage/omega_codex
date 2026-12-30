import Gln.GaussianModel.QuaternionForms.Specialisation.Place.Main
import Gln.GaussianModel.QuaternionForms.Spectral.Baire.Main
import Gln.GaussianModel.QuaternionForms.Rings.Subring
import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Field

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MeasurableSpace

variable {R : Type} [NRing R] {a b : R}

namespace Plain

def regular (a : R) : Set (RankType R) := {x | x.rank a = 1}

theorem isClosed_regular (a : R) : IsClosed (regular a) := isClosed_eq (RankType.continuous_rank a) continuous_const
theorem baire_regular (a : R) : MeasurableSet[baire _] (regular a) := (RankType.continuous_rank a).baire (measurableSet_singleton 1)

@[simp] theorem regular_one : regular (1 : R) = univ := by ext x; obtain ⟨E, _, y, rfl⟩ := x.exists_eq_type; simp [regular]
@[simp] theorem regular_smul (g : 𝔖) : regular (g • a) = regular a := by ext x; obtain ⟨E, _, y, rfl⟩ := x.exists_eq_type; simp [regular]

theorem regular_mul : regular (a * b) = regular a ∩ regular b := by
  ext x; obtain ⟨E, _, y, rfl⟩ := x.exists_eq_type
  simp only [regular, mem_inter_iff, mem_ofPred, RankType.rank_type_hom, map_mul, ← isUnit_iff_rank]
  exact ⟨fun h => ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩, fun h => h.1.mul h.2⟩

theorem isPiSystem_regular : IsPiSystem (range (regular (R := R))) := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -; exact ⟨_, regular_mul⟩

variable [HasConst R]

theorem exists_minor (a : R) {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) : ∃ b, regular b = {x | r ≤ x.rank a} := by
  obtain ⟨k, _, c, s⟩ := HasConst.out (R := R)
  obtain ⟨e, i, rfl⟩ := exists_idempotent k p l
  have key (a b : R) : ∃ γ : R, ∀ (E : Type) [OpField E] (y : R →ᵣ E), ‖y (a * γ * b)‖ = min ‖y a‖ ‖y b‖ := by
    obtain ⟨γ, h⟩ := s.exists_generic (A := {a, b}) (by simp)
    exact ⟨c γ, fun E _ y => by simpa using (image_pair y a b ▸ h.map y).rank_mul⟩
  obtain ⟨γ, h⟩ := key a (c e)
  obtain ⟨δ, k⟩ := key (c e) (a * γ * c e)
  refine ⟨c e * δ * (a * γ * c e) + (1 - c e), ext fun x => ?_⟩
  obtain ⟨E, _, y, rfl⟩ := x.exists_eq_type
  have i : y (c e) * y (c e) = y (c e) := IsIdempotentElem.map i (y.comp c)
  have r : ‖y (c e)‖ = ‖e‖ := (y.comp c).rank_map e
  change ‖y _‖ = 1 ↔ _ ≤ ‖y a‖
  rw [map_add, map_sub, map_one, rank_add_of_blocks (e := y (c e)) (f := y (c e)) (by simp [← mul_assoc, i]) (by simp [mul_sub, i])
    (by simp [mul_assoc, i]) (by simp [sub_mul, i]), k, h, rank_one_sub i, r]
  grind

theorem baire_eq : baire (RankType R) = generateFrom (range regular) := by
  refine le_antisymm (iSup_le fun u => Measurable.comap_le ?_) (generateFrom_le (forall_mem_range.2 baire_regular))
  let m := generateFrom (range (regular (R := R)))
  have k (a) : Measurable fun x : RankType R => x.rank a := measurable_of_Ici fun r => by
    obtain l | l := le_or_gt r 1
    · obtain ⟨b, e⟩ := exists_minor a (le_max_left 0 r) (by simpa)
      exact measurableSet_generateFrom ⟨b, by simpa [preimage] using e⟩
    · simp [preimage, fun x : RankType R => ((x.rank_le_one a).trans_lt l).not_ge]
  let S : Subalgebra ℝ C(RankType R, ℝ) :=
    { carrier := {u | Measurable u}, mul_mem' := Measurable.mul, add_mem' := Measurable.add, algebraMap_mem' _ := measurable_const }
  obtain ⟨w, h, t⟩ := mem_closure_iff_seq_limit.1 (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints S (fun x y n =>
    let ⟨a, n⟩ := ne_iff.1 (mt RankType.ext n); ⟨_, ⟨⟨_, RankType.continuous_rank a⟩, k a, rfl⟩, n⟩) u)
  exact measurable_of_tendsto_metrizable h ((continuous_coeFun.tendsto _).comp t)

end Plain

open Plain in
theorem RankType.measure_ext_invertible [HasConst R] {μ ν : Measure (RankType R)} [μ.Regular] [ν.Regular]
    (h : ∀ a, μ {x | x.rank a = 1} = ν {x | x.rank a = 1}) : μ = ν := measure_ext_of_baire fun _ m =>
  ext_on_measurableSpace_of_generate_finite _ _ (forall_mem_range.2 h) baire_le baire_eq isPiSystem_regular (regular_one (R := R) ▸ h 1) m

end QuaternionForms
