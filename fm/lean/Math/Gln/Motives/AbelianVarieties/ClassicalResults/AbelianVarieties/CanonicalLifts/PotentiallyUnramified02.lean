import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.OpenSubgroup

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Filter Topology ShtukaTheory.Abelian
open ComplexMultiplication (Mx)

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem eventually_congr_one (g j : ℕ) : ∀ᶠ A : Mx g ℤ_[ℓ] in 𝓝 1, ∃ w, A = 1 + ℓ ^ j • w := by
  have pos : (0 : ℝ) < (ℓ : ℝ) ^ (-j : ℤ) := zpow_pos (Nat.cast_pos.2 (Fact.out : ℓ.Prime).pos) _
  have key (i k : HomologyBasisIndex g) : ∀ᶠ A : Mx g ℤ_[ℓ] in 𝓝 1, ∃ w, A i k - (1 : Mx g ℤ_[ℓ]) i k = (ℓ : ℤ_[ℓ]) ^ j * w := by
    have c : Continuous fun A : Mx g ℤ_[ℓ] => A i k := continuous_id.matrix_elem i k
    filter_upwards [Metric.tendsto_nhds.1 (c.tendsto 1) _ pos] with A h
    rw [dist_eq_norm] at h
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ j).1 h.le)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k => key i k] with A h
  choose w hw using h
  refine ⟨Matrix.of w, ?_⟩
  ext i k
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul, Nat.cast_pow, ← hw, add_sub_cancel]

variable (ℓ)

theorem fUnram (op : ComplexMultiplication.OpenSubgroupActsThroughFrobeniusLift ℓ) (tame : AbelianAdicRepresentationUnramified ℓ) : FUnram ℓ := by
  intro g p X P j D e x f r w B tr sep h hw ne
  obtain ⟨H, hH, act⟩ := op g p X P j D e x f B tr sep h
  have near (k : ℕ) : ∀ᶠ σ : GalQ in 𝓝 1, ∃ u, X.gal σ x = 1 + ℓ ^ k • u :=
    ((ComplexMultiplication.FOpenAux.continuous_gal B h.on).tendsto' 1 1 (B.gal_one h.on)).eventually (eventually_congr_one g k)
  obtain ⟨K, fin, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (inter_mem (hH.mem_nhds H.one_mem) (near 2))
  have fix (σ : K.fixingSubgroup) : (σ : GalQ) ∘ x = x := (act σ (le σ.2).1).1
  let ρ : K.fixingSubgroup →* Mx g ℤ_[ℓ] :=
    { toFun σ := X.gal σ x
      map_one' := B.gal_one h.on
      map_mul' σ τ := by rw [Subgroup.coe_mul, B.gal_mul h.on, fix τ] }
  have unit : IsUnit ((X.betti x e * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) :=
    ((B.isUnit_betti h.on e).mul (h.unit.map (Int.castRingHom ℤ_[ℓ]).mapMatrix)).map PadicInt.Coe.ringHom.mapMatrix
  have comm (σ τ) : Commute (ρ σ) (ρ τ) := by
    obtain ⟨s, hs⟩ := (act σ (le σ.2).1).2.2
    obtain ⟨t, ht⟩ := (act τ (le τ.2).1).2.2
    rw [mul_assoc, coe_mul] at hs ht
    refine Matrix.map_injective (Subtype.val_injective : Function.Injective ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) (unit.mul_right_cancel ?_)
    change (X.gal σ x * X.gal τ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * _ = (X.gal τ x * X.gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * _
    rw [coe_mul (X.gal σ x), coe_mul (X.gal τ x), mul_assoc, mul_assoc, hs, ht, ← mul_assoc, ← mul_assoc, hs, ht, mul_assoc,
      mul_assoc, ← map_mul, ← map_mul, mul_comm s]
  refine ⟨K, fin, fun i => ?_, fun σ m k => ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    exact fun σ m => congrFun (fix ⟨σ, m⟩) i
  · exact tame g r w _ ρ hw ne K.fixingSubgroup_isOpen comm
      (fun k => (continuous_subtype_val.tendsto (1 : K.fixingSubgroup)).eventually (near k)) (fun σ => (le σ.2).2) ⟨σ, m⟩ k

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
