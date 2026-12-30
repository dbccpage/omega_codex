import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.LatticeSpace

noncomputable section
namespace Automorphic.Plain
open Function MeasureTheory Set
open scoped MatrixGroups ENNReal
variable {K : Subgroup SL(2, ℤ)} {ι : Type*} [Fintype ι] {t : ι → SL(2, ℤ)}

theorem mk_mul_eq_iff (g : G) (γ δ) : ((g * ofInt γ : G) : G ⧸ K.map ofInt) = (g * ofInt δ : G) ↔ (γ : _ ⧸ K) = δ := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← Subgroup.mem_map_iff_mem ofInt_injective]; simp [mul_assoc]

def Represents (K : Subgroup SL(2, ℤ)) (t : ι → SL(2, ℤ)) : Prop := Bijective fun i => (t i : _ ⧸ K)

namespace Represents
variable (h : Represents K t)
include h

omit [Fintype ι] in
theorem exists_perm (γ) : ∃ σ : ι ≃ ι, ∀ i, (t (σ i) : _ ⧸ K) = (γ * t i : SL(2, ℤ)) :=
  let e := Equiv.ofBijective _ h
  ⟨e.trans ((MulAction.toPerm γ).trans e.symm), fun _ => e.apply_symm_apply _⟩

theorem sum_eq {E : Type*} [AddCommMonoid E] (F : G ⧸ K.map ofInt → E) {g g' : G} (e : (g : Lat) = g') :
    ∑ i, F (g * ofInt (t i) : G) = ∑ i, F (g' * ofInt (t i) : G) := by
  obtain ⟨γ, rfl⟩ := mk_eq_mk.1 e
  obtain ⟨σ, e⟩ := h.exists_perm γ
  rw [← σ.sum_comp]; simp only [mul_assoc, ← map_mul, (mk_mul_eq_iff ..).2 (e _)]

theorem sum_map : ∑ i, volume.map (fun Λ => ((basis Λ * ofInt (t i) : G) : G ⧸ K.map ofInt)) = (Fintype.card ι : ℝ≥0∞) • volume := by
  have := Finite.of_surjective _ h.2
  have := K.finiteIndex_of_finite_quotient
  have := h.2.nonempty
  set μ := ∑ i, volume.map fun Λ => ((basis Λ * ofInt (t i) : G) : G ⧸ K.map ofInt)
  have m i : Measurable fun Λ => ((basis Λ * ofInt (t i) : G) : G ⧸ K.map ofInt) := by fun_prop
  have a {F} (k : Measurable F) : ∫⁻ x, F x ∂μ = ∫⁻ Λ, ∑ i, F (basis Λ * ofInt (t i) : G) := by
    rw [lintegral_finsetSum _ fun _ _ => by fun_prop]; simp [μ, lintegral_map k (m _)]
  have : SMulInvariantMeasure G _ μ := ⟨fun g A b => by
    have i := measurable_one.indicator (β := ℝ≥0∞) b
    rw [← lintegral_indicator_one b, ← lintegral_indicator_one (measurable_const_smul g b), a i,
      ← (measurePreserving_smul g volume).lintegral_comp (by fun_prop), a (measurable_one.indicator (measurable_const_smul g b))]
    refine lintegral_congr fun Λ => .trans ?_ (h.sum_eq _ (g := g * basis Λ) ((congrArg (g • ·) (mk_basis Λ)).trans (mk_basis _).symm))
    simp only [mul_assoc]; rfl⟩
  have : IsProbabilityMeasure ((Fintype.card ι : ℝ≥0∞)⁻¹ • μ) := ⟨by simp [μ, Measure.map_apply (m _), ENNReal.inv_mul_cancel]⟩
  simp [← eq_volume _ ((Fintype.card ι : ℝ≥0∞)⁻¹ • μ), smul_smul, ENNReal.mul_inv_cancel]

theorem integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : G ⧸ K.map ofInt → E} (i : Integrable F) :
    ∫ Λ, ∑ i, F (basis Λ * ofInt (t i) : G) = (Fintype.card ι : ℝ) • ∫ x, F x := by
  have j := integrable_finsetSum_measure.1 (h.sum_map ▸ i.smul_measure (ENNReal.natCast_ne_top (Fintype.card ι)))
  rw [← ENNReal.toReal_natCast, ← integral_smul_measure, ← h.sum_map, integral_finsetSum_measure j,
    integral_finsetSum _ fun i m => by exact (j i m).comp_measurable (by fun_prop)]
  exact Finset.sum_congr rfl fun i m => (integral_map (by fun_prop) (j i m).1).symm
end Represents

variable {Λ Λ' : Subgroup G} {m : G}

def shift (Λ : Subgroup G) (m : G) (x : G ⧸ Λ') : G ⧸ Λ := (x.out * m : G)
theorem shift_mk (h : ∀ γ ∈ Λ', m⁻¹ * γ * m ∈ Λ) (g : G) : shift Λ m (g : G ⧸ Λ') = (g * m : G) := by
  obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul Λ' g
  exact (QuotientGroup.eq.2 (by simpa [e, mul_assoc] using h _ γ.2)).symm
theorem preserving_shift [IsLattice Λ] [IsLattice Λ'] (h : ∀ γ ∈ Λ', m⁻¹ * γ * m ∈ Λ) : MeasurePreserving (shift (Λ' := Λ') Λ m) :=
  preserving_of_smul fun g x => by induction x using QuotientGroup.induction_on; simp [shift_mk h, mul_assoc]

end Automorphic.Plain
