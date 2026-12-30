import Gln.Reciprocity.FontaineMazur.Cover.FrobeniusElements
import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup
import Gln.Reciprocity.FontaineMazur.Marks.Places
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open MeasureTheory Real Filter Topology FontaineMazurTheory.Primes
open scoped BigOperators

namespace FontaineMazurTheory

variable (F : Type) [Field F] [NumberField F] {p : ℕ}

instance SheetGroup.galois : SheetGroup Gal(F/ℚ) :=
  letI := borel Gal(F/ℚ)
  have : BorelSpace Gal(F/ℚ) := ⟨rfl⟩
  have h := (exists_rep Gal(F/ℚ)).choose_spec.choose_spec
  ofRep _ h.1 continuous_of_discreteTopology h.2

namespace Cover

def galoisMeasure (p : ℕ) : Measure Gal(F/ℚ) :=
  if p ∈ ramified F then 0 else ∑ g, (law F p g).toNNReal • .dirac g

instance (p : ℕ) : IsFiniteMeasure (galoisMeasure F p) := by unfold galoisMeasure; split_ifs <;> infer_instance

theorem integral_galoisMeasure (p : ℕ) (f : Gal(F/ℚ) → ℝ) :
    ∫ g, f g ∂galoisMeasure F p = if p ∈ ramified F then 0 else ∑ g, law F p g * f g := by
  unfold galoisMeasure
  split_ifs
  · simp
  · rw [integral_finsetSum_measure fun _ _ => .of_finite]
    simp [NNReal.smul_def, law_nonneg]

variable [IsGalois ℚ F]

theorem tendsto_frobeniusSum_galois {D : Pt Gal(F/ℚ) → ℝ} (hD : Continuous D) (hs : HasCompactSupport D) :
    Tendsto (fun u => frobeniusSum (galoisMeasure F) D (.central u)) atTop (𝓝 (deg D)) := by
  have cont (g : Gal(F/ℚ)) : Continuous fun u => D ⟨u, g⟩ := by fun_prop
  have compact (g : Gal(F/ℚ)) : HasCompactSupport fun u => D ⟨u, g⟩ :=
    .intro (hs.image Pt.continuous_u) fun u h => image_eq_zero_of_notMem_tsupport fun mem => h ⟨_, mem, rfl⟩
  convert tendsto_tsum_law_mul F (ramified F) (fun g => cont g⁻¹) fun g => compact g⁻¹ using 2 with u
  · have (p : ℕ) (g : Gal(F/ℚ)) : (Pt.frob p g)⁻¹ * .central u = ⟨u - log p, g⁻¹⟩ :=
      Pt.ext (by simp [neg_add_eq_sub]) (by simp)
    simp [frobeniusSum, integral_galoisMeasure, this]
  · simp only [deg, Pt.integral_eq (hD.integrable_of_hasCompactSupport hs), SheetGroup.integral_eq_sum]
    rw [integral_const_mul, integral_finsetSum _ fun g _ => (cont g).integrable_of_hasCompactSupport (compact g),
      Fintype.expect_eq_sum_div_card, inv_mul_eq_div, ← Equiv.sum_comp (Equiv.inv Gal(F/ℚ))]
    rfl

@[simps] def galoisLaw : FrobeniusLaw Gal(F/ℚ) where
  bad := ramified F
  measure := galoisMeasure F
  measure_univ p := by
    have := integral_galoisMeasure F p fun _ => 1
    simp only [integral_const, smul_eq_mul, mul_one] at this
    rw [← ofReal_measureReal, this]
    by_cases hp : p.Prime <;> by_cases bad : p ∈ ramified F <;> simp [hp, bad, sum_law, law_of_not_prime]
  equidistributed := ⟨_, tendsto_natCast_atTop_atTop, fun _ hD hs =>
    (tendsto_frobeniusSum_galois F hD hs).comp tendsto_natCast_atTop_atTop⟩

end Cover

variable {F} [IsGalois ℚ F] {Λ Λ' : DepthSpace} {P : PrimeDepths Λ}

theorem PlaceDepths.le_primeDepth {K : Type} [Fintype K] {bad law} (V : PlaceDepths P (K := K) bad law) (p : ℕ) (g : K) :
    V p g ≤ P p := by
  by_cases h : p ∈ bad
  · exact (V.eq_zero h g).trans_le (P.nonneg p)
  · exact (Finset.single_le_sum (fun g _ => V.nonneg p g) (Finset.mem_univ g)).trans_eq (V.sum_eq h)

namespace PlaceDepths

variable (V : PlaceDepths P (ramified F) (law F))

def toPlaces : Cover.Places P (Cover.galoisLaw F) where
  chart p :=
    { toFun f := ∑ g, f g • V p g
      map_add _ _ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul _ _ _ := by simp [Finset.smul_sum, mul_smul]
      map_inf _ _ := (Depth.Apart.sum_inf_sum ⟨fun g _ => V.nonneg p g, fun _ _ _ _ => V.disjoint p⟩ _ _).symm
      size_eq _ := by
        rw [Cover.FrobeniusLaw.integral_weighted, Cover.galoisLaw_measure, Cover.integral_galoisMeasure]
        split_ifs with bad
        · simp [V.eq_zero bad]
        by_cases hp : p.Prime
        · simp [V.size_eq hp bad, Finset.mul_sum, mul_comm, mul_left_comm]
        · simp [law_of_not_prime hp, fun g => ((V.le_primeDepth p g).trans_eq (P.eq_zero hp)).antisymm (V.nonneg p g)] }
  chart_one good := by simpa using V.sum_eq good.2

theorem toPlaces_chart (p : ℕ) (f : Gal(F/ℚ) → ℝ) : V.toPlaces.chart p f = ∑ g, f g • V p g := rfl

@[simp] theorem toPlaces_above_singleton (p : ℕ) (g : Gal(F/ℚ)) : V.toPlaces.above p {g} = V p g := by
  classical
  simp [Cover.Places.above, toPlaces_chart, Pi.single_apply]

theorem toPlaces_map (φ : DepthHom Λ Λ') : (V.map φ).toPlaces = V.toPlaces.map φ := by
  simp [toPlaces, Cover.Places.map, Chart.map]

end PlaceDepths

end FontaineMazurTheory
