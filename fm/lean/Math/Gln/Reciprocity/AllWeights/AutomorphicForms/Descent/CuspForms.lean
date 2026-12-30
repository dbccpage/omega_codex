import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.CuspidalityCriterion
import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.InducedParameterModulus
import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Criterion

noncomputable section

open Filter
open NumberField hiding Place

namespace CuspFormDescent

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Automorphy.Completion.Descent FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Automorphy.EllipticTwists

def setting : ReciprocityAllWeights.Setting where
  char v := v.residueChar
  above F _ _ p := primesAbove F {p}
  Mean := PrimeMean
  Automorphic := EllipticTwists.IsAutomorphic
  Cuspidal {F} _ _ bad Z := ∃ f : RamanujanSelberg.Form F, ∀ v : Place F, v.residueChar ∉ bad → RamanujanSelberg.Sat v f.φ (Z v)

theorem means : setting.Means :=
  ⟨PrimeMean.add, PrimeMean.const_mul, PrimeMean.congr, PrimeMean.le, primeMean_of_obtuse⟩

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {bad : Finset ℕ} {Z : Completion.System F}

open private of_sums from Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Forms in
theorem baseChange (change : RamanujanSelberg.BaseChangeExists F K) (h : EllipticTwists.IsAutomorphic bad Z) : EllipticTwists.IsAutomorphic bad (ReciprocityAllWeights.baseChange K Z) := by
  obtain ⟨ι, _, ⟨i₀⟩, f, h⟩ := h
  choose π rank unitary sat _ using fun i => change (f i)
  refine of_sums unitary i₀ ((f i₀).pos.trans_eq (rank i₀).symm) fun v good => ?_
  obtain ⟨hf, eq, unit⟩ := h (v.under (𝓞 F)) (by rwa [v.residueChar_under])
  refine ⟨_, fun i => sat i v _ (hf i), ?_, Multiset.forall_mem_map_iff.2 fun z hz => by rw [norm_pow, unit z hz, one_pow]⟩
  rw [ReciprocityAllWeights.baseChange, eq]
  exact map_sum (Multiset.mapAddMonoidHom _) _ _

theorem permutation (induction : RamanujanSelberg.C1 F K) : EllipticTwists.IsAutomorphic (ReciprocityAllWeights.ramifiedPrimes K) (ReciprocityAllWeights.permutation F K) := by
  obtain ⟨f, one⟩ := exists_constant_form K
  obtain ⟨π, -, unitary, sat, -⟩ := induction f
  refine .isAutomorphic_of_isobaric unitary fun v good => ⟨sat v (fun _ => {1}) fun w e => ⟨?_, one w⟩,
    ReciprocityAllWeights.roots_unit (Z := fun _ => {1}) (fun w => Ideal.inertiaDeg_pos _ _) fun _ _ => by simp⟩
  rw [← e, w.residueChar_under] at good
  exact ReciprocityAllWeights.ramificationIdx_eq_one_of_mem w.residueChar_prime (w.natCast_mem_iff.2 dvd_rfl) good

theorem parts (h : EllipticTwists.IsAutomorphic bad Z) : ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Completion.System F),
    (∀ i, setting.Cuspidal bad (Y i) ∧ EllipticTwists.IsAutomorphic bad (Y i) ∧ HasInner (traces (Y i)) (traces (Y i)) 1) ∧
      ∀ v : Place F, v.residueChar ∉ bad → Z v = ∑ i, Y i v := by
  obtain ⟨ι, _, _, f, hf⟩ := h
  have unit (i v) (good : v.residueChar ∉ bad) : ∀ z ∈ satake (f i) v, ‖z‖ = 1 := fun z hz =>
    (hf v good).2.2 z ((hf v good).2.1 ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hz⟩)
  exact ⟨ι, _, fun i => satake (f i), fun i => ⟨⟨f i, fun v good => (hf v good).1 i⟩,
    ⟨Unit, inferInstance, inferInstance, fun _ => f i, fun v good => ⟨fun _ => (hf v good).1 i, by simp, unit i v good⟩⟩,
    hasInner_self ((tendsto_residueChar.eventually bad.eventually_cofinite_notMem).mono fun v good => ⟨_, (hf v good).1 i, unit i v good⟩)⟩,
    fun v good => (hf v good).2.1⟩

theorem unit (h : EllipticTwists.IsAutomorphic bad Z) (v : Place F) (good : v.residueChar ∉ bad) : Z v ≠ 0 ∧ ∀ z ∈ Z v, ‖z‖ = 1 := by
  obtain ⟨ι, _, ⟨i⟩, f, hf⟩ := h
  obtain ⟨sat, eq, unit⟩ := hf v good
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 ((f i).pos.trans_eq (sat i).1.symm)
  exact ⟨fun zero => Multiset.notMem_zero z (zero ▸ eq ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hz⟩), unit⟩

variable (F) in
theorem one : EllipticTwists.IsAutomorphic ∅ fun _ : Place F => ({1} : Multiset ℂ) := by
  obtain ⟨f, sat⟩ := exists_constant_form F
  exact ⟨Unit, inferInstance, inferInstance, fun _ => f, fun v _ => ⟨fun _ => (satake_eq (sat v)).symm ▸ sat v, by simp [satake_eq (sat v)], by simp⟩⟩

theorem laws (induction : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], RamanujanSelberg.C1 F K)
    (change : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], RamanujanSelberg.BaseChangeExists F K)
    (tensor : ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.TensorProductWithTemperedFactor F) : setting.Laws where
  means := means
  field F _ _ :=
    { prime v := v.residueChar_prime
      char_mem v := v.natCast_mem_iff.2 dvd_rfl
      mem_above := mem_primesAbove_singleton
      card_le := card_degreeOne_le
      mean_card := primeMean_card_degreeOneAbove F
      frequently := frequently_residueDegree_eq_one F
      sum_induced := OtherFields.sum_inducedAt
      reciprocity := hasInner_restriction_iff
      mono := EllipticTwists.IsAutomorphic.mono
      congr := fun ⟨ι, a, b, f, h⟩ eq => ⟨ι, a, b, f, fun v good => eq v good ▸ h v good⟩
      bound := EllipticTwists.IsAutomorphic.exists_bound
      unit := unit
      parts := parts
      one := one F
      mul := EllipticTwists.IsAutomorphic.mul (tensor F)
      induce := EllipticTwists.IsAutomorphic.induce (induction ℚ F)
      restrict := EllipticTwists.IsAutomorphic.restrict (change ℚ F)
      change K _ _ _ := baseChange (change F K)
      permute K _ _ _ := permutation (induction F K)
      exists_inner := EllipticTwists.IsAutomorphic.exists_inner
      one_le := EllipticTwists.IsAutomorphic.one_le
      apply_eq h h' := EllipticTwists.IsAutomorphic.apply_eq h h'
      cuspidal_induction := hasInner_inducedAt_of_one_mem (induction ℚ F) (change ℚ F) }

end CuspFormDescent
