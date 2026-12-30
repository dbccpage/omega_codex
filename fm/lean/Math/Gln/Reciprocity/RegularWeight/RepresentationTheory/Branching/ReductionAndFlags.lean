import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.MultiplicativeBlockFactor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.SatakeHeckeRoots
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.LaurentMatrices
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ReductionAtFinitePlace
variable {F : Type} [Field F] [NumberField F] (w : Pl F)

abbrev lc (x : F) : Fv F w := algebraMap F (Fv F w) x

theorem lc_int (c : 𝓞 F) : ‖lc w (c : F)‖ ≤ 1 := SymplecticTransfer.norm_toCompletion_integer_le_one c

theorem lc_small (c : 𝓞 F) : ‖lc w (c : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ↔ c ∈ w.asIdeal := by
  rw [← SymplecticTransfer.norm_lt_one_iff]; exact SymplecticTransfer.norm_toCompletion_lt_one_iff₂ c

theorem sub_le_max (x y : Fv F w) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem qv_inv_le_one : (SymplecticTransfer.qv w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le

def red (x : F) : 𝓞 F ⧸ w.asIdeal :=
  if h : ‖lc w x‖ ≤ 1 then Ideal.Quotient.mk _ (SymplecticTransfer.exists_int_approx h one_pos).choose else 0

theorem red_spec {x : F} (h : ‖lc w x‖ ≤ 1) :
    ∃ c : 𝓞 F, ‖lc w x - lc w (c : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ∧ red w x = Ideal.Quotient.mk _ c := by
  refine ⟨(SymplecticTransfer.exists_int_approx h one_pos).choose, ?_, by rw [red, dif_pos h]⟩
  rw [← SymplecticTransfer.norm_lt_one_iff]; exact (SymplecticTransfer.exists_int_approx h one_pos).choose_spec

theorem int_of_near {x : F} {c : 𝓞 F} (h : ‖lc w x - lc w (c : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹) : ‖lc w x‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (lc w x - lc w (c : F)) (lc w (c : F))
  rw [sub_add_cancel] at this
  exact this.trans (max_le (h.trans (qv_inv_le_one w)) (lc_int w c))

theorem red_eq {x : F} {c : 𝓞 F} (h : ‖lc w x - lc w (c : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹) :
    red w x = Ideal.Quotient.mk _ c := by
  obtain ⟨d, hd, e⟩ := red_spec w (int_of_near w h)
  rw [e, Ideal.Quotient.eq, ← lc_small]
  have : lc w ((d - c : 𝓞 F) : F) = (lc w x - lc w (c : F)) - (lc w x - lc w (d : F)) := by
    push_cast; simp only [lc]; ring
  rw [this]
  exact (sub_le_max w _ _).trans (max_le h hd)

theorem red_int (c : 𝓞 F) : red w (c : F) = Ideal.Quotient.mk _ c := red_eq w (by simp [(SymplecticTransfer.residueCard_pos₃ w).le])

theorem red_zero_iff {x : F} (h : ‖lc w x‖ ≤ 1) : red w x = 0 ↔ ‖lc w x‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
  obtain ⟨c, hc, e⟩ := red_spec w h
  rw [e, Ideal.Quotient.eq_zero_iff_mem, ← lc_small]
  constructor
  · intro h2
    have := IsUltrametricDist.norm_add_le_max (lc w x - lc w (c : F)) (lc w (c : F))
    rw [sub_add_cancel] at this; exact this.trans (max_le hc h2)
  · intro h2
    have := sub_le_max w (lc w x) (lc w x - lc w (c : F))
    rw [sub_sub_cancel] at this; exact this.trans (max_le h2 hc)

def HasIntegralEntriesAt {ι κ : Type} (M : Matrix ι κ F) : Prop := ∀ i j, ‖lc w (M i j)‖ ≤ 1

abbrev entrywiseReduction {ι κ : Type} (M : Matrix ι κ F) : Matrix ι κ (𝓞 F ⧸ w.asIdeal) := M.map (red w)

theorem approxM {ι κ : Type} {M : Matrix ι κ F} (h : HasIntegralEntriesAt w M) :
    ∃ C : Matrix ι κ (𝓞 F), (∀ i j, ‖lc w (M i j) - lc w (C i j : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹) ∧
      entrywiseReduction w M = C.map (Ideal.Quotient.mk _) := by
  choose C hC e using fun i j => red_spec w (h i j)
  exact ⟨C, hC, Matrix.ext fun i j => e i j⟩

theorem hasIntegralEntriesAt_map_coe {ι κ : Type} (C : Matrix ι κ (𝓞 F)) : HasIntegralEntriesAt w (C.map ((↑) : 𝓞 F → F)) := fun i j => lc_int w (C i j)

theorem entrywiseReduction_map_coe {ι κ : Type} (C : Matrix ι κ (𝓞 F)) :
    entrywiseReduction w (C.map ((↑) : 𝓞 F → F)) = C.map (Ideal.Quotient.mk _) :=
  Matrix.ext fun i j => red_int w (C i j)

theorem mul_near {x y : F} {c d : 𝓞 F} (hx : ‖lc w x‖ ≤ 1) (hd : ‖lc w (d : F)‖ ≤ 1)
    (h1 : ‖lc w x - lc w (c : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹) (h2 : ‖lc w y - lc w (d : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹) :
    ‖lc w x * lc w y - lc w (c : F) * lc w (d : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
  have e : lc w x * lc w y - lc w (c : F) * lc w (d : F) =
      lc w x * (lc w y - lc w (d : F)) + (lc w x - lc w (c : F)) * lc w (d : F) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · simpa using mul_le_mul hx h2 (norm_nonneg _) zero_le_one
  · simpa using mul_le_mul h1 hd (norm_nonneg _) (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)).le

theorem entrywiseReduction_mul {ι κ μ : Type} [Fintype κ] {M : Matrix ι κ F} {N : Matrix κ μ F} (hM : HasIntegralEntriesAt w M)
    (hN : HasIntegralEntriesAt w N) : entrywiseReduction w (M * N) = entrywiseReduction w M * entrywiseReduction w N := by
  obtain ⟨C, hC, eC⟩ := approxM w hM
  obtain ⟨D, hD, eD⟩ := approxM w hN
  rw [eC, eD, ← Matrix.map_mul]
  ext i j
  simp only [Matrix.map_apply]
  refine red_eq w ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  push_cast
  simp only [lc, map_sum, map_mul, ← Finset.sum_sub_distrib]
  exact SymplecticTransfer.norm_sum_le_of_le_local _ _ (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)).le fun k _ => mul_near w (hM i k) (lc_int w _) (hC i k) (hD k j)

theorem entrywiseReduction_one {ι : Type} [DecidableEq ι] : entrywiseReduction w (1 : Matrix ι ι F) = 1 := by
  have : (1 : Matrix ι ι F) = (1 : Matrix ι ι (𝓞 F)).map ((↑) : 𝓞 F → F) := by simp
  rw [this, entrywiseReduction_map_coe]; simp

theorem hasIntegralEntriesAt_mul {ι κ μ : Type} [Fintype κ] {M : Matrix ι κ F} {N : Matrix κ μ F} (hM : HasIntegralEntriesAt w M)
    (hN : HasIntegralEntriesAt w N) : HasIntegralEntriesAt w (M * N) := fun i j => by
  rw [Matrix.mul_apply]; simp only [lc, map_sum, map_mul]
  exact SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun k _ => by
    rw [norm_mul]; simpa using mul_le_mul (hM i k) (hN k j) (norm_nonneg _) zero_le_one

end ReductionAtFinitePlace
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IntegralMatrixLifting
open ReductionAtFinitePlace
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

theorem cmp_ent (w : Pl F) (x : GLq F n) (i j : Fin n) : (localComponentGL w (rationalToAdelicGL₅ F n x)).val i j = lc w (x.val i j) := rfl

theorem cmp_inv_ent (w : Pl F) (x : GLq F n) (i j : Fin n) :
    ((localComponentGL w (rationalToAdelicGL₅ F n x))⁻¹).val i j = lc w ((x⁻¹).val i j) := by
  rw [← ParabolicLevelSubgroup.inv_map]; rfl

theorem mem_Km_zero_iff_integral (w : Pl F) (x : GLq F n) :
    localComponentGL w (rationalToAdelicGL₅ F n x) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n 0 ↔ HasIntegralEntriesAt w x.val ∧ HasIntegralEntriesAt w (x⁻¹).val := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero, SymplecticTransfer.mem_integralGLSubgroup]
  simp only [SymplecticTransfer.IsIntegralMatrix₃, HasIntegralEntriesAt, cmp_ent, cmp_inv_ent]

theorem mem_cong_zero_iff_integral {S : Finset (Pl F)} (x : GLq F n) :
    x ∈ WeightedShifting.cong n S (fun _ => 0) ↔ ∀ w ∈ S, HasIntegralEntriesAt w x.val ∧ HasIntegralEntriesAt w (x⁻¹).val := by
  simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply, mem_Km_zero_iff_integral]

theorem mem_parahoric_iff_integral_and_red_eq_zero (w : Pl F) (o : Fin n → ℕ) (x : GLq F n) : localComponentGL w (rationalToAdelicGL₅ F n x) ∈ TameTaylorWilesSystems.Par w o ↔
    (HasIntegralEntriesAt w x.val ∧ HasIntegralEntriesAt w (x⁻¹).val) ∧ ∀ i j, o j < o i → red w (x.val i j) = 0 := by
  rw [ParahoricLevelMembership.mem_par_iff_isParahoricByNorm]
  simp only [ParahoricLevelMembership.IsParahoricByNorm, cmp_ent, cmp_inv_ent, HasIntegralEntriesAt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i j => (h1 i j).1, fun i j => (h1 i j).2⟩, fun i j h => (red_zero_iff w (h1 i j).1).2 (h2 i j h)⟩
  · rintro ⟨⟨h1, h1'⟩, h2⟩
    exact ⟨fun i j => ⟨h1 i j, h1' i j⟩, fun i j h => (red_zero_iff w (h1 i j)).1 (h2 i j h)⟩

theorem exists_chineseRemainder_at_places (S : Finset (Pl F)) (t : Pl F → 𝓞 F) : ∃ y : 𝓞 F, ∀ w ∈ S, y - t w ∈ w.asIdeal := by
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) (fun w : Pl F => w.asIdeal) (fun _ => 1)
    (fun w _ => Ideal.prime_of_isPrime w.ne_bot w.isPrime)
    (fun w _ w' _ h e => h (IsDedekindDomain.HeightOneSpectrum.ext e)) (fun w => t w.1)
  exact ⟨y, fun w hw => by simpa using hy w hw⟩

theorem exists_matrix_chineseRemainder_at_places (S : Finset (Pl F)) (T : Pl F → Matrix (Fin n) (Fin n) (𝓞 F)) (Z : Fin n → Fin n → Prop)
    (hZ : ∀ w ∈ S, ∀ i j, Z i j → T w i j = 0) :
    ∃ G : Matrix (Fin n) (Fin n) (𝓞 F), (∀ w ∈ S, G.map (Ideal.Quotient.mk w.asIdeal) =
      (T w).map (Ideal.Quotient.mk _)) ∧ ∀ i j, Z i j → G i j = 0 := by
  choose y hy using fun i j => exists_chineseRemainder_at_places S (fun w => T w i j)
  refine ⟨Matrix.of fun i j => if Z i j then 0 else y i j, fun w hw => Matrix.ext fun i j => ?_,
    fun i j h => by simp [h]⟩
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · rw [hZ w hw i j h]
  · exact Ideal.Quotient.eq.2 (hy i j w hw)

theorem norm_unit {w : Pl F} {c : 𝓞 F} (h : c ∉ w.asIdeal) : ‖lc w (c : F)‖ = 1 :=
  le_antisymm (lc_int w c) (not_lt.1 fun h' => h ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ c).1 h'))

theorem integral_inv_of_det_not_mem {w : Pl F} (G : Matrix (Fin n) (Fin n) (𝓞 F)) (h : G.det ∉ w.asIdeal) :
    HasIntegralEntriesAt w ((G.map ((↑) : 𝓞 F → F))⁻¹) := fun i j => by
  have e1 : (G.map ((↑) : 𝓞 F → F)).det = ((G.det : 𝓞 F) : F) := (RingHom.map_det (algebraMap (𝓞 F) F) G).symm
  have e2 : (G.map ((↑) : 𝓞 F → F)).adjugate = G.adjugate.map ((↑) : 𝓞 F → F) :=
    (RingHom.map_adjugate (algebraMap (𝓞 F) F) G).symm
  have hu := norm_unit h
  have hi := lc_int w (G.adjugate i j)
  simp only [lc] at hu hi
  rw [Matrix.inv_def, e1, e2, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  simp only [lc, map_mul, norm_mul, map_inv₀, norm_inv, hu, inv_one, one_mul]
  exact hi

theorem exists_gl {S : Finset (Pl F)} {w₀ : Pl F} (hw₀ : w₀ ∈ S) (G : Matrix (Fin n) (Fin n) (𝓞 F))
    (hG : ∀ w ∈ S, G.det ∉ w.asIdeal) :
    ∃ g : GLq F n, g.val = G.map ((↑) : 𝓞 F → F) ∧ g ∈ WeightedShifting.cong n S (fun _ => 0) := by
  have hd : (G.map ((↑) : 𝓞 F → F)).det ≠ 0 := by
    have e1 : (G.map ((↑) : 𝓞 F → F)).det = ((G.det : 𝓞 F) : F) := (RingHom.map_det (algebraMap (𝓞 F) F) G).symm
    rw [e1]
    intro h0
    apply hG w₀ hw₀
    rw [RingOfIntegers.coe_eq_zero_iff.1 h0]; exact zero_mem _
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, rfl, (mem_cong_zero_iff_integral _).2 fun w hw => ⟨hasIntegralEntriesAt_map_coe w G, ?_⟩⟩
  rw [Matrix.coe_units_inv]
  exact integral_inv_of_det_not_mem G (hG w hw)

end IntegralMatrixLifting
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParahoricConjugation
open ReductionAtFinitePlace IntegralMatrixLifting BruhatDecompositionField
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

def Kw (w : Pl F) (x : GLq F n) : Prop := HasIntegralEntriesAt w x.val ∧ HasIntegralEntriesAt w (x⁻¹).val

theorem red_inv_mul {w : Pl F} {x : GLq F n} (hx : Kw w x) : entrywiseReduction w (x⁻¹).val * entrywiseReduction w x.val = 1 := by
  rw [← entrywiseReduction_mul w hx.2 hx.1, Units.inv_mul, entrywiseReduction_one]

theorem kw_mul_of_kw {w : Pl F} {x y : GLq F n} (hx : Kw w x) (hy : Kw w y) : Kw w (x * y) :=
  ⟨by rw [Units.val_mul]; exact hasIntegralEntriesAt_mul w hx.1 hy.1, by rw [mul_inv_rev, Units.val_mul]; exact hasIntegralEntriesAt_mul w hy.2 hx.2⟩

theorem kw_inv_of_kw {w : Pl F} {x : GLq F n} (hx : Kw w x) : Kw w x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem entrywiseReduction_inv_of_eq_permMatrix {w : Pl F} {g : GLq F n} {π : Equiv.Perm (Fin n)} (hg : Kw w g) (hπ : entrywiseReduction w g.val = PermutationMatrixOf π) :
    entrywiseReduction w (g⁻¹).val = PermutationMatrixOf π.symm := by
  have h := red_inv_mul hg
  rw [hπ] at h
  calc entrywiseReduction w (g⁻¹).val = entrywiseReduction w (g⁻¹).val * (PermutationMatrixOf π * PermutationMatrixOf π.symm) := by
        rw [permutationMatrixOf_mul_permutationMatrixOf, ← Equiv.Perm.inv_def, mul_inv_cancel, pm_one, Matrix.mul_one]
    _ = (entrywiseReduction w (g⁻¹).val * PermutationMatrixOf π) * PermutationMatrixOf π.symm := (Matrix.mul_assoc _ _ _).symm
    _ = PermutationMatrixOf π.symm := by rw [h, Matrix.one_mul]

theorem red_conj {w : Pl F} {g y : GLq F n} {π : Equiv.Perm (Fin n)} (hg : Kw w g) (hπ : entrywiseReduction w g.val = PermutationMatrixOf π)
    (hy : Kw w y) : entrywiseReduction w (g * y * g⁻¹).val = (entrywiseReduction w y.val).submatrix π.symm π.symm := by
  rw [Units.val_mul, Units.val_mul, entrywiseReduction_mul w (hasIntegralEntriesAt_mul w hg.1 hy.1) hg.2, entrywiseReduction_mul w hg.1 hy.1, hπ,
    entrywiseReduction_inv_of_eq_permMatrix hg hπ, permutationMatrixOf_mul_eq_submatrix, mul_permutationMatrixOf_eq_submatrix]
  rfl

theorem par_rel {w : Pl F} {o o' : Fin n → ℕ} {π : Equiv.Perm (Fin n)} (h : ∀ i j, o' j < o' i ↔ o (π j) < o (π i))
    (y : GLq F n) : localComponentGL w (rationalToAdelicGL₅ F n y) ∈ TameTaylorWilesSystems.Par w o' ↔ localComponentGL w (rationalToAdelicGL₅ F n y) ∈ TameTaylorWilesSystems.Par w (o ∘ π) := by
  rw [mem_parahoric_iff_integral_and_red_eq_zero, mem_parahoric_iff_integral_and_red_eq_zero]; simp only [Function.comp_apply, h]

theorem par_conj {w : Pl F} {o : Fin n → ℕ} {g y : GLq F n} {π : Equiv.Perm (Fin n)} (hg : Kw w g)
    (hπ : entrywiseReduction w g.val = PermutationMatrixOf π) (hy : Kw w y) :
    localComponentGL w (rationalToAdelicGL₅ F n (g * y * g⁻¹)) ∈ TameTaylorWilesSystems.Par w o ↔ localComponentGL w (rationalToAdelicGL₅ F n y) ∈ TameTaylorWilesSystems.Par w (o ∘ π) := by
  rw [mem_parahoric_iff_integral_and_red_eq_zero, mem_parahoric_iff_integral_and_red_eq_zero]
  have hc : Kw w (g * y * g⁻¹) := kw_mul_of_kw (kw_mul_of_kw hg hy) (kw_inv_of_kw hg)
  refine ⟨fun h => ⟨⟨hy.1, hy.2⟩, fun i j hij => ?_⟩, fun h => ⟨⟨hc.1, hc.2⟩, fun i j hij => ?_⟩⟩
  · have h2 := h.2 (π i) (π j) hij
    have e := congrFun (congrFun (red_conj hg hπ hy) (π i)) (π j)
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at e
    rw [e] at h2; exact h2
  · have e := congrFun (congrFun (red_conj hg hπ hy) i) j
    simp only [Matrix.map_apply, Matrix.submatrix_apply] at e
    rw [e]
    apply h.2
    simpa using hij

theorem lev_conj {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F} {o o' : Pl F → Fin n → ℕ} {g : GLq F n}
    (hS : a ∈ S ∧ cP a ∈ S) (hg : g ∈ WeightedShifting.cong n S (fun _ => 0))
    (hπ : ∀ w, w = a ∨ w = cP a → ∃ π : Equiv.Perm (Fin n), entrywiseReduction w g.val = PermutationMatrixOf π ∧
      ∀ i j, o' w j < o' w i ↔ o w (π j) < o w (π i))
    (y : GLq F n) : y ∈ lev n S m a o' ↔ g * y * g⁻¹ ∈ lev n S m a o := by
  have hgS := (mem_cong_zero_iff_integral g).1 hg
  have hkm : ∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F n g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n 0 := fun w hw => (mem_Km_zero_iff_integral w g).2 (hgS w hw)
  have hS' : (∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F n y) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)) ↔
      ∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F n (g * y * g⁻¹)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w) := by
    refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
    · simpa [map_mul, map_inv] using WeightedShifting.SubspaceStabiliserConj.conj_mem_principalCongruence_of_level_zero (hkm w hw) (h w hw)
    · have := WeightedShifting.SubspaceStabiliserConj.conj_mem_principalCongruence_of_level_zero (inv_mem (hkm w hw)) (h w hw)
      simpa [map_mul, map_inv, mul_assoc] using this
  have hwS : ∀ w, w = a ∨ w = cP a → w ∈ S := fun w hw => hw.elim (fun e => e ▸ hS.1) (fun e => e ▸ hS.2)
  rw [ParahoricLevelNormality.mem_lev, ParahoricLevelNormality.mem_lev]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hS'.1 h1, fun w hw => ?_⟩
    obtain ⟨π, hr, hrel⟩ := hπ w hw
    have hy : Kw w y := (mem_Km_zero_iff_integral w y).1 (ParahoricLevelNormality.Km_antitone (Nat.zero_le _) (h1 w (hwS w hw)))
    exact (par_conj (hgS w (hwS w hw)) hr hy).2 ((par_rel hrel y).1 (h2 w hw))
  · rintro ⟨h1, h2⟩
    have h1' := hS'.2 h1
    refine ⟨h1', fun w hw => ?_⟩
    obtain ⟨π, hr, hrel⟩ := hπ w hw
    have hy : Kw w y := (mem_Km_zero_iff_integral w y).1 (ParahoricLevelNormality.Km_antitone (Nat.zero_le _) (h1' w (hwS w hw)))
    exact (par_rel hrel y).2 ((par_conj (hgS w (hwS w hw)) hr hy).1 (h2 w hw))

end ParahoricConjugation
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace BruhatLifting
open ReductionAtFinitePlace IntegralMatrixLifting BruhatDecompositionField ParahoricConjugation
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

theorem not_mem_of_unit {w : Pl F} {d : 𝓞 F} (h : IsUnit (Ideal.Quotient.mk w.asIdeal d)) : d ∉ w.asIdeal :=
  fun hd => by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hd, isUnit_zero_iff] at h
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_one]; exact h.symm)))

def lft {w : Pl F} (Z : Fin n → Fin n → Prop) (M : Matrix (Fin n) (Fin n) (𝓞 F ⧸ w.asIdeal)) :
    Matrix (Fin n) (Fin n) (𝓞 F) := Matrix.of fun i j => if Z i j then 0 else Quotient.out (M i j)

theorem lft_map_quotient_mk {w : Pl F} (Z : Fin n → Fin n → Prop) (M : Matrix (Fin n) (Fin n) (𝓞 F ⧸ w.asIdeal))
    (hM : ∀ i j, Z i j → M i j = 0) : (lft Z M).map (Ideal.Quotient.mk _) = M := by
  ext i j
  simp only [lft, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · rw [map_zero, hM i j h]
  · exact Ideal.Quotient.mk_out _

theorem unit_det_of {w : Pl F} {M : Matrix (Fin n) (Fin n) (𝓞 F ⧸ w.asIdeal)} {G : Matrix (Fin n) (Fin n) (𝓞 F)}
    (hG : G.map (Ideal.Quotient.mk w.asIdeal) = M) (hM : IsUnit M.det) : G.det ∉ w.asIdeal := by
  refine not_mem_of_unit ?_
  rw [RingHom.map_det]; change IsUnit (G.map (Ideal.Quotient.mk w.asIdeal)).det; rw [hG]; exact hM

theorem exists_red {S : Finset (Pl F)} {a : Pl F} (ha : a ∈ S) (hc : cP a ∈ S) (hne : cP a ≠ a)
    (Z : Fin n → Fin n → Prop) (hZ : ∀ i j, Z i j → i ≠ j)
    (A : Matrix (Fin n) (Fin n) (𝓞 F ⧸ a.asIdeal)) (C : Matrix (Fin n) (Fin n) (𝓞 F ⧸ (cP a).asIdeal))
    (hA : IsUnit A.det) (hC : IsUnit C.det) (hA0 : ∀ i j, Z i j → A i j = 0) (hC0 : ∀ i j, Z i j → C i j = 0) :
    ∃ g : GLq F n, g ∈ WeightedShifting.cong n S (fun _ => 0) ∧ entrywiseReduction a g.val = A ∧ entrywiseReduction (cP a) g.val = C ∧
      ∀ i j, Z i j → g.val i j = 0 := by
  set T : Pl F → Matrix (Fin n) (Fin n) (𝓞 F) := fun w => if w = a then lft Z A else if w = cP a then lft Z C else 1
  have hTa : T a = lft Z A := if_pos rfl
  have hTc : T (cP a) = lft Z C := by simp only [T, if_neg hne]; rfl
  have hT1 : ∀ w, w ≠ a → w ≠ cP a → T w = 1 := fun w h1 h2 => by simp only [T, if_neg h1, if_neg h2]
  obtain ⟨G, hG, hGZ⟩ := exists_matrix_chineseRemainder_at_places S T Z (fun w hw i j hij => by
    by_cases h1 : w = a
    · subst h1; rw [hTa]; simp [lft, hij]
    by_cases h2 : w = cP a
    · subst h2; rw [hTc]; simp [lft, hij]
    rw [hT1 w h1 h2, Matrix.one_apply_ne (hZ i j hij)])
  have hGa : G.map (Ideal.Quotient.mk a.asIdeal) = A := by rw [hG a ha, hTa, lft_map_quotient_mk Z A hA0]
  have hGc : G.map (Ideal.Quotient.mk (cP a).asIdeal) = C := by rw [hG _ hc, hTc, lft_map_quotient_mk Z C hC0]
  have hdet : ∀ w ∈ S, G.det ∉ w.asIdeal := fun w hw => by
    by_cases h1 : w = a
    · subst h1; exact unit_det_of hGa hA
    by_cases h2 : w = cP a
    · subst h2; exact unit_det_of hGc hC
    refine unit_det_of (hG w hw) ?_
    rw [hT1 w h1 h2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]; exact isUnit_one
  obtain ⟨g, hgv, hg⟩ := exists_gl ha G hdet
  refine ⟨g, hg, ?_, ?_, fun i j h => ?_⟩
  · rw [hgv, entrywiseReduction_map_coe, hGa]
  · rw [hgv, entrywiseReduction_map_coe, hGc]
  · rw [hgv, Matrix.map_apply, hGZ i j h]; rfl

theorem permMatrix_map_quotient_mk {w : Pl F} (π : Equiv.Perm (Fin n)) :
    (PermutationMatrixOf π : Mx (𝓞 F) n).map (Ideal.Quotient.mk w.asIdeal) = PermutationMatrixOf π := by
  ext i j; simp only [PermutationMatrixOf, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp

theorem isUnit_det_permMatrix {R : Type} [CommRing R] (π : Equiv.Perm (Fin n)) : IsUnit (PermutationMatrixOf π : Mx R n).det := by
  refine IsUnit.of_mul_eq_one (PermutationMatrixOf π⁻¹ : Mx R n).det ?_
  rw [← Matrix.det_mul, permutationMatrixOf_mul_permutationMatrixOf, mul_inv_cancel, pm_one, Matrix.det_one]

theorem exists_reduction_eq_permMatrix_pair {S : Finset (Pl F)} {a : Pl F} (ha : a ∈ S) (hc : cP a ∈ S) (hne : cP a ≠ a)
    (πa πc : Equiv.Perm (Fin n)) : ∃ g : GLq F n, g ∈ WeightedShifting.cong n S (fun _ => 0) ∧ entrywiseReduction a g.val = PermutationMatrixOf πa ∧
      entrywiseReduction (cP a) g.val = PermutationMatrixOf πc := by
  obtain ⟨g, hg, h1, h2, -⟩ := exists_red ha hc hne (fun _ _ => False) (fun _ _ h => h.elim) (PermutationMatrixOf πa) (PermutationMatrixOf πc)
    (isUnit_det_permMatrix πa) (isUnit_det_permMatrix πc) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
  exact ⟨g, hg, h1, h2⟩

theorem red_mul_inv {w : Pl F} {x : GLq F n} (hx : Kw w x) : entrywiseReduction w x.val * entrywiseReduction w (x⁻¹).val = 1 := by
  rw [← entrywiseReduction_mul w hx.1 hx.2, Units.mul_inv, entrywiseReduction_one]

theorem exists_cmpGL_mem_par_of_reduction (w : Pl F) {g₀ : GLq F n} (h₀ : Kw w g₀) (o : Fin n → ℕ) :
    ∃ (π : Equiv.Perm (Fin n)) (qb : Matrix (Fin n) (Fin n) (𝓞 F ⧸ w.asIdeal)), (∀ i j, j < i → qb i j = 0) ∧
      IsUnit qb.det ∧ ∀ q gπ : GLq F n, Kw w q → Kw w gπ → entrywiseReduction w q.val = qb → entrywiseReduction w gπ.val = PermutationMatrixOf π →
        localComponentGL w (rationalToAdelicGL₅ F n (g₀ * q⁻¹ * gπ⁻¹)) ∈ TameTaylorWilesSystems.Par w o := by
  have := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hM : IsUnit (entrywiseReduction w g₀.val).det :=
    IsUnit.of_mul_eq_one_right _ (by rw [← Matrix.det_mul, red_inv_mul h₀, Matrix.det_one])
  obtain ⟨π, b, qb, hb, hqb, hqu, he⟩ := bruhatB o (entrywiseReduction w g₀.val) hM
  refine ⟨π, qb, fun i j h => hqb h, hqu, fun q gπ hq hg hrq hrg => ?_⟩
  have hi : Kw w (g₀ * q⁻¹ * gπ⁻¹) := kw_mul_of_kw (kw_mul_of_kw h₀ (kw_inv_of_kw hq)) (kw_inv_of_kw hg)
  have hr : entrywiseReduction w (g₀ * q⁻¹ * gπ⁻¹).val = b := by
    have hq' := red_mul_inv hq
    rw [hrq] at hq'
    rw [Units.val_mul, Units.val_mul, entrywiseReduction_mul w (hasIntegralEntriesAt_mul w h₀.1 hq.2) hg.2, entrywiseReduction_mul w h₀.1 hq.2, he,
      entrywiseReduction_inv_of_eq_permMatrix hg hrg, Matrix.mul_assoc (b * PermutationMatrixOf π), hq', Matrix.mul_one, Matrix.mul_assoc, permutationMatrixOf_mul_permutationMatrixOf,
      ← Equiv.Perm.inv_def, mul_inv_cancel, pm_one, Matrix.mul_one]
  rw [mem_parahoric_iff_integral_and_red_eq_zero]
  refine ⟨⟨hi.1, hi.2⟩, fun i j hij => ?_⟩
  have := congrFun (congrFun hr i) j
  simp only [Matrix.map_apply] at this
  rw [this]; exact hb i j hij

theorem exists_bruhat_decomposition_level {S : Finset (Pl F)} {a : Pl F} (ha : a ∈ S) (hc : cP a ∈ S) (hne : cP a ≠ a)
    {g₀ : GLq F n} (h₀ : g₀ ∈ WeightedShifting.cong n S (fun _ => 0)) (o : Pl F → Fin n → ℕ) :
    ∃ (πa πc : Equiv.Perm (Fin n)) (q : GLq F n), q ∈ WeightedShifting.cong n S (fun _ => 0) ∧ q.val.BlockTriangular id ∧
      ∀ gπ : GLq F n, gπ ∈ WeightedShifting.cong n S (fun _ => 0) → entrywiseReduction a gπ.val = PermutationMatrixOf πa → entrywiseReduction (cP a) gπ.val = PermutationMatrixOf πc →
        g₀ * q⁻¹ * gπ⁻¹ ∈ lev n S (fun _ => 0) a o := by
  have hK := (mem_cong_zero_iff_integral g₀).1 h₀
  obtain ⟨πa, qa, hqa, hua, ha'⟩ := exists_cmpGL_mem_par_of_reduction a (hK a ha) (o a)
  obtain ⟨πc, qc, hqc, huc, hc'⟩ := exists_cmpGL_mem_par_of_reduction (cP a) (hK _ hc) (o (cP a))
  obtain ⟨q, hq, hra, hrc, hz⟩ := exists_red ha hc hne (fun i j => j < i) (fun i j h => ne_of_gt h) qa qc hua huc
    hqa hqc
  refine ⟨πa, πc, q, hq, fun i j h => hz i j h, fun gπ hg hga hgc => ?_⟩
  have hgK := (mem_cong_zero_iff_integral gπ).1 hg
  have hqK := (mem_cong_zero_iff_integral q).1 hq
  rw [ParahoricLevelNormality.mem_lev]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have : g₀ * q⁻¹ * gπ⁻¹ ∈ WeightedShifting.cong n S (fun _ => 0) := mul_mem (mul_mem h₀ (inv_mem hq)) (inv_mem hg)
    exact (mem_Km_zero_iff_integral w _).2 ((mem_cong_zero_iff_integral _).1 this w hw)
  · rcases hw with h | h
    · rw [h]; exact ha' q gπ (hqK _ ha) (hgK _ ha) hra hga
    · rw [h]; exact hc' q gπ (hqK _ hc) (hgK _ hc) hrc hgc

end BruhatLifting
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ConjugationEquivalence
open ReductionAtFinitePlace IntegralMatrixLifting BruhatDecompositionField ParahoricConjugation BruhatLifting ConjugateAlgebraicity
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ}

def cjE {G : Type} [Group G] (H K : Subgroup G) (g : G) (h : ∀ y, y ∈ H ↔ g * y * g⁻¹ ∈ K) : H ≃* K where
  toFun y := ⟨g * y.1 * g⁻¹, (h y.1).1 y.2⟩
  invFun z := ⟨g⁻¹ * z.1 * g, (h _).2 (by rw [show g * (g⁻¹ * z.1 * g) * g⁻¹ = z.1 by group]; exact z.2)⟩
  left_inv y := Subtype.ext (by simp only; group)
  right_inv z := Subtype.ext (by simp only; group)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem cjE_val {G : Type} [Group G] (H K : Subgroup G) (g : G) (h : ∀ y, y ∈ H ↔ g * y * g⁻¹ ∈ K) (y : H) :
    ((cjE H K g h y : K) : G) = g * y.1 * g⁻¹ := rfl

theorem cjE_symm_val {G : Type} [Group G] (H K : Subgroup G) (g : G) (h : ∀ y, y ∈ H ↔ g * y * g⁻¹ ∈ K) (z : K) :
    (((cjE H K g h).symm z : H) : G) = g⁻¹ * z.1 * g := rfl

theorem exists_rel (o o' : Fin n → ℕ)
    (h : ((∀ i, o i = 0) ∧ ∀ i, o' i = 0) ∨ (Function.Injective o ∧ Function.Injective o')) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, o' j < o' i ↔ o (π j) < o (π i) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨1, fun i j => by simp [h1, h2]⟩
  · have s1 : StrictMono (o ∘ Tuple.sort o) :=
      (Tuple.monotone_sort o).strictMono_of_injective (h1.comp (Tuple.sort o).injective)
    have s2 : StrictMono (o' ∘ Tuple.sort o') :=
      (Tuple.monotone_sort o').strictMono_of_injective (h2.comp (Tuple.sort o').injective)
    refine ⟨Tuple.sort o * (Tuple.sort o').symm, fun i j => ?_⟩
    have e1 := s1.lt_iff_lt (a := (Tuple.sort o').symm j) (b := (Tuple.sort o').symm i)
    have e2 := s2.lt_iff_lt (a := (Tuple.sort o').symm j) (b := (Tuple.sort o').symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at e1 e2
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e1, e2]

theorem exists_perm_order_iff_of_levO {s : Prop} {a : Pl F} {o o' : Pl F → Fin n → ℕ} (h : IsLevelOrder s a o) (h' : IsLevelOrder s a o') {w : Pl F}
    (hw : w = a ∨ w = cP a) : ∃ π : Equiv.Perm (Fin n), ∀ i j, o' w j < o' w i ↔ o w (π j) < o w (π i) := by
  by_cases hs : s
  · exact exists_rel _ _ (Or.inl ⟨(h w hw).1 hs, (h' w hw).1 hs⟩)
  · exact exists_rel _ _ (Or.inr ⟨(h w hw).2 hs, (h' w hw).2 hs⟩)

theorem mRep_eq {Γ₁ Γ₂ δ : Type} [Group Γ₁] [Group Γ₂] [Fintype δ] [DecidableEq δ] (k : ℕ)
    (V₁ : Γ₁ →* Matrix δ δ (Ol p)) (V₂ : Γ₂ →* Matrix δ δ (Ol p)) {γ₁ : Γ₁} {γ₂ : Γ₂} (h : V₁ γ₁ = V₂ γ₂) :
    mRep p k V₁ γ₁ = mRep p k V₂ γ₂ := by
  show (Matrix.toLin' ((V₁ γ₁).map (algebraMap (Ol p) (WeightedShifting.Ok p k)))).restrictScalars (Ol p) =
    (Matrix.toLin' ((V₂ γ₂).map (algebraMap (Ol p) (WeightedShifting.Ok p k)))).restrictScalars (Ol p)
  rw [h]

theorem part1 {s : Prop} {S : Finset (Pl F)} {a : Pl F} (ι : Ql p ≃+* ℂ) (ha : a ∈ S) (hc : cP a ∈ S)
    (hne : cP a ≠ a) (o : Pl F → Fin n → ℕ) {δ : Type} [Fintype δ] [DecidableEq δ]
    (W : maximalLevel n S a o →* Matrix δ δ (Ol p)) (hO : IsLevelOrder s a o) (hW : IsAlgebraicLatticeAt ι a W) (o' : Pl F → Fin n → ℕ)
    (hO' : IsLevelOrder s a o') : ∃ W' : maximalLevel n S a o' →* Matrix δ δ (Ol p), IsAlgebraicLatticeAt ι a W' ∧
      ∀ m (h : lev n S m a o ≤ maximalLevel n S a o) (h' : lev n S m a o' ≤ maximalLevel n S a o')
        (A : (WeightedShifting.hyperspecialAwayLevel p n S).Act (WeightedShifting.HeckeRingGLAwayS p n S)) k q (I : Ideal (WeightedShifting.HeckeRingGLAwayS p n S)), m a = 0 → m (cP a) = 0 →
        WeightedShifting.Kills I (TorsionLatticeCohomology A h' W' k q) → WeightedShifting.Kills I (TorsionLatticeCohomology A h W k q) := by
  obtain ⟨πa, hπa⟩ := exists_perm_order_iff_of_levO hO hO' (Or.inl rfl)
  obtain ⟨πc, hπc⟩ := exists_perm_order_iff_of_levO hO hO' (Or.inr rfl)
  obtain ⟨g, hg, hga, hgc⟩ := exists_reduction_eq_permMatrix_pair ha hc hne πa πc
  have hrel : ∀ w, w = a ∨ w = cP a → ∃ π : Equiv.Perm (Fin n), entrywiseReduction w g.val = PermutationMatrixOf π ∧
      ∀ i j, o' w j < o' w i ↔ o w (π j) < o w (π i) := by
    rintro w (rfl | rfl)
    · exact ⟨πa, hga, hπa⟩
    · exact ⟨πc, hgc, hπc⟩
  have hL : ∀ m y, y ∈ lev n S m a o' ↔ g * y * g⁻¹ ∈ lev n S m a o := fun m y => lev_conj ⟨ha, hc⟩ hg hrel y
  let E0 := cjE (maximalLevel n S a o') (maximalLevel n S a o) g (hL _)
  refine ⟨W.comp E0.toMonoidHom, alg1_comp_conj ι W hW g _ (fun y => rfl), fun m h h' A k q I _ _ hk => ?_⟩
  let Em := (cjE (lev n S m a o') (lev n S m a o) g (hL m)).symm
  refine kills_conj A _ _ Em (rationalToAdelicGL₅ F n g) (fun γ => ?_) _ _ (LinearEquiv.refl _ _) (fun γ x => ?_) q I hk
  · show rationalToAdelicGL₅ F n (g⁻¹ * γ.1 * g) = _
    simp only [map_mul, map_inv, MonoidHom.comp_apply, Subgroup.coe_subtype]
  · rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply]
    have e : (W.comp (Subgroup.inclusion h)) γ = ((W.comp E0.toMonoidHom).comp (Subgroup.inclusion h')) (Em γ) := by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      congr 1
      apply Subtype.ext
      rw [Subgroup.coe_inclusion, cjE_val, Subgroup.coe_inclusion, cjE_symm_val]
      group
    exact LinearMap.congr_fun (mRep_eq k _ _ e) x

end ConjugationEquivalence
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace FlagConjugationStep
open ReductionAtFinitePlace IntegralMatrixLifting BruhatDecompositionField ParahoricConjugation BruhatLifting ConjugateAlgebraicity ConjugationEquivalence
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ}



section gen
variable {S T 𝒢 Γ₀ Γ₁' Γ₁ Γ₂ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ₀] [Group Γ₁']
  [Group Γ₁] [Group Γ₂] [AddCommGroup N] [Module S N] {L : Level S 𝒢}

theorem kills_groupCohomology_res_res (a : L.Act T) (ρ : Representation S Γ₀ N) (ι : Γ₀ →* 𝒢) (φ₁ : Γ₁' →* Γ₀) (φ₂ : Γ₁ →* Γ₁')
    (ι₂ : Γ₂ →* 𝒢) (e : Γ₁ ≃* Γ₂) (G : 𝒢) (he : ∀ γ, ι₂ (e γ) = G⁻¹ * ι (φ₁ (φ₂ γ)) * G)
    (ρ₂ : Representation S Γ₂ N) (uf ug : N →ₗ[S] N) (h₁ : uf ∘ₗ ug = LinearMap.id) (h₂ : ug ∘ₗ uf = LinearMap.id)
    (hu : ∀ γ x, uf (ρ (φ₁ (φ₂ γ)) x) = ρ₂ (e γ) (uf x)) (q : ℕ)
    (I : Ideal T) (h : WeightedShifting.Kills I (groupCohomology (AutomorphicCohomology.coefficientModule a ρ₂ ι₂) q)) :
    WeightedShifting.Kills I (groupCohomology (Rep.res φ₂ (Rep.res φ₁ (AutomorphicCohomology.coefficientModule a ρ ι))) q) := by
  refine WeightedShifting.FlagAnnihilatorTransport.kills_of_equiv (groupCohomology.mapIso (A := AutomorphicCohomology.coefficientModule a ρ₂ ι₂)
    (B := Rep.res φ₂ (Rep.res φ₁ (AutomorphicCohomology.coefficientModule a ρ ι))) e (trE a G (LinearEquiv.ofLinearMap uf ug h₁ h₂)) ?_ q).toLinearEquiv h
  intro γ
  refine LinearMap.ext fun (f : ArithmeticGroupCohomology.Fn a N) => ArithmeticGroupCohomology.Fn.ext (T := T) (a := a) (N := N) fun y => ?_
  show uf (ρ (φ₁ (φ₂ γ)) (f.val ((ι (φ₁ (φ₂ γ)))⁻¹ * ((G⁻¹)⁻¹ * y)))) =
    ρ₂ (e γ) (uf (f.val ((G⁻¹)⁻¹ * ((ι₂ (e γ))⁻¹ * y))))
  rw [hu, he]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

theorem rep_conj {G V : Type} [Group G] [AddCommGroup V] [Module S V] (ρ : Representation S G V) (j x : G) (v : V) :
    ρ j⁻¹ (ρ x v) = ρ (j⁻¹ * x * j) (ρ j⁻¹ v) := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← Module.End.mul_apply (ρ j), ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply]

end gen

theorem flag_step {S : Finset (Pl F)} {a : Pl F} {o o' : Pl F → Fin n → ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
    (W : maximalLevel n S a o →* Matrix δ δ (Ol p)) (gπ ii H : GLq F n)
    (hL : ∀ m y, y ∈ lev n S m a o' ↔ gπ * y * gπ⁻¹ ∈ lev n S m a o)
    (hii : ii ∈ maximalLevel n S a o) (hH : H = ii * gπ) (m : Pl F → ℕ) (Γ : Subgroup (GLq F n)) (h : Γ ≤ maximalLevel n S a o)
    (A : (WeightedShifting.hyperspecialAwayLevel p n S).Act (WeightedShifting.HeckeRingGLAwayS p n S)) (k q : ℕ) (Fl : Finset (Submodule F (Fin n → F)))
    (hΓ : lev n S m a o ≤ Γ) (hne : Fl.Nonempty) (hprop : ∀ U ∈ Fl, U ≠ ⊤ ∧ U ≠ ⊥)
    (hFl : ∀ U ∈ Fl, U = (WeightedShifting.stdSub F n (Module.finrank F U)).map (Matrix.toLin' H.val)) :
    ∃ σ : Finset ℕ, σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < n) ∧
      ∀ (h' : lev n S m a o' ⊓ AutomorphicCohomology.standardParabolic F n σ ≤ maximalLevel n S a o') (I : Ideal (WeightedShifting.HeckeRingGLAwayS p n S)),
        (∀ j ≤ q, WeightedShifting.Kills I (TorsionLatticeCohomology A h' (W.comp (cjE (maximalLevel n S a o') (maximalLevel n S a o) gπ (hL _)).toMonoidHom) k j)) →
        WeightedShifting.Kills (I ^ (q + 1)) (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
          (AutomorphicCohomology.coefficientModule A (mRep p k (W.comp (Subgroup.inclusion h))) ((rationalToAdelicGL₅ F n).comp Γ.subtype))) q) := by
  classical
  refine ⟨Fl.image (fun U : Submodule F (Fin n → F) => Module.finrank F U), hne.image _, fun j hj => ?_,
    fun h' I hI => ?_⟩
  · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hj
    refine ⟨Nat.pos_of_ne_zero fun e => (hprop U hU).2 (Submodule.finrank_eq_zero.1 e), ?_⟩
    have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 (hprop U hU).1)
    rwa [finrank_top, Module.finrank_fin_fun] at this
  set σ := Fl.image (fun U : Submodule F (Fin n → F) => Module.finrank F U) with hσ
  set Γ' := IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl with hΓ'
  set N : Subgroup Γ' := (lev n S m a o).comap (Γ.subtype.comp Γ'.subtype) with hNdef
  set P := lev n S m a o' ⊓ AutomorphicCohomology.standardParabolic F n σ with hP
  have hNn : N.Normal := ⟨fun x hx γ => ParahoricLevelNormality.lev_normal (h γ.1.2) hx⟩
  have hstab : ∀ x : GL (Fin n) F, (∀ U ∈ Fl, ∀ v, x.val *ᵥ v ∈ U ↔ v ∈ U) ↔ H⁻¹ * x * H ∈ AutomorphicCohomology.standardParabolic F n σ := by
    intro x
    simp only [hσ, AutomorphicCohomology.standardParabolic, Subgroup.mem_iInf, Finset.mem_image, forall_exists_index, and_imp]
    constructor
    · rintro hx j U hU rfl
      refine (WeightedShifting.SubspaceStabiliserConj.mem_parabolic_iff_mulVec_mem_stdSub _ _).2 ((WeightedShifting.SubspaceStabiliserConj.stab_conj _ H x).1 ?_)
      rw [← hFl U hU]; exact hx U hU
    · intro hx U hU v
      have := (WeightedShifting.SubspaceStabiliserConj.stab_conj _ H x).2 ((WeightedShifting.SubspaceStabiliserConj.mem_parabolic_iff_mulVec_mem_stdSub _ _).1 (hx _ U hU rfl))
      rw [← hFl U hU] at this; exact this v
  have hlev1 : ∀ z ∈ lev n S m a o, H⁻¹ * z * H ∈ lev n S m a o' := fun z hz => by
    rw [hL, show gπ * (H⁻¹ * z * H) * gπ⁻¹ = ii⁻¹ * z * ii⁻¹⁻¹ by rw [hH]; group]
    exact ParahoricLevelNormality.lev_normal (inv_mem hii) hz
  have hlev2 : ∀ y ∈ lev n S m a o', H * y * H⁻¹ ∈ lev n S m a o := fun y hy => by
    rw [show H * y * H⁻¹ = ii * (gπ * y * gπ⁻¹) * ii⁻¹ by rw [hH]; group]
    exact ParahoricLevelNormality.lev_normal hii ((hL m y).1 hy)
  have h1 : ∀ x : N, H⁻¹ * x.1.1.1 * H ∈ P := fun x => ⟨hlev1 _ x.2, (hstab _).1 fun U hU v => x.1.2 U hU v⟩
  have h2a : ∀ y : P, H * y.1 * H⁻¹ ∈ Γ := fun y => hΓ (hlev2 _ y.2.1)
  have h2b : ∀ y : P, (⟨_, h2a y⟩ : Γ) ∈ Γ' := fun y U hU v => by
    have := (hstab (H * y.1 * H⁻¹)).2 (by rw [show H⁻¹ * (H * y.1 * H⁻¹) * H = y.1 by group]; exact y.2.2)
    exact this U hU v
  have h2c : ∀ y : P, (⟨⟨_, h2a y⟩, h2b y⟩ : Γ') ∈ N := fun y => hlev2 _ y.2.1
  refine WeightedShifting.nilI_holds (WeightedShifting.HeckeRingGLAwayS p n S) Γ' N _ I q (fun b hb => ?_)
  let iiL : maximalLevel n S a o := ⟨ii, hii⟩
  refine kills_groupCohomology_res_res A _ _ _ _ _ (WeightedShifting.FlagAnnihilatorTransport.nestedSubgroupConjEquiv N P H h1 h2a h2b h2c) (rationalToAdelicGL₅ F n H) (fun γ => ?_) _ (mRep p k W iiL⁻¹)
    (mRep p k W iiL) (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl) (fun γ x => ?_) b I (hI b hb)
  · rw [MonoidHom.comp_apply, Subgroup.coe_subtype, WeightedShifting.FlagAnnihilatorTransport.nestedSubgroupConjEquiv_val]
    simp only [map_mul, map_inv, MonoidHom.comp_apply, Subgroup.coe_subtype]
  · have e1 := MonoidHom.comp_apply W (Subgroup.inclusion h) (Γ'.subtype (N.subtype γ))
    have e2 : ((W.comp (cjE (maximalLevel n S a o') (maximalLevel n S a o) gπ (hL _)).toMonoidHom).comp (Subgroup.inclusion h'))
        (WeightedShifting.FlagAnnihilatorTransport.nestedSubgroupConjEquiv N P H h1 h2a h2b h2c γ) = W (iiL⁻¹ * Subgroup.inclusion h (Γ'.subtype (N.subtype γ)) * iiL) := by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      congr 1
      apply Subtype.ext
      rw [cjE_val, Subgroup.coe_inclusion, WeightedShifting.FlagAnnihilatorTransport.nestedSubgroupConjEquiv_val]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion, Subgroup.coe_subtype, iiL, hH]
      group
    rw [ConjugationEquivalence.mRep_eq k _ W e1, ConjugationEquivalence.mRep_eq k _ W e2]
    exact rep_conj (mRep p k W) iiL _ x

end FlagConjugationStep
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace FlagLevelComparison
open ReductionAtFinitePlace IntegralMatrixLifting BruhatDecompositionField ParahoricConjugation BruhatLifting ConjugateAlgebraicity ConjugationEquivalence FlagConjugationStep
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

def oP (a : Pl F) (o : Pl F → Fin n → ℕ) (πa πc : Equiv.Perm (Fin n)) : Pl F → Fin n → ℕ :=
  fun w => if w = a then o a ∘ πa else if w = cP a then o (cP a) ∘ πc else o w

theorem oP_apply_self (a : Pl F) (o : Pl F → Fin n → ℕ) (πa πc : Equiv.Perm (Fin n)) : oP a o πa πc a = o a ∘ πa :=
  if_pos rfl

theorem oP_apply_conjugatePlace {a : Pl F} (hne : cP a ≠ a) (o : Pl F → Fin n → ℕ) (πa πc : Equiv.Perm (Fin n)) :
    oP a o πa πc (cP a) = o (cP a) ∘ πc := by
  simp only [oP, if_neg hne]; rfl

theorem levO_oP {s : Prop} {a : Pl F} {o : Pl F → Fin n → ℕ} (hne : cP a ≠ a) (h : IsLevelOrder s a o)
    (πa πc : Equiv.Perm (Fin n)) : IsLevelOrder s a (oP a o πa πc) := by
  intro w hw
  have key : ∀ π : Equiv.Perm (Fin n), (s → ∀ i, (o w ∘ π) i = 0) ∧ (¬ s → Function.Injective (o w ∘ π)) :=
    fun π => ⟨fun hs i => (h w hw).1 hs (π i), fun hs => ((h w hw).2 hs).comp π.injective⟩
  rcases hw with e | e
  · rw [e, oP_apply_self]; rw [e] at key; exact key πa
  · rw [e, oP_apply_conjugatePlace hne]; rw [e] at key; exact key πc

theorem exists_perm_reduction_and_oP_lt_iff {a : Pl F} (hne : cP a ≠ a) (o : Pl F → Fin n → ℕ) (g : GLq F n) (πa πc : Equiv.Perm (Fin n))
    (hga : entrywiseReduction a g.val = PermutationMatrixOf πa) (hgc : entrywiseReduction (cP a) g.val = PermutationMatrixOf πc) :
    ∀ w, w = a ∨ w = cP a → ∃ π : Equiv.Perm (Fin n), entrywiseReduction w g.val = PermutationMatrixOf π ∧
      ∀ i j, oP a o πa πc w j < oP a o πa πc w i ↔ o w (π j) < o w (π i) := by
  rintro w (e | e) <;> rw [e]
  · exact ⟨πa, hga, fun i j => by rw [oP_apply_self]; rfl⟩
  · exact ⟨πc, hgc, fun i j => by rw [oP_apply_conjugatePlace hne]; rfl⟩

end FlagLevelComparison

theorem flagW_holds : ∀ s, OrderChangeAndFlagStabilisers s := by
  intro s F _ _ p _ ι S a hS hp ha n o δ _ _ W hO hW
  have haS : a ∈ S := hp ha
  have hcS : cP a ∈ S := (hS a haS).2
  have hne : cP a ≠ a := (hS a haS).1
  refine ⟨fun o' hO' => ConjugationEquivalence.part1 ι haS hcS hne o W hO hW o' hO', ?_⟩
  classical
  choose gP hgP hga hgc using fun π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    BruhatLifting.exists_reduction_eq_permMatrix_pair (n := n) haS hcS hne π.1 π.2
  have hL : ∀ π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), ∀ m y,
      y ∈ lev n S m a (FlagLevelComparison.oP a o π.1 π.2) ↔ gP π * y * (gP π)⁻¹ ∈ lev n S m a o :=
    fun π m y => ParahoricConjugation.lev_conj ⟨haS, hcS⟩ (hgP π) (FlagLevelComparison.exists_perm_reduction_and_oP_lt_iff hne o (gP π) π.1 π.2 (hga π) (hgc π)) y
  refine ⟨Equiv.Perm (Fin n) × Equiv.Perm (Fin n), inferInstance, fun π => FlagLevelComparison.oP a o π.1 π.2,
    fun π => W.comp (ConjugationEquivalence.cjE (maximalLevel n S a (FlagLevelComparison.oP a o π.1 π.2)) (maximalLevel n S a o) (gP π) (hL π _)).toMonoidHom,
    fun π => ⟨FlagLevelComparison.levO_oP hne hO π.1 π.2, ConjugateAlgebraicity.alg1_comp_conj ι W hW (gP π) _ (fun y => rfl)⟩, ?_⟩
  intro m Γ h A k q Fl hma hmc hΓ hFne hprop hch
  obtain ⟨g₀, hg₀, hgW⟩ := WeightedShifting.FlagAnnihilatorTransport.flag_g WeightedShifting.flagSt0_holds F n S Fl hch
  obtain ⟨πa, πc, q₀, hq₀, hqu, hbru⟩ := BruhatLifting.exists_bruhat_decomposition_level haS hcS hne hg₀ o
  have hii := hbru (gP (πa, πc)) (hgP (πa, πc)) (hga (πa, πc)) (hgc (πa, πc))
  have hqi : (q₀⁻¹).val.BlockTriangular id := by
    have := Units.invertible q₀
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hqu
  have key : ∀ d, (WeightedShifting.stdSub F n d).map (Matrix.toLin' (g₀ * q₀⁻¹).val) =
      (WeightedShifting.stdSub F n d).map (Matrix.toLin' g₀.val) := fun d => by
    rw [Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp, WeightedShifting.StandardFlag.std_map hqi]
  obtain ⟨σ, hσ, hσb, hfin⟩ := FlagConjugationStep.flag_step W (gP (πa, πc)) (g₀ * q₀⁻¹ * (gP (πa, πc))⁻¹) (g₀ * q₀⁻¹)
    (hL (πa, πc)) hii (by group) m Γ h A k q Fl hΓ hFne hprop (fun U hU => (hgW U hU).trans (key _).symm)
  exact ⟨(πa, πc), σ, hσ, hσb, hfin⟩

end NonPolarizableAndCovers.J
end
end
