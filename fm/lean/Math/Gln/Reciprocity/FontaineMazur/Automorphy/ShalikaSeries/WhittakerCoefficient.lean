import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.ConstantTerms

noncomputable section

open MeasureTheory Set Function Matrix
open scoped ComplexConjugate
open LocalHarmonicAnalysis.FlathNumberField (φK)

namespace FontaineMazurTheory.Automorphy.Series

variable {K R : Type} [Field K] [NumberField K] [CommRing R] {n : ℕ} {F W : G K n → ℂ}

def column (k : Fin n) (c : Fin n → R) : GL (Fin n) R := upper fun i j => if j = k then c i else 0

def columns (k : ℕ) (x : Fin n → Fin n → R) : GL (Fin n) R := upper fun i j => if k ≤ j.val then x i j else 0

theorem columns_update (k : Fin n) (x : Fin n → Fin n → R) (c : Fin n → R) :
    columns k (fun i => update (x i) k (c i)) = columns (k + 1) x * column k c :=
  ((upper_mul_upper_of fun i l j _ _ => by split_ifs <;> first | omega | simp).trans (upper_congr fun i j _ => by
    simp only [Pi.add_apply, update_apply]; split_ifs <;> first | omega | simp)).symm

theorem column_eq_radical (k : Fin n) (c : Fin n → R) : column k c = radical k fun i j => if j = k then c i else 0 :=
  upper_congr fun i j _ => by dsimp only; split_ifs <;> first | omega | rfl

theorem superSum_radical {l k : Fin n} (h : k.val = l.val + 1) (x : Fin n → Fin n → R) :
    superSum (radical k x).val = x l k := by
  rw [radical, superSum_upper, superSum, ← Fintype.sum_prod_type', Fintype.sum_eq_single (l, k)]
  · simp [h]
  · rintro ⟨i, j⟩ ne
    simp only [Ne, Prod.ext_iff] at ne ⊢
    split_ifs <;> first | omega | rfl

theorem superSum_conj_column {l k : Fin n} (h : k.val = l.val + 1) {γ : GL (Fin n) R} (hγ : γ ∈ rowGroup R n k)
    (c : Fin n → R) : γ * column k c * γ⁻¹ ∈ unipotent n R ∧
      superSum (γ * column k c * γ⁻¹).val = (fun a => if a < k then γ.val l a else 0) ⬝ᵥ c := by
  rw [column_eq_radical, conj_radical (rowGroup_le_parabolic hγ), superSum_radical h]
  refine ⟨radical_mem _ _, ?_⟩
  rw [mul_apply, Fintype.sum_eq_single k fun b ne => by simp [mul_apply, cornerBlock, ne], inv_mem hγ k le_rfl k le_rfl]
  simp [mul_apply, cornerBlock, dotProduct]

@[fun_prop] theorem continuous_column (k : Fin n) : Continuous (column k : _ → G K n) :=
  continuous_upper.comp (continuous_pi fun i => continuous_pi fun j => by split_ifs <;> fun_prop)

@[fun_prop] theorem continuous_columns (k : ℕ) : Continuous (columns k : _ → G K n) :=
  continuous_upper.comp (continuous_pi fun i => continuous_pi fun j => by split_ifs <;> fun_prop)

def columnCoefficient (k : Fin n) (F : G K n → ℂ) (g : G K n) : ℂ :=
  ∫ c, F (column k c * g) * psi K (superSum (column k c).val) ∂vectorMeasure K n

def tailCoefficient (k : ℕ) (F : G K n → ℂ) (g : G K n) : ℂ :=
  ∫ x, F (columns k x * g) * psi K (superSum (columns k x).val) ∂matrixMeasure K n

theorem tailCoefficient_of_le_one {k : ℕ} (h : k ≤ 1) (F : G K n → ℂ) : tailCoefficient k F = whittaker F := by
  have eq (x : Fin n → Fin n → Adele K) : columns k x = upper x := upper_congr fun _ _ _ => if_pos (by omega)
  ext g; simp only [tailCoefficient, eq, superSum_upper, whittaker]

theorem tailCoefficient_of_ge {k : ℕ} (h : n ≤ k) (F : G K n → ℂ) : tailCoefficient k F = F := by
  have eq (x : Fin n → Fin n → Adele K) : columns k x = 1 :=
    (upper_congr (y := 0) fun _ _ _ => by exact if_neg (by omega)).trans upper_zero
  ext g; simp only [tailCoefficient, eq, superSum_one]; simp

private theorem measurePreserving_update {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (k : Fin n) : MeasurePreserving (fun p : X × (Fin n → X) => update p.2 k p.1) (μ.prod (.pi fun _ => μ)) (.pi fun _ => μ) := by
  have m : Measurable fun p : X × (Fin n → X) => update p.2 k p.1 := by fun_prop
  refine ⟨m, (Measure.pi_eq fun A hA => ?_).symm⟩
  have eq : (fun p : X × (Fin n → X) => update p.2 k p.1) ⁻¹' univ.pi A = A k ×ˢ univ.pi (update A k univ) := by
    ext p; simp [forall_update_iff _ fun i x => x ∈ A i, forall_update_iff _ fun i (s : Set X) => p.2 i ∈ s]
  rw [Measure.map_apply m (.univ_pi hA), eq, Measure.prod_prod, Measure.pi_pi, Fintype.prod_eq_mul_prod_subtype_ne _ k,
    Fintype.prod_eq_mul_prod_subtype_ne _ k, update_self, measure_univ, one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [update_of_ne i.2])

theorem tailCoefficient_eq (k : Fin n) {g : G K n}
    (int : Integrable (fun x => F (columns k x * g) * psi K (superSum (columns k x).val)) (matrixMeasure K n)) :
    tailCoefficient k F g = columnCoefficient k (tailCoefficient (k + 1) F) g := by
  have keep : MeasurePreserving (fun p i => update (p.2 i) k (p.1 i)) ((vectorMeasure K n).prod (matrixMeasure K n))
      (matrixMeasure K n) :=
    (measurePreserving_pi _ _ fun _ => measurePreserving_update (torusMeasure K) k).comp
      (measurePreserving_arrowProdEquivProdArrow _ _ (Fin n) (fun _ => torusMeasure K) fun _ => vectorMeasure K n).symm
  rw [← keep.map_eq] at int
  rw [tailCoefficient, ← keep.map_eq, integral_map keep.aemeasurable int.1]
  refine (integral_prod _ (int.comp_measurable keep.1)).trans ?_
  have add (x c) := superSum_mul (g := (columns (k + 1) x : G K n)) (h := column k c) (upper_mem _) (upper_mem _)
  simp only [Function.comp_apply, columns_update, add, AddChar.map_add_eq_mul, columnCoefficient, tailCoefficient,
    ← integral_mul_const, mul_assoc]

open scoped Classical in
theorem columnCoefficient_term (hW : IsWhittaker W) {l k : Fin n} (h : k.val = l.val + 1) {γ : GL (Fin n) K}
    (hγ : γ ∈ rowGroup K n k) (g : G K n) : columnCoefficient k (fun g => conj (W (rat K γ * g))) g =
      if γ ∈ rowGroup K n l then conj (W (rat K γ * g)) else 0 := by
  let ξ (a : Fin n) : K := if a < k then (if l = a then 1 else 0) - γ.val l a else 0
  have eq (c) : conj (W (rat K γ * (column k c * g))) * psi K (superSum (column k c).val) =
      conj (W (rat K γ * g)) * psi K ((fun a => φK K (ξ a)) ⬝ᵥ c) := by
    obtain ⟨mem, e⟩ := superSum_conj_column h (γ := rat K γ) (map_mem_rowGroup _ hγ) c
    have e₁ := (superSum_conj_column h (one_mem _) c).2
    rw [inv_one, mul_one, one_mul] at e₁
    rw [show rat K γ * (column k c * g) = rat K γ * column k c * (rat K γ)⁻¹ * (rat K γ * g) by group,
      hW.unipotent_mul mem, e, e₁, map_mul, ← psi_neg, mul_right_comm, ← AddChar.map_add_eq_mul, neg_add_eq_sub,
      ← sub_dotProduct, mul_comm]
    congr 3; funext a
    by_cases lt : a < k <;> simp [ξ, lt, one_apply, rat, GeneralLinearGroup.map_apply]
  have zero : ξ = 0 ↔ γ ∈ rowGroup K n l := by
    simp only [funext_iff, ξ, Pi.zero_apply, ite_eq_right_iff, sub_eq_zero]
    refine ⟨fun e i hi j hj => ?_, fun e a lt => (e l le_rfl a (by omega)).symm⟩
    obtain rfl | le : l = i ∨ k.val ≤ i := by omega
    exacts [(e j (by omega)).symm, hγ i le j hj]
  simp only [columnCoefficient, eq, integral_const_mul, integral_psi_dotProduct, zero, mul_ite, mul_one, mul_zero]

end FontaineMazurTheory.Automorphy.Series
