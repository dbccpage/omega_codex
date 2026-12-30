import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Flag
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Value

noncomputable section

namespace SteinbergRankThree.Coordinates.Reader
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Maass.Adic Half Set
open Pattern (coefOf_spec exists_columns indep_of_coe)

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {K K' : Lin} [Tensor K] [Complete K]
  [Tensor K'] [Complete K'] {𝕜 : Coef} {S : Set Site} (q : Reader K)

theorem valueOver_congr {F' : Type} [NontriviallyNormedField F'] [NormedAlgebra ℚ_[ℓ] F'] {𝒜 : Adic σ F K} {𝒜' : Adic σ F' K} {q r : Reader K} {z ζ z' ζ'}
    (l : q.label = r.label) (h : ∀ X, q.withinAt 𝒜 z ζ X = r.withinAt 𝒜' z' ζ' X) : q.valueOver 𝒜 z ζ = r.valueOver 𝒜' z' ζ' := by
  unfold valueOver flag; rw [l, funext h]

section
variable [IsUltrametricDist F] (𝒜 : Adic σ F K) {z : Fin 3 → F} (ζ : Fin 3 → F)

theorem valueOver_smul {c : F} (hc : c ≠ 0) : q.valueOver 𝒜 (c • z) (c • ζ) = q.valueOver 𝒜 z ζ := valueOver_congr rfl fun X => by
  have k (X) := count_smul 𝒜 (z := z) (w := q.degreeAt 0) ((q.isProblem 0 ζ).insert (μ := ⟨0, q.scaledThicknessAt, X⟩) q.isThickness_scaledThicknessAt) hc
  simp only [image_insert_eq, Pattern.problem, ← range_comp', smul_zero] at k
  simp only [within_eq, Pattern.problem, k]

theorem valueOver_units (hz : LinearIndependent ℚ_[ℓ] z) (δ : Dˣ) : (q.translate (unitAddr δ)).valueOver 𝒜 (site z (matL δ)) ζ = q.valueOver 𝒜 z ζ :=
  valueOver_congr rfl fun X => by
    have d : (q.translate (unitAddr δ)).degreeAt 0 = q.degreeAt 0 / modulus (unitAddr δ) := by
      simp [translate, Real.exp_neg, Real.exp_log (modulus_pos _), inv_mul_eq_div]
    have e : (q.translate (unitAddr δ)).problem 0 ζ = (fun μ => ⟨μ.shift, fun u => μ.thick (u * addr δ), μ.sub⟩) '' q.problem 0 ζ := by
      rw [Pattern.problem, Pattern.problem, ← range_comp]
      refine congrArg range (funext fun a => Mark.ext rfl (funext fun x => ?_) rfl)
      show Real.exp 0 * q.height * (q.thick a (x * addr δ + 0) - _) = _
      rw [Real.exp_zero, one_mul, add_zero]; rfl
    have b : (q.translate (unitAddr δ)).scaledThicknessAt = fun u => q.scaledThicknessAt (u * unitAddr δ) := by simp [translate]
    have k (X) := count_units 𝒜 hz (q.degreeAt_pos 0) ((q.isProblem 0 ζ).insert (μ := ⟨0, q.scaledThicknessAt, X⟩) q.isThickness_scaledThicknessAt) δ
    simp only [image_insert_eq] at k
    simp only [within_eq, d, e, b, mass_comp_mul]
    simp only [val_unitAddr, k, ← sub_div, div_div_div_cancel_right₀ (pow_pos (modulus_pos _) 3).ne']

end

variable [AdicAction σ K] [AdicAction σ K']

theorem value_eq {z : Hs} {ζ} {z' ζ' : Fin 3 → 𝕜.field} (e : ∀ j, (z' j : Cl) = z.vec j) (e' : ∀ j, (ζ' j : Cl) = ζ j) :
    q.value z ζ = q.valueOver (adic K 𝕜) z' ζ' := valueOver_congr rfl fun X => by
  have h := coefOf_spec z ζ
  let μ (𝕜 : Coef) (ζ X) (a : Option (Fin q.n)) : Mark 𝕜.field K := a.elim ⟨0, q.scaledThicknessAt, X⟩ fun a => ⟨ζ, q.thickAt 0 a, q.sub a⟩
  have k (X) := count_coef (w := q.degreeAt 0) (μ := μ 𝕜 ζ' X) (ν := μ (coefOf z.vec ζ) (lower _ ζ) X) (z' := lower _ z.vec) univ (indep_of_coe e)
    (by simp [e, lower, h.1]) (by rintro (_ | a) - <;> simp [μ, e', lower, h.2])
  simp only [image_univ, Option.range_eq] at k
  simp only [within_eq]; exact congr(($(k X) - $(k ⊥)) / _).symm

theorem value_eq_lower {z : Hs} {ζ} (h : 𝕜.Has z) (k : ∀ j, ζ j ∈ 𝕜) : q.value z ζ = q.valueOver (adic K 𝕜) (lower 𝕜 z.vec) (lower 𝕜 ζ) :=
  have : ∀ j, z.vec j ∈ 𝕜 | 0 => h 0 | 1 => h 1 | 2 => z.vec_two ▸ one_mem 𝕜
  q.value_eq (by simp [lower, this]) (by simp [lower, k])

theorem value_zero {z : Hs} (h : 𝕜.Has z) : q.value z 0 = q.valueOver (adic K 𝕜) (lower 𝕜 z.vec) 0 :=
  (q.value_eq_lower h fun _ => zero_mem _).trans (congrArg _ (funext fun _ => Subtype.ext (by simp [lower])))

theorem on_value (o : q.In (On S)) (z ζ) : On S (q.value z ζ) := by
  obtain ⟨𝕜, z', ζ', e, e'⟩ := exists_columns z ζ
  rw [q.value_eq e e']; exact q.on_valueOver _ (indep_of_coe e) _ o

theorem on_coord (o : q.In (On S)) (g z) : On S (q.coord g z) := on_value _ (o.translate g) z 0

theorem map_value [IsRich K] (j : SitedFieldEmbedding K K') (e : ∀ 𝕜, (adic K 𝕜).map j = adic K' 𝕜) (z ζ) : j (q.value z ζ) = (q.map j).value z ζ := by
  unfold value; rw [q.map_valueOver _ (indep_of_coe (z := z) (by simp [lower, (coefOf_spec z ζ).1])), e]

theorem map_coord [IsRich K] (j : SitedFieldEmbedding K K') (e : ∀ 𝕜, (adic K 𝕜).map j = adic K' 𝕜) (g z) : j (q.coord g z) = (q.map j).coord g z := map_value _ j e z 0

theorem value_units (δ : Dˣ) (z : Hs) (ζ : Fin 3 → Cl) :
    (q.translate (unitAddr δ)).value (unitMat δ • z) ((z.factor (unitMat δ))⁻¹ • ζ) = q.value z ζ := by
  obtain ⟨𝕜, z', ζ', e, e'⟩ := exists_columns z ζ
  have s (j) : (site z' (matL δ) j : Cl) = z.form ((unitMat δ).1 j) := by simp [site_apply, dot_apply, Hs.form_apply, e]
  have k : LinearIndependent ℚ_[ℓ] (site z' (matL δ)) := .of_comp 𝕜.field.val.toLinearMap (by convert z.indep_form (unitMat δ); exact s _)
  rw [q.value_eq e e', ← q.valueOver_units _ _ (indep_of_coe e) δ, ← valueOver_smul _ _ _ (inv_ne_zero (k.ne_zero 2))]
  exact value_eq _ (by simp [Hs.vec_smul, Hs.factor, s]) (by simp [Hs.factor, s, e'])

theorem coord_units (δ : Dˣ) (g) (z : Hs) : q.coord (unitAddr δ * g) (unitMat δ • z) = q.coord g z := by
  simpa only [coord, translate_mul, smul_zero] using (q.translate g).value_units δ z 0

end SteinbergRankThree.Coordinates.Reader
