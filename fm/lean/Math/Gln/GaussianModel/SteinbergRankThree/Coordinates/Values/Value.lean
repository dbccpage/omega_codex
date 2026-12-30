import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.StepSequence
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.CoefficientField

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set

variable [Datum] {σ : Scale} {K K' : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction σ K] [Tensor K'] [Complete K'] [AdicAction σ K'] {𝕜 : Coef}
  {S : Set Site}

namespace Pattern

theorem coefOf_spec (z : Hs) (ζ) : (∀ j, z.vec j ∈ coefOf z.vec ζ) ∧ ∀ j, ζ j ∈ coefOf z.vec ζ := by
  have h := (Coef.exists_subset ((finite_range z.vec).union (finite_range ζ))).choose_spec
  unfold coefOf; exact ⟨fun j => h (.inl ⟨j, rfl⟩), fun j => h (.inr ⟨j, rfl⟩)⟩

theorem exists_columns (z : Hs) (ζ : Fin 3 → Cl) : ∃ (𝕜 : Coef) (z' ζ' : Fin 3 → 𝕜.field), (∀ j, (z' j : Cl) = z.vec j) ∧ ∀ j, (ζ' j : Cl) = ζ j :=
  ⟨coefOf z.vec ζ, fun j => ⟨_, (coefOf_spec z ζ).1 j⟩, fun j => ⟨_, (coefOf_spec z ζ).2 j⟩, fun _ => rfl, fun _ => rfl⟩

theorem indep_of_coe {z : Hs} {z' : Fin 3 → 𝕜.field} (e : ∀ j, (z' j : Cl) = z.vec j) : LinearIndependent ℚ_[ℓ] z' :=
  .of_comp 𝕜.field.val.toLinearMap (by convert z.indep; exact funext e)

private theorem vec_mem {z : Hs} (h : 𝕜.Has z) : ∀ j, z.vec j ∈ 𝕜
  | 0 => h 0 | 1 => h 1 | 2 => z.vec_two ▸ one_mem 𝕜

variable (p : Pattern K)

omit [IsRich K] in
theorem stepAt_coef {𝕜' : Coef} {z ζ : Fin 3 → 𝕜.field} {z' ζ' : Fin 3 → 𝕜'.field} (hz : LinearIndependent ℚ_[ℓ] z) (e : ∀ j, (z j : Cl) = z' j)
    (e' : ∀ j, (ζ j : Cl) = ζ' j) : p.stepAt (adic K 𝕜) z ζ = p.stepAt (adic K 𝕜') z' ζ' := funext fun τ => step_congr fun β Y _ => by
  let μ (𝕜 : Coef) (ζ) (a : Fin p.n) : Mark 𝕜.field K := ⟨ζ, p.thickAt τ a, p.sub a⟩
  have h := count_coef (w := p.degreeAt τ) (μ := μ 𝕜 ζ) (ν := μ 𝕜' ζ') univ hz e fun _ _ => ⟨e', rfl, rfl⟩
  have k := count_coef (w := p.degreeAt τ) (μ := (Option.elim · ⟨0, β, Y⟩ (μ 𝕜 ζ))) (ν := (Option.elim · ⟨0, β, Y⟩ (μ 𝕜' ζ'))) univ hz e
    (by rintro (_ | a) -; exacts [⟨fun _ => rfl, rfl, rfl⟩, ⟨e', rfl, rfl⟩])
  simp only [image_univ, Option.range_eq] at h k
  exact Eq.congr k h

theorem value_eq {z : Hs} {ζ} {z' ζ' : Fin 3 → 𝕜.field} (e : ∀ j, (z' j : Cl) = z.vec j) (e' : ∀ j, (ζ' j : Cl) = ζ j) :
    p.value z ζ = p.valueOver (adic K 𝕜) z' ζ' := by
  have h := coefOf_spec z ζ
  exact (congrArg p.label.integral (p.stepAt_coef (indep_of_coe e) (by simp [e, lower, h.1]) (by simp [e', lower, h.2]))).symm

theorem value_eq_lower {z : Hs} {ζ} (h : 𝕜.Has z) (k : ∀ j, ζ j ∈ 𝕜) : p.value z ζ = p.valueOver (adic K 𝕜) (lower 𝕜 z.vec) (lower 𝕜 ζ) :=
  p.value_eq (by simp [lower, vec_mem h]) (by simp [lower, k])

theorem value_zero {z : Hs} (h : 𝕜.Has z) : p.value z 0 = p.valueOver (adic K 𝕜) (lower 𝕜 z.vec) 0 := p.value_eq (by simp [lower, vec_mem h]) fun _ => rfl

theorem on_value (o : p.In (On S)) (z ζ) : On S (p.value z ζ) := by
  obtain ⟨𝕜, z', ζ', e, e'⟩ := exists_columns z ζ
  rw [p.value_eq e e']; exact p.on_valueOver _ (indep_of_coe e) _ o

theorem on_coord (o : p.In (On S)) (g z) : On S (p.coord g z) := on_value _ (o.translate g) z 0

theorem map_value (j : SitedFieldEmbedding K K') (e : ∀ 𝕜, (adic K 𝕜).map j = adic K' 𝕜) (z ζ) : j (p.value z ζ) = (p.map j).value z ζ := by
  unfold value; rw [p.map_valueOver _ (indep_of_coe (z := z) (by simp [lower, (coefOf_spec z ζ).1])), e]

theorem map_coord (j : SitedFieldEmbedding K K') (e : ∀ 𝕜, (adic K 𝕜).map j = adic K' 𝕜) (g z) : j (p.coord g z) = (p.map j).coord g z := map_value _ j e z 0

theorem value_rename (g : Addrˣ) (u) (a : D) (z : Hs) (ζ) : (p.pull g (u + addr a * g)).value z (ζ + site z.vec (matL a)) = (p.pull g u).value z ζ := by
  obtain ⟨𝕜, z', ζ', e, e'⟩ := exists_columns z ζ
  rw [value_eq _ e e', ← p.valueOver_rename _ (indep_of_coe e) _ g u a]
  exact value_eq _ e (by simp [site_apply, dot_apply, e, e'])

theorem value_units (δ : Dˣ) (z : Hs) (ζ : Fin 3 → Cl) :
    (p.translate (unitAddr δ)).value (unitMat δ • z) ((z.factor (unitMat δ))⁻¹ • ζ) = p.value z ζ := by
  obtain ⟨𝕜, z', ζ', e, e'⟩ := exists_columns z ζ
  have i := indep_of_coe e
  have s (j) : (site z' (matL δ) j : Cl) = z.form ((unitMat δ).1 j) := by simp [site_apply, dot_apply, Hs.form_apply, e]
  have k : LinearIndependent ℚ_[ℓ] (site z' (matL δ)) := .of_comp 𝕜.field.val.toLinearMap (by convert z.indep_form (unitMat δ); exact s _)
  rw [p.value_eq e e', ← p.valueOver_units _ i _ δ, ← valueOver_smul _ _ k _ (inv_ne_zero (k.ne_zero 2))]
  exact value_eq _ (by simp [Hs.vec_smul, Hs.factor, s]) (by simp [Hs.factor, s, e'])

theorem coord_units (δ : Dˣ) (g) (z : Hs) : p.coord (unitAddr δ * g) (unitMat δ • z) = p.coord g z := by
  simpa only [coord, translate_mul, smul_zero] using (p.translate g).value_units δ z 0

end SteinbergRankThree.Coordinates.Pattern
