import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.RationalCoordinates
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.ShimuraLaw
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Value

noncomputable section

namespace SteinbergRankThree.Special
open GaussianFoundations GaussianFoundations.Galois Maass Half Coordinates SteinbergRankThree.Line

variable [Datum] (x : Special) {σ : Scale} {K L : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction σ K] [Tensor L] [Complete L] [IsRich L] {𝕜 : Coef}
  {Q : Embedding x.prime 𝕜.field} {m : σ → ℤ} {C : Curve K (Shift x.prime) (Away x.prime)} {𝒰 : Set (Maass.Frame L (Shift x.prime) (Away x.prime))}

theorem exists_value (eig : ∀ a, Q.pos a = x.eig a) (line : IsLine Q (adic K 𝕜) m C) (full : C.IsFull) (ample : Line.Ample 𝒰) (p : Coordinates.Pattern L) :
    ∃ X : L.Sub Unit, ∀ j s t, Carries C 𝒰 j (Real.exp s) t →
      j X = (((p.map j).pull (Units.map x.away.toMonoidHom t)⁻¹ 0).scale 0 s).value x.pt 0 := by
  let z (j) : 𝕜.field := ⟨_, Cube.vec_mem eig j⟩
  have vec (j) : z j = x.pt.vec j := rfl
  obtain ⟨δ, h⟩ := Cube.exists_standard eig vec
  refine (h.exists_value line full ample (ι := fun t => unitAddr δ * Units.map x.away.toMonoidHom t * (unitAddr δ)⁻¹) (fun θ l => ?_)
    (p.translate (unitAddr δ))).imp fun X k j s t c => ?_
  · obtain ⟨e, g, Ψ, a, n, mul⟩ := Cube.exists_aligned eig vec δ l.1 l.2
    refine ⟨e, g, Ψ, a, n, fun t u => ?_⟩
    simp only [Units.val_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]; exact mul t u
  rw [k j s t c, Pattern.value_eq _ vec (ζ := 0) (ζ' := 0) fun _ => rfl,
    ← Pattern.valueOver_units (z := z) (δ := δ) (hz := .of_comp 𝕜.field.val.toLinearMap x.pt.indep)]
  simp only [Pattern.translate, Pattern.map_scale, Pattern.map_pull, Pattern.pull_scale, Pattern.pull_pull, Pattern.scale_scale, inv_mul_cancel_right, zero_mul,
    add_zero, zero_add, map_inv]

theorem exists_coord (eig : ∀ a, Q.pos a = x.eig a) (line : IsLine Q (adic K 𝕜) m C) (full : C.IsFull) (ample : Line.Ample 𝒰) (p : Coordinates.Pattern L)
    (g : Addrˣ) : ∃ X : L.Sub Unit, ∀ j s t, Carries C 𝒰 j (Real.exp s) t → ∀ g' h, Units.map x.away.toMonoidHom t * g' * h = g →
      Real.exp s * SteinbergRankThree.modulus (Units.map x.away.toMonoidHom t) = 1 → j X = (((p.map j).translate h).scale s s).coord g' x.pt := by
  refine (x.exists_value eig line full ample (p.translate g)).imp fun X k j s t c g' h e n => ?_
  replace n := congrArg Real.log n
  rw [Real.log_mul (Real.exp_ne_zero _) (SteinbergRankThree.modulus_pos _).ne', Real.log_exp, Real.log_one] at n
  simp only [k j s t c, ← e, Pattern.coord, Pattern.translate, Pattern.map_scale, Pattern.map_pull, Pattern.pull_scale, Pattern.pull_pull, Pattern.scale_scale,
    mul_assoc, inv_mul_cancel_left, zero_mul, add_zero, zero_add, log_modulus_mul]
  congr 2; linarith

end SteinbergRankThree.Special
