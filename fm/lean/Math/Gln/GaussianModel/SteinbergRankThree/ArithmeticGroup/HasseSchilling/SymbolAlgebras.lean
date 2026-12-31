import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra
import Mathlib.Tactic

namespace SteinbergRankThree.Hasse
open Module Matrix

variable [Datum] {F K : Type} [Field F] [Algebra E F] [Field K] [Algebra E K] {ζ : K} {c j : Alg K}

variable (K) in
def Isotropic : Prop := ∃ x : Alg K, x ≠ 0 ∧ reducedNorm₂ x = 0

theorem reducedNorm_eq_inv_six_mul (x : Alg K) : reducedNorm₂ x = 6⁻¹ * (trd x ^ 3 - 3 * trd x * trd (x ^ 2) + 2 * trd (x ^ 3)) := by
  rw [← map_ofNat (algebraMap E K) 6, ← map_inv₀]; rfl

theorem reducedTrace_eq_zero_of_skew_commute (h : c * j = ζ • (j * c)) (n : ζ ≠ 1) (u : reducedNorm₂ c ≠ 0) : trd j = 0 := by
  obtain ⟨c, rfl⟩ := isUnit_reducedNorm.1 u.isUnit
  have := congr(trd ($h * c⁻¹.1))
  rw [reducedTrace_comm] at this
  simp at this
  exact eq_zero_of_mul_eq_self_left n this.symm

theorem reducedTrace_sq_eq_zero_of_skew_commute (h : c * j = ζ • (j * c)) (n : ζ ^ 2 ≠ 1) (u : reducedNorm₂ c ≠ 0) : trd j = 0 ∧ trd (j ^ 2) = 0 :=
  ⟨reducedTrace_eq_zero_of_skew_commute h (by rintro rfl; simp at n) u, reducedTrace_eq_zero_of_skew_commute (by rw [sq, ← mul_assoc, h]; simp [mul_assoc, h, sq, mul_smul]) n u⟩

theorem cube_eq (h : trd j = 0 ∧ trd (j ^ 2) = 0) : j ^ 3 = reducedNorm₂ j • 1 := by
  simp [Alg.cube j, reducedMiddleCoeff, h, Algebra.algebraMap_eq_smul_one]

theorem reducedNorm_quadratic_of_traces_eq_zero [CharZero K] (h : trd j = 0 ∧ trd (j ^ 2) = 0) (x y z : K) :
    reducedNorm₂ (x • 1 + y • j + z • j ^ 2) = x ^ 3 + reducedNorm₂ j * y ^ 3 + reducedNorm₂ j ^ 2 * z ^ 3 - 3 * reducedNorm₂ j * x * y * z := by
  have e := cube_eq h
  rw [reducedNorm_eq_inv_six_mul (_ + _)]
  generalize reducedNorm₂ j = n at e
  simp only [pow_three, sq] at e h
  simp only [pow_three, sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, e, map_add, map_smul, h, reducedTrace_one₂,
    smul_eq_mul]
  ring

theorem isotropic [CharZero K] (h : c * j = ζ • (j * c)) (z0 : ζ ≠ 0) (n : ζ ^ 2 ≠ 1) (j0 : reducedNorm₂ j ≠ 0) {x y z t : K} (t0 : t ≠ 0)
    (e : (x ^ 3 + reducedNorm₂ j * y ^ 3 + reducedNorm₂ j ^ 2 * z ^ 3 - 3 * reducedNorm₂ j * x * y * z) * reducedNorm₂ c = t ^ 3) : Isotropic K := by
  rw [← reducedNorm_quadratic_of_traces_eq_zero (reducedTrace_sq_eq_zero_of_skew_commute h n (right_ne_zero_of_mul (e ▸ pow_ne_zero 3 t0))), ← map_mul] at e
  have k : Commute j (x • 1 + y • j + z • j ^ 2) :=
    (((Commute.one_right j).smul_right x).add_right ((Commute.refl j).smul_right y)).add_right ((Commute.self_pow j 2).smul_right z)
  generalize x • 1 + y • j + z • j ^ 2 = u at e k
  have w := reducedTrace_sq_eq_zero_of_skew_commute (c := j) (j := u * c) (ζ := ζ⁻¹) (by simp [mul_assoc, h, z0, k.left_comm]) (by rwa [inv_pow, inv_ne_one]) j0
  refine ⟨(-t) • 1 + (1 : K) • (u * c) + (0 : K) • (u * c) ^ 2, fun z => ?_, by rw [reducedNorm_quadratic_of_traces_eq_zero w, e]; ring⟩
  simpa [w, t0] using congrArg trd z

theorem exists_eigenvector (hζ : IsPrimitiveRoot ζ 3) {b : K} (h : c ^ 3 = b • 1) (u : IsUnit c) {d : Alg K} (n : c * d ≠ d * c) :
    ∃ (ζ : K) (j : Alg K), IsPrimitiveRoot ζ 3 ∧ j ≠ 0 ∧ c * j = ζ • (j * c) := by
  by_contra! no
  rw [pow_three] at h
  have h' (x) : c * (c * (c * x)) = b • x := by simpa [mul_assoc] using congr($h * x)
  have k {ζ : K} (p : IsPrimitiveRoot ζ 3) : c * c * d + ζ • (c * d * c) + ζ ^ 2 • (d * c * c) = 0 := by_contra fun z => no ζ _ p z <| by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, h, h', mul_one]
    linear_combination (norm := module) -p.pow_eq_one • b • d
  have : (ζ ^ 1 - ζ ^ 2) • (c * d * c - d * c * c) = 0 := by
    linear_combination (norm := module) k hζ - k (hζ.pow_of_coprime 2 (by decide)) + hζ.pow_eq_one • ζ • (d * c * c)
  rw [smul_eq_zero, sub_eq_zero, sub_eq_zero, u.mul_left_inj] at this
  exact this.elim (fun e => absurd (hζ.pow_inj (by decide) (by decide) e) (by decide)) n

theorem Isotropic.descend [Algebra F K] [IsScalarTower E F K] (h : Isotropic K) (n : ¬3 ∣ finrank F K) : Isotropic F := by
  obtain ⟨x, x0, z⟩ := h
  obtain ⟨ρ⟩ := Alg.nonempty_algEquiv x0 z
  by_contra no
  have : Nontrivial (Alg F) := nontrivial_of_ne _ _ ((Alg.basis F).ne_zero 0)
  let _ : DivisionRing (Alg F) := .ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 fun z => isUnit_reducedNorm.1 (Ne.isUnit fun e => no ⟨x, z, e⟩)
  let _ : Module (Alg F) (Fin 3 → K) := .compHom _ (ρ.toRingHom.comp (Alg.map (IsScalarTower.toAlgHom E F K)))
  have : IsScalarTower F (Alg F) (Fin 3 → K) := .of_algebraMap_smul fun r v =>
    show ρ (Alg.map _ _) • v = _ by rw [Alg.map_algebraMap, ρ.commutes, algebraMap_smul]; exact algebraMap_smul K r v
  have := finrank_mul_finrank F (Alg F) (Fin 3 → K)
  rw [← finrank_mul_finrank F K (Fin 3 → K), finrank_eq_card_basis (Alg.basis F), finrank_fin_fun, Fintype.card_fin] at this
  omega

theorem Isotropic.exists_cube (h : Isotropic F) (n : finrank E F = 3) {t : F} {a : E} (e : t ^ 3 = algebraMap E F a) :
    ∃ x : D, x ^ 3 = algebraMap E D a := by
  obtain ⟨x, x0, z⟩ := h
  obtain ⟨ρ⟩ := Alg.nonempty_algEquiv x0 z
  have := finite_of_finrank_eq_succ n
  let r : D →ₐ[E] M3 F := ⟨ρ.toRingHom.comp (Alg.of F), fun a => by simp [IsScalarTower.algebraMap_apply E F (M3 F)]⟩
  let f : D →ₗ[E] Fin 3 → F := ⟨⟨(r · *ᵥ 1), by simp [add_mulVec]⟩, by simp [smul_mulVec]⟩
  have mul (x y) : f (x * y) = r x *ᵥ f y := by simp [f]
  have one : f 1 = 1 := by simp [f]
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x z => by_contra fun n => by simpa [z, n, one] using mul x⁻¹ x
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_D, finrank_pi_fintype, n])).1 inj (t • 1)
  have k (y) : f (y * x) = t • f y := by rw [mul, hx, mulVec_smul]; rfl
  refine ⟨x, inj ?_⟩
  rw [pow_three', k, k, hx, smul_smul, smul_smul, ← pow_three', e, algebraMap_smul, Algebra.algebraMap_eq_smul_one, map_smul, one]

end SteinbergRankThree.Hasse
