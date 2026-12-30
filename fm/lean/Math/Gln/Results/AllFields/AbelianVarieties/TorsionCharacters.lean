import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps

set_option autoImplicit false

open Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry.Limit
open MainClauses.AbelianCuspForms (Coord)
open PadicInt (toZModPow)

variable {ℓ : ℕ} [Fact ℓ.Prime] {N N' : ℕ} {M M' : Type} [Group M] [Group M']

def divPrimePow (n : ℕ) (x : Fin N → ℤ_[ℓ]) : Fin N → ℚ_[ℓ] := fun i => (x i : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) ^ n

theorem cast_ne : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

theorem quo_zero (n : ℕ) : divPrimePow n (0 : Fin N → ℤ_[ℓ]) = 0 := funext fun _ => zero_div _

theorem quo_mulVec (n : ℕ) (G : Matrix (Fin N') (Fin N) ℤ_[ℓ]) (x : Fin N → ℤ_[ℓ]) : divPrimePow n (G *ᵥ x) = G.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) *ᵥ divPrimePow n x := by
  funext i
  change algebraMap ℤ_[ℓ] ℚ_[ℓ] (∑ j, G i j * x j) / (ℓ : ℚ_[ℓ]) ^ n = ∑ j, algebraMap ℤ_[ℓ] ℚ_[ℓ] (G i j) * (algebraMap ℤ_[ℓ] ℚ_[ℓ] (x j) / (ℓ : ℚ_[ℓ]) ^ n)
  rw [map_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_div_assoc]

theorem red_pow (n : ℕ) : toZModPow n ((ℓ : ℤ_[ℓ]) ^ n) = 0 := by
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]

theorem additive_eq {n : ℕ} (f : (Fin N → ℤ_[ℓ]) → ZMod (ℓ ^ n)) (hf : ∀ x y, f (x + y) = f x + f y) (u : Fin N → ℤ_[ℓ])
    (hu : ∀ i, toZModPow n (u i) = f (Pi.single i 1)) (x : Fin N → ℤ_[ℓ]) : f x = toZModPow n (u ⬝ᵥ x) := by
  let F : (Fin N → ℤ_[ℓ]) →+ ZMod (ℓ ^ n) := AddMonoidHom.mk' f hf
  have key : ∀ (c : ℤ_[ℓ]) v, F (c • v) = toZModPow n c * F v := fun c v => by
    obtain ⟨a, w, rfl⟩ : ∃ (a : ℕ) (w : ℤ_[ℓ]), c = a + (ℓ : ℤ_[ℓ]) ^ n * w := by
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n c)
      exact ⟨c.appr n, w, by linear_combination -hw⟩
    have e : ((a : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ n * w) • v = a • v + (ℓ ^ n) • (w • v) := by
      rw [add_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    rw [e, map_add, map_nsmul, map_nsmul, map_add, map_mul, red_pow, map_natCast, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self]
    ring
  have hx : x = ∑ i, x i • (Pi.single i 1 : Fin N → ℤ_[ℓ]) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : F x = ∑ i, F (x i • (Pi.single i 1 : Fin N → ℤ_[ℓ])) := (congrArg F hx).trans (map_sum F _ _)
  refine h1.trans ?_
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key, map_mul, hu, mul_comm]
  rfl

theorem toMatrix_of {R T₁ T₂ : Type} [CommRing R] [AddCommMonoid T₁] [Module R T₁] [AddCommMonoid T₂] [Module R T₂] (e₁ : (Fin N → R) ≃ₗ[R] T₁)
    (e₂ : (Fin N' → R) ≃ₗ[R] T₂) (P : T₂ →ₗ[R] T₁) (G : Matrix (Fin N') (Fin N) R) (h : ∀ u, P (e₂ u) = e₁ (u ᵥ* G)) :
    LinearMap.toMatrix (Module.Basis.ofEquivFun e₂.symm) (Module.Basis.ofEquivFun e₁.symm) P = Gᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
  change e₁.symm (P (e₂ (Pi.single j 1))) i = G j i
  rw [h, LinearEquiv.symm_apply_apply]
  simp [vecMul]

variable (S : Coord ℓ N M)

def pt (n : ℕ) (x : Fin N → ℤ_[ℓ]) : M := S.p (.ofAdd (divPrimePow n x))

theorem p_zero : S.p (.ofAdd 0) = 1 := map_one S.p

theorem p_pow (z : Fin N → ℚ_[ℓ]) (k : ℕ) : S.p (.ofAdd z) ^ k = S.p (.ofAdd (k • z)) := by rw [ofAdd_nsmul, map_pow]

theorem pt_add (n : ℕ) (x y : Fin N → ℤ_[ℓ]) : pt S n (x + y) = pt S n x * pt S n y := by
  have e : divPrimePow n (x + y) = divPrimePow n x + divPrimePow n y := funext fun i => add_div (x i : ℚ_[ℓ]) (y i) _
  rw [pt, e, ofAdd_add, map_mul]
  rfl

theorem pt_pow (m k : ℕ) (x : Fin N → ℤ_[ℓ]) : pt S (m + k) x ^ ℓ ^ k = pt S m x := by
  have e : (ℓ ^ k) • divPrimePow (m + k) x = divPrimePow m x := by
    funext i
    have := cast_ne (ℓ := ℓ)
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, divPrimePow, divPrimePow, pow_add]
    field_simp
  rw [pt, p_pow, e]
  rfl

theorem pt_torsion (n : ℕ) (x : Fin N → ℤ_[ℓ]) : pt S n x ^ ℓ ^ n = 1 := by
  rw [pt, p_pow, S.ker]
  intro i
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, divPrimePow, mul_div_cancel₀ _ (pow_ne_zero n cast_ne)]
  exact (x i).2

theorem pt_surj (n : ℕ) (y : M) (hy : y ^ ℓ ^ n = 1) : ∃ x, pt S n x = y := by
  obtain ⟨z, hz⟩ := (S.range y).2 ⟨n, hy⟩
  have h : S.p (.ofAdd ((ℓ ^ n) • z.toAdd)) = 1 := by rw [← p_pow, ofAdd_toAdd, hz, hy]
  let x : Fin N → ℤ_[ℓ] := fun i => ⟨_, (S.ker _).1 h i⟩
  have e : divPrimePow n x = z.toAdd := by
    funext i
    change ((ℓ ^ n) • z.toAdd) i / (ℓ : ℚ_[ℓ]) ^ n = _
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ _ (pow_ne_zero n cast_ne)]
  exact ⟨x, by rw [pt, e, ofAdd_toAdd, hz]⟩

theorem pt_inj {n : ℕ} {x y : Fin N → ℤ_[ℓ]} (h : pt S n x = pt S n y) (i : Fin N) : toZModPow n (x i) = toZModPow n (y i) := by
  have h1 := pt_add S n (x - y) y
  rw [sub_add_cancel, h] at h1
  have h2 : pt S n (x - y) = 1 := mul_right_cancel (h1.symm.trans (one_mul _).symm)
  let w : ℤ_[ℓ] := ⟨_, (S.ker _).1 h2 i⟩
  have e : x i - y i = (ℓ : ℤ_[ℓ]) ^ n * w := PadicInt.ext (mul_div_cancel₀ ((x i - y i : ℤ_[ℓ]) : ℚ_[ℓ]) (pow_ne_zero n cast_ne)).symm
  rw [← sub_eq_zero, ← map_sub, e, map_mul, red_pow, zero_mul]

def ch (n : ℕ) (u : Fin N → ℤ_[ℓ]) (y : M) : ZMod (ℓ ^ n) := toZModPow n (u ⬝ᵥ Function.invFun (pt S n) y)

theorem character_point_eq_toZModPow_dotProduct (n : ℕ) (u x : Fin N → ℤ_[ℓ]) : ch S n u (pt S n x) = toZModPow n (u ⬝ᵥ x) := by
  have h := pt_inj S (Function.invFun_eq (f := pt S n) ⟨x, rfl⟩)
  simp only [ch, dotProduct, map_sum, map_mul, h]

theorem integral (T : Coord ℓ N' M') (F : Matrix (Fin N') (Fin N) ℚ_[ℓ])
    (h : ∀ x y, S.p (.ofAdd x) = S.p (.ofAdd y) → T.p (.ofAdd (F *ᵥ x)) = T.p (.ofAdd (F *ᵥ y))) : ∃ G : Matrix (Fin N') (Fin N) ℤ_[ℓ], F = G.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) := by
  have key : ∀ i j, ‖F i j‖ ≤ 1 := fun i j => by
    have h1 : S.p (.ofAdd (Pi.single j 1)) = 1 := (S.ker _).2 fun k => by
      rw [Pi.single_apply]
      split_ifs <;> simp
    have h2 := h _ _ (h1.trans (p_zero S).symm)
    rw [mulVec_zero, p_zero, T.ker] at h2
    have e : (F *ᵥ Pi.single j 1) i = F i j := dotProduct_single_one (F i) j
    exact e ▸ h2 i
  exact ⟨fun i j => ⟨F i j, key i j⟩, rfl⟩

end MainClauses.ArithmeticGeometry.AbelGeometry.Limit
