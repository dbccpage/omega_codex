import Gln.Results.AllFields.WeightFiltration.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange

set_option autoImplicit false

noncomputable section

open Function TensorProduct

namespace MainClauses.ArithmeticGeometry.Mixed

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] {A B : Tower G ℓ}

theorem Dual.red (x : A.lim) {n m : ℕ} (h : m ≤ n) : A.red h (x.1 n) = x.1 m :=
  (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 x.2 n) m) h

def Dual.ev (A : Tower G ℓ) (n : ℕ) : A.lim →ₗ[ℤ_[ℓ]] A.M n := LinearMap.proj n ∘ₗ A.lim.subtype

theorem Dual.injective {b : ∀ n, A.M n →ₗ[ℤ_[ℓ]] B.M n →ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.Zn ℓ n} {P : A.lim →ₗ[ℤ_[ℓ]] B.lim →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
    {β : ℚ_[ℓ] ⊗[ℤ_[ℓ]] A.lim →ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] B.lim →ₗ[ℚ_[ℓ]] ℚ_[ℓ]}
    (hP : ∀ n x y, (PadicInt.toZModPow n (P x y) : ZMod (ℓ ^ n)) = b n (x.1 n) (y.1 n))
    (hβ : ∀ x y, β (1 ⊗ₜ x) (1 ⊗ₜ y) = (P x y : ℚ_[ℓ])) (lifts : B.Lifts) (inj : ∀ n, Injective (b n)) : Injective β := by
  obtain ⟨N, hN⟩ := lifts
  refine (injective_iff_map_eq_zero β).2 fun x hx => EtaleCohomologyTheory.nondeg_abs P β hβ N (fun t ht => Subtype.ext (funext fun n => ?_)) x
    fun y => LinearMap.congr_fun hx y
  refine (injective_iff_map_eq_zero (b n)).1 (inj n) ((ℓ : ℤ_[ℓ]) ^ N • t.1 n) (LinearMap.ext fun y => ?_)
  obtain ⟨s, hs⟩ := hN n y
  rw [LinearMap.map_smul₂, ← map_smul, ← hs]
  exact (hP n t s).symm.trans (by rw [ht s, map_zero]; rfl)

theorem dual (tow : TowerLimitLaws) : St_Dual := fun G ℓ _ A B χ b h => by
  refine ⟨fun fin inj n => ?_, ?_⟩
  · have := fin n
    have := EtaleCohomologyTheory.neZero_prime_pow₄ (l := ℓ) n
    have : Finite (EtaleCohomologyTheory.Zn ℓ n) := inferInstanceAs (Finite (ZMod (ℓ ^ n)))
    have : Finite (B.M n →ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.Zn ℓ n) := .of_injective _ DFunLike.coe_injective
    exact .of_injective _ (inj n)
  obtain ⟨⟨P, β⟩, ⟨hP, hβ⟩, -⟩ := EtaleCohomologyTheory.exists_limit_pairing (M := A.lim) (N := B.lim)
    (fun n => (b n).compl₁₂ (Dual.ev A n) (Dual.ev B n))
    fun n m e x y => (h.red e (x.1 n) (y.1 n)).trans (by rw [Dual.red, Dual.red]; rfl)
  replace hP : ∀ n x y, (PadicInt.toZModPow n (P x y) : ZMod (ℓ ^ n)) = b n (x.1 n) (y.1 n) := hP
  replace hβ : ∀ x y, β (1 ⊗ₜ x) (1 ⊗ₜ y) = (P x y : ℚ_[ℓ]) := hβ
  refine ⟨β, fun g x y => ?_, Dual.injective hP hβ, Dual.injective (b := fun n => (b n).flip) (P := P.flip) (β := β.flip)
    (fun n y x => hP n x y) fun y x => hβ x y⟩
  have key := EtaleCohomologyTheory.padic_bilinear_ext_one_tmul ((χ g : ℚ_[ℓ]) • β.compl₁₂ ((A.limMap A (A.act g)).baseChange ℚ_[ℓ]) ((B.limMap B (B.act g)).baseChange ℚ_[ℓ])) β
    fun x y => by
      have e : χ g * P (A.limMap A (A.act g) x) (B.limMap B (B.act g) y) = P x y := PadicInt.ext_of_toZModPow.1 fun n => by
        rw [map_mul, hP, hP, (tow G ℓ).act h.left, (tow G ℓ).act h.right]
        exact h.act g n _ _
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        hβ, hβ, ← e, PadicInt.coe_mul, smul_eq_mul]
  exact LinearMap.congr_fun₂ key x y

end MainClauses.ArithmeticGeometry.Mixed
