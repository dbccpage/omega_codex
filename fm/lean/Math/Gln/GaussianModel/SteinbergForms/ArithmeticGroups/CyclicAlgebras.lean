import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Datum
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.FieldTheory.Galois.Abelian

noncomputable section

namespace SteinbergForms

open NumberField GaussianFoundations.Ideles

export SteinbergRankThree.Datum (ℓ)

class Base where
  [three : SteinbergRankThree.Datum]
  m : ℕ
  two_le_m : 2 ≤ m
  F : Type
  [field : Field F]
  [numberField : NumberField F]
  [cm : IsCMField F]
  [abelian : IsAbelianGalois ℚ F]
  M : Type
  [fieldM : Field M]
  [numberFieldM : NumberField M]
  [cmM : IsCMField M]
  [abelianM : IsAbelianGalois ℚ M]
  [algebraM : Algebra F M]
  finrank_M : Module.finrank F M = m + 1
  frob : M ≃ₐ[F] M
  orderOf_frob : orderOf frob = m + 1
  frob_spec (x : M) : IsIntegral ℤ x → IsIntegral ℤ ((frob x - x ^ ℓ) / ℓ)
  imag : F
  imag_sq : ∃ d : ℕ, d ≠ 0 ∧ imag ^ 2 = -d
  lam : Fin 2 → Place F
  lam_injective : Function.Injective lam
  embL : Fin 2 → F →+* ℚ_[ℓ]
  norm_embL (i a) : ‖embL i a‖ = ‖algebraMap F ((lam i).adicCompletion F) a‖
  embL_conj (a) : embL 0 (IsCMField.complexConj F a) = embL 1 a

export Base (m two_le_m F M frob frob_spec imag imag_sq lam lam_injective embL norm_embL embL_conj)

attribute [instance_reducible, instance] Base.three Base.field Base.fieldM Base.algebraM
attribute [instance] Base.numberField Base.cm Base.abelian Base.numberFieldM Base.cmM Base.abelianM

variable [Base]

abbrev n : ℕ := m + 1

theorem n_eq : n = m + 1 := rfl
theorem three_le_n : 3 ≤ n := Nat.succ_le_succ two_le_m
theorem n_ne_zero : n ≠ 0 := m.succ_ne_zero
theorem finrank_M : Module.finrank F M = n := Base.finrank_M
theorem orderOf_frob : orderOf frob = n := Base.orderOf_frob

instance : NeZero m := ⟨by have := two_le_m; omega⟩
instance : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (le_trans (by decide) three_le_n)
instance : Countable F := GaussianFoundations.Ideles.countable F
instance : IsGalois F M := IsGalois.tower_top_of_isGalois ℚ F M

def lams : Finset (Place F) := Finset.univ.map ⟨lam, lam_injective⟩

theorem mem_places_iff_exists_index {v} : v ∈ lams ↔ ∃ i, lam i = v := by simp [lams, -Fin.exists_fin_two]
@[simp] theorem lam_mem (i) : lam i ∈ lams := mem_places_iff_exists_index.2 ⟨i, rfl⟩

abbrev Mat (K : Type*) := Matrix (Fin n) (Fin n) K

variable (B : Type) [DivisionRing B] [Algebra F B]

class Cyclic where
  [central : Algebra.IsCentral F B]
  finrank_eq : Module.finrank F B = n ^ 2
  ofM : M →ₐ[F] B
  gen : B
  param : F
  param_ne_zero : param ≠ 0
  gen_mul (x) : gen * ofM x = ofM (frob x) * gen
  gen_pow : gen ^ n = algebraMap F B param
  matM : B →ₐ[F] Mat M
  matM_ofM (x) : matM (ofM x) = .diagonal fun i => (frob ^ i.1) x
  matM_gen (i j) : matM gen i j = if j = i + 1 then if j = 0 then algebraMap F M param else 1 else 0
  split_or (v : Place F) : Nonempty (B →ₐ[F] Mat (v.adicCompletion F)) ∨ (ℓ : 𝓞 F) ∈ v.asIdeal ∧
    (‖algebraMap F (v.adicCompletion F) param‖ = ℓ ∨ ‖algebraMap F (v.adicCompletion F) param‖ = (ℓ : ℝ)⁻¹)

export Cyclic (ofM matM matM_ofM)

attribute [instance] Cyclic.central

instance [Cyclic B] : FiniteDimensional F B := Module.finite_of_finrank_pos (by simp [Cyclic.finrank_eq])

theorem Cyclic.countable [Cyclic B] : Countable B := (Module.finBasis F B).equivFun.injective.countable

structure SplitPrime (p : ℕ) [Fact p.Prime] where
  place : Place F
  emb : F →+* ℚ_[p]
  norm_emb (a) : ‖emb a‖ = ‖algebraMap F (place.adicCompletion F) a‖
  mat : B →+* Mat ℚ_[p]
  mat_algebraMap (a) : mat (algebraMap F B a) = algebraMap ℚ_[p] _ (emb a)

attribute [simp] SplitPrime.mat_algebraMap

end SteinbergForms
