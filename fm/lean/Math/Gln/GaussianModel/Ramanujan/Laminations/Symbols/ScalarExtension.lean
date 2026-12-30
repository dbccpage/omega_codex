import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs
import Gln.GaussianModel.Ramanujan.Variety.Defs

noncomputable section

namespace RamanujanBound.Symbols

open CategoryTheory TensorProduct

variable (k : Type) {K R V : Type} [Field k] [Field K] (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) k] [Ring R] [Algebra (ZMod p) R] [AddCommGroup V]

variable {k} in
def liftPrime (f : k →+ R →+ V) : k ⊗[ZMod p] R →+ V := liftAddHom f fun z a x => by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]

theorem exists_linear [Module k V] (f : R →+ V) : ∃ l : k ⊗[ZMod p] R →ₗ[k] V, ∀ a x, l (a ⊗ₜ x) = a • f x := by
  refine ⟨⟨liftPrime p ((smulAddHom k V).compl₂ f), fun c x => ?_⟩, fun _ _ => rfl⟩
  induction x with
  | tmul a x => exact mul_smul c a (f x)
  | add _ _ a b => simp_all

theorem exists_linear_of_add [Module k V] {Γ : Type} (σ : k ⊗[ZMod p] R →+ V) (P : Submodule k V) (mem : ∀ x, σ x ∈ P) (s t : Γ → V →ₗ[k] V)
    (u v : Γ → R) (h : ∀ γ x, s γ (σ (1 ⊗ₜ u γ * x * 1 ⊗ₜ v γ)) = t γ (σ x)) : ∃ l : k ⊗[ZMod p] R →ₗ[k] V, (∀ x, l x ∈ P) ∧
      (∀ γ x, s γ (l (1 ⊗ₜ u γ * x * 1 ⊗ₜ v γ)) = t γ (l x)) ∧ ∀ x, l (1 ⊗ₜ x) = σ (1 ⊗ₜ x) := by
  obtain ⟨l, e⟩ := exists_linear k p (σ.comp (TensorProduct.mk (ZMod p) k R 1).toAddMonoidHom)
  refine ⟨l, fun x => ?_, fun γ x => ?_, by simp [e]⟩
  · induction x with
    | tmul z x => exact e z x ▸ P.smul_mem z (mem _)
    | add _ _ a b => rw [map_add]; exact add_mem a b
  · induction x with
    | tmul z x => simp [e, ← h]
    | add _ _ a b => simp only [mul_add, add_mul, map_add, a, b]

def overPrime (f : R →+* R) : R →ₐ[ZMod p] R := ⟨f, fun z => congr($(RingHom.ext_zmod (f.comp (algebraMap (ZMod p) R)) (algebraMap _ R)) z)⟩

@[simp] theorem overPrime_apply (f : R →+* R) (x) : overPrime p f x = f x := rfl

theorem isAlgebraic [Formal.IsLocallyFinite k p] : Algebra.IsAlgebraic (ZMod p) k := ⟨fun a =>
  let ⟨_, pos, e⟩ := Formal.IsLocallyFinite.out (p := p) a
  ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) pos.ne' hp.out.one_lt, by simp [e]⟩⟩

variable {k}

theorem countable_point [Countable k] (X : Variety k) [X.Projective] : Countable X.Point := by
  obtain ⟨n, f, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType k X.A)
  have : Countable (MvPolynomial (Fin n) k) := (MvPolynomial.basisMonomials (Fin n) k).repr.injective.countable
  have := s.countable
  have : Countable (Ideal X.A) := Function.Surjective.countable (f := fun t : Finset X.A => Ideal.span t) IsNoetherian.noetherian
  exact Function.Injective.countable (f := Variety.Point.ideal) fun _ _ => Variety.Point.ext

variable {D : Type} [SmallCategory D] [Preadditive D] [Linear K D] {W W' : D} (ι : k →+* K) (ρ : R →+* End W)

def extend : k ⊗[ZMod p] R →+* End W :=
  let f := liftPrime p (((smulAddHom K (End W)).compl₂ ρ.toAddMonoidHom).comp ι.toAddMonoidHom)
  have e a x : f (a ⊗ₜ x) = ι a • ρ x := rfl
  { f with
    map_one' := (e 1 1).trans (by rw [map_one, map_one, one_smul])
    map_mul' x y := by
      change f _ = f x * f y
      induction x with
      | add _ _ a b => simp only [add_mul, map_add, a, b]
      | tmul a x =>
        induction y with
        | add _ _ a b => simp only [mul_add, map_add, a, b]
        | tmul b y => simp only [Algebra.TensorProduct.tmul_mul_tmul, e, map_mul, smul_mul_smul_comm] }

theorem extend_tmul (a x) : (extend p ι ρ (a ⊗ₜ x)).asHom = ι a • (ρ x).asHom := rfl

@[simp] theorem extend_one_tmul (x) : extend p ι ρ (1 ⊗ₜ x) = ρ x := (extend_tmul ..).trans (by rw [map_one, one_smul])

@[simp] theorem extend_algebraMap (a) : extend p ι ρ (algebraMap k _ a) = ι a • 𝟙 W := (extend_tmul p ι ρ a 1).trans (by rw [map_one]; rfl)

theorem extend_natural {ρ' : R →+* End W'} {f : W ⟶ W'} (φ : R →ₐ[ZMod p] R) (h : ∀ x, (ρ x).asHom ≫ f = f ≫ (ρ' (φ x)).asHom) (x) :
    (extend p ι ρ x).asHom ≫ f = f ≫ (extend p ι ρ' (Algebra.TensorProduct.map (.id k k) φ x)).asHom := by
  induction x with
  | tmul a x => rw [Algebra.TensorProduct.map_tmul, extend_tmul, extend_tmul, Linear.smul_comp, Linear.comp_smul, h]; rfl
  | add _ _ a b => simp only [map_add]; exact (Preadditive.add_comp ..).trans ((congrArg₂ _ a b).trans (Preadditive.comp_add ..).symm)

end RamanujanBound.Symbols
