import Gln.Results.AllFields.Lifts.FinitePlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry FinitePlaceParameters
open CharactersWithLocalConditions (Gal Qb)
open AutomorphicRepresentationsGL (plE)
open WeilDeligneTheory (weil)

theorem st_satake (at' : St_attached) : St_satake := fun a ε rec L F _ _ s E _ _ _ n ℓ _ j σ ρ ψ att => by
  obtain ⟨C, j', ρ', A, H, att', e⟩ := at' a ε rec L F s E n ℓ j σ ρ ψ att
  have : IsAlgClosure C.k Qb := ⟨inferInstance, .tower_top (K := ℚ) C.k⟩
  let c := IsAlgClosure.equiv C.k Qb (AlgebraicClosure C.k)
  obtain ⟨S⟩ := ((BlockLifts.result.2.2.2.1 C.k s C.K C.le ℓ c j' σ A n).1 ρ' att').1
  obtain ⟨l⟩ := parameters C S
  let R := (LGroupGaloisRepresentations.toComplex σ.toRingHom).comp ρ'.1
  have right (g) : (R g).right = g := ρ'.2 g
  filter_upwards [(plE C.σ).injective.tendsto_cofinite.eventually ((BlockLifts.result.2.2.2.2.1 C.k s C.K C.le ℓ c j' σ A n S ρ' att').and (inertia C.le))] with v ⟨⟨un, sa⟩, fix⟩ ι l' N' o h
  obtain ⟨b, one, sa⟩ := sa l
  obtain ⟨θ, g, Λ, hΛ, deg, P, ⟨_, l₀, N₀, B⟩, -⟩ := bridge C S l H o
  obtain ⟨π, val, hπ⟩ : ∃ π : _ → _ → Gal C.k, (∀ w z, (π w z : CharactersWithLocalConditions.G) = θ w) ∧
      ∀ w z, Λ (w, z) = C.Φ (⟨1, g⟩ * (b⁻¹ * R (π w z) * b) * (⟨1, g⟩ : FunctorialOperations.ComplexLGroup C.k C.K n)⁻¹) :=
    ⟨fun w z => (l.fin (plE C.σ v) (θ w, z)).right, fun w z => (l.isFin _ (θ w, z)).1, fun w z => (hΛ (w, z)).trans (congrArg (fun x => C.Φ (_ * x * _))
      (eq_mul_of_mul_inv_eq (eq_inv_mul_of_mul_eq ((mul_assoc _ _ _).symm.trans (sa (θ w, z)).symm))))⟩
  obtain ⟨zero, d, d1, hd⟩ := unramified P B (fun z => by
    rw [hπ, show π 1 z = 1 from Subtype.ext ((val _ _).trans (congrArg Subtype.val (map_one θ))), map_one, mul_one, inv_mul_cancel, mul_one, mul_inv_cancel, map_one]) h
  replace hd (w) : Λ (w, 1) = d * l' w * d⁻¹ := hd w
  have key (w) : toComplex σ.toRingHom (ρ.1 (l' w).right) = C.Φ (R (g * π w 1 * g⁻¹)) := e _ _ ((C.eq_gal_iff _ _).2 (by
    have := congrArg SemidirectProduct.right (hd w)
    rw [hπ, C.Φ_right] at this
    replace this : C.gal (g * (b.right⁻¹ * (R (π w 1)).right * b.right) * g⁻¹) = d.right * (l' w).right * d.right⁻¹ := this
    rw [one, d1, right, show (1 : Gal C.k)⁻¹ * π w 1 * 1 = π w 1 from (mul_one _).trans (inv_mul_eq_of_eq_mul (one_mul _).symm)] at this
    exact (eq_mul_inv_of_mul_eq ((mul_one _).trans (one_mul _).symm)).trans this.symm))
  refine ⟨zero, fun w dw => funext₂ fun i t => ?_, C.Φ (R g * b * (⟨1, g⟩ : FunctorialOperations.ComplexLGroup C.k C.K n)⁻¹) * d, ?_, fun w => ?_⟩
  · obtain ⟨y, rfl⟩ := (C.emb i).surjective t
    generalize hγ : π w 1 = γ
    have m : (γ : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup C.k (WeilDeligneTheory.ptV C.k (plE C.σ v)).P := by
      rw [← hγ, val]
      exact (weil.ker (WeilDeligneTheory.ptV C.k (plE C.σ v)) _ (θ w).2).1.1 ((deg w).trans dw)
    have mul (p q : Gal C.k) (z) : (R (p * q)).left i z = (R p).left i z * (R q).left i (p⁻¹ • z) := by rw [map_mul, ← congrArg (·⁻¹ • z) (right p)]; rfl
    have triv (z) : (R γ).left i z = 1 := (congrArg (fun x => GeneralLinearGroup.map σ.toRingHom (x i z)) (un γ m)).trans (map_one _)
    have fin : (R (g * γ * g⁻¹)).left i y = 1 := by
      rw [mul_assoc, mul, mul, triv, one_mul, fix γ m, ← mul, mul_inv_cancel, map_one]
      rfl
    have := congrArg (fun x : LGroup ℂ F E n => x.left i (C.emb i y)) (key w)
    rw [hγ] at this
    exact Units.ext (Matrix.map_injective σ.injective ((congrArg Units.val (this.trans ((C.Φ_left _ i y).trans fin))).trans (Matrix.map_one _ (map_zero σ) (map_one σ)).symm))
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, C.Φ_right, one, d1, right, mul_one, mul_inv_cancel, map_one]
  · have := hd w
    rw [hπ] at this
    show toComplex σ.toRingHom (ρ.1 (l' w).right) = _
    rw [key, show ∀ x : LGroup ℂ F E n, x * d * l' w * (x * d)⁻¹ = x * (d * l' w * d⁻¹) * x⁻¹ from fun x => by group, ← this, ← map_inv, ← map_mul, ← map_mul, map_mul R, map_mul R, map_inv R]
    congr 1
    group

end SectionsAndComplements.Close.FunctorialLifts
