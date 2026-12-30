import Gln.Results.AllFields.Lifts.AlgebraicRepresentations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model Lifts
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)

namespace HolomorphicFunctoriality
variable {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {m : ℕ}
  {r : LGroup ℂ F E n →* GL (Fin m) ℂ} {ψ : ∀ i, Fam (E i) (n i)} {χ χ' : Fam F m}

theorem move {A A' B : Matrix (Fin m) (Fin m) ℂ} {X X' : GL (Fin m) ℂ} (h : A * X.val = X.val * B) (h' : A' * X'.val = X'.val * B) : A' * (X' * X⁻¹).val = (X' * X⁻¹).val * A := by
  rw [Units.val_mul, ← mul_assoc, h', mul_assoc, mul_assoc, ← Units.mul_inv_cancel_right A X, h, mul_assoc X.val, Units.inv_mul_cancel_left]

theorem iso_at (P : Parameters F ψ) {v} (a : IsLiftAt r ψ χ v) (a' : IsLiftAt r ψ χ' v) : (χ.fin v).Iso (χ'.fin v) := by
  obtain ⟨⟨ι, o⟩, P⟩ := P.fin v
  obtain ⟨l, N, f⟩ := (P ι o).1
  obtain ⟨X, x, y⟩ := a ι l N o f
  obtain ⟨X', x', y'⟩ := a' ι l N o f
  refine ⟨X' * X⁻¹, ?_, fun w => move (x w) (x' w)⟩
  generalize hZ : X' * X⁻¹ = Z
  rw [show (χ'.fin v).N = Z.val * (χ.fin v).N * Z⁻¹.val from FunctorialOperations.Local.eq_of_exp fun c => ?_, Units.inv_mul_cancel_right]
  have e := move (y c (fun i t => (Matrix.isUnit_exp (c • N i t)).unit) fun _ _ => rfl) (y' c _ fun _ _ => rfl)
  rw [hZ] at e
  rw [← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_units_conj, ← e, Units.mul_inv_cancel_right]

theorem iso (P : Parameters F ψ) (a : IsFunctorialLift r ψ χ) (a' : IsFunctorialLift r ψ χ') : χ.Iso χ' := by
  refine ⟨fun v => iso_at P (a.1 v) (a'.1 v), fun τ => ?_⟩
  obtain ⟨θ, rfl⟩ := P.inf.1 τ
  obtain ⟨l, f⟩ := (P.inf.2 θ).1
  obtain ⟨X, x⟩ := a.2 θ l f
  obtain ⟨X', x'⟩ := a'.2 θ l f
  let e : (Fin m → ℂ) ≃ₗ[ℂ] Fin m → ℂ := LinearEquiv.ofLinearMap (X' * X⁻¹).val.mulVecLin (X' * X⁻¹)⁻¹.val.mulVecLin
    (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one]) (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one])
  refine ⟨.mk e fun w => LinearMap.ext fun z => ?_⟩
  have q (z : Fin m → ℂ) : (X' * X⁻¹).val *ᵥ X.val *ᵥ z = X'.val *ᵥ z := by rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨z, rfl⟩ : ∃ y, z = X.val *ᵥ y := ⟨X⁻¹.val *ᵥ z, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  show (X' * X⁻¹).val *ᵥ χ.inf _ w _ = χ'.inf _ w ((X' * X⁻¹).val *ᵥ _)
  rw [x, q, q, x']

theorem step {l : ℕ} (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ) (X g : GL (Fin m) ℂ) (X' : GL (Fin l) ℂ) : X'.val * (r' (X * g * X⁻¹)).val * (r' X).val = (X' * r' X).val * (r' g).val := by
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, mul_assoc, ← map_mul, inv_mul_cancel_right, map_mul, mul_assoc]

theorem comp {l : ℕ} {r' : GL (Fin m) ℂ →* GL (Fin l) ℂ} {Z : Fam F l} (a : IsFunctorialLift r ψ χ) (b : IsLift r' χ Z) : IsFunctorialLift (r'.comp r) ψ Z := by
  have val {X g : GL (Fin m) ℂ} {A} (h : A * X.val = X.val * g.val) : (X * g * X⁻¹).val = A := by rw [Units.val_mul, Units.val_mul, ← h, Units.mul_inv_cancel_right]
  refine ⟨fun v ι l N o f => ?_, fun θ l f => ?_⟩
  · obtain ⟨X, x, y⟩ := a.1 v ι l N o f
    obtain ⟨X', x', y'⟩ := b.fin v
    refine ⟨X' * r' X, fun w => ?_, fun c u e => ?_⟩
    · rw [MonoidHom.comp_apply, ← step, ← x' w _ (val (x w)), Units.val_mul, mul_assoc]
    · rw [MonoidHom.comp_apply, ← step, ← y' c _ (val (y c u e)), Units.val_mul, mul_assoc]
  · obtain ⟨X, x⟩ := a.2 θ l f
    obtain ⟨X', x'⟩ := b.inf (θ.comp (algebraMap F _))
    refine ⟨X' * r' X, fun w z => ?_⟩
    rw [MonoidHom.comp_apply, mulVec_mulVec, ← step, Units.val_mul, ← mulVec_mulVec, x' w (X * r (l w) * X⁻¹) (LinearMap.ext fun y => ?_), mulVec_mulVec, mulVec_mulVec]
    have := x w (X⁻¹.val *ᵥ y)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    exact this.symm

theorem key (Ch : St_chart) (Fi : St_fin) (In : St_inf) {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) (C : Chart F E n) {A} (S : BlockLifts.Splitting C.k A n) (a : ∀ i, Has (C.τ i) (ψ i) (A i)) :
    Parameters F ψ ∧ ∀ m (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsHolomorphic r → ∃ Y, AutomorphicTensorProduct.rank Y = m ∧
      (∀ Y', FunctorialOperations.IsComplexLift S.f S.x ((r.comp C.Φ.toMonoidHom).comp S.β) Y' ↔ Y' = Y) ∧ ∀ χ, IsFunctorialLift r ψ χ ↔ Has C.σ χ Y := by
  have fi := Fi x ε rec L F s E n C ψ A S a
  have inf := In x ε rec L F s E n C ψ A S a
  have P : Parameters F ψ := ⟨fun v => (fi v).1, inf.1⟩
  refine ⟨P, fun m r hol => ?_⟩
  replace hol := (((Ch x ε rec L F s E n).2.2 C).2.2 m r).1.1 hol
  have alg := (lGroups.2.2.2.2.1 C.k s C.K C.le n m _).2 hol
  obtain ⟨Y, rk, one⟩ := (BlockLifts.result.2.2.1 C.k s C.K C.le A n).2 m _ hol ((((BlockLifts.result.2.1 C.k s C.K C.le).2 A).1 n).1 ⟨S⟩)
  have p := ((models.2.2.2.2 x ε rec L).1 C.k F C.σ).1
  have t (χ) (c : Has C.σ χ Y) : IsFunctorialLift r ψ χ := ⟨fun v => (fi v).2 m r χ Y alg c rk ((one S Y).2 rfl), inf.2 m r χ Y alg c rk ((one S Y).2 rfl)⟩
  obtain ⟨χ₀, c⟩ := exists_has p rk
  exact ⟨Y, rk, one S, fun χ => ⟨fun h => ((p.unique m χ₀ Y c).2.1 χ).2 (iso P (t χ₀ c) h), t χ⟩⟩
end HolomorphicFunctoriality
open HolomorphicFunctoriality

theorem a_charts (Ch : St_chart) (Fi : St_fin) (In : St_inf) : A_charts := fun x ε rec L F _ _ s E _ _ _ n => by
  refine ⟨(Ch x ε rec L F s E n).1, fun C m r => ⟨(((Ch x ε rec L F s E n).2.2 C).2.2 m r).1, fun ψ A S χ hol a => ?_⟩⟩
  obtain ⟨Y, -, one, h⟩ := (key Ch Fi In L C S a).2 m r hol
  exact (h χ).trans ⟨fun c => ⟨Y, c, (one Y).2 rfl⟩, fun ⟨Z, c, z⟩ => (one Z).1 z ▸ c⟩

theorem a_liftsL (Li : A_lifts) (Ch : St_chart) (Fi : St_fin) (In : St_inf) : LiftsReduction := fun x ε rec L F _ _ s E _ _ _ n ψ iso => by
  obtain ⟨⟨C⟩, -, ch⟩ := Ch x ε rec L F s E n
  obtain ⟨dg, cen, ch⟩ := ch C
  have D := (models.2.2.2.2 x ε rec L)
  have p := (D.1 C.k F C.σ).1
  have q (i) := (D.1 (C.K i) (E i) (C.τ i)).1
  choose A a using fun i => ((q i).isobaric _ (ψ i)).2.1.1 (iso i)
  obtain ⟨S⟩ := (((BlockLifts.result.2.1 C.k s C.K C.le).2 A).1 n).2 fun i => ((q i).unique _ _ _ (a i)).1
  obtain ⟨P, key⟩ := key Ch Fi In L C S a
  refine ⟨P, fun m r hol => ?_⟩
  obtain ⟨Y, rk, one, h⟩ := key m r hol
  have y := (one Y).2 rfl
  refine ⟨one_of p rk h, fun χ => ⟨⟨fun c => ⟨(p.isobaric m χ).2.1.2 ⟨Y, (h χ).1 c⟩, .of_forall c.1⟩, fun ⟨i, c⟩ => ?_⟩, fun i st => (h χ).trans ?_,
    fun c => ⟨fun t z u e => ?_, fun l r' Z alg => ?_⟩⟩⟩
  · obtain ⟨χ₀, c₀⟩ := exists_has p rk
    exact (h χ).2 (((p.unique m χ₀ Y c₀).2.1 χ).2 ((D.2 F).2.1 m χ₀ χ ((p.isobaric m χ₀).2.1.2 ⟨Y, c₀⟩) i (c.mono fun v => iso_at P (((h χ₀).2 c₀).1 v))))
  · replace st := ((ch m r).2.2 i).1.1 st
    have ind := Side.induced C.le st S y
    obtain rfl : m = n i * Module.finrank F (E i) := (((lGroups.2.2.2.2.2.1 C.k s C.K C.le n i).2.2 m _).1 st).1.trans (congrArg _ (dg i))
    obtain ⟨W, w, -, -, hw⟩ := ind_has inputs (C.comm i) p (q i) (a i)
    exact ⟨fun c => ind_of inputs (C.comm i) c (a i) ind, fun c => (transfers_holds.2.2.2.1 _ _ (C.le i) (A i)).1.unique w ind ▸ hw χ c⟩
  · exact (single p ((h χ).1 c) z).2 (Side.exponent C.le ((ch m r).1.1 hol) S y (fun i => (single (q i) (a i) _).1 (u i)) fun w => (congrArg (fun g => (r g).val) (cen t w)).trans (e w))
  · have al := lGroups.2.2.2.2.1 C.k s C.K C.le n
    have hol' : IsHolomorphic (r'.comp r) := (ch l _).1.2 ((al l _).1 (Side.algebraic_comp ((al m _).2 ((ch m r).1.1 hol)) alg))
    refine ⟨hol', fun z => ?_, comp c⟩
    obtain ⟨Z₀, z₀⟩ := (Li x ε rec L F m l r' χ alg ((p.isobaric m χ).2.1.2 ⟨Y, (h χ).1 c⟩)).1
    exact (z₀ Z).2 (HolomorphicFunctoriality.iso P (comp c ((z₀ Z₀).2 ⟨fun _ => ⟨1, by simp, by simp⟩, fun _ => ⟨.refl _⟩⟩)) z)

end SectionsAndComplements.Close.FunctorialLifts
