import Gln.Results.AllFields.LGroups.HodgeCocharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry FunctorialLifts FunctorialLifts.Weil Place ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.WeilToGaloisMap
open ArchimedeanLanglandsParameter (W)
open AutomorphicRepresentation (Fam)

namespace Hodge
variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {la mu : ℂˣ →* Dual ℂ F E n}

section
variable {τ : F →+* ℂ} {l : W τ →* LGroup ℂ F E n} (H : IsHodge l la mu)
include H

theorem form (i t) : ∃ X p q, (∀ z, la z i t = X * cochar p z * X⁻¹) ∧ ∀ z, mu z i t = X * cochar q z * X⁻¹ :=
  have ⟨X, p, q, h⟩ := H.1 i t
  ⟨X, p, q, fun z => eq_mul_inv_of_mul_eq (Units.ext (h z).1), fun z => eq_mul_inv_of_mul_eq (Units.ext (h z).2)⟩

theorem good (i t) : (Good fun g => la g.1 i t * mu g.2 i t) ∧ (Good fun g => (la g.1 i t * mu g.2 i t)⁻¹) ∧ Good fun g => la g.2 i t * mu g.1 i t := by
  obtain ⟨X, p, q, a, b⟩ := form H i t
  exact ⟨by simpa using (Good.conj a 1 0).mul (.conj b 0 1), by simpa using (Good.conj b 0 (-1)).mul (.conj a (-1) 0), by simpa using (Good.conj a 0 1).mul (.conj b 1 0)⟩

theorem weights {m : ℕ} {r : LGroup ℂ F E n →* GL (Fin m) ℂ} (alg : IsAlgebraicLRepresentation r) {a : Representation ℂ (W τ) (Fin m → ℂ)} {b p q} (d : IsHodgeBasis a b p q) {Y : GL (Fin m) ℂ}
    (y : ∀ w z, a w (Y.val *ᵥ z) = Y.val *ᵥ (r (l w)).val *ᵥ z) (z : ℂˣ) : (r ⟨la z⁻¹, 1⟩).val.trace = ((Finset.univ.val.map p).map fun b => (z : ℂ) ^ b).sum := by
  obtain ⟨X, x⟩ := exists_matrix b
  have reg := Subalgebra.sum_mem _ (t := Finset.univ) fun b _ => alg.2 b b
  rw [Finset.sum_fn] at reg
  have := eq_of_weil (f := fun g => (r ⟨la g.1 * mu g.2, 1⟩).val.trace) (mem_regular reg fun i t => ⟨(good H i t).1, (good H i t).2.1⟩)
    (sum_mem (t := Finset.univ) fun b _ => Submodule.subset_span ⟨(-p b, -q b), rfl⟩) (fun u => by
      have y : mat a _ * Y = Y * r (l (toW τ u)) := Units.ext ((intertwine_iff ..).1 (y _))
      rw [← H.2 (toW τ u) u rfl, eq_inv_mul_of_mul_eq y.symm, eq_mul_inv_of_mul_eq ((basis_iff x).1 d _ u rfl), ← mul_assoc, Units.val_mul, Units.val_mul, trace_units_conj',
        Units.val_mul, Units.val_mul, trace_units_conj, cochar_mul, trace_diagonal, Finset.sum_apply]
      rfl) (z⁻¹, 1)
  simpa [monomial, List.sum_ofFn] using this

variable {w : W τ} (e : w.1 = quatJUnit)
include e

theorem swap (g : ℂˣ × ℂˣ) : l w * ⟨la g.1 * mu g.2, 1⟩ = ⟨la g.2 * mu g.1, 1⟩ * l w :=
  SemidirectProduct.ext (funext₂ fun i t => Units.ext (Matrix.ext fun b c => eq_of_weil (((Good.const _).mul (good H i _).1) b c) (((good H i t).2.2.mul (.const _)) b c) (fun u => by
    have : l w * ⟨la u * mu (star u), 1⟩ = ⟨la (star u) * mu (star (star u)), 1⟩ * l w := by
      rw [← H.2 (toW τ u) u rfl, ← H.2 (toW τ (star u)) _ rfl, ← map_mul, ← map_mul]
      exact congrArg l (Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, e]; exact j_mul u))
    rw [star_star] at this
    exact congrArg (fun a => (a.left i t).val b c) this) g)) ((mul_one _).trans (one_mul _).symm)

theorem square : l w * l w = ⟨la (-1) * mu (-1), 1⟩ := by
  rw [← map_mul, H.2 _ (-1) (by rw [Subgroup.coe_mul, e, j_sq]; rfl), show star (-1 : ℂˣ) = -1 from Units.ext (by simp)]

theorem involution {z : ℂˣ} (hz : (z : ℂ) = I) : l w * ⟨la z * mu z, 1⟩ * (l w * ⟨la z * mu z, 1⟩) = 1 := by
  rw [mul_assoc, ← mul_assoc _ (l w), ← swap H e (z, z), ← mul_assoc, ← mul_assoc, square H e]
  refine SemidirectProduct.ext (funext₂ fun i t => ?_) rfl
  obtain ⟨X, p, q, a, b⟩ := form H i t
  have c (u) : la u i t * mu u i t = MulAut.conj X (cochar (p + q) u) := by rw [a, b, cochar_add, map_mul]; rfl
  show la _ i t * mu _ i t * (la z i t * mu z i t) * (la z i t * mu z i t) = 1
  rw [c, c, ← map_mul, ← map_mul, ← map_mul, ← map_mul, show -1 * z * z = 1 from Units.ext (by simp [hz]), map_one, map_one]
end

variable [∀ i, NumberField (E i)] {ψ : ∀ i, Fam (E i) (n i)} {θ : AlgebraicClosure F →+* ℂ} {l} (h : IsInf ψ θ l)
include h

theorem entry (i t) : ∃ Y, ∀ (w' : W (θ.comp t.toRingHom)) w, w'.1 = w.1 → mat ((ψ i).inf _) w' * Y = Y * (l w).left i t :=
  (h.entry i t).imp fun _ y w' w e => Units.ext ((intertwine_iff ..).1 (y w' w e))

theorem exists_hodge (B : ∀ i τ, ∃ b p q, IsHodgeBasis ((ψ i).inf τ) b p q) : ∃ la mu, IsHodge l la mu := by
  choose Y hY using entry h
  choose b p q hb using fun i (t : Emb F (E i)) => B i (θ.comp t.toRingHom)
  choose X hX using fun i t => exists_matrix (b i t)
  let c (p : ∀ i, Emb F (E i) → Fin (n i) → ℤ) : ℂˣ →* Dual ℂ F E n := .pi fun i => .pi fun t => (MulAut.conj ((Y i t)⁻¹ * X i t)).toMonoidHom.comp (cochar (-p i t))
  refine ⟨c p, c q, fun i t => ⟨_, -p i t, -q i t, fun z => ⟨congrArg Units.val (inv_mul_cancel_right _ _), congrArg Units.val (inv_mul_cancel_right _ _)⟩⟩,
    fun w z e => SemidirectProduct.ext (funext₂ fun i t => .trans ?_ (map_mul (MulAut.conj ((Y i t)⁻¹ * X i t)) _ _)) (rel_uniq θ (h.galois w) (rel_one_of_inC θ ((inC_iff_exists_eq_coe _).2 ⟨z, e⟩)))⟩
  rw [eq_inv_mul_of_mul_eq (hY i t (toW _ z) w (Units.ext e.symm)).symm, eq_mul_inv_of_mul_eq ((basis_iff (hX i t)).1 (hb i t) _ z rfl), MulAut.conj_apply]
  group

theorem conjugation {rec} {ℓ : ℕ} [Fact ℓ.Prime] {j} {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : Admissible _ F E n} {τ} (en : HasEntries j ρ τ) (C : ∀ i, IsCompatible rec ι (τ i) (ψ i)) (H : IsHodge l la mu)
    {w} (e : w.1 = quatJUnit) {z : ℂˣ} (hz : (z : ℂ) = I) : ∃ a : LGroup ℂ F E n, a.right = 1 ∧ toComplex ι.toRingHom (ρ.1 (l w).right) = a * (⟨la z * mu z, 1⟩ * l w) * a⁻¹ := by
  have e' : w.1 = quatJUnit * complexUnitToQuat 1 := by rw [map_one, mul_one, e]
  rw [← swap H e (z, z)]
  refine conj_involution (involution H e hz) (by rw [← map_mul, ← map_mul, ← SemidirectProduct.mul_right, square H e, map_one, map_one]) ((ρ.2 _).trans (mul_one _).symm) fun i t f => ?_
  replace f : act (l w).right t = t := f
  have f' : act (l w).right⁻¹ t = t := AlgHom.ext fun y => (l w).right.symm_apply_eq.2 (AlgHom.congr_fun f y).symm
  let w' : W (θ.comp t.toRingHom) := ⟨_, Infinite.mem t (h.galois w) w.2 f⟩
  obtain ⟨c, hc⟩ := conj_ex θ (real e')
  obtain rfl := rel_uniq θ (h.galois w) (rel_conj_of_inJ θ (e' ▸ inJ 1) hc)
  obtain ⟨γ, g⟩ := exists_act ((j i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _)) t
  let θ' := θ.comp ((j i).trans γ).toAlgHom.toRingHom
  have o : θ'.comp (algebraMap (E i) _) = θ.comp t.toRingHom := g ▸ rfl
  obtain ⟨c, hc'⟩ := conj_ex θ' (o ▸ real (w := w') e')
  obtain ⟨Y, y⟩ := entry h i t
  obtain ⟨X, p, q, a, b⟩ := form H i t
  obtain ⟨d, x⟩ := exists_basis (Y * X)
  obtain ⟨Z, k⟩ := (C i).sign _ d (-p) (-q) θ' c w' ((basis_iff x).2 fun v u m => by
    rw [← mul_assoc, y v (toW _ u) (Units.ext m), H.2 _ u rfl, neg_neg, neg_neg]
    show Y * (la u i t * mu _ i t) * X = _
    rw [a, b]
    group) o (RingHom.ext fun v => (hc' v).symm) (congrArg Units.val e)
  have k : GeneralLinearGroup.map ι.toRingHom (τ i c) * (Z * (Y * X)) = Z * (mat _ w' * (Y * X)) * cochar (p + q) z := Units.ext (cols.2 fun v => by
    have := k v
    rw [x, ← mat_vec, Pi.neg_apply, Pi.neg_apply, neg_neg, neg_neg, ← hz] at this
    exact this)
  have m : (ρ.1 γ).left i t * τ i c = (ρ.1 (l w).right).left i t * (ρ.1 γ).left i t := by
    have : ρ.1 γ * ρ.1 (γ⁻¹ * ((l w).right * γ)) = ρ.1 (l w).right * ρ.1 γ := by rw [← map_mul, ← map_mul, mul_inv_cancel_left]
    replace : (ρ.1 γ).left i t * (ρ.1 _).left i (act (ρ.1 γ).right⁻¹ t) = _ * (ρ.1 γ).left i (act (ρ.1 _).right⁻¹ t) := congrArg (·.left i t) this
    rw [ρ.2, ρ.2, f'] at this
    rw [en i c (γ⁻¹ * ((l w).right * γ)) fun v => γ.symm_apply_eq.2 (θ.injective ((hc _).trans (hc' v).symm)), ← this, ← g]
    exact congrArg (fun t => _ * (ρ.1 _).left i t) (AlgHom.ext fun v => (γ.symm_apply_apply _).symm)
  refine ⟨GeneralLinearGroup.map ι.toRingHom ((ρ.1 γ).left i t) * Z * Y, ?_⟩
  show GeneralLinearGroup.map ι.toRingHom _ = _ * (_ * (la z * mu z) i (act (l w).right⁻¹ t)) * _
  rw [eq_mul_inv_of_mul_eq m.symm, map_mul, map_mul, map_inv, eq_mul_inv_of_mul_eq k, ← mul_assoc (mat _ _), y w' w rfl, f', Pi.mul_apply, Pi.mul_apply, a, b, cochar_add]
  group

end Hodge
open Hodge

theorem a_attachedC : A_attachedC := fun x ε rec L F _ _ s E _ _ _ n ψ I ℓ _ j ι ρ att => ⟨fun e l h => by
  obtain ⟨R, T, -, -, B⟩ := (FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n
  have ⟨τ, en, co⟩ := att
  have C (i) := (Place.result.2 x ε rec L (E i)).1 ℓ _ ι _ _ (co i).1 (I i) (co i).2.2.2
  refine ⟨exists_hodge h fun i t => ((C i).hodgeTate t).1, fun la mu H => ⟨fun m r w hol => ?_, fun w z o => conjugation h en C H (Units.ext o)⟩⟩
  have alg := (R.algebraic m r).1.2 hol
  obtain ⟨χ, c⟩ := ((T ψ I).2 m r hol).1
  replace c := (c χ).2 (LiftsAlongModels.iso_refl χ)
  have k := ((B ℓ j ι).functorial ρ ψ m r χ att alg).2 c
  obtain ⟨⟨b, p, q, d⟩, y⟩ := ((Place.result.2 x ε rec L F).1 ℓ _ ι _ _ k.1 k.2.2.1 k.2.2.2).hodgeTate (under ι e)
  obtain ⟨Y, u⟩ := c.2 _ l h
  simp only [weights H alg d u]
  exact ((y b p q d e w).1 rfl).trans ⟨fun o _ => o ▸ rfl, fun o => (multiset_eq o).symm⟩⟩

end SectionsAndComplements.Close.Gq
