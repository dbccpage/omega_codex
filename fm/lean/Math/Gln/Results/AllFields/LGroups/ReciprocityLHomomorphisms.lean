import Gln.Results.AllFields.LGroups.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SatakeParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations SatakeAux
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
namespace AdicHom

variable {k : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ}

def ofComplex {R : Type} [Field R] (σ : ℂ →+* R) : ComplexLGroup k E n →* LGroupOver R k E n where
  toFun a := ⟨fun i t => GeneralLinearGroup.map σ (a.left i t), a.right⟩
  map_one' := SemidirectProduct.ext (funext₂ fun _ _ => map_one (GeneralLinearGroup.map σ)) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext₂ fun _ _ => map_mul (GeneralLinearGroup.map σ) _ _) rfl

theorem trace_conj (a y : ComplexLGroup k E n) (h : a.right = 1) (i t) (m : y.right⁻¹ • t = t) : ((a * y * a⁻¹).left i t).val.trace = (y.left i t).val.trace := by
  obtain ⟨a, _⟩ := a
  obtain rfl := h
  show (a i t * y.left i ((1 : Gal k)⁻¹ • t) * (a i ((1 : Gal k)⁻¹⁻¹ • (1 * y.right)⁻¹ • t))⁻¹).val.trace = _
  rw [one_mul, m, inv_inv, inv_one, one_smul, Units.val_mul, Units.val_mul, trace_units_conj]

variable {ℓ : ℕ} [Fact ℓ.Prime] {j : ∀ i, Qb ≃ₐ[E i] AlgebraicClosure (E i)} (σ : PadicAlgCl ℓ ≃+* ℂ) {ρ : Admissible (PadicAlgCl ℓ) k E n} {τ}

theorem trace_entry (en : HasEntries j ρ τ) (i) (t g : Gal k) (m : (t : GQ)⁻¹ * g * t ∈ Gal (E i)) :
    ((toComplex σ.toRingHom (ρ.1 g)).left i t).val.trace = (GeneralLinearGroup.map σ.toRingHom (τ i ((gal (j i)).symm ⟨_, m⟩))).val.trace := by
  rw [en i _ (t⁻¹ * g * t) (congrArg Subtype.val ((gal (j i)).apply_symm_apply ⟨_, m⟩).symm)]
  exact (congrArg (·.val.trace) (left_conj ((toComplex σ.toRingHom).comp ρ.1) ρ.2 i t g m)).trans (trace_units_conj ..)

end AdicHom
open AdicHom

theorem adicLHomomorphisms (L : LGroupGaloisRepresentationsTheorem) (H : LHomomorphismFunctoriality) : ReciprocityCommutesLHomomorphisms := by
  obtain ⟨⟨-, ⟨-, -, -, -, -, C, -⟩, -⟩, -, -, -, -, -, -, BG, S, Fn, -⟩ := L
  intro k _ s E _ h ℓ _ c j σ f x ρ un att s' E' _ n' u j' h' hu
  let ρ' : Admissible (PadicAlgCl ℓ) k E' n' := ⟨(ofComplex σ.symm.toRingHom).comp (u.comp ((toComplex σ.toRingHom).comp ρ.1)), fun g => (hu.1 _).trans (ρ.2 g)⟩
  have e (g) : toComplex σ.toRingHom (ρ'.1 g) = u (toComplex σ.toRingHom (ρ.1 g)) :=
    SemidirectProduct.ext (funext₂ fun _ _ => Units.ext (Matrix.ext fun _ _ => σ.apply_symm_apply _)) rfl
  have comp (m) (r : _ →* GL (Fin m) ℂ) : composite c σ ρ' r = composite c σ ρ (r.comp u) :=
    MonoidHom.ext fun g => congrArg (fun a => GeneralLinearGroup.map σ.symm.toRingHom (r a)) (e _)
  have geo := (((BG k s E h ℓ c j σ _).2 ρ).2 _ att).2.1
  obtain ⟨A, hA, -⟩ := ((BG k s' E' h' ℓ c j' σ n').2 ρ').1 fun m r a => comp m r ▸ geo m _ (hu.2 m r a)
  obtain ⟨Z, hZ, -⟩ := ((H k s E h f x un).2 s' E' n' u h' hu).1
  obtain ⟨-, -, ⟨l⟩, -⟩ := C k s E f fun i => ⟨h i, un i⟩
  have same (A Z) (a : IsAttached j' σ ρ' A) (z : IsTransfer f x u Z) : A = Z := funext fun i => by
    obtain ⟨τ, en, co⟩ := a
    refine eq_of_recF ?_
    filter_upwards [good (co i) (R := (GeneralLinearGroup.map σ.toRingHom).comp ((τ i).comp (gal (j' i)).symm.toMonoidHom))
      fun g => congrArg (fun a => (τ i a).val.map σ) ((gal (j' i)).symm_apply_apply g),
      (BaseChangeAndInduction.ev_ov' (h := h' i)).2 ((S k s E h ℓ c j σ f x ρ un att).mono fun v p w (q : AutomorphicTensorProduct.und (h' i) w = v) => (q ▸ p.2 l :
        ∃ a : ComplexLGroup .., a.right = 1 ∧ ∀ g, toComplex σ.toRingHom (ρ.1 (l.fin (AutomorphicTensorProduct.und (h' i) w) g).right) = a * normTwistFinite x l _ g * a⁻¹))] with w gd ⟨a, a1, ha⟩
    obtain ⟨t, o⟩ : ∃ t : Gal k, WeilDeligneTheory.Ov (ptV k (AutomorphicTensorProduct.und (h' i) w)) (ptV (E' i) w) (t : GQ)⁻¹ := by
      have O := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := h' i) (w := w) (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
      exact ⟨(⟨_, O.mem⟩ : Gal k)⁻¹, by rw [Subgroup.coe_inv, inv_inv]; exact O⟩
    refine characters.1 _ _ _ fun g p d => ?_
    let γ : WW k (ptV k (AutomorphicTensorProduct.und (h' i) w)).P × SU2 := (⟨_, (o.memW weil).1 (o.leW weil p)⟩, d)
    have e₀ := (l.isFin _ γ).1
    have e₁ : (t : GQ)⁻¹ * γ.1 * t = g := by
      show _ * (_ * _ * _) * _ = _
      group
    have m : g ∈ Gal (E' i) := ((weil.le (ptV (E' i) w)).2 p).2
    have e₂ : (t : GQ)⁻¹ * (l.fin _ γ).right * t = g := by rw [e₀, e₁]
    have m' : (t : GQ)⁻¹ * (l.fin _ γ).right * t ∈ Gal (E' i) := by rwa [e₂]
    have a₁ := (trace_entry σ en i t _ m').trans ((gd.char ⟨_, m'⟩ d (Set.mem_of_eq_of_mem e₂ p)).trans (congrArg (characterAt _ _ · d) e₂))
    rw [e, ha, map_mul, map_mul, map_inv, trace_conj _ _ ((hu.1 a).trans a1) _ _ (by
      rw [hu.1, show (normTwistFinite x l _ γ).right = (l.fin _ γ).right from mul_one _]
      exact (FunctorialityConsequences.fix_iff _ t t).2 m'), (z l i t).1 _ γ (by rwa [e₁]), ← o.eq, e₁] at a₁
    exact (characterAt_ptV _ w g d).symm.trans (a₁.symm.trans (characterAt_ptV _ w g d))
  refine ⟨ρ', e, fun B => ⟨fun b => same B Z b hZ ▸ hZ, fun b => same A B hA b ▸ hA⟩, fun m r Y a => ?_⟩
  rw [comp]
  exact (Fn k s E h ℓ c j σ f x ρ un att m _ (hu.2 m r a)).1 Y

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
