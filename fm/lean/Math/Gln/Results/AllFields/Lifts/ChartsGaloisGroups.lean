import Gln.Results.AllFields.Lifts.Defs
import Mathlib.FieldTheory.Galois.Profinite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Qb Gal)

theorem exists_closure {F E : Type} [Field F] [Field E] [Algebra F E] (t : Emb F E) :
    ∃ j : AlgebraicClosure E ≃ₐ[F] AlgebraicClosure F, ∀ y, j (algebraMap E _ y) = t y := by
  let _ := t.toRingHom.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a => (t.commutes a).symm
  have : IsAlgClosure E (AlgebraicClosure F) := ⟨inferInstance, .tower_top (K := F) E⟩
  exact ⟨(IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure F)).restrictScalars F, (IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure F)).commutes⟩

theorem exists_act {F E : Type} [Field F] [Field E] [Algebra F E] (t u : Emb F E) : ∃ g : Γ F, act g t = u := by
  obtain ⟨a, ha⟩ := exists_closure t
  obtain ⟨b, hb⟩ := exists_closure u
  exact ⟨a.symm.trans b, AlgHom.ext fun y => show b (a.symm (t y)) = u y by rw [← ha, a.symm_apply_apply, hb]⟩

theorem exists_over {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] (_ : IsAlgClosure K L) (σ : K ≃+* F) :
    ∃ J : L ≃+* AlgebraicClosure F, ∀ a, J (algebraMap K L a) = algebraMap F _ (σ a) :=
  ⟨_, IsAlgClosure.equivOfEquiv_algebraMap L (AlgebraicClosure F) σ⟩

theorem mem_gal {k : Fld} {g : CharactersWithLocalConditions.G} : g ∈ Gal k ↔ ∀ y : k, g y = y := (IntermediateField.mem_fixingSubgroup_iff k g).trans Subtype.forall'

section
variable {k : Fld} {F : Type} [Field F] {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} (lies : ∀ a : k, J a = algebraMap F _ (σ a))

variable (σ) in
theorem exists_lies : ∃ J : Qb ≃+* AlgebraicClosure F, ∀ a : k, J a = algebraMap F _ (σ a) := exists_over ⟨inferInstance, .tower_top (K := ℚ) k⟩ σ

def galOf : Gal k ≃* Γ F where
  toFun g := AlgEquiv.ofRingEquiv (f := J.symm.trans (g.1.toRingEquiv.trans J)) fun x => show J (g.1 (J.symm _)) = _ by
    obtain ⟨a, rfl⟩ := σ.surjective x
    rw [← lies, J.symm_apply_apply, mem_gal.1 g.2]
  invFun γ := ⟨(J.trans (γ.toRingEquiv.trans J.symm)).toRatAlgEquiv, mem_gal.2 fun a => show J.symm (γ (J a)) = a by
    rw [lies, γ.commutes, ← lies, J.symm_apply_apply]⟩
  left_inv g := Subtype.ext (AlgEquiv.ext fun z => show J.symm (J (g.1 (J.symm (J z)))) = g.1 z by rw [J.symm_apply_apply, J.symm_apply_apply])
  right_inv g := AlgEquiv.ext fun z => show J (J.symm (g (J (J.symm z)))) = g z by rw [J.apply_symm_apply, J.apply_symm_apply]
  map_mul' g g' := AlgEquiv.ext fun z => show J (g.1 (g'.1 (J.symm z))) = J (g.1 (J.symm (J (g'.1 (J.symm z))))) by rw [J.symm_apply_apply]

theorem galOf_apply (g : Gal k) (z) : galOf lies g (J z) = J (g.1 z) := congrArg (fun y => J (g.1 y)) (J.symm_apply_apply z)

theorem continuous_galOf_symm : Continuous (galOf lies).symm := by
  refine continuous_induced_rng.2 (continuous_of_continuousAt_one ((Gal k).subtype.comp (galOf lies).symm.toMonoidHom) fun U hU => ?_)
  rw [map_one] at hU
  obtain ⟨N, fin, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  let b := Module.finBasis ℚ N
  have o : ∀ᶠ g : Γ F in 𝓝 1, ∀ i, g (J (b i)) = J (b i) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := F) (J (b i))).mem_nhds (one_mem (MulAction.stabilizer (Γ F) (J (b i))))
  refine mem_map.2 (mem_of_superset o fun g hg => sub ((IntermediateField.mem_fixingSubgroup_iff N _).2 fun x hx => ?_))
  exact LinearMap.congr_fun (b.ext (f₁ := ((galOf lies).symm g).1.toLinearMap.comp N.val.toLinearMap) (f₂ := N.val.toLinearMap) fun i =>
    (congrArg J.symm (hg i)).trans (J.symm_apply_apply _)) ⟨x, hx⟩

theorem continuous_galOf [CharZero F] : Continuous (galOf lies) :=
  Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (galOf lies).symm.toEquiv) (continuous_galOf_symm lies)

section
variable {K : Fld} {E : Type} [Field E] [Algebra F E] {le : k ≤ K} {τ : K ≃+* E} (comm : ∀ a : k, τ (AutomorphicRepresentationsGL.incl le a) = algebraMap F E (σ a))

def baseOf : Emb F E :=
  { J.toRingHom.comp ((algebraMap K Qb).comp τ.symm.toRingHom) with
    commutes' x := show J (τ.symm _ : K) = _ by
      obtain ⟨a, rfl⟩ := σ.surjective x
      rw [← comm, τ.symm_apply_apply, ← lies]
      rfl }

theorem act_baseOf (u : Gal k) (y : K) : act (galOf lies u) (baseOf lies comm) (τ y) = J (u.1 y) :=
  (galOf_apply lies u (τ.symm (τ y) : K)).trans (by rw [τ.symm_apply_apply])

theorem act_baseOf_iff (u u' : Gal k) : act (galOf lies u) (baseOf lies comm) = act (galOf lies u') (baseOf lies comm) ↔ u⁻¹ * u' ∈ (Gal K).subgroupOf (Gal k) := by
  refine AlgHom.ext_iff.trans (τ.surjective.forall.trans (.trans (forall_congr' fun y => ?_) (mem_gal (g := u.1⁻¹ * u'.1)).symm))
  rw [act_baseOf, act_baseOf, J.injective.eq_iff, eq_comm]
  exact u.1.symm_apply_eq.symm

def embOf : LocalLanglandsTheory.Emb k K ≃ Emb F E := .ofBijective
  (Quotient.lift (fun u => act (galOf lies u) (baseOf lies comm)) fun u u' h => (act_baseOf_iff lies comm u u').2 (QuotientGroup.leftRel_apply.1 h))
  ⟨fun u u' => Quotient.inductionOn₂ u u' fun u u' h => QuotientGroup.eq.2 ((act_baseOf_iff lies comm u u').1 h), fun t => by
    obtain ⟨g, rfl⟩ := exists_act (baseOf lies comm) t
    obtain ⟨u, rfl⟩ := (galOf lies).surjective g
    exact ⟨(u : LocalLanglandsTheory.Emb k K), rfl⟩⟩

theorem embOf_apply (u : Gal k) (y : K) : embOf lies comm u (τ y) = J (u.1 y) := act_baseOf lies comm u y

theorem act_embOf (g : Gal k) (t : LocalLanglandsTheory.Emb k K) : act (galOf lies g) (embOf lies comm t) = embOf lies comm (g • t) :=
  Quotient.inductionOn t fun u => (congrArg (act · (baseOf lies comm)) (map_mul (galOf lies) g u)).symm
end

variable {s : ℕ} {K : Fin s → Fld} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {le : ∀ i, k ≤ K i} {τ : ∀ i, K i ≃+* E i}
  (comm : ∀ i (a : k), τ i (AutomorphicRepresentationsGL.incl (le i) a) = algebraMap F (E i) (σ a)) {R : Type} [Field R] {n : Fin s → ℕ}
def groupOf {φ : Gal k →* MulAut (LGroupGaloisRepresentations.DualOver R k K n)} (hφ : ∀ g U i t, φ g U i t = U i (g⁻¹ • t)) : LGroupGaloisRepresentations.DualOver R k K n ⋊[φ] Gal k ≃* LGroup R F E n where
  toFun a := ⟨fun i t => a.left i ((embOf lies (comm i)).symm t), galOf lies a.right⟩
  invFun b := ⟨fun i t => b.left i (embOf lies (comm i) t), (galOf lies).symm b.right⟩
  left_inv a := SemidirectProduct.ext (funext₂ fun i t => congrArg (a.left i) (Equiv.symm_apply_apply _ t)) (MulEquiv.symm_apply_apply _ _)
  right_inv b := SemidirectProduct.ext (funext₂ fun i t => congrArg (b.left i) (Equiv.apply_symm_apply _ t)) (MulEquiv.apply_symm_apply _ _)
  map_mul' a b := SemidirectProduct.ext (funext₂ fun i t => by
    obtain ⟨t, rfl⟩ := (embOf lies (comm i)).surjective t
    show a.left i _ * φ a.right b.left i _ = a.left i _ * b.left i ((embOf lies (comm i)).symm (act (galOf lies a.right)⁻¹ _))
    rw [hφ, ← map_inv, act_embOf, Equiv.symm_apply_apply, Equiv.symm_apply_apply]) (map_mul (galOf lies) a.right b.right)
end

namespace Chart
variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (C : Chart F E n)

def gal : Gal C.k ≃* Γ F := galOf C.lies
def emb (i) : LocalLanglandsTheory.Emb C.k (C.K i) ≃ Emb F (E i) := embOf C.lies (C.comm i)
def Ψ (R : Type) [Field R] : LGroupGaloisRepresentations.LGroupOver R C.k C.K n ≃* LGroup R F E n := groupOf C.lies C.comm fun _ _ _ _ => rfl

theorem gal_apply (g : Gal C.k) (z) : C.gal g (C.J z) = C.J (g.1 z) := galOf_apply C.lies g z
theorem eq_gal_iff (g : Gal C.k) (γ : Γ F) : (∀ z, γ (C.J z) = C.J (g.1 z)) ↔ γ = C.gal g :=
  ⟨fun h => AlgEquiv.ext (C.J.surjective.forall.2 fun z => (h z).trans (C.gal_apply g z).symm), fun h => h ▸ C.gal_apply g⟩
theorem continuous_gal [CharZero F] : Continuous C.gal := continuous_galOf C.lies
theorem continuous_gal_symm : Continuous C.gal.symm := continuous_galOf_symm C.lies
theorem emb_apply (i) (u : Gal C.k) (y : C.K i) : C.emb i u (C.τ i y) = C.J (u.1 y) := embOf_apply C.lies (C.comm i) u y
theorem eq_emb_iff (i) (u : Gal C.k) (t : Emb F (E i)) : (∀ y : C.K i, t (C.τ i y) = C.J (u.1 y)) ↔ t = C.emb i u :=
  ⟨fun h => AlgHom.ext ((C.τ i).surjective.forall.2 fun y => (h y).trans (C.emb_apply i u y).symm), fun h => h ▸ C.emb_apply i u⟩
theorem act_emb (g : Gal C.k) (i t) : act (C.gal g) (C.emb i t) = C.emb i (g • t) := act_embOf C.lies (C.comm i) g t
theorem Φ_right (a) : (C.Φ a).right = C.gal a.right := (C.eq_gal_iff _ _).1 (C.right a)
theorem Φ_left (a i t) : (C.Φ a).left i (C.emb i t) = a.left i t := Quotient.inductionOn t fun u => C.left a i u _ (C.emb_apply i u)
theorem Φ_eq (a) : C.Φ a = ⟨fun i t => a.left i ((C.emb i).symm t), C.gal a.right⟩ :=
  SemidirectProduct.ext (funext₂ fun i t => by rw [← C.Φ_left, Equiv.apply_symm_apply]) (C.Φ_right a)
theorem Φ_symm_eq (b) : C.Φ.symm b = ⟨fun i t => b.left i (C.emb i t), C.gal.symm b.right⟩ := by
  obtain ⟨a, rfl⟩ := C.Φ.surjective b
  rw [MulEquiv.symm_apply_apply, C.Φ_right, MulEquiv.symm_apply_apply]
  exact SemidirectProduct.ext (funext₂ fun i t => (C.Φ_left a i t).symm) rfl
variable {R : Type} [Field R]
theorem Ψ_right (a) : (C.Ψ R a).right = C.gal a.right := rfl
theorem Ψ_left (a i t) : (C.Ψ R a).left i (C.emb i t) = a.left i t := congrArg (a.left i) ((C.emb i).symm_apply_apply t)
theorem toComplex_Ψ (f : R →+* ℂ) (a) : toComplex f (C.Ψ R a) = C.Φ (LGroupGaloisRepresentations.toComplex f a) := (C.Φ_eq (LGroupGaloisRepresentations.toComplex f a)).symm
end Chart

end SectionsAndComplements.Close.FunctorialLifts
