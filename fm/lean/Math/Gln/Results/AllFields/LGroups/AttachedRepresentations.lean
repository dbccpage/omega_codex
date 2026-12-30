import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels
open AutomorphicRepresentation (Fam)

namespace Att
variable {F : Type} [Field F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, Algebra F (E' j)]
  {n : Fin s → ℕ} {n' : Fin s' → ℕ}

def ofComplex {R : Type} [Field R] (σ : ℂ →+* R) : LGroup ℂ F E n →* LGroup R F E n where
  toFun a := ⟨fun i t => GeneralLinearGroup.map σ (a.left i t), a.right⟩
  map_one' := SemidirectProduct.ext (funext₂ fun _ _ => map_one (GeneralLinearGroup.map σ)) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext₂ fun _ _ => map_mul (GeneralLinearGroup.map σ) _ _) rfl

variable [NumberField F] [∀ i, NumberField (E i)] [∀ j, NumberField (E' j)] {x : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) {ℓ : ℕ} [Fact ℓ.Prime]
include L

theorem bg (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) (ι : PadicAlgCl ℓ ≃+* ℂ) : BuzzardGee rec n j ι := ((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).2.2.2.2 ℓ j ι

theorem hol {m : ℕ} (r : LGroup ℂ F E n →* GL (Fin m) ℂ) : IsAlgebraicLRepresentation r ↔ IsHolomorphic r := (((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).1.algebraic m r).1

theorem transfer (cr : A_criterion) (ta : A_transfersA) {ψ : ∀ i, Fam (E i) (n i)} (I : ∀ i, Isobaric rec (ψ i) .univ) {j} {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : Admissible _ F E n}
    (att : IsAttached ψ rec j ι ρ) (u : _ →* LGroup ℂ F E' n') (hu : IsLHom u) : ∃ ρ' : Admissible (PadicAlgCl ℓ) F E' n',
    (∀ g, toComplex ι.toRingHom (ρ'.1 g) = u (toComplex ι.toRingHom (ρ.1 g))) ∧ ∀ j' φ, IsAttached φ rec j' ι ρ' ↔ IsTransfer u ψ φ := by
  let ρ' : Admissible (PadicAlgCl ℓ) F E' n' := ⟨(ofComplex ι.symm.toRingHom).comp (u.comp ((toComplex ι.toRingHom).comp ρ.1)), fun g => (hu.1 _).trans (ρ.2 g)⟩
  have e (g) : toComplex ι.toRingHom (ρ'.1 g) = u (toComplex ι.toRingHom (ρ.1 g)) :=
    SemidirectProduct.ext (funext₂ fun _ _ => Units.ext (Matrix.ext fun _ _ => ι.apply_symm_apply _)) rfl
  have comp (m) (r : _ →* GL (Fin m) ℂ) : composite r ι ρ' = composite (r.comp u) ι ρ :=
    MonoidHom.ext fun g => congrArg (fun a => GeneralLinearGroup.map ι.symm.toRingHom (r a)) (e _)
  have T := ta x ε rec L F s E n ψ I s' E' n' u hu
  have key (j' φ) (a : IsAttached φ rec j' ι ρ') : IsTransfer u ψ φ := by
    have I' := (((bg L j' ι).unique ρ' φ a).2 φ).1 a
    refine (T.weak φ).2 ⟨I'.1, ?_⟩
    filter_upwards [(bg L j ι).satake ρ ψ att, (bg L j' ι).satake ρ' φ a] with v p q c l N o f
    obtain ⟨l', N', f'⟩ := (((parameters L I'.1).fin v).2 c o).1
    obtain ⟨rfl, -, b, b1, hb⟩ := p c l N o f
    obtain ⟨rfl, -, b', b1', hb'⟩ := q c l' N' o f'
    have one : (⟨((u b)⁻¹ * b').left, 1⟩ : LGroup ℂ F E' n') = (u b)⁻¹ * b' := SemidirectProduct.ext rfl (by simp [hu.1, b1, b1'])
    have := isFin_conj ((u b)⁻¹ * b').left f'
    rw [one, show (MulAut.conj ((u b)⁻¹ * b')).toMonoidHom.comp l' = u.comp l from MonoidHom.ext fun w => ?_] at this
    · refine ⟨_, this, fun z a h i t => ?_⟩
      rw [show a = 1 from funext₂ fun i t => Units.ext ((h i t).trans (by simp)), show u ⟨1, 1⟩ = 1 from map_one u]
      simp
    have r : (l' w).right = (l w).right := AlgEquiv.ext fun z => c.injective ((f'.galois w z).trans (f.galois w z).symm)
    have := (hb' w).symm.trans ((e _).trans ((congrArg (fun g => u (toComplex ι.toRingHom (ρ.1 g))) r).trans (congrArg u (hb w))))
    rw [map_mul, map_mul, map_inv] at this
    show (u b)⁻¹ * b' * l' w * ((u b)⁻¹ * b')⁻¹ = u (l w)
    rw [show (u b)⁻¹ * b' * l' w * ((u b)⁻¹ * b')⁻¹ = (u b)⁻¹ * (b' * l' w * b'⁻¹) * u b by group, this]
    group
  refine ⟨ρ', e, fun j' φ => ⟨key j' φ, fun t => ?_⟩⟩
  obtain ⟨φ₀, a⟩ := ((bg L j' ι).automorphic ρ').1 fun m r a => comp m r ▸ ((bg L j ι).automorphic ρ).2 ⟨ψ, att⟩ m _
    ((hol L _).2 (((cr x ε rec L F s E n s' E' n' u).1 hu.1).1.1 hu m r ((hol L r).1 a)))
  obtain ⟨φ₁, h⟩ := T.exist
  exact (((bg L j' ι).unique ρ' φ₀ a).2 φ).2 ⟨((T.weak φ).1 t).1, fun i => iso_trans (iso_symm ((h φ₀).1 (key j' φ₀ a) i)) ((h φ).1 t i)⟩

omit L in
theorem algebraic_cast {m : ℕ} {i i' : Fin s} (h : i = i') {φ : Fam (E i) m} {u} :
    (Isobaric rec (cast (congrArg (fun i => Fam (E i) m) h) φ) u ↔ Isobaric rec φ u) ∧ (Algebraic (cast (congrArg (fun i => Fam (E i) m) h) φ) ↔ Algebraic φ) := by
  subst h
  exact ⟨.rfl, .rfl⟩

theorem algebraic_of_sum {κ : Type} [Fintype κ] {d : κ → ℕ} {m : ℕ} {φ : ∀ i, Fam F (d i)} {ψ : Fam F m} (I : ∀ i, Isobaric rec (φ i) .univ) (ι : PadicAlgCl ℓ ≃+* ℂ) (h : IsSum φ ψ)
    (a : Algebraic ψ) (i) : Algebraic (φ i) := by
  obtain ⟨k, _, ⟨σ⟩⟩ := LiftsAlongModels.exists_model F
  choose B b _ using fun i => has_of L σ (I i)
  have M (r) := (modelsAdic.2 x ε rec L F ℓ r ι).models k σ
  obtain ⟨θ, t⟩ := (M m).1
  exact ((M _).2.2 θ 1 _ _ t (b i)).2.1.2 fun π p => ((M m).2.2 θ 1 _ _ t ((sum_iff b ψ).1 h)).2.1.1 a π (Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, p⟩)
end Att
open Att

theorem a_attachedA (cr : A_criterion) (ta : A_transfersA) (ex : A_examplesB) : A_attachedA := fun x ε rec L F _ _ s E _ _ _ n ψ I ℓ _ j ι ρ att => by
  have G := (FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n
  have lift (m) (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (h : IsHolomorphic r) : ∃ χ, IsFunctorialLift r ψ χ ∧ Corresponds rec ι (composite r ι ρ) χ :=
    ((G.2.1 ψ I).2 m r h).1.imp fun χ c => ⟨(c χ).2 (iso_refl χ), ((bg L j ι).functorial ρ ψ m r χ att ((hol L r).2 h)).2 ((c χ).2 (iso_refl χ))⟩
  refine ⟨fun _ _ _ _ _ _ => transfer L cr ta I att, fun t p d β φ j' b I' tr => ?_, fun m r τ w d h en pu dg => ?_, fun m r v c l N V h o f wd => ?_⟩
  · obtain ⟨-, hb, sum⟩ := ((ex x ε rec L F s E n ψ I).blocks t p d).2 β b
    obtain ⟨ρ', a⟩ := ((bg L j' ι).galois φ).1 fun i => ⟨I' i, algebraic_of_sum L (fun k : {k // p k = p i} => (algebraic_cast k.2).1.2 (I' k)) ι ((sum φ I').1 tr (p i))
      (((bg L j ι).galois ψ).2 ⟨ρ, att⟩ (p i)).2 ⟨i, rfl⟩⟩
    obtain ⟨ρ₀, e, q⟩ := transfer L cr ta I' a β hb
    obtain ⟨y, y1, hy⟩ := (((bg L j ι).unique ρ₀ ψ ((q j ψ).2 tr)).1 ρ).1 att
    exact ⟨ρ', a, toComplex ι.toRingHom y, y1, fun g => (congrArg _ (hy g)).trans (by rw [map_mul, map_mul, map_inv, e])⟩
  · obtain ⟨χ, c, co⟩ := lift m r h
    obtain ⟨τ', en', co'⟩ := att
    obtain rfl := ((bg L j ι).shapiro.2 ρ).1.unique en en'
    have pure {K : Type} [Field K] [NumberField K] {m} {τ : AdicRepresentation K ℓ m} {χ} (co : Corresponds rec ι τ χ) := (((FunctorialLifts.result x ε rec L K).2.2.2.2.1 ℓ m ι).2 τ χ co).pure
    refine (pure co _).2 (((((G.2.1 ψ I).2 m r h).2 χ).2.2 c).1 _ _ (fun i => (pure (co' i) _).1 (pu i)) fun z => ?_)
    refine (dg (fun i => Units.mk0 _ (exp_ne_zero (z * (-(w i : ℝ) / 2 : ℝ)))) _ fun i _ => Algebra.algebraMap_eq_smul_one _).trans (congrArg (· • (1 : LocalCorrespondence.Mat m)) ?_)
    simp only [Units.val_mk0, ← exp_int_mul, ← exp_sum]
    congr 1
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨χ, c', co⟩ := lift m r h
    obtain ⟨X, p, q⟩ := c'.1 v c l N o f
    obtain ⟨Y, p', q'⟩ := ((Place.result.2 x ε rec L F).1 ℓ m ι _ χ co.1 co.2.2.1 co.2.2.2).semisimple co.2.1 v V wd
    refine ⟨Y⁻¹ * X, fun w => FinitePlaceParameters.between (p w) ?_, fun z a e => FinitePlaceParameters.between (q z a e) (FinitePlaceParameters.exp_comm p' z)⟩
    simpa using q' w

end SectionsAndComplements.Close.Gq
