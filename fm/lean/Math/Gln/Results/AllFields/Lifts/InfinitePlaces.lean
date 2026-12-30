import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.AllFields.Lifts.ArchimedeanParameters
import Gln.Results.AllFields.BlockLifts.Main
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.WeilToGaloisMap Weil
open ArchimedeanLanglandsParameter (W)
open LocalLanglandsTheory (along)
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)

namespace Infinite

section
variable {F K : Type} [Field F] [Field K] [Algebra F K] {θ : AlgebraicClosure F →+* ℂ} {x : (Quaternion ℝ)ˣ} {g : Γ F} (t : Emb F K)

@[reducible] def action : MulAction (Γ F) (Emb F K) where
  smul := act
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem le : W (θ.comp t.toRingHom) ≤ W (θ.comp (algebraMap F _)) := ArchimedeanLanglandsParameter.W_le (RingHom.ext fun y => congrArg θ (t.commutes y))

theorem fixed (h : Rel θ x g) (m : x ∈ W (θ.comp t.toRingHom)) (y) : g (t y) = t y := by
  by_cases z : θ (t y) = 0
  · rw [(map_eq_zero θ).1 z, map_zero]
  exact θ.injective (coe_inj (x.isUnit.mul_right_cancel ((h _).trans (congrArg Units.val (m.2 (Units.mk0 _ (coe_ne z)) ⟨y, rfl⟩)).symm)))

theorem mem (h : Rel θ x g) (m : x ∈ W (θ.comp (algebraMap F _))) (f : act g t = t) : x ∈ W (θ.comp t.toRingHom) := by
  refine ⟨m.1, ?_⟩
  rintro y ⟨a, e⟩
  have := h (t a)
  rw [show g (t a) = t a from AlgHom.congr_fun f a] at this
  ext1
  rw [Units.val_mul, Units.val_mul, e]
  exact this
end

variable {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  {ψ : ∀ i, Fam (E i) (n i)} {θ : AlgebraicClosure F →+* ℂ} {l l' : W (θ.comp (algebraMap F _)) →* LGroup ℂ F E n}

omit [NumberField F] in
theorem unique (a : IsInf ψ θ l) (b : IsInf ψ θ l') : IsConjugate l l' := by
  let _ (i) : MulAction (Γ F) (Emb F (E i)) := action
  let π := SemidirectProduct.rightHom.comp l
  have h' (w) : (l' w).right = π w := rel_uniq θ (b.galois w) (a.galois w)
  choose c hc using fun i => Lift.cocycle π (fun g x => (l g).left i x) (fun g x => (l' g).left i x) (fun g g' x => by rw [map_mul]; rfl)
    (fun g g' x => by rw [map_mul, ← h']; rfl) fun t => by
      obtain ⟨X, p⟩ := a.entry i t
      obtain ⟨Y, q⟩ := b.entry i t
      refine ⟨Y⁻¹ * X, fun w f => ?_⟩
      have p : mat _ _ * X = X * (l w).left i t := Units.ext ((intertwine_iff ..).1 (p ⟨_, mem t (a.galois w) w.2 f⟩ w rfl))
      have q : mat _ _ * Y = Y * (l' w).left i t := Units.ext ((intertwine_iff ..).1 (q ⟨_, mem t (a.galois w) w.2 f⟩ w rfl))
      rw [eq_inv_mul_of_mul_eq q.symm, eq_mul_inv_of_mul_eq p]
      group
  refine ⟨⟨c, 1⟩, rfl, fun g => eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext fun i => funext fun x => ?_) ?_)⟩
  · have := hc i g x
    rw [← h'] at this
    exact this
  · exact (mul_one _).trans ((h' g).trans (one_mul _).symm)

variable (C : Chart F E n)

theorem exists_rep (i) (t : Emb F (E i)) : ∃ u : Gal C.k, ∀ y : C.K i, t (C.τ i y) = C.J (u.1 y) := by
  let φ : C.K i →ₐ[ℚ] Qb := (C.J.symm.toRingHom.comp (t.toRingHom.comp (C.τ i).toRingHom)).toRatAlgHom
  have e (y : C.K i) : t (C.τ i y) = C.J (φ.liftNormal Qb y) := C.J.symm_apply_eq.1 (φ.liftNormal_commutes Qb y).symm
  refine ⟨⟨.ofBijective (φ.liftNormal Qb) (AlgHom.normal_bijective ℚ Qb Qb _), Transfer.mem_gal.2 fun y m => C.J.injective ?_⟩, e⟩
  exact (e (AutomorphicRepresentationsGL.incl (C.le i) ⟨y, m⟩)).symm.trans (by rw [C.comm, t.commutes, ← C.lies])

variable {A : ∀ i, Isob (C.K i)} (S : BlockLifts.Splitting C.k A n) (θ)

theorem along_one : along (θ.comp C.J.toRingHom) 1 C.k = (θ.comp (algebraMap F _)).comp C.σ.toRingHom := RingHom.ext fun a => congrArg θ (C.lies a)

variable {C S θ}
theorem isInf (h : ∀ i, Has (C.τ i) (ψ i) (A i)) {L} (M : IsModel S (θ.comp C.J.toRingHom) (τ := θ.comp (algebraMap F _)) L) :
    IsInf ψ θ ((C.Φ.toMonoidHom.comp S.β).comp L) := by
  let l := (C.Φ.toMonoidHom.comp S.β).comp L
  have right (w z) : (l w).right (C.J z) = C.J ((L w).right.1 z) := (C.right _ z).trans (by rw [S.isBlockEmbedding.right])
  have gal (w) : Rel θ w.1 (l w).right := by
    obtain ⟨u, e⟩ | ⟨u, e⟩ := split w
    · rw [show (l w).right = 1 from AlgEquiv.ext (C.J.surjective.forall.2 fun z => by rw [right, (M.complex w u e).1]; rfl)]
      exact rel_one_of_inC θ (e ▸ inC_complexUnitToQuat u)
    · exact rel_conj_of_inJ θ (e ▸ inJ u) (C.J.surjective.forall.2 fun z => by rw [right]; exact (M.real w u e).1 z)
  refine ⟨gal, fun i t => ?_⟩
  obtain ⟨u, hu⟩ := exists_rep C i t
  let j := Subgroup.inclusion (le (θ := θ) t)
  have fix (w) := fixed t (gal (j w)) w.2
  let D : W (θ.comp t.toRingHom) →* GL (Fin (n i)) ℂ := .mk' (fun w => (l (j w)).left i t) fun a b => by
    rw [map_mul, map_mul]
    exact congrArg (fun y => (l (j a)).left i t * (l (j b)).left i y) (AlgHom.ext fun y => (l (j a)).right.symm_apply_eq.2 (fix a y).symm)
  have val (w) : D w = (S.β (L (j w))).left i u := C.left _ i u t hu
  have al : along (θ.comp C.J.toRingHom) u (C.K i) = (θ.comp t.toRingHom).comp (C.τ i).toRingHom := RingHom.ext fun y => congrArg θ (hu y).symm
  obtain ⟨X, x⟩ := conjugate transfers_holds.2.1 (h i) (L := D) (Normal.semisimple 1 fun w => ⟨_, (mul_one _).trans (one_mul _).symm, by
      obtain ⟨a, y, e⟩ := M.form (j w)
      exact normal_entry S a y i u (by rw [val, e])⟩)
    ⟨fun w z e => by rw [val, ← al, (M.complex (j w) z e).2], fun w z e => by
      rw [val, ← al]
      refine (M.real (j w) z e).2 i u (Transfer.mem_gal.2 fun y m => u.1.symm_apply_eq.2 (C.J.injective ?_))
      exact (right _ _).symm.trans (hu ⟨y, m⟩ ▸ fix w _)⟩
  exact ⟨X, fun w' w e => (Subtype.ext e : j w' = w) ▸ x w'⟩

end Infinite
open Infinite

theorem st_inf (N : St_normal) : St_inf := fun _ _ _ _ F _ _ s E _ _ _ n C ψ A S h => by
  obtain ⟨-, p, ⟨P⟩, -⟩ := exactLifts.2.2.2.2.2.2.1 C.k _ _ S.f fun j => ⟨C.le _, S.isSplitting.1 j⟩
  have ex (θ : AlgebraicClosure F →+* ℂ) := exists_model S (θ.comp C.J.toRingHom) (τ := θ.comp (algebraMap F _)) p P
    (fun l => ((BlockLifts.result.2.2.1 C.k s C.K C.le A n).1 S l).1) fun r => (along_one θ C).symm ▸ (ComplexEmbedding.isReal_comp_iff (f := C.σ)).2 r
  refine ⟨⟨fun τ => ?_, fun θ => ⟨(ex θ).elim fun L M => ⟨_, isInf h M⟩, fun _ _ => unique⟩⟩, fun m r χ Y alg y _ c θ l q => ?_⟩
  · letI := τ.toAlgebra
    exact ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ), AlgHom.comp_algebraMap _⟩
  obtain ⟨L, M⟩ := ex θ
  obtain ⟨a, -, e⟩ := unique (isInf h M) q
  obtain ⟨X, x⟩ := conjugate transfers_holds.2.1 y (N C.k _ _ (fun _ => C.le _) _ m _ S.x _ L
    ((lGroups.2.2.2.2.1 C.k _ _ (fun _ => C.le _) _ m _).1 (S.isBlockEmbedding.algebraic alg)) M.form) (along_one θ C ▸ M.lift m _ Y c)
  refine ⟨X * (r a)⁻¹, fun w => (intertwine_iff ..).2 (congrArg Units.val (?_ : mat _ w * _ = _ * _))⟩
  have : mat _ w * X = X * r (C.Φ (S.β (L w))) := Units.ext ((intertwine_iff ..).1 (x w))
  rw [← mul_assoc, this, e, map_mul, map_mul, map_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel_right]
  rfl

end SectionsAndComplements.Close.FunctorialLifts
