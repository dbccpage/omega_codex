import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.Lifts.InfinitePlaces
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.WeilToGaloisMap Weil Infinite
open ArchimedeanLanglandsParameter (W)
open LocalLanglandsTheory (along characterOnComplexUnits characterOnNontrivialCoset)
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open WeilForm (complexWeilFormToGalois twist)

namespace Arch
variable {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  {ψ : ∀ i, Fam (E i) (n i)} {θ : AlgebraicClosure F →+* ℂ} {C : Chart F E n} {A : ∀ i, Isob (C.K i)} {S : BlockLifts.Splitting C.k A n}

theorem isInf (h : ∀ i, Has (C.τ i) (ψ i) (A i)) (L : W (θ.comp (algebraMap F _)) →* _) (form : ∀ w, ∃ a y, L w = FunctorialOperations.compact a * FunctorialOperations.central S.x y)
    (gal : ∀ w, Rel θ w.1 (C.Φ (S.β (L w))).right)
    (complex : ∀ w u, w.1 = complexUnitToQuat u → ∀ i (t : Gal C.k), ((S.β (L w)).left i t).val.trace = characterOnComplexUnits (A i) (along (θ.comp C.J.toRingHom) t (C.K i)) u)
    (real : ∀ w u, w.1 = quatJUnit * complexUnitToQuat u → ∀ i (t : Gal C.k), t.1⁻¹ * (L w).right.1 * t.1 ∈ Gal (C.K i) →
      ((S.β (L w)).left i t).val.trace = characterOnNontrivialCoset (A i) (along (θ.comp C.J.toRingHom) t (C.K i)) u) : IsInf ψ θ ((C.Φ.toMonoidHom.comp S.β).comp L) := by
  let l := (C.Φ.toMonoidHom.comp S.β).comp L
  have right (w z) : (l w).right (C.J z) = C.J ((L w).right.1 z) := (C.right _ z).trans (by rw [S.isBlockEmbedding.right])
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
      obtain ⟨a, y, e⟩ := form (j w)
      exact normal_entry S a y i u (by rw [val, e])⟩)
    ⟨fun w z e => by rw [val, ← al, complex (j w) z e], fun w z e => by
      rw [val, ← al]
      refine real (j w) z e i u (Transfer.mem_gal.2 fun y m => u.1.symm_apply_eq.2 (C.J.injective ?_))
      exact (right _ _).symm.trans (hu ⟨y, m⟩ ▸ fix w _)⟩
  exact ⟨X, fun w' w e => (Subtype.ext e : j w' = w) ▸ x w'⟩

omit [∀ i, NumberField (E i)] in
theorem galois_embed (b : WeilForm.LC 𝒲 C.k S.f) : galois (embed 𝒲 C S b) = C.Φ (S.β (complexWeilFormToGalois b)) := by
  have e : (C.Φ (S.β (complexWeilFormToGalois b))).right = gal (eqv 𝒲 C.lies b.right) := (C.Φ_right _).trans (congrArg C.gal (S.isBlockEmbedding.right _))
  show (⟨(C.Φ (S.β (complexWeilFormToGalois b))).left, gal (eqv 𝒲 C.lies b.right)⟩ : LGroup ℂ F E n) = _
  rw [← e]
end Arch
open Arch

theorem s_inf (_ : St_chart) (In : St_infMap) (Pu : St_pull) : St_inf := fun a ε rec Li 𝒲 H F _ _ s E _ _ _ n C ψ A S m r h rep χ Y y c θ l μ q mu => by
  have N := WeilForm.s_norm WeilForm.inputs
  obtain ⟨-, T, nor⟩ := Pu a ε rec Li 𝒲 H F s E n C ψ A S m r h rep
  obtain ⟨ι, i, onC, onJ⟩ := (In a ε rec Li 𝒲 H F C.J C.k C.σ C.lies θ μ).1 mu
  obtain ⟨⟨l₀, p⟩, ex⟩ := (WeilForm.result.2.2.1 𝒲 H C.k _ _ S.f fun j => ⟨C.le _, S.isSplitting.1 j⟩).1.inf (θ.comp C.J.toRingHom)
  obtain rfl := ((WeilForm.s_same WeilForm.inputs 𝒲 H C.k).2.2 _ _ _).1 i p.2
  obtain ⟨J₀, re⟩ : ∃ J₀, ∀ z : ArchimedeanWeilGroup.IsRealEmbedding (θ.comp (algebraMap F _)), WeilForm.IsReal _ l₀ J₀ ∧ J₀.right = (eqv 𝒲 C.lies).symm (μ ⟨_, j_mem _ z⟩) :=
    (em _).elim (fun z => ((ex l₀ p).1 _ (onJ ⟨_, j_mem _ z⟩ rfl)).imp fun _ r _ => r) fun no => ⟨1, fun z => (no z).elim⟩
  obtain ⟨L, lC, lJ⟩ := exists_hom (τ := θ.comp (algebraMap F _)) l₀ J₀ fun z => ⟨SemidirectProduct.ext (congrArg SemidirectProduct.left (re z).1.1.2.2.1 :) (re z).1.2.sq,
    fun u => SemidirectProduct.ext (congrArg SemidirectProduct.left ((re z).1.1.2.2.2.1 u (star u) rfl) :) ((re z).1.2.move u _ rfl)⟩
  have right (w) : eqv 𝒲 C.lies (L w).right = μ w := by
    obtain ⟨u, e⟩ | ⟨u, e⟩ := split w
    · rw [lC w u e, onC w u e]
      rfl
    · rw [lJ w u e, SemidirectProduct.mul_right, map_mul, (re (real e)).2, ContinuousMulEquiv.apply_symm_apply]
      exact (congrArg (_ * ·) (onC (toW _ u) u rfl).symm).trans ((map_mul μ _ _).symm.trans (congrArg μ (Subtype.ext e.symm)))
  let M := (MonoidHom.mk' (twist S.x) (WeilForm.twist_mul S.x (N 𝒲 H C.k).2.2.1)).comp L
  have inf := Arch.isInf (S := S) h (complexWeilFormToGalois.comp M) (fun w => ⟨_, _, WeilForm.galoisC_twist S.x (L w)⟩)
    (fun w => (congrArg (Rel θ w.1) ((congrArg SemidirectProduct.right (galois_embed (M w))).symm.trans (congrArg gal (right w)))).mpr (mu.galois w))
    (fun w u e i t => by
      rw [S.isBlockEmbedding.trace_block, S.isSplitting.sum (fun i B => characterOnComplexUnits B (along (θ.comp C.J.toRingHom) t (C.K i)) u) (fun _ => FunctorialOperations.trC_zero ..) fun _ _ _ => FunctorialOperations.trC_add ..]
      refine Finset.sum_congr rfl fun j _ => (congrArg Matrix.trace (WeilForm.twist_val S.x (L w) j t)).trans ?_
      rw [lC w u e, p.norm N H, trace_smul, FunctorialOperations.trC_normTwist, ← (p.1 u).2 j t, FunctorialOperations.exp_norm]
      rfl)
    fun w u e i t o => by
      have z := (re (real e)).1
      have g : (complexWeilFormToGalois.comp M w).right = (WeilForm.galois J₀).right :=
        (congrArg (fun b => (WeilForm.galois b).right) (lJ w u e)).trans ((congrArg ((WeilForm.galois J₀).right * ·) (p.1 u).1).trans (mul_one _) ▸ map_mul (WeilForm.toGal 𝒲 C.k) _ _)
      rw [S.isBlockEmbedding.trace_block, S.isSplitting.sum (fun i B => characterOnNontrivialCoset B (along (θ.comp C.J.toRingHom) t (C.K i)) u) (fun _ => FunctorialOperations.trR_zero ..) fun _ _ _ => FunctorialOperations.trR_add ..]
      refine Finset.sum_congr rfl fun j f => (congrArg Matrix.trace (WeilForm.twist_val S.x (L w) j t)).trans ?_
      rw [g, ← (Finset.mem_filter.1 f).2] at o
      rw [lJ w u e, z.norm N H, trace_smul, FunctorialOperations.trR_normTwist, ← z.1.2.2.2.2 u j t o, FunctorialOperations.exp_norm]
      rfl
  obtain ⟨b, one, e⟩ := unique inf q
  let R := (r.comp (embed 𝒲 C S)).comp M
  have vR (w) : R w = pull C S r (L w) := rfl
  obtain ⟨X, x⟩ := conjugate transfers_holds.2.1 y (L := R) (Normal.semisimple T fun w => nor (L w)) (along_one θ C ▸
    ⟨fun w u e => by rw [vR, lC w u e]; exact c.complex _ l₀ u p, fun w u e => by rw [vR, lJ w u e]; exact c.real _ l₀ J₀ u (re (real e)).1⟩)
  let d : Form 𝒲 C.J E n := ⟨b.left, 1⟩
  have gd : galois d = b := SemidirectProduct.ext rfl one.symm
  have key (w) : (⟨(l w).left, μ w⟩ : Form 𝒲 C.J E n) = d * embed 𝒲 C S (M w) * d⁻¹ := by
    refine SemidirectProduct.ext (congrArg SemidirectProduct.left (?_ : l w = galois (d * embed 𝒲 C S (M w) * d⁻¹)) :) ?_
    · rw [map_mul, map_mul, map_inv, gd, galois_embed, e]
      rfl
    · show μ w = 1 * eqv 𝒲 C.lies (L w).right * 1⁻¹
      rw [right, mul_inv_eq_iff_eq_mul.2 ((one_mul (μ w)).trans (mul_one _).symm)]
  refine ⟨X * (r d)⁻¹, fun w => (intertwine_iff ..).2 (congrArg Units.val (?_ : mat _ w * _ = _ * _))⟩
  have : mat _ w * X = X * r (embed 𝒲 C S (M w)) := Units.ext ((intertwine_iff ..).1 (x w))
  rw [← mul_assoc, this, key, map_mul, map_mul, map_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel_right]

end SectionsAndComplements.Close.Gr
