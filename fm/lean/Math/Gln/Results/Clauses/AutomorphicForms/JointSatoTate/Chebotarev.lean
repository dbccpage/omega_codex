import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Steps
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.CompactUnitaryGroups
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Statement

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Matrix Complex
open GeneralLinearForms.MainStatements₂ (PrimeSum Equidistributed Simple unitaryMatrixEigenvalues)
open scoped ComplexConjugate Classical

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI SphI)
open Lift (U)
open Transfer (Grp)
open Transfer.Global (mem)

variable {D : Datum} {k : Fld} [NumberField k] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : Grp D k →ₜ* H) {n : ℕ}

omit [NumberField k] in
theorem dense_toImage : DenseRange (toImage φ) := fun x => by
  rw [closure_subtype, ← Set.range_comp]
  exact x.2

omit [NumberField k] in
theorem compact_image [CompactSpace H] : CompactSpace (image φ) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact

omit [NumberField k] in
theorem map_image {J : Type} {n : J → ℕ} (ρ : ∀ i, Rep D k (n i)) (i) : (image (family ρ)).map (Pi.evalMonoidHom _ i) = image (ρ i) := by
  have := compact_unitary
  have e := (continuous_apply (A := fun i => U (n i)) i).isClosedMap.closure_image_eq_of_continuous (continuous_apply i) (Set.range (family ρ))
  rw [← Set.range_comp] at e
  exact SetLike.coe_injective e.symm

theorem prime_ideal_theorem (P : Dict.Primes k) : PrimeSum (fun _ : RamanujanSelberg.Pl k => 1) fun x => x := by
  have := P _ (Transfer.Global.unit_power 0) (fun _ => 1) (.of_forall fun v => by
    have s : satI {normPower k (-((0 : ℝ) * I))} v = _ := (Multiset.singleton_bind _ _).trans (LFunctionPoles.sat_normPower LocalLanglandsTheory.compatibilityPrerequisites_holds.inn.glob _ v).2
    simp only [s]
    simp)
  rw [LFunctionPoles.poles_power] at this
  simpa [GeneralLinearForms.MainStatements₂.expImaginaryMul₂] using this

variable (B : Base D)
include B

theorem eig_eq (ρ : Rep D k n) {v a} (u : D.Unr (inc k) (mat ρ) v a) {z} (f : IsFrobenius v z) : unitaryMatrixEigenvalues (ρ z) = a := by
  obtain ⟨p, x, σ, c, w, e⟩ := f
  have pw (m : ℕ) : D.Weil (inc k) v p x (σ ^ m) (-(m : ℕ)) ∧ (z ^ m : Grp D k) = D.loc p x (σ ^ m) (c ^ m) := by
    induction m with
    | zero => exact ⟨⟨w.1, fun a => rfl, by simpa using WeilAux.deg_one⟩, by rw [pow_zero, pow_zero, pow_zero, B.weil.one]; rfl⟩
    | succ m ih =>
      refine ⟨⟨w.1, fun a => by rw [pow_succ, AlgEquiv.mul_apply, w.2.1, ih.1.2.1], ?_⟩, ?_⟩
      · have := WeilAux.deg_mul ih.1.2.2 w.2.2
        rwa [← pow_succ, ← neg_add, ← Nat.cast_succ] at this
      · rw [pow_succ, pow_succ, pow_succ, B.weil.mul p x _ _ _ _ (B.weil.inW k _ v p x _ _ ih.1).1 (B.weil.inW k _ v p x _ _ w).1, ← ih.2, ← e]
        rfl
  refine (Artin.roots_unique _ _ a fun m => ?_).symm
  rw [← u p x _ m (c ^ m) (pw m).1, ← (pw m).2, mat_coe, map_pow]
  rfl

variable (K : Key D) {z : RamanujanSelberg.Pl k → Grp D k} (f : ∀ v, IsFrobenius v (z v))
include K f

theorem eig_ae {A} {ρ : Rep D k n} (h : IsParameter A ρ) : ∀ᶠ v in cofinite, unitaryMatrixEigenvalues (ρ (z v)) = satI A v :=
  ((K k n A ρ).1 h).2.2.mono fun v u => eig_eq B ρ u (f v)

theorem character_ae {A} {ρ : Rep D k n} (h : IsParameter A ρ) : ∀ᶠ v in cofinite, (ρ (z v)).val.trace = (satI A v).sum :=
  (eig_ae B K f h).mono fun v e => by rw [← e, trace_eq_sum_roots_charpoly]; rfl

variable (P : Dict.Primes k)
include P

theorem input : Input (fun v => toImage φ (z v)) fun χ t => IsParameter {normPower k (t * I)} (χ.comp (toImage φ)) := by
  refine ⟨fun d r => ?_, fun χ h => ?_, fun χ t h => ?_⟩
  · obtain ⟨A, a⟩ := (B.lawsA k).aut d _ (isRep_mat (r.comp (toImage φ)) B)
    have h := (K k d A _).2 a
    refine ⟨_, P A a.1 _ (character_ae B K f h), fun s u hu => ?_⟩
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 ((GlobalCorrespondence₂.irr B a).2 ⟨s.1, fun V st => s.2 V fun x y hy => by
      refine (dense_toImage φ).induction_on (p := fun x => (r x).val *ᵥ y ∈ V) x
        (isClosed_stable r V y) fun w => ?_
      have := st w ((mem B _).2 w.2) y hy
      rwa [mat_coe] at this⟩)
    rw [← Multiset.one_le_count_iff_mem, LFunctionPoles.count_poles, Multiset.one_le_count_iff_mem, Multiset.mem_singleton] at hu
    subst hu
    obtain rfl : d = 1 := (B.lawsA k).dim _ _ _ a
    exact ⟨r, by rwa [ofReal_neg, neg_mul], fun _ => rfl⟩
  · have a := (K k 1 _ _).1 h
    have := (B.laws k (inc k)).unique 1 1 _ (fun _ => 1) a.2.1 ⟨rfl, by simp, by simp, continuousOn_const⟩ (a.2.2.mono fun v u => ⟨_, u, fun p x σ m c _ => by
      have s : satI {normPower k ((0 : ℝ) * I)} v = _ := (Multiset.singleton_bind _ _).trans (LFunctionPoles.sat_normPower B.prerequisites₃.inn.glob _ v).2
      rw [s]
      simp⟩)
    refine fun x => (dense_toImage φ).induction_on (p := fun x => (χ x).val.trace = 1) x (isClosed_character χ 1) fun w => ?_
    have := this w ((mem B _).2 w.2)
    rw [mat_coe, trace_one, Fintype.card_fin, Nat.cast_one] at this
    exact this
  · have := P _ h.unitary _ (character_ae B K f h)
    rwa [show (t * I : ℂ) = -((-t : ℝ) * I) by simp, LFunctionPoles.poles_power] at this

variable [CompactSpace H] (M : Means k) {m : Type} [Fintype m] [DecidableEq m] (j : H →* Matrix m m ℂ) (hj : Continuous j) (inj : Function.Injective j)
include M hj inj

theorem distribution : Distribution φ fun v => toImage φ (z v) := by
  have := compact_image φ
  have I := input φ B K f P
  have hj' : Continuous (j.comp (image φ).subtype) := hj.comp continuous_subtype_val
  have inj' : Function.Injective (j.comp (image φ).subtype) := inj.comp Subtype.val_injective
  have e (u : Untwisted φ) := equidistributed M I _ hj' inj' (.inl u)
  refine ⟨this, fun μ _ _ => logarithmic M I _ hj' inj' μ, fun d r => ?_, ⟨fun h => untwisted_of_law M I (Law.Indep.isEquidistributed h), e⟩,
    untwisted_of_law M I, fun u => Law.Indep.isEquidistributed (e u)⟩
  obtain ⟨A, a⟩ := (B.lawsA k).aut d _ (isRep_mat (r.comp (toImage φ)) B)
  have h := (K k d A _).2 a
  have p := P A a.1 _ (character_ae B K f h)
  exact ⟨A, h, p, count_eq M I _ hj' inj' (hom r) (hom_cont r) p⟩

theorem untwisted (mom : St_moments) {A : Isob k} (nA : IsNormalised A) (star : ∀ x, j x⁻¹ = (j x)ᴴ) (e : ∀ᶠ v in cofinite, (j (φ (z v))).trace = (satI A v).sum) :
    Untwisted φ := by
  have := compact_image φ
  refine (distribution φ B K f P M j hj inj).natural.1.1 (equidistributed M (input φ B K f P) (j.comp (image φ).subtype) (hj.comp continuous_subtype_val)
    (inj.comp Subtype.val_injective) (.inr fun a b => (mom k A nA a b).imp fun c p => Law.Three.primeSum_congr p (e.mono fun v e => ?_)))
  show (j (φ (z v))).trace ^ a * (j (φ (z v))⁻¹).trace ^ b = _
  rw [star, trace_conjTranspose, e]
  rfl

end MainClauses.ArithmeticGeometry.Joint

open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Joint MainClauses.ArithmeticGeometry.Param in
theorem MainClauses.ArithmeticGeometry.Joint.s_sums (G : GlobalCorrespondence) (W : AutomorphicFormDictionary) : St_sums := fun means mom D h k _ => by
  have B := Pairs.base h
  have K : Key D := fun k _ n A ρ => (((G.2.2 D h k).bijection n).characters A ρ).2
  have P := (W.2 k).primes
  have M := means k (prime_ideal_theorem P)
  have := compact_unitary
  have ex (v) : ∃ z : Transfer.Grp D k, IsFrobenius v z := by
    obtain ⟨p, x, σ, w⟩ := B.weil.ex k (LocalLanglandsTheory.inc k) v (-1)
    exact ⟨⟨_, (Transfer.Global.mem B _).1 ((B.weil.inW k _ v p x σ _ w).2 1)⟩, p, x, σ, 1, w, rfl⟩
  choose z f using id ex
  refine ⟨ex, fun n A ρ a => ⟨LocalLanglandsTheory.Dict.sph_ae B.prerequisites₃.inn.glob A, fun v z s f => eig_eq B ρ ((B.lawsA k).good _ _ _ ((K k n A ρ).1 a) v s) f⟩, fun n ρ => ?_, fun J _ n ρ => ?_⟩
  · exact ⟨fun z f => distribution ρ B K f P M (Submonoid.subtype _) continuous_subtype_val Subtype.val_injective, fun A a nA =>
      untwisted ρ B K f P M (Submonoid.subtype _) continuous_subtype_val Subtype.val_injective mom nA (fun _ => rfl) (character_ae B K f a)⟩
  · obtain ⟨j, hj, inj, st, tr⟩ := Joint.exists_diagonal n
    refine ⟨fun z f => distribution _ B K f P M j hj inj, map_image ρ, fun A a => untwisted _ B K f P M j hj inj mom (A := ∑ i, A i)
      (fun π m => let ⟨i, _, m⟩ := Multiset.mem_sum.1 m; (a i).2 π m) st ?_⟩
    filter_upwards [eventually_all.2 fun i => character_ae B K f (a i).1] with v e
    refine (tr _).trans ((Finset.sum_congr rfl fun i _ => e i).trans ?_)
    let s : AutomorphicTensorProduct.Isob k →+ ℂ := ⟨⟨fun A => (AutomorphicTensorProduct.satI A v).sum, by simp [AutomorphicTensorProduct.satI]⟩, fun A B => by simp [AutomorphicTensorProduct.satI]⟩
    exact (map_sum s A _).symm
