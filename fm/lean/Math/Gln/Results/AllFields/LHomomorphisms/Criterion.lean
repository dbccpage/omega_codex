import Gln.Results.AllFields.LHomomorphisms.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.HolomorphicAlgebraic
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SatakeLemmas
import Gln.Results.Clauses.GaloisRepresentations.LGroup.GeometricMatrixCoefficients
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CentralWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.Hom

theorem continuous_sum {X ι : Type} [TopologicalSpace X] [Fintype ι] {F : ι → X → ℂ} (h : ∀ i, Continuous (F i)) : Continuous fun x => ∑ i, F i x :=
  have : ContinuousAdd ℂ := ⟨(SeminormedAddCommGroup.toIsTopologicalAddGroup (E := ℂ)).continuous_add⟩
  continuous_finsetSum _ fun i _ => h i

open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI)
open LGroupGaloisRepresentations.LGroupRepresentations SatakeAux

variable {k : Fld} {s s' s'' m : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} {E'' : Fin s'' → Fld} {n : Fin s → ℕ} {n' : Fin s' → ℕ} {n'' : Fin s'' → ℕ}
  {u : ComplexLGroup k E n →* ComplexLGroup k E' n'} {r : ComplexLGroup k E n →* GL (Fin m) ℂ} {G : Type} [Group G]

variable (k E n) in
abbrev regularFunctionsOnDual₂ : Subalgebra ℂ (ComplexDualGroup k E n → ℂ) := Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : ComplexDualGroup k E n => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c}

theorem pull {X : Type} {S : Subalgebra ℂ (X → ℂ)} (F : X → ComplexDualGroup k E n) (h : ∀ i t b c, (fun x => (F x i t).val b c) ∈ S ∧ (fun x => (F x i t)⁻¹.val b c) ∈ S)
    {φ} (p : φ ∈ regularFunctionsOnDual₂ k E n) : (fun x => φ (F x)) ∈ S := by
  refine Algebra.adjoin_induction (p := fun φ _ => (fun x => φ (F x)) ∈ S) ?_ (fun z => S.algebraMap_mem z) (fun _ _ _ _ x y => add_mem x y) (fun _ _ _ _ x y => mul_mem x y) p
  rintro _ ⟨i, t, b, c, rfl | rfl⟩
  exacts [(h i t b c).1, (h i t b c).2]

theorem reg_inv {φ} (p : φ ∈ regularFunctionsOnDual₂ k E n) : (fun a => φ a⁻¹) ∈ regularFunctionsOnDual₂ k E n :=
  pull (S := regularFunctionsOnDual₂ k E n) (fun a => a⁻¹) (fun i t b c => ⟨Algebra.subset_adjoin ⟨i, t, b, c, .inr rfl⟩, Algebra.subset_adjoin ⟨i, t, b, c, .inl rfl⟩⟩) p

theorem IsOver.eq (o : IsOver u) (a g) : u ⟨a, g⟩ = ⟨(u ⟨a, g⟩).left, g⟩ := SemidirectProduct.ext rfl (o _)

theorem lHom (o : IsOver u) (p : IsPolynomial u) : IsLHomomorphism u := by
  obtain ⟨⟨N, fd, triv⟩, ent⟩ := p
  refine ⟨o, fun m r ⟨⟨N', fd', triv'⟩, a⟩ => ⟨⟨N ⊔ N', inferInstance, fun g h => ?_⟩, fun p q => ?_⟩⟩
  · rw [MonoidHom.comp_apply, o.eq, triv g (CharactersWithLocalConditions.Gal_anti le_sup_left h), triv' g (CharactersWithLocalConditions.Gal_anti le_sup_right h)]
  · let D : ComplexDualGroup k E n →* ComplexDualGroup k E' n' := .mk' (fun a => (u ⟨a, 1⟩).left) fun a b => by
      have e : (⟨a * b, 1⟩ : ComplexLGroup k E n) = ⟨a, 1⟩ * ⟨b, 1⟩ := (SemidirectProduct.inl (φ := galoisPermuteComplexDual k E n)).map_mul a b
      rw [e, map_mul, SemidirectProduct.mul_left, o, map_one]
      rfl
    have := pull D (fun i t b c => ⟨ent i t b c, by
      have e (x) : (D x i t)⁻¹ = D x⁻¹ i t := by rw [map_inv]; rfl
      simp only [e]
      exact reg_inv (ent i t b c)⟩) (a p q)
    exact Set.mem_of_eq_of_mem (funext fun x => by rw [MonoidHom.comp_apply, o.eq]; rfl) this

variable (G) in
def coef : Subalgebra ℂ (G → ℂ) :=
  (Submodule.span ℂ {φ | ∃ (N : ℕ) (R : G →* GL (Fin N) ℂ) (c d : Fin N), (∀ g, ∃ z : ℂ, (R g).valᴴ = z • (R g⁻¹).val) ∧ ∀ g, φ g = (R g).val c d}).toSubalgebra
  (Submodule.subset_span ⟨1, 1, 0, 0, fun _ => ⟨1, by simp⟩, fun _ => rfl⟩) fun _ _ a b => by
    refine FunctorialOperations.Galois.span_mul ?_ a b
    rintro φ ⟨N, R, a, b, c, e⟩ φ' ⟨N', R', a', b', c', e'⟩
    obtain ⟨T, t⟩ := System.exists_isTensor R R'
    have v (g a b a' b') : (T g).val (finProdFinEquiv (a, a')) (finProdFinEquiv (b, b')) = (R g).val a b * (R' g).val a' b' := by
      rw [t g]
      simp
    refine ⟨_, T, finProdFinEquiv (a, a'), finProdFinEquiv (b, b'), fun g => ?_, fun x => by rw [v, Pi.mul_apply, e, e']⟩
    obtain ⟨z, hz⟩ := c g
    obtain ⟨z', hz'⟩ := c' g
    refine ⟨z * z', Matrix.ext fun p q => ?_⟩
    obtain ⟨⟨p, p'⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨q, q'⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [conjTranspose_apply, Matrix.smul_apply, v, v, star_mul', ← conjTranspose_apply, ← conjTranspose_apply, hz, hz', Matrix.smul_apply, Matrix.smul_apply]
    simp only [smul_eq_mul]
    ring

theorem semisimple {τ : G →* GL (Fin m) ℂ} (h : ∀ p q, (fun g => (τ g).val p q) ∈ coef G) : IsSemisimple τ := Coef.semisimple_of_span fun a b =>
  Submodule.span_mono (by rintro _ ⟨N, R, c, d, p, e⟩; exact ⟨N, R, c, d, semisimple_adjoint p, e⟩) (h a b)

theorem sum_mem' {X ι : Type} {S : Subalgebra ℂ (X → ℂ)} [Fintype ι] {φ : ι → X → ℂ} (h : ∀ i, φ i ∈ S) : (fun x => ∑ i, φ i x) ∈ S := by
  rw [← Finset.sum_fn]
  exact sum_mem fun i _ => h i

theorem mul_entry {X : Type} {S : Subalgebra ℂ (X → ℂ)} {A B : X → LocalLanglandsTheory.Mat m} (a : ∀ i j, (fun x => A x i j) ∈ S) (b : ∀ i j, (fun x => B x i j) ∈ S) (i j) :
    (fun x => (A x * B x) i j) ∈ S := sum_mem' (φ := fun l x => A x i l * B x l j) fun l => mul_mem (a i l) (b l j)

variable [∀ i, NumberField (E i)]

theorem entries {i} (st : IsInducedStandard r i) : ∃ e : Emb k (E i) × Fin (n i) → Fin m, ∀ (a : ComplexLGroup k E n) t p q,
    (a.left i t).val p q = (r a).val (e (t, p)) (e (a.right⁻¹ • t, q)) ∧ (a.left i t).val p q = ∑ y, (r a).val (e (t, p)) (e (y, q)) ∧
    (a.left i t)⁻¹.val p q = ∑ y, (r a⁻¹).val (e (y, p)) (e (t, q)) := by
  obtain ⟨e, he⟩ := st
  refine ⟨e, fun a t p q => ⟨by rw [he, ite_eq_left (smul_inv_smul ..)], ?_, ?_⟩⟩
  · simp only [he, smul_eq_iff_eq_inv_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    show _ = (a.left i (a.right⁻¹⁻¹ • a.right⁻¹ • t))⁻¹.val p q
    rw [inv_smul_smul]

variable [NumberField k] [∀ i, NumberField (E' i)] [∀ i, NumberField (E'' i)]

theorem standard (h : ∀ i, k ≤ E i) (i) : ∃ (m : ℕ) (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsInducedStandard r i := ⟨_, (representations k s E h n i).1⟩

omit [∀ i, NumberField (E i)] in
theorem polynomial (h' : ∀ i, k ≤ E' i) (o : IsOver u) (H : ∀ j m (r : _ →* GL (Fin m) ℂ), IsInducedStandard r j → IsAlgebraicLGroupRep (r.comp u)) : IsPolynomial u := by
  choose m r st using standard (n := n') h'
  choose e he using fun j => entries (st j)
  refine ⟨exists_field (S := {g | (u ⟨1, g⟩).left = 1}) ?_, fun j t p q => ?_⟩
  · refine (eventually_all.2 fun j => ?_ : ∀ᶠ g in nhds (1 : Gal k), ∀ j, (u ⟨1, g⟩).left j = 1).mono fun g p => funext p
    obtain ⟨N, fd, triv⟩ := (H j _ _ (st j)).1
    obtain ⟨N', fd', fix⟩ := exists_fix (k := k) (K := E' j)
    filter_upwards [(N.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds (one_mem N.fixingSubgroup),
      (N'.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds (one_mem N'.fixingSubgroup)] with g a b
    refine funext fun t => Units.ext (Matrix.ext fun p q => ?_)
    rw [(he j _ t p q).1, show r j (u ⟨1, g⟩) = 1 from triv g a, o, fix g⁻¹ (inv_mem b), ← map_one (r j)]
    exact ((he j 1 t p q).1.trans (congrArg (fun y => (r j 1).val (e j (t, p)) (e j (y, q))) (fix 1⁻¹ (inv_mem (one_mem (Gal N'))) t))).symm
  · simp only [(he j _ t p q).2.1]
    exact sum_mem' fun y => (H j _ _ (st j)).2 _ _

theorem criterion : Criterion := fun k _ s E _ h s' E' _ h' n n' u => by
  have alg (j m) (r : ComplexLGroup k E' n' →* GL (Fin m) ℂ) (st : IsInducedStandard r j) := (((representations k s' E' h' n' j).2.2 m r).1 st).2.1
  have test (a : IsLHomomorphism u) (j m r st) := a.2 m r (alg j m r st)
  refine ⟨⟨fun a => ⟨a.1, polynomial h' a.1 (test a)⟩, fun a => lHom a.1 a.2⟩, ⟨fun a => ⟨a.1, ?_, fun j t p q => (hol ((polynomial h' a.1 (test a)).2 j t p q)).2⟩,
    fun ⟨o, c, a⟩ => lHom o (polynomial h' o fun j m r st => (algebraic k s E h _ _ _).2 ⟨?_, fun p q => ?_⟩)⟩,
    ⟨fun a => ⟨a.1, test a⟩, fun a => lHom a.1 (polynomial h' a.1 a.2)⟩,
    fun _ _ _ _ _ u' a b => ⟨fun x => (b.1 _).trans (a.1 x), fun m r c => a.2 m _ (b.2 m r c)⟩⟩
  · refine continuous_pi fun j => continuous_pi fun t => Std.continuous_of_val (continuous_matrix fun p q => ?_)
    obtain ⟨m, r, st⟩ := standard (n := n') h' j
    obtain ⟨e, he⟩ := entries st
    have c := Units.continuous_val.comp ((algebraic k s E h _ _ _).1 (test a j m r st)).1
    exact (continuous_sum fun y => c.matrix_elem (e (t, p)) (e (y, q))).congr fun x => (he _ t p q).2.1.symm
  · exact (((algebraic k s' E' h' _ _ _).1 (alg j m r st)).1.comp (c.prodMk continuous_snd)).congr fun x => congrArg r (o.eq ..).symm
  · obtain ⟨e, he⟩ := st
    obtain ⟨⟨t, p⟩, rfl⟩ := e.surjective p
    obtain ⟨⟨y, q⟩, rfl⟩ := e.surjective q
    simp only [MonoidHom.comp_apply, he, o _]
    split_ifs
    exacts [a j t p q, ⟨fun _ => 0, fun _ => ⟨differentiableAt_const _, rfl⟩⟩]

theorem mem_scalar (H : IsHolomorphic r) (T : G →* ComplexLGroup k E n) (h : ∀ g, ∃ (z : ℂ) (a : _), (r (T g)).val = z • (r (compact a)).val) (p q) :
    (fun g => (r (T g)).val p q) ∈ coef G ∧ (fun g => (r (T g)⁻¹).val p q) ∈ coef G := by
  obtain ⟨r₀, -, M, e⟩ := (blocks 0 st_blocks H).1
  let R := (MulAut.conj M⁻¹).toMonoidHom.comp (r.comp T)
  have val (g) : (r (T g)).val = M.val * (R g).val * M⁻¹.val := congrArg Units.val (show r (T g) = M * (M⁻¹ * r (T g) * M⁻¹⁻¹) * M⁻¹ by group)
  have c (g) : ∃ z : ℂ, (R g).valᴴ = z • (R g⁻¹).val := by
    obtain ⟨z, a, ha⟩ := h g
    have v : (R g).val = z • (r₀ a).val := by
      show M⁻¹.val * (r (T g)).val * M.val = _
      rw [ha, e, Matrix.mul_smul, Matrix.smul_mul, ← Units.val_mul, ← Units.val_mul, show M⁻¹ * (M * Unitary.toUnits (r₀ a) * M⁻¹) * M = Unitary.toUnits (r₀ a) by group]
      rfl
    refine ⟨star z * z, ?_⟩
    rw [map_inv, ← mul_one (_ᴴ), ← (R g).mul_inv, ← mul_assoc, v, conjTranspose_smul, smul_mul_smul_comm,
      show (r₀ a).valᴴ * (r₀ a).val = 1 from (r₀ a).2.1, smul_mul_assoc, one_mul]
  have const (A : LocalLanglandsTheory.Mat m) (i j) : (fun _ : G => A i j) ∈ coef G := (coef G).algebraMap_mem _
  simp only [← map_inv T, val]
  refine ⟨mul_entry (mul_entry (const _) fun i j => Submodule.subset_span ⟨m, R, i, j, c, fun _ => rfl⟩) (const _) p q,
    mul_entry (mul_entry (B := fun g => (R g⁻¹).val) (const _) fun i j => Submodule.subset_span ⟨m, dual R, j, i, fun g => ?_, fun g => ?_⟩) (const _) p q⟩
  · obtain ⟨z, hz⟩ := c g⁻¹
    exact ⟨z, by rw [DualFunctionalEquation.dual_val_eq, DualFunctionalEquation.dual_val_eq, ← transpose_smul, ← hz]; rfl⟩
  · rw [DualFunctionalEquation.dual_val_eq]
    rfl

def Tame {X : Type} (T : X → ComplexLGroup k E n) : Prop := ∀ g, ∃ a x z, T g = compact a * central x z

theorem mem_alg (h : ∀ i, k ≤ E i) (alg : IsAlgebraicLGroupRep r) (T : G →* ComplexLGroup k E n) (t : Tame T) (p q) : (fun g => (r (T g)).val p q) ∈ coef G := by
  have val (g) : (r (T g)).val = (r ⟨(T g).left, 1⟩).val * (r ⟨1, (T g).right⟩).val := by
    rw [← Units.val_mul, ← map_mul]
    exact congrArg (fun a => (r a).val) (SemidirectProduct.inl_left_mul_inr_right _).symm
  simp only [val]
  refine mul_entry (fun p q => pull (fun g => (T g).left) (fun i y b c => ?_) (alg.2 p q)) (fun p q => ?_) p q
  · obtain ⟨m, R, st⟩ := standard (n := n) h i
    obtain ⟨-, a, cen, -⟩ := ((representations k s E h n i).2.2 m R).1 st
    obtain ⟨e, he⟩ := entries st
    have mem := mem_scalar ((algebraic k s E h _ _ _).1 a) T fun g => by
      obtain ⟨a, x, z, e⟩ := t g
      exact ⟨_, a, by rw [e, map_mul, Units.val_mul, cen, Matrix.mul_smul, Matrix.mul_one]⟩
    exact ⟨Set.mem_of_eq_of_mem (funext fun g => (he _ y b c).2.1) (sum_mem' fun _ => (mem _ _).1),
      Set.mem_of_eq_of_mem (funext fun g => (he _ y b c).2.2) (sum_mem' fun _ => (mem _ _).2)⟩
  · exact (mem_scalar ((algebraic k s E h _ _ _).1 alg) (SemidirectProduct.inr.comp (SemidirectProduct.rightHom.comp T))
      (fun g => ⟨1, ⟨1, (T g).right⟩, by
        rw [one_smul]
        exact congrArg (fun a => (r a).val) (SemidirectProduct.ext (funext₂ fun _ _ => Units.ext rfl) rfl)⟩) p q).1

theorem semisimple_entry (h : ∀ i, k ≤ E i) (h' : ∀ i, k ≤ E' i) (hu : IsLHomomorphism u) (T : G →* ComplexLGroup k E n) (t : Tame T) {π} (o) (j y) : IsSemisimple (entry (u.comp T) π o j y) := by
  obtain ⟨m, R, st⟩ := standard (n := n') h' j
  obtain ⟨e, he⟩ := entries st
  exact semisimple fun p q => Set.mem_of_eq_of_mem (funext fun g => (he _ y p q).2.1) (sum_mem' fun _ =>
    mem_alg h (hu.2 _ _ (((representations k s' E' h' n' j).2.2 m R).1 st).2.1) (T.comp (Subgroup.subtype _)) (fun g => t g) _ _)

theorem conj {u' : ComplexLGroup k E'' n'' →* ComplexLGroup k E' n'} (h : ∀ i, k ≤ E i) (h' : ∀ i, k ≤ E' i) (h'' : ∀ i, k ≤ E'' i) (hu : IsLHomomorphism u) (hu' : IsLHomomorphism u')
    (T : G →* ComplexLGroup k E n) (T' : G →* ComplexLGroup k E'' n'') (t : Tame T) (t' : Tame T') (e : ∀ g, (T' g).right = (T g).right)
    (tr : ∀ g j (y : Gal k), (y : GQ)⁻¹ * (T g).right * y ∈ Gal (E' j) → ((u (T g)).left j y).val.trace = ((u' (T' g)).left j y).val.trace) : IsDualConjugate (u ∘ T) (u' ∘ T') :=
  shapiro (u.comp T) (u'.comp T') (SemidirectProduct.rightHom.comp T) (fun _ => hu.1 _) (fun g => (hu'.1 _).trans (e g)) fun j y =>
    IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ ℂ _ _ _ (semisimple_entry h h' hu T t _ j y) (semisimple_entry h'' h' hu' T' t' _ j y) fun ⟨g, p⟩ => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      exact tr g j y ((FunctorialityConsequences.fix_iff (T g).right y y).1 (inv_smul_eq_iff.2 (Eq.symm p)))

end MainClauses.ArithmeticGeometry.Rest.Hom
