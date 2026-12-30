import Gln.Results.AllFields.WeilDeligneOperations.GrothendieckFixedFrobenius
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InducedDeRham
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open WeilDeligneTheory LocalLanglandsTheory MainClauses.ArithmeticGeometry.FunctorialOperations
open CharactersWithLocalConditions (IsFrob)

theorem mem_of_sum {M : Type} [AddCommGroup M] [Module ℂ M] (A : Submodule ℂ M) {f : ℕ → M} {K j : ℕ} (h : ∀ k : ℕ, ∑ a ∈ Finset.range K, (k : ℂ) ^ a • f a ∈ A)
    (lt : j < K) : f j ∈ A := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A _).1 fun φ mem => ?_
  have zero : (∑ a ∈ Finset.range K, Polynomial.monomial a (φ (f a))) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective fun k => ?_)
    show Polynomial.eval _ _ = 0
    rw [Polynomial.eval_finsetSum, ← (Submodule.mem_dualAnnihilator φ).1 mem _ (h k), map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, lt] using congrArg (Polynomial.coeff · j) zero

variable {x : Pt} {n m : ℕ} {Φ : GQ} {t : GQ → ℂ} {L : x.W →* GL (Fin n) ℂ} {L' : x.W →* GL (Fin m) ℂ} {V : ComplexWeilDeligne x n} {V' : ComplexWeilDeligne x m}

theorem exp_mem (A : Subalgebra ℂ (LocalLanglandsTheory.Mat n)) {N : LocalLanglandsTheory.Mat n} (nil : IsNilpotent N) (mem : N ∈ A) (c : ℂ) : NormedSpace.exp (c • N) ∈ A := by
  obtain ⟨K, z⟩ := nil.smul c
  rw [Model.exp_eq z]
  exact sum_mem fun _ _ => A.smul_mem (pow_mem (A.smul_mem mem c) _) _

variable (frob : IsFrob x.k x.P Φ⁻¹) (ne : ∀ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N → ∃ s ∈ LocalInertiaGroup x.k x.P, s ∈ CharactersWithLocalConditions.Gal N ∧ t s ≠ 0)
include frob ne

theorem With.mem (h : With Φ t L V) (A : Subalgebra ℂ (LocalLanglandsTheory.Mat n)) (mem : ∀ w, (L w).val ∈ A) : V.N ∈ A ∧ ∀ w, V.ρ w ∈ A := by
  have N : V.N ∈ A := by
    obtain ⟨E, fd, triv⟩ := V.smooth
    obtain ⟨s, hs, gal, ne⟩ := ne E fd
    have e := h.inertia ⟨s, (weil.le x).1 hs⟩ hs
    rw [triv _ hs gal, one_mul] at e
    obtain ⟨K, z⟩ := V.nil.smul (t s)
    have := mem_of_sum A.toSubmodule (f := fun a => (a.factorial : ℂ)⁻¹ • (t s • V.N) ^ a) (K := K + 2) (j := 1) (fun k => by
      have := pow_mem (mem ⟨s, (weil.le x).1 hs⟩) k
      rw [e, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Model.exp_eq (K := K + 2) (by rw [_root_.smul_pow, pow_add, pow_add _ K, z, zero_mul, smul_zero])] at this
      simpa only [_root_.smul_pow (k : ℂ), smul_comm _ ((k : ℂ) ^ _), Subalgebra.mem_toSubmodule] using this) (by omega)
    have := A.smul_mem this (t s)⁻¹
    rwa [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, inv_smul_smul₀ ne] at this
  refine ⟨N, fun w => ?_⟩
  obtain ⟨c, e⟩ := h.each frob w
  have := mul_mem (mem w) (exp_mem A V.nil N (-c))
  rwa [e, mul_assoc, ← exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, mul_one] at this

theorem With.pair (h : With Φ t L V) (h' : With Φ t L' V') {e : LocalLanglandsTheory.Mat n} {P : Matrix (Fin m) (Fin n) ℂ}
    (k : ∀ w, e * ((L w).val * e) = (L w).val * e ∧ P * ((L w).val * e) = (L' w).val * (P * e)) :
    (e * (V.N * e) = V.N * e ∧ P * (V.N * e) = V'.N * (P * e)) ∧ ∀ w, e * (V.ρ w * e) = V.ρ w * e ∧ P * (V.ρ w * e) = V'.ρ w * (P * e) := by
  have ee : e * e = e := by simpa only [map_one, Units.val_one, one_mul] using (k 1).1
  let A : Subalgebra ℂ (LocalLanglandsTheory.Mat n × LocalLanglandsTheory.Mat m) :=
    { carrier := {a | e * (a.1 * e) = a.1 * e ∧ P * (a.1 * e) = a.2 * (P * e)}
      mul_mem' := fun {a b} p q => by
        have z : (a * b).1 * e = a.1 * e * (b.1 * e) := by rw [mul_assoc a.1, q.1, Prod.fst_mul, mul_assoc]
        refine ⟨by rw [z, ← mul_assoc e, p.1], ?_⟩
        rw [z, ← Matrix.mul_assoc P, p.2, Matrix.mul_assoc, Matrix.mul_assoc P, q.1, q.2, Prod.snd_mul, Matrix.mul_assoc]
      add_mem' := fun {a b} p q => ⟨by rw [Prod.fst_add, add_mul, mul_add, p.1, q.1], by
        rw [Prod.fst_add, Prod.snd_add, add_mul, Matrix.mul_add, Matrix.add_mul, p.2, q.2]⟩
      algebraMap_mem' := fun c => by simp [Algebra.algebraMap_eq_smul_one, ee] }
  have inj : Function.Injective (blocks n m) := fun a b q => by
    have := fromBlocks_inj.1 ((reindexAlgEquiv ℂ ℂ finSumFinEquiv).injective q)
    exact Prod.ext this.1 this.2.2.2
  obtain ⟨⟨a, p, q⟩, all⟩ := (h.sum h' (M := ((blocks n m).toMonoidHom.comp (((Units.coeHom _).comp L).prod ((Units.coeHom _).comp L'))).toHomUnits)
    fun _ => rfl).mem frob ne (A.map (blocks n m)) fun w => ⟨((L w).val, (L' w).val), k w, rfl⟩
  obtain rfl := inj q
  refine ⟨p, fun w => ?_⟩
  obtain ⟨a, p, q⟩ := all w
  obtain rfl := inj q
  exact p

omit frob ne

variable {G E : Type} [Group G] [Field E]

theorem exists_matrices {ρ : G →* GL (Fin n) E} {τ : G →* GL (Fin m) E} (h : IsSubquotient τ ρ) :
    ∃ (e : Matrix (Fin n) (Fin n) E) (P : Matrix (Fin m) (Fin n) E) (s : Matrix (Fin n) (Fin m) E), P * (e * s) = 1 ∧
      ∀ g, e * ((ρ g).val * e) = (ρ g).val * e ∧ P * ((ρ g).val * e) = (τ g).val * (P * e) := by
  obtain ⟨W, p, onto, hp⟩ := h
  obtain ⟨W', c⟩ := W.exists_isCompl
  obtain ⟨e, mem, fix⟩ : ∃ e : Matrix (Fin n) (Fin n) E, (∀ v, e *ᵥ v ∈ W) ∧ ∀ v ∈ W, e *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (W.subtype ∘ₗ W.projectionOnto W' c), fun v => by rw [LinearMap.toMatrix'_mulVec]; exact Subtype.prop _,
      fun v m => by rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (Submodule.projectionOnto_apply_left c ⟨v, m⟩)⟩
  have ex (j : Fin m) : ∃ v ∈ W, p v = Pi.single j 1 := Submodule.mem_map.1 (onto.ge Submodule.mem_top)
  choose t tm ht using ex
  obtain ⟨P, rfl⟩ := Matrix.toLin'.surjective p
  simp only [toLin'_apply] at hp ht
  let s : Matrix (Fin n) (Fin m) E := .of fun a j => t j a
  have es : e * s = s := Matrix.ext fun a j => congrFun (fix _ (tm j)) a
  refine ⟨e, P, s, es.symm ▸ Matrix.ext fun a j => (congrFun (ht j) a).trans (by rw [Pi.single_apply, one_apply]),
    fun g => ⟨IsobaricReciprocityDirectSums.SemiLin.ext_mulVec fun v => ?_, IsobaricReciprocityDirectSums.SemiLin.ext_mulVec fun v => ?_⟩⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (hp g _ (mem v)).1]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, (hp g _ (mem v)).2, ← mulVec_mulVec, ← mulVec_mulVec]

theorem exists_unit {H : Type} [Group H] {res : H →* G} (inj : Function.Injective res) {ρ : H →* GL (Fin n) E} {τ : G →* GL (Fin m) E} (h : IsInduced res ρ τ) :
    ∃ ι : Matrix (Fin m) (Fin n) E, (∀ s, (τ (res s)).val * ι = ι * (ρ s).val) ∧ ∀ c, ∃ g b, ∀ a, ((τ g).val * ι) a b = (1 : Matrix (Fin m) (Fin m) E) a c := by
  obtain ⟨q, hq⟩ := h
  let y : G ⧸ res.range := (1 : G)
  refine ⟨(τ y.out⁻¹).val * (1 : Matrix (Fin m) (Fin m) E).submatrix id fun b => q (y, b), fun s => ?_, fun c => ?_⟩
  · rw [Matrix.mul_assoc, ← System.induced_mul_block inj hq (g := y.out * res s * y.out⁻¹) (by group), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel_left]
  · obtain ⟨⟨z, b⟩, rfl⟩ := q.surjective c
    refine ⟨z.out, b, fun a => ?_⟩
    obtain ⟨⟨z', a⟩, rfl⟩ := q.surjective a
    have left (M : Matrix (Fin m) (Fin m) E) : (M * (1 : Matrix (Fin m) (Fin m) E).submatrix id (fun b => q (y, b))) (q (z', a)) b = M (q (z', a)) (q (y, b)) := by
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, left, ← Units.val_one, ← map_one τ, hq, hq]
    exact congrArg _ (by group)

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
