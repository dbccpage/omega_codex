import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Steps
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement

set_option autoImplicit false

open Matrix Polynomial

namespace MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums

namespace SemiBrauer

section ring

variable {R : Type} [CommRing R] {r k : ℕ} {n : Fin k → ℕ} (p : ∀ i, Matrix (Fin (n i)) (Fin r) R)
  (s : ∀ i, Matrix (Fin r) (Fin (n i)) R)

theorem det_partial (one : ∀ i, p i * s i = 1) (zero : ∀ i j, i ≠ j → p i * s j = 0)
    (N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R) (t : Finset (Fin k)) :
    (1 + ∑ i ∈ t, s i * (N i - 1) * p i).det = ∏ i ∈ t, (N i).det := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h0 : s a * (N a - 1) * p a * ∑ i ∈ t, s i * (N i - 1) * p i = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      calc s a * (N a - 1) * p a * (s i * (N i - 1) * p i)
          = s a * (N a - 1) * (p a * s i) * ((N i - 1) * p i) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [zero a i hne, Matrix.mul_zero, Matrix.zero_mul]
    have h1 : 1 + (s a * (N a - 1) * p a + ∑ i ∈ t, s i * (N i - 1) * p i)
        = (1 + s a * (N a - 1) * p a) * (1 + ∑ i ∈ t, s i * (N i - 1) * p i) := by
      rw [mul_add, mul_one, add_mul, one_mul, h0, add_zero, add_assoc]
    have h2 : (1 + s a * (N a - 1) * p a).det = (N a).det := by
      rw [det_one_add_mul_comm, ← Matrix.mul_assoc, one a, Matrix.one_mul, add_sub_cancel]
    rw [Finset.sum_insert ha, Finset.prod_insert ha, h1, det_mul, ih, h2]

theorem eq_sum (sum : ∑ i, s i * p i = 1) {M : Matrix (Fin r) (Fin r) R}
    {N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (h : ∀ i, M * s i = s i * N i) :
    M = ∑ i, s i * N i * p i := by
  calc M = M * ∑ i, s i * p i := by rw [sum, mul_one]
    _ = ∑ i, s i * N i * p i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, h i]

theorem det_eq (one : ∀ i, p i * s i = 1) (zero : ∀ i j, i ≠ j → p i * s j = 0) (sum : ∑ i, s i * p i = 1)
    {M : Matrix (Fin r) (Fin r) R} {N : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R} (h : ∀ i, M * s i = s i * N i) :
    M.det = ∏ i, (N i).det := by
  have e : M - 1 = ∑ i, s i * (N i - 1) * p i := eq_sum p s sum fun i => by
    rw [Matrix.sub_mul, Matrix.mul_sub, h i, Matrix.one_mul, Matrix.mul_one]
  rw [← det_partial p s one zero N Finset.univ, ← e, add_sub_cancel]

end ring

variable {E : Type} [Field E] {r k : ℕ} {n : Fin k → ℕ} (D : Split E r n)
  {M : Matrix (Fin r) (Fin r) E} {Ms : ∀ i, Matrix (Fin (n i)) (Fin (n i)) E}

theorem trace_eq (h : D.IsMatrixDirectSum M Ms) : M.trace = ∑ i, (Ms i).trace := by
  rw [eq_sum D.p D.s D.sum fun i => (h i).2, trace_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [trace_mul_cycle, D.one i, Matrix.one_mul]

theorem charpoly_eq (h : D.IsMatrixDirectSum M Ms) : M.charpoly = ∏ i, (Ms i).charpoly := by
  refine det_eq (fun i => (D.p i).map (C : E →+* E[X])) (fun i => (D.s i).map (C : E →+* E[X]))
    (fun i => ?_) (fun i j hij => ?_) ?_ fun i => ?_
  · rw [← Matrix.map_mul, D.one i, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, D.zero i j hij, Matrix.map_zero _ (map_zero _)]
  · have e := congrArg (C : E →+* E[X]).mapMatrix D.sum
    rw [map_sum, map_one] at e
    rw [← e]
    exact Finset.sum_congr rfl fun i _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul]
  · rw [charmatrix, charmatrix, Matrix.sub_mul, Matrix.mul_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      ← Matrix.map_mul, ← Matrix.map_mul, (h i).2]
    congr 1
    refine Matrix.ext fun a b => ?_
    rw [Matrix.scalar_apply, Matrix.scalar_apply, diagonal_mul, mul_diagonal, mul_comm]

theorem semisimple (h : D.IsMatrixDirectSum M Ms) (hs : ∀ i, Module.End.IsSemisimple (Ms i).mulVecLin) :
    Module.End.IsSemisimple M.mulVecLin := by
  have inst : ∀ i, IsSemisimpleModule E[X] (Module.AEval' (Ms i).mulVecLin) := hs
  let f : ∀ i, Module.AEval' M.mulVecLin →ₗ[E[X]] Module.AEval' (Ms i).mulVecLin := fun i =>
    LinearMap.ofAEval _ ((Module.AEval'.of (Ms i).mulVecLin).toLinearMap ∘ₗ (D.p i).mulVecLin) fun v => by
      change Module.AEval'.of (Ms i).mulVecLin (D.p i *ᵥ (M *ᵥ v))
        = (X : E[X]) • Module.AEval'.of (Ms i).mulVecLin (D.p i *ᵥ v)
      rw [Module.AEval'.X_smul_of, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, (h i).1]
  refine IsSemisimpleModule.of_injective (LinearMap.pi f) ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  obtain ⟨v, rfl⟩ := (Module.AEval'.of M.mulVecLin).surjective v
  have h0 : ∀ i, D.p i *ᵥ v = 0 := fun i =>
    (Module.AEval'.of (Ms i).mulVecLin).map_eq_zero_iff.1 (congrFun hv i)
  have : v = 0 := by
    rw [← one_mulVec v, ← D.sum, sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [← mulVec_mulVec, h0 i, mulVec_zero]
  rw [this, map_zero]

theorem exists_equiv {α : Type} {k k' : ℕ} (f : Fin k → α) (g : Fin k' → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : Fin k ≃ Fin k', ∀ i, g (e i) = f i := by
  classical
  have c : ∀ a, Fintype.card {i // f i = a} = Fintype.card {j // g j = a} := fun a => by
    have e := congrArg (Multiset.count a) h
    rw [Multiset.count_map, Multiset.count_map] at e
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (b := a)]
    exact e
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (c a), fun i => Equiv.ofFiberEquiv_map _ i⟩

def mat {G : Type} [Group G] {m : ℕ} (τ : G →* GL (Fin m) E) : G →* WeilDeligneTheory.Mat m E :=
  (Units.coeHom (Matrix (Fin m) (Fin m) E)).comp τ

def irreducibleCharacter {G : Type} [Group G] {m : ℕ} (τ : G →* GL (Fin m) E) (h : IsIrreducible τ) : WeilDeligneTheory.IrreducibleCharacters E G :=
  ⟨WeilDeligneTheory.trc (mat τ), m, mat τ, h, rfl⟩

theorem sum_chr {G : Type} [Group G] {τ : G →* GL (Fin r) E} {τs : ∀ i, G →* GL (Fin (n i)) E}
    (h : D.Rep τ τs) (hi : ∀ i, IsIrreducible (τs i)) :
    ((Finset.univ.val.map fun i => irreducibleCharacter (τs i) (hi i)).map fun θ : WeilDeligneTheory.IrreducibleCharacters E G => θ.1).sum
      = fun g => (τ g).val.trace := by
  rw [Multiset.map_map]
  change ∑ i, WeilDeligneTheory.trc (mat (τs i)) = _
  funext g
  rw [Finset.sum_apply, trace_eq D (h g)]
  rfl

end SemiBrauer

open SemiBrauer

theorem st_charpoly : St_charpoly := by
  intro E _ r k n D
  refine ⟨?_, fun M Ms h => ⟨charpoly_eq D h, trace_eq D h⟩⟩
  have h : D.IsMatrixDirectSum 1 fun _ => 1 := fun i => ⟨by rw [Matrix.mul_one, Matrix.one_mul], by rw [Matrix.mul_one, Matrix.one_mul]⟩
  have e := congrArg natDegree (charpoly_eq D h)
  rw [natDegree_prod_of_monic _ _ fun i _ => charpoly_monic _] at e
  simpa only [charpoly_natDegree_eq_dim, Fintype.card_fin] using e.symm

theorem st_brauerNesbitt : BrauerNesbittTheorem := by
  intro hd G E _ _ _ r τ τ' h h' ht
  obtain ⟨k, n, D, τs, hD, hi⟩ := hd G E r τ h
  obtain ⟨k', n', D', τs', hD', hi'⟩ := hd G E r τ' h'
  obtain ⟨e, he⟩ := exists_equiv (fun i => irreducibleCharacter (τs i) (hi i)) (fun i => irreducibleCharacter (τs' i) (hi' i))
    (WeilDeligneTheory.multiset_map_sum_injective (WeilDeligneTheory.linearIndependent_irreducibleCharacters (E := E) (H := G)) ((sum_chr D hD hi).trans ((funext ht).trans (sum_chr D' hD' hi').symm)))
  have hb : ∀ i, ∃ (A : Matrix (Fin (n i)) (Fin (n' (e i))) E) (B : Matrix (Fin (n' (e i))) (Fin (n i)) E),
      A * B = 1 ∧ B * A = 1 ∧ ∀ g, (τs i g).val * A = A * (τs' (e i) g).val := fun i =>
    WeilDeligneTheory.bn' (ρ := mat (τs i)) (ρ' := mat (τs' (e i))) (hi i) (hi' (e i)) (congrArg Subtype.val (he i)).symm
  choose A B _ hBA hA using hb
  have hTs : ∀ j, (∑ i, D'.s (e i) * B i * D.p i) * D.s j = D'.s (e j) * B j := fun j => by
    rw [Matrix.sum_mul, Finset.sum_eq_single j]
    · rw [Matrix.mul_assoc, D.one j, Matrix.mul_one]
    · intro i _ hij
      rw [Matrix.mul_assoc, D.zero i j hij, Matrix.mul_zero]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have hT : (∑ i, D'.s (e i) * B i * D.p i) * (∑ i, D.s i * A i * D'.p (e i)) = 1 := by
    rw [Finset.mul_sum, ← D'.sum, ← Equiv.sum_comp e fun j => D'.s j * D'.p j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hTs j, Matrix.mul_assoc (D'.s (e j)), hBA j, Matrix.mul_one]
  refine ⟨⟨_, _, hT, mul_eq_one_comm.1 hT⟩, fun g => Units.ext ?_⟩
  have hc : (τ g).val * (∑ i, D.s i * A i * D'.p (e i)) = (∑ i, D.s i * A i * D'.p (e i)) * (τ' g).val := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (τ g).val * D.s j = D.s j * (τs j g).val := (hD g j).2
    have h2 : D'.p (e j) * (τ' g).val = (τs' (e j) g).val * D'.p (e j) := (hD' g (e j)).1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc (D.s j), hA j g,
      Matrix.mul_assoc (D.s j * A j), h2]
    simp only [Matrix.mul_assoc]
  change (τ' g).val = (∑ i, D'.s (e i) * B i * D.p i) * (τ g).val * (∑ i, D.s i * A i * D'.p (e i))
  rw [mul_assoc, hc, ← mul_assoc, hT, one_mul]

theorem frobeniusSemisimpleDirectSum_holds : FrobeniusSemisimpleDirectSum := fun _ _ _ _ _ _ D _ _ h hs w hw => semisimple D (h.2 w) fun i => hs i w hw

end MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums
