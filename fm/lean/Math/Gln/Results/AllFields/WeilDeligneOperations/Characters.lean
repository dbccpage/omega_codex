import Gln.Results.AllFields.WeilDeligneOperations.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicSemisimplicity
import Gln.Results.Clauses.AutomorphicForms.Functoriality.RegularFunctions
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FromSemisimplification
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt

set_option autoImplicit false

open Matrix Kronecker

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂

variable {G E : Type} [Group G] [Field E] {n m : ℕ}

theorem charpoly_of_character (σ : E →+* ℂ) {ρ ρ' : G →* GL (Fin n) E} (h : ∀ g, (ρ' g).val.trace = (ρ g).val.trace) (g) : (ρ' g).val.charpoly = (ρ g).val.charpoly := by
  refine Polynomial.map_injective σ σ.injective ?_
  rw [← charpoly_map, ← charpoly_map]
  refine MainClauses.ArithmeticGeometry.FunctorialOperations.st_alg.newton n _ _ fun j => ?_
  have key (τ : G →* GL (Fin n) E) : ((τ g).val.map σ ^ j).trace = σ (τ (g ^ j)).val.trace := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, map_pow τ, Units.val_pow_eq_pow_val]
    exact (AddMonoidHom.map_trace σ _).symm
  rw [key, key, h]

theorem exists_isSum (ρ : G →* GL (Fin n) E) (ρ' : G →* GL (Fin m) E) : ∃ τ, IsSum ρ ρ' τ := by
  let f : G →* Matrix (Fin (n + m)) (Fin (n + m)) E :=
    { toFun := fun g => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (ρ g).val 0 0 (ρ' g).val)
      map_one' := by simp only [map_one, Units.val_one, fromBlocks_one, reindex_apply, submatrix_one_equiv]
      map_mul' := fun g h => by
        simp only [map_mul, Units.val_mul, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] }
  exact ⟨f.toHomUnits, fun _ => rfl⟩

theorem IsSum.charpoly {ρ : G →* GL (Fin n) E} {ρ' : G →* GL (Fin m) E} {τ} (h : IsSum ρ ρ' τ) (g) :
    (τ g).val.charpoly = (ρ g).val.charpoly * (ρ' g).val.charpoly := by
  rw [h, charpoly_reindex, charpoly_fromBlocks_zero₁₂]

theorem IsSum.character {ρ : G →* GL (Fin n) E} {ρ' : G →* GL (Fin m) E} {τ} (h : IsSum ρ ρ' τ) (g) :
    (τ g).val.trace = (ρ g).val.trace + (ρ' g).val.trace := by
  rw [h]
  exact (finSumFinEquiv.symm.sum_comp fun i => fromBlocks (ρ g).val 0 0 (ρ' g).val i i).trans (Fintype.sum_sum_type _)

theorem character_tensor {ρ : G →* GL (Fin n) E} {ρ' : G →* GL (Fin m) E} {τ} (h : IsTensor ρ ρ' τ) (g) :
    (τ g).val.trace = (ρ g).val.trace * (ρ' g).val.trace := by
  rw [h]
  exact (finProdFinEquiv.symm.sum_comp fun i => ((ρ g).val ⊗ₖ (ρ' g).val) i i).trans (trace_kronecker _ _)

theorem character_induced {H : Type} [Group H] {res : H →* G} {ρ : H →* GL (Fin n) E} {τ : G →* GL (Fin m) E} [Fintype (G ⧸ res.range)]
    (h : IsInduced res ρ τ) (g) : (τ g).val.trace = ∑ x : G ⧸ res.range, Function.extend res (fun s => (ρ s).val.trace) 0 (x.out⁻¹ * g * x.out) := by
  classical
  obtain ⟨e, he⟩ := h
  refine (e.sum_comp fun a => (τ g).val a a).symm.trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ => ?_))
  simp only [he, Function.extend_def]
  split_ifs
  · rfl
  · simp

theorem exists_cut (ρ : G →* GL (Fin n) E) (e : Matrix (Fin n) (Fin n) E) (idem : e * e = e)
    (mul : ∀ g g', e * (ρ g).val * e * (ρ g').val * e = e * (ρ g).val * (ρ g').val * e) :
    ∃ (k : ℕ) (S : G →* GL (Fin k) E), PureGeometricRepresentations.IsImage S ρ ∧ ∀ g, (S g).val.trace = ((ρ g).val * e).trace := by
  obtain ⟨k, p, s, one, rfl⟩ := IsobaricReciprocityDirectSums.SemiLin.exists_factor e idem
  have one' {l : ℕ} (X : Matrix (Fin k) (Fin l) E) : p * (s * X) = X := by rw [← Matrix.mul_assoc, one, Matrix.one_mul]
  let f : G →* Matrix (Fin k) (Fin k) E :=
    { toFun := fun g => p * (ρ g).val * s
      map_one' := by rw [map_one, Units.val_one, Matrix.mul_one, one]
      map_mul' := fun g h => by
        have := congrArg (p * · * s) (mul g h)
        simp only [Matrix.mul_assoc, one, one', Matrix.mul_one] at this
        simp only [map_mul, Units.val_mul, Matrix.mul_assoc, this] }
  refine ⟨k, f.toHomUnits, ⟨⟨⟨fun M => p * M * s, fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩, fun _ => rfl⟩, fun g => ?_⟩
  show (p * (ρ g).val * s).trace = _
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem exists_complement {ρ : G →* GL (Fin n) E} {τ : G →* GL (Fin m) E} (h : IsSubquotient τ ρ) :
    ∃ (k l : ℕ) (S : G →* GL (Fin k) E) (Q : G →* GL (Fin l) E), PureGeometricRepresentations.IsImage S ρ ∧ PureGeometricRepresentations.IsImage Q ρ ∧
      ∀ g, (ρ g).val.trace = (τ g).val.trace + ((S g).val.trace + (Q g).val.trace) := by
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
  have Ps : P * s = 1 := Matrix.ext fun a j => (congrFun (ht j) a).trans (by rw [Pi.single_apply, one_apply])
  have es : e * s = s := Matrix.ext fun a j => congrFun (fix _ (tm j)) a
  have ee : e * e = e := IsobaricReciprocityDirectSums.SemiLin.ext_mulVec fun v => by rw [← mulVec_mulVec, fix _ (mem v)]
  have eρ (g) : e * ((ρ g).val * e) = (ρ g).val * e := IsobaricReciprocityDirectSums.SemiLin.ext_mulVec fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (hp g _ (mem v)).1]
  have Pρ (g) : P * ((ρ g).val * e) = (τ g).val * (P * e) := IsobaricReciprocityDirectSums.SemiLin.ext_mulVec fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, (hp g _ (mem v)).2, ← mulVec_mulVec, ← mulVec_mulVec]
  clear_value s
  have assoc {a b c d : ℕ} {X : Matrix (Fin a) (Fin b) E} {Y : Matrix (Fin b) (Fin c) E} {Z : Matrix (Fin a) (Fin c) E} (k : X * Y = Z)
      (U : Matrix (Fin c) (Fin d) E) : X * (Y * U) = Z * U := by rw [← Matrix.mul_assoc, k]
  have ef : e * (e - s * (P * e)) = e - s * (P * e) := by rw [mul_sub, ee, assoc es]
  have Pf : P * (e - s * (P * e)) = 0 := by rw [Matrix.mul_sub, assoc Ps, Matrix.one_mul, sub_self]
  have fρ (g) : (e - s * (P * e)) * ((ρ g).val * (e - s * (P * e))) = (ρ g).val * (e - s * (P * e)) := by
    have a : e * ((ρ g).val * (e - s * (P * e))) = (ρ g).val * (e - s * (P * e)) := by
      conv_lhs => rw [← ef, ← mul_assoc (ρ g).val, assoc (eρ g), mul_assoc, ef]
    have b : P * ((ρ g).val * (e - s * (P * e))) = 0 := by
      rw [← ef, ← mul_assoc (ρ g).val, assoc (Pρ g), Matrix.mul_assoc, Matrix.mul_assoc, ef, Pf, Matrix.mul_zero]
    rw [sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, a, b, Matrix.mul_zero, sub_zero]
  obtain ⟨k, S, iS, tS⟩ := exists_cut ρ (e - s * (P * e)) (by simpa only [map_one, Units.val_one, one_mul] using fρ 1)
    fun g g' => by simp only [mul_assoc, fρ g']
  have qρ (g) : (1 - e) * (ρ g).val * (1 - e) = (1 - e) * (ρ g).val := by
    rw [mul_sub, mul_one, mul_assoc, sub_mul 1 e (_ * e), one_mul, eρ, sub_self, sub_zero]
  obtain ⟨l, Q, iQ, tQ⟩ := exists_cut ρ (1 - e) (by simpa only [map_one, Units.val_one, mul_one] using qρ 1) fun g g' => by rw [qρ g]
  refine ⟨k, l, S, Q, iS, iQ, fun g => ?_⟩
  have a : ((ρ g).val * (s * (P * e))).trace = (τ g).val.trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    conv_lhs => rw [← es, ← Matrix.mul_assoc (ρ g).val, assoc (eρ g), assoc (Pρ g), Matrix.mul_assoc, Matrix.mul_assoc, es, Ps, mul_one]
  rw [tS, tQ, mul_sub, mul_sub, trace_sub, trace_sub, a, mul_one]
  ring

def St_character : Prop := ∀ (x : WeilDeligneTheory.Pt) (ℓ r : ℕ) [Fact ℓ.Prime] (M : CharactersWithLocalConditions.G → WeilDeligneTheory.Mat r (PadicAlgCl ℓ)) V, WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P M V → ∀ g : x.W, (M g).trace = (V.ρ g).trace

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
