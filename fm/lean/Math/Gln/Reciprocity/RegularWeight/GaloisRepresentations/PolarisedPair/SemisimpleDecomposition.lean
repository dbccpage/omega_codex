import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.Transvections
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.FormsOnIsotypicSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.ChangeOfBasis
section
open scoped Matrix
open Polynomial
noncomputable section
namespace DeRhamReciprocity
namespace IrreducibleDecompositionCharpoly
open WeilDeligneTheory AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {E H : Type} [Field E] [Group H]

lemma charpoly_eq_mul_of_two_blocks {n a b : ℕ} (hab : a + b = n) (A : Matrix (Fin n) (Fin n) E) (B : Matrix (Fin a) (Fin a) E)
    (C : Matrix (Fin b) (Fin b) E) (R : Matrix (Fin a) (Fin n) E) (I : Matrix (Fin n) (Fin a) E)
    (R' : Matrix (Fin b) (Fin n) E) (I' : Matrix (Fin n) (Fin b) E) (h1 : R * I = 1) (h2 : R' * I' = 1)
    (h3 : R * I' = 0) (h4 : R' * I = 0) (h5 : I * R + I' * R' = 1) (hB : A * I = I * B) (hC : A * I' = I' * C) :
    A.charpoly = B.charpoly * C.charpoly := by
  have e1 : Matrix.fromRows R R' * (A * Matrix.fromCols I I') = Matrix.fromBlocks B 0 0 C := by
    rw [Matrix.mul_fromCols, hB, hC, Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2, h3, h4]
    simp
  have e2 : A * Matrix.fromCols I I' * Matrix.fromRows R R' = A := by
    rw [Matrix.mul_assoc, Matrix.fromCols_mul_fromRows, h5, Matrix.mul_one]
  have key := Matrix.charpoly_mul_comm' (Matrix.fromRows R R') (A * Matrix.fromCols I I')
  rw [e1, e2, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hab,
    Matrix.charpoly_fromBlocks_zero₁₂] at key
  exact (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) key).symm

lemma exists_decomposition_charpoly_eq_prod : ∀ (n : ℕ) (ρ : H →* Mat n E), IsSemisimpleMatrixRep ρ → ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ)
    (σ : ∀ i, H →* Mat (m i) E) (R : ∀ i, Matrix (Fin (m i)) (Fin n) E) (I : ∀ i, Matrix (Fin n) (Fin (m i)) E),
    (∀ i, Irred (σ i)) ∧ (∀ i g, ρ g * I i = I i * σ i g) ∧ (∀ i, R i * I i = 1) ∧
    (∀ i j, i ≠ j → R i * I j = 0) ∧ ∑ i, I i * R i = 1 ∧ ∀ g, (ρ g).charpoly = ∏ i, (σ i g).charpoly := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ h
  by_cases hn : n = 0
  · subst hn
    exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, Subsingleton.elim _ _,
      fun g => by simp [Matrix.charpoly, Matrix.det_fin_zero]⟩
  by_cases hi : Irred ρ
  · exact ⟨Unit, inferInstance, fun _ => n, fun _ => ρ, fun _ => 1, fun _ => 1, fun _ => hi, by simp,
      by simp, fun _ _ e => absurd rfl e, by simp, by simp⟩
  simp only [Irred, not_and, not_forall, not_or] at hi
  obtain ⟨U, hU, h0, h1⟩ := hi (Nat.pos_of_ne_zero hn)
  obtain ⟨W, hW, c⟩ := h U hU
  obtain ⟨a, σ, R, I, ha, a1, a2, a3, a4, a5⟩ := piece ρ hU c
  obtain ⟨b, τ, R', I', hb, b1, b2, b3, b4, b5⟩ := piece ρ hW c.symm
  have hab : a + b = n := by simpa [ha, hb] using Submodule.finrank_add_eq_of_isCompl c
  have ha1 : a < n := by simpa [ha] using Submodule.finrank_lt h1
  have hb1 : b < n := by
    have ha0 : 0 < a := ha ▸ Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)
    omega
  obtain ⟨ι, _, m, s, r, i, c1, c2, c3, c4, c5, c6⟩ := ih a ha1 σ (h.sub a1 a2)
  obtain ⟨ι', _, m', s', r', i', d1, d2, d3, d4, d5, d6⟩ := ih b hb1 τ (h.sub b1 b2)
  have z1 : R * I' = 0 := ext_mv fun v => by simp [← Matrix.mulVec_mulVec, a4 _ (b3 v)]
  have z2 : R' * I = 0 := ext_mv fun v => by simp [← Matrix.mulVec_mulVec, b4 _ (a3 v)]
  have z3 : I * R + I' * R' = 1 := ext_mv fun v => by
    rw [Matrix.add_mulVec, a5, b5, Matrix.one_mulVec]
    exact Submodule.projection_add_projection_eq_self c v
  have as : ∀ {x y z w} (A : Matrix (Fin x) (Fin y) E) (B : Matrix (Fin y) (Fin n) E)
      (C : Matrix (Fin n) (Fin z) E) (D : Matrix (Fin z) (Fin w) E), A * B * (C * D) = A * (B * C) * D := by
    intros; simp only [Matrix.mul_assoc]
  refine ⟨ι ⊕ ι', inferInstance, Sum.rec m m', Sum.rec s s', Sum.rec (fun j => r j * R) fun j => r' j * R',
    Sum.rec (fun j => I * i j) fun j => I' * i' j, Sum.rec c1 d1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | j) g
    · show ρ g * (I * i j) = I * i j * s j g
      rw [← Matrix.mul_assoc, a2, Matrix.mul_assoc, c2, Matrix.mul_assoc]
    · show ρ g * (I' * i' j) = I' * i' j * s' j g
      rw [← Matrix.mul_assoc, b2, Matrix.mul_assoc, d2, Matrix.mul_assoc]
  · rintro (j | j)
    · exact (as _ _ _ _).trans (by rw [a1, Matrix.mul_one]; exact c3 j)
    · exact (as _ _ _ _).trans (by rw [b1, Matrix.mul_one]; exact d3 j)
  · rintro (j | j) (k | k) e
    · exact (as _ _ _ _).trans (by rw [a1, Matrix.mul_one]; exact c4 j k fun h => e (h ▸ rfl))
    · exact (as _ _ _ _).trans (by simp [z1])
    · exact (as _ _ _ _).trans (by simp [z2])
    · exact (as _ _ _ _).trans (by rw [b1, Matrix.mul_one]; exact d4 j k fun h => e (h ▸ rfl))
  · rw [Fintype.sum_sum_type, ← z3]
    congr 1
    · show ∑ j, I * i j * (r j * R) = _
      conv_rhs => rw [← Matrix.mul_one I, ← c5, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
    · show ∑ j, I' * i' j * (r' j * R') = _
      conv_rhs => rw [← Matrix.mul_one I', ← d5, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
  · intro g
    rw [Fintype.prod_sum_type, charpoly_eq_mul_of_two_blocks hab (ρ g) (σ g) (τ g) R I R' I' a1 b1 z1 z2 z3 (a2 g) (b2 g), c6, d6]

end IrreducibleDecompositionCharpoly
end DeRhamReciprocity
end
end
section
open scoped Matrix Classical
noncomputable section
namespace DeRhamReciprocity
namespace IrreducibleTraceIndependence
open WeilDeligneTheory
variable {E H : Type} [Field E] [Group H]

lemma lift_surj [IsAlgClosed E] {n : ℕ} (ρ : H →* Mat n E) (h : Irred ρ) :
    Function.Surjective (MonoidAlgebra.lift E (Mat n E) H ρ) := by
  have hspan := DworkFamily.C.BrauerNesbittIrreducible₂.burnside_span_eq_top₂ h.1 (MonoidHom.toHomUnits ρ) fun V hV => h.2 V fun g v hv => by
    simpa using hV g v hv
  have hle : Submodule.span E (Set.range fun g => (MonoidHom.toHomUnits ρ g).val) ≤
      LinearMap.range (MonoidAlgebra.lift E (Mat n E) H ρ).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨MonoidAlgebra.single g 1, by simp [MonoidAlgebra.lift_single]⟩
  rw [hspan, top_le_iff] at hle
  exact LinearMap.range_eq_top.1 hle

lemma tr_lift {ι : Type} [Fintype ι] {m : ι → ℕ} (ρ : ∀ i, H →* Mat (m i) E) (c : ι → E)
    (hc : ∑ i, c i • trc (ρ i) = 0) (x : MonoidAlgebra E H) :
    ∑ i, c i * (MonoidAlgebra.lift E _ H (ρ i) x).trace = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | single g a =>
    have := congrFun hc g
    simp only [Finset.sum_apply, Pi.smul_apply, trc, smul_eq_mul, Pi.zero_apply] at this
    rw [← mul_zero a, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp; ring

lemma linearIndependent_trace_family [IsAlgClosed E] {ι : Type} [Fintype ι] (m : ι → ℕ) (ρ : ∀ i, H →* Mat (m i) E)
    (hi : ∀ i, Irred (ρ i))
    (h : ∀ i j, i ≠ j → ∀ A : Matrix (Fin (m i)) (Fin (m j)) E, (∀ g, ρ i g * A = A * ρ j g) → A = 0) :
    LinearIndependent E fun i => trc (ρ i) := by
  haveI := fun i => (hi i).simple
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨r, hr⟩ := sep_mod (R := MonoidAlgebra E H) (fun i => (toRep (ρ i)).asModule)
    (fun i j hij f => by
      let f' : (Fin (m i) → E) →ₗ[E] (Fin (m j) → E) := f.restrictScalars E
      have : LinearMap.toMatrix' f' = 0 := h j i hij.symm _ fun g => by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v => ?_
        have := f.map_smul (MonoidAlgebra.single g 1) (show (toRep (ρ i)).asModule from v)
        rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul] at this
        exact this.symm
      have h0 : f' = 0 := by simpa using this
      exact LinearMap.ext fun v => congrArg (fun φ => φ v) h0)
    (Finset.univ.image fun p : Σ i, Fin (m i) =>
      Pi.single p.1 (Pi.single p.2 (1 : E) : Fin (m p.1) → E)) i₀
  have e : ∀ i, (MonoidAlgebra.lift E _ H (ρ i) r) = if i = i₀ then 1 else 0 := fun i => by
    ext a b
    have := congrFun (hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, b⟩))) i
    simp only [Pi.smul_apply, Pi.single_eq_same] at this
    have h2 : (toRep (ρ i)).asAlgebraHom r (Pi.single b 1) = (MonoidAlgebra.lift E _ H (ρ i) r) *ᵥ Pi.single b 1 := by
      clear this hr
      generalize (Pi.single b 1 : Fin (m i) → E) = v
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Matrix.add_mulVec]
      | single g a => simp [Matrix.smul_mulVec]
    erw [Pi.single_eq_same] at this
    have h3 := congrFun (h2.symm.trans this) a
    rw [Matrix.mulVec_single_one] at h3
    refine h3.trans ?_
    by_cases hi : i = i₀
    · subst hi; erw [Pi.single_eq_same, Pi.single_eq_same]; simp [Pi.single_apply, Matrix.one_apply]
    · erw [Pi.single_eq_of_ne hi, if_neg hi]; rfl
  let o : Fin (m i₀) := ⟨0, (hi i₀).1⟩
  obtain ⟨y, hy⟩ := lift_surj (ρ i₀) (hi i₀) (Matrix.single o o 1)
  have := tr_lift ρ c hc (r * y)
  rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [map_mul, e, hb]) (by simp), map_mul, e, hy] at this
  simpa using this

theorem bn0 [IsAlgClosed E] {n n' : ℕ} {ρ : H →* Mat n E} {ρ' : H →* Mat n' E} (h : Irred ρ) (h' : Irred ρ')
    (e : trc ρ = trc ρ') : ∃ (A : Matrix (Fin n) (Fin n') E) (B : Matrix (Fin n') (Fin n) E),
    A * B = 1 ∧ B * A = 1 ∧ ∀ g, ρ g * A = A * ρ' g := by
  by_contra hc
  have := linearIndependent_trace_family (ι := Bool) (fun b => Bool.rec n n' b) (fun b => Bool.rec ρ ρ' b)
    (fun b => Bool.rec h h' b) (by
      rintro (_ | _) (_ | _) hij A hA
      · exact absurd rfl hij
      · exact (h.schur h' A hA).resolve_right fun ⟨B, h1, h2⟩ => hc ⟨A, B, h1, h2, hA⟩
      · refine (h'.schur h A hA).resolve_right fun ⟨B, h1, h2⟩ => hc ⟨B, A, h2, h1, fun g => ?_⟩
        have hA : ρ' g * A = A * ρ g := hA g
        calc ρ g * B = B * A * ρ g * B := by rw [h2, one_mul]
          _ = B * ρ' g * (A * B) := by rw [Matrix.mul_assoc B A, ← hA]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.mul_one]
      · exact absurd rfl hij)
  exact absurd (this.injective (a₁ := false) (a₂ := true) e) (by simp)

end IrreducibleTraceIndependence
end DeRhamReciprocity
end
end
section
open scoped Matrix
noncomputable section
namespace DeRhamReciprocity
namespace IsotypicIsoAssembly
open WeilDeligneTheory
variable {E H : Type} [Field E] [Group H]

lemma assemble [IsAlgClosed E] {n : ℕ} {ρ ρ' : H →* Mat n E} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {m : ι → ℕ} {m' : ι' → ℕ} {s : ∀ i, H →* Mat (m i) E} {s' : ∀ i, H →* Mat (m' i) E}
    {r : ∀ i, Matrix (Fin (m i)) (Fin n) E} {i : ∀ i, Matrix (Fin n) (Fin (m i)) E}
    {r' : ∀ i, Matrix (Fin (m' i)) (Fin n) E} {i' : ∀ i, Matrix (Fin n) (Fin (m' i)) E}
    (c1 : ∀ j, Irred (s j)) (c2 : ∀ j g, ρ g * i j = i j * s j g) (c3 : ∀ j, r j * i j = 1)
    (c4 : ∀ j k, j ≠ k → r j * i k = 0) (c5 : ∑ j, i j * r j = 1)
    (d1 : ∀ j, Irred (s' j)) (d2 : ∀ j g, ρ' g * i' j = i' j * s' j g) (d3 : ∀ j, r' j * i' j = 1)
    (d4 : ∀ j k, j ≠ k → r' j * i' k = 0) (d5 : ∑ j, i' j * r' j = 1)
    (ε : ι ≃ ι') (hε : ∀ j, trc (s' (ε j)) = trc (s j)) :
    ∃ X : GL (Fin n) E, ∀ g, X.val * ρ g = ρ' g * X.val := by
  choose A B x1 x2 x3 using fun j => IrreducibleTraceIndependence.bn0 (d1 (ε j)) (c1 j) (hε j)
  have rc : ∀ j g, r j * ρ g = s j g * r j := fun j g => by
    rw [← Matrix.mul_one (r j * ρ g), ← c5, Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (r j), c2, ← Matrix.mul_assoc, c3, Matrix.one_mul]
    · intro k _ hk
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (r j), c2, ← Matrix.mul_assoc, c4 _ _ hk.symm]; simp
    · simp
  have inv : (∑ j, i' (ε j) * A j * r j) * ∑ j, i j * B j * r' (ε j) = 1 := by
    rw [← d5, ← ε.sum_comp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (r j), c3, Matrix.one_mul, ← Matrix.mul_assoc (A j), x1, Matrix.one_mul]
    · intro k _ hk
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (r j), c4 _ _ hk.symm]; simp
    · simp
  refine ⟨⟨_, _, inv, mul_eq_one_comm.1 inv⟩, fun g => ?_⟩
  show (∑ j, _) * _ = _ * ∑ j, _
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc, rc, ← Matrix.mul_assoc, Matrix.mul_assoc (i' _), ← x3]
  simp only [← Matrix.mul_assoc, d2]

lemma charpoly_eq_of_intertwining {a b : ℕ} {σ : H →* Mat a E} {τ : H →* Mat b E} (A : Matrix (Fin a) (Fin b) E)
    (B : Matrix (Fin b) (Fin a) E) (h1 : A * B = 1) (h2 : B * A = 1) (h : ∀ g, σ g * A = A * τ g) (g : H) :
    (σ g).charpoly = (τ g).charpoly := by
  have hab : a = b := by
    let e : (Fin b → E) ≃ₗ[E] (Fin a → E) := LinearEquiv.ofLinear (Matrix.toLin' A) (Matrix.toLin' B)
      (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one]) (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
    simpa using e.finrank_eq.symm
  have e1 : σ g = A * (τ g * B) := by rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, h1, Matrix.mul_one]
  have key := Matrix.charpoly_mul_comm' A (τ g * B)
  rw [Matrix.mul_assoc, h2, Matrix.mul_one, ← e1, Fintype.card_fin, Fintype.card_fin,
    show (Polynomial.X : Polynomial E) ^ b = Polynomial.X ^ a by rw [hab]] at key
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) key

end IsotypicIsoAssembly
end DeRhamReciprocity
end
end
section
open scoped Matrix Classical
open Polynomial
noncomputable section
namespace DeRhamReciprocity
namespace CharpolyMultiplicityEq
open WeilDeligneTheory
variable {k H : Type} [Field k] [Group H]

lemma prod_count {α R κ : Type} [Fintype κ] [CommMonoid R] (T : Finset α) (t : κ → α) (ht : ∀ i, t i ∈ T)
    (F : α → R) : ∏ i, F (t i) = ∏ θ : T, F θ ^ (Finset.univ.val.map t).count θ.1 := by
  rw [Finset.prod_coe_sort T (fun θ => F θ ^ (Finset.univ.val.map t).count θ)]
  rw [← Finset.prod_subset (s₁ := (Finset.univ.val.map t).toFinset)
    (fun θ h => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 h)
      exact ht i)
    (fun θ _ h => by rw [Multiset.count_eq_zero.2 (fun h' => h (Multiset.mem_toFinset.2 h')), pow_zero])]
  rw [← Finset.prod_multiset_map_count, Multiset.map_map]
  rfl

theorem traceMultiset_eq_of_prod_charpoly_eq [IsAlgClosed k] {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ι → ℕ} {m' : ι' → ℕ}
    (s : ∀ i, H →* Mat (m i) k) (s' : ∀ i, H →* Mat (m' i) k) (c1 : ∀ j, Irred (s j)) (d1 : ∀ j, Irred (s' j))
    (hc : ∀ g, ∏ i, (s i g).charpoly = ∏ i, (s' i g).charpoly) :
    Finset.univ.val.map (fun i => trc (s i)) = Finset.univ.val.map (fun i => trc (s' i)) := by
  set M := Finset.univ.val.map (fun i => trc (s i)) with hM
  set M' := Finset.univ.val.map (fun i => trc (s' i)) with hM'
  set T : Finset (H → k) := M.toFinset ∪ M'.toFinset with hT
  have t1 : ∀ i, trc (s i) ∈ T := fun i => Finset.mem_union_left _ (Multiset.mem_toFinset.2
    (Multiset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩))
  have t2 : ∀ i, trc (s' i) ∈ T := fun i => Finset.mem_union_right _ (Multiset.mem_toFinset.2
    (Multiset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩))
  have hex : ∀ θ : T, ∃ (d : ℕ) (σ : H →* Mat d k), Irred σ ∧ trc σ = θ.1 := by
    rintro ⟨θ, hθ⟩
    rcases Finset.mem_union.1 hθ with h | h
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 h)
      exact ⟨m i, s i, c1 i, rfl⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 h)
      exact ⟨m' i, s' i, d1 i, rfl⟩
  choose d σ hσ hσt using hex
  let F : H → (H → k) → k[X] := fun g θ => if h : θ ∈ T then (σ ⟨θ, h⟩ g).charpoly else 1
  have hF : ∀ {a : ℕ} (τ : H →* Mat a k), Irred τ → ∀ (h : trc τ ∈ T) g, (τ g).charpoly = F g (trc τ) :=
    fun τ hτ h g => by
      simp only [F, dif_pos h]
      obtain ⟨A, B, h1, h2, h3⟩ := IrreducibleTraceIndependence.bn0 hτ (hσ ⟨_, h⟩) (hσt ⟨_, h⟩).symm
      exact IsotypicIsoAssembly.charpoly_eq_of_intertwining A B h1 h2 h3 g
  have hli : LinearIndependent k fun θ : T => fun g => ((σ θ g).charpoly).nextCoeff := by
    have li := IrreducibleTraceIndependence.linearIndependent_trace_family (fun θ : T => d θ) σ hσ fun θ₁ θ₂ hne A hA =>
      ((hσ θ₁).schur (hσ θ₂) A hA).resolve_right fun ⟨B, h1, h2⟩ =>
        hne (Subtype.ext (by rw [← hσt θ₁, ← hσt θ₂, trace_eq_of_intertwining_iso h1 h2 hA]))
    rw [Fintype.linearIndependent_iff] at li ⊢
    intro c hc0 θ
    refine li c (funext fun g => ?_) θ
    have := congrFun hc0 g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, trc,
      Matrix.trace_eq_neg_charpoly_nextCoeff] at this ⊢
    simp only [mul_neg, Finset.sum_neg_distrib, this, neg_zero]
  have hab := PolynomialProductMultiplicities.mult_eq (fun θ : T => fun g => (σ θ g).charpoly) (fun θ g => Matrix.charpoly_monic _) hli _
    (fun θ => M.count θ.1) (fun θ => M'.count θ.1) le_rfl fun g => by
      have e1 := prod_count T (fun i => trc (s i)) t1 (F g)
      have e2 := prod_count T (fun i => trc (s' i)) t2 (F g)
      have f1 : ∀ θ : T, F g θ.1 = (σ θ g).charpoly := fun θ => by simp only [F, dif_pos θ.2]
      simp only [f1] at e1 e2
      rw [← hM] at e1
      rw [← hM'] at e2
      rw [← e1, ← e2]
      have := hc g
      simp only [fun i => hF (s i) (c1 i) (t1 i) g, fun i => hF (s' i) (d1 i) (t2 i) g] at this
      exact this
  refine Multiset.ext.2 fun θ => ?_
  by_cases h : θ ∈ T
  · exact congrFun hab ⟨θ, h⟩
  · rw [Multiset.count_eq_zero.2 fun h' => h (Finset.mem_union_left _ (Multiset.mem_toFinset.2 h')),
      Multiset.count_eq_zero.2 fun h' => h (Finset.mem_union_right _ (Multiset.mem_toFinset.2 h'))]

end CharpolyMultiplicityEq
end DeRhamReciprocity
end
end
section
open scoped Matrix
noncomputable section
namespace DeRhamReciprocity

theorem bNc_holds : BNc := by
  intro k _ _ n Γ _ r r' hr hr' hc
  let ρ : Γ →* WeilDeligneTheory.Mat n k := (Units.coeHom _).comp r
  let ρ' : Γ →* WeilDeligneTheory.Mat n k := (Units.coeHom _).comp r'
  have sρ : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ := fun U hU => by
    obtain ⟨W, h1, h2⟩ := hr U fun g v hv => hU g v hv
    exact ⟨W, fun g v hv => h1 g v hv, h2⟩
  have sρ' : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ' := fun U hU => by
    obtain ⟨W, h1, h2⟩ := hr' U fun g v hv => hU g v hv
    exact ⟨W, fun g v hv => h1 g v hv, h2⟩
  obtain ⟨ι, _, m, s, R, I, c1, c2, c3, c4, c5, c6⟩ := IrreducibleDecompositionCharpoly.exists_decomposition_charpoly_eq_prod n ρ sρ
  obtain ⟨ι', _, m', s', R', I', d1, d2, d3, d4, d5, d6⟩ := IrreducibleDecompositionCharpoly.exists_decomposition_charpoly_eq_prod n ρ' sρ'
  have hms := CharpolyMultiplicityEq.traceMultiset_eq_of_prod_charpoly_eq s s' c1 d1 fun g => by
    rw [← c6, ← d6]
    exact hc g
  obtain ⟨ε, hε⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ex_equiv _ _ hms
  obtain ⟨X, hX⟩ := IsotypicIsoAssembly.assemble c1 c2 c3 c4 c5 d1 d2 d3 d4 d5 ε hε
  refine ⟨X, fun g => ?_⟩
  have e : X * r g = r' g * X := Units.ext (hX g)
  rw [e, mul_inv_cancel_right]

end DeRhamReciprocity

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements LevelFiltration
namespace GradedFlagQuotient

theorem qq {k : Type} [Field k] {n : ℕ} (Q : GL (Fin n) k) (u : Fin n → k) :
    Q⁻¹.val *ᵥ (Q.val *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem qq' {k : Type} [Field k] {n : ℕ} (Q : GL (Fin n) k) (u : Fin n → k) :
    Q.val *ᵥ (Q⁻¹.val *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem grd_diff {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) k)
    (hA : IsLevelBlockTriangular l A) (a : ℤ) (y : Fin n → k) (hy : y ∈ LevelSpan₂ l (· = a)) :
    A *ᵥ y - grd l A *ᵥ y ∈ LevelSpan₂ l (· < a) := by
  intro i hi
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hyj : y j = 0
  · simp [hyj]
  have hj : l j = a := by
    by_contra h
    exact hyj (hy j h)
  simp only [grd]
  by_cases hij : l i = l j
  · simp [hij]
  · rw [if_neg hij, hA i j (by omega)]
    simp

theorem E_inf {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (a : ℤ) (x : Fin n → k)
    (h1 : x ∈ LevelSpan₂ l (· = a)) (h2 : x ∈ LevelSpan₂ l (· < a)) : x = 0 := by
  funext i
  by_cases h : l i = a
  · exact h2 i (by simp only; omega)
  · exact h1 i h

end GradedFlagQuotient
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements LevelFiltration GradedFlagQuotient
namespace GradedFlagSemisimple

theorem existsCompositionFlag_holds : ExistsCompositionFlag := by
  intro k _ n Γ _ r
  obtain ⟨m, F, hFm, hF0, hFt, hFi, hFmax⟩ := StableSubspaceChain.chainFrom_all (fun g => (r g).val) ⊥
    (by intro g v hv; rw [Submodule.mem_bot] at hv ⊢; simp [hv])
  obtain ⟨Q, l, hl0, hQF⟩ := AdaptedBasisMatrix.adapted F m hFm hF0 hFt
  have hA : ∀ g u, (Q⁻¹ * r g * Q).val *ᵥ u = Q⁻¹.val *ᵥ ((r g).val *ᵥ (Q.val *ᵥ u)) := by
    intro g u
    simp [Units.val_mul, Matrix.mulVec_mulVec, mul_assoc]
  have hst : ∀ g (t : ℕ) u, u ∈ LevelSpan₂ l (· < (t : ℤ)) →
      (Q⁻¹ * r g * Q).val *ᵥ u ∈ LevelSpan₂ l (· < (t : ℤ)) := by
    intro g t u hu
    rw [hA, ← hQF]
    apply hFi t g
    rw [hQF, qq]
    exact hu
  have hlm : ∀ i, l i < m := by
    intro i
    have h1 : Q.val *ᵥ Pi.single i 1 ∈ F m := by rw [hFt]; exact Submodule.mem_top
    rw [hQF, qq] at h1
    by_contra h
    have h2 := h1 i h
    simp at h2
  have hB : ∀ g, IsLevelBlockTriangular l (Q⁻¹ * r g * Q).val := by
    intro g i j hij
    have h1 := hst g (l j + 1).toNat (Pi.single j 1) (by
      intro i' hi'
      have hne : i' ≠ j := by
        rintro rfl
        have := hl0 i'
        omega
      simp [hne])
    have h2 := h1 i (by have := hl0 j; omega)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
  refine ⟨Q, l, hB, ?_⟩
  intro a V hV hVa
  by_cases ha : 0 ≤ a ∧ a < m
  swap
  · left
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    funext i
    apply hVa hy i
    intro h
    exact ha ⟨by have := hl0 i; omega, by have := hlm i; omega⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, a = t := ⟨a.toNat, by omega⟩
  let W := Submodule.comap (Matrix.toLin' Q⁻¹.val) (LevelSpan₂ l (· < (t : ℤ)) ⊔ V)
  have hmemW : ∀ v, v ∈ W ↔ Q⁻¹.val *ᵥ v ∈ LevelSpan₂ l (· < (t : ℤ)) ⊔ V := fun v => by
    simp [W, Matrix.toLin'_apply]
  have hWi : Inv (fun g => (r g).val) W := by
    intro g v hv
    rw [hmemW] at hv ⊢
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hv
    have e1 : Q⁻¹.val *ᵥ ((r g).val *ᵥ v) = (Q⁻¹ * r g * Q).val *ᵥ x +
        grd l (Q⁻¹ * r g * Q).val *ᵥ y +
        ((Q⁻¹ * r g * Q).val *ᵥ y - grd l (Q⁻¹ * r g * Q).val *ᵥ y) := by
      have e2 : (Q⁻¹ * r g * Q).val *ᵥ x + grd l (Q⁻¹ * r g * Q).val *ᵥ y +
          ((Q⁻¹ * r g * Q).val *ᵥ y - grd l (Q⁻¹ * r g * Q).val *ᵥ y) =
          (Q⁻¹ * r g * Q).val *ᵥ (x + y) := by
        rw [Matrix.mulVec_add]; abel
      rw [e2, hxy, hA, qq']
    rw [e1]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (hst g t x hx))
      (Submodule.mem_sup_right (hV g y hy))) (Submodule.mem_sup_left (grd_diff l _ (hB g) t y (hVa hy)))
  have hW1 : F t ≤ W := by
    intro v hv
    rw [hmemW]
    exact Submodule.mem_sup_left ((hQF t v).mp hv)
  have hle : LevelSpan₂ l (· = (t : ℤ)) ≤ (LevelSpan₂ l (· < ((t + 1 : ℕ) : ℤ)) : Submodule k (Fin n → k)) :=
    Lv_le_Lv_of_imp l (fun b hb => by push_cast; omega)
  have hW2 : W ≤ F (t + 1) := by
    intro v hv
    rw [hmemW] at hv
    rw [hQF]
    exact sup_le (Lv_le_Lv_of_imp l (fun b hb => by push_cast; omega)) (hVa.trans hle) hv
  rcases hFmax t (by omega) W hWi hW1 hW2 with h | h
  · left
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    have h1 : Q.val *ᵥ y ∈ W := by rw [hmemW, qq]; exact Submodule.mem_sup_right hy
    rw [h, hQF, qq] at h1
    exact E_inf l t y (hVa hy) h1
  · right
    apply le_antisymm hVa
    intro z hz
    have h1 : Q.val *ᵥ z ∈ F (t + 1) := by rw [hQF, qq]; exact hle hz
    rw [← h, hmemW, qq] at h1
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
    have hxz : x = z - y := by rw [← hxy]; abel
    have hx0 : x = 0 := E_inf l t x (by rw [hxz]; exact Submodule.sub_mem _ hz (hVa hy)) hx
    rw [← hxy, hx0, zero_add]
    exact hy

end GradedFlagSemisimple
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
namespace LevelSubspaceSpan

theorem single_eq_smul {k : Type} [Field k] {n : ℕ} (i : Fin n) (c : k) :
    (Pi.single i c : Fin n → k) = c • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem Lv_eq_span_range_single {k : Type} [Field k] {n : ℕ} (L : Fin n → ℤ) (Pr : ℤ → Prop) :
    (LevelSpan₂ L Pr : Submodule k (Fin n → k)) =
      Submodule.span k (Set.range (fun j : {j // Pr (L j)} => (Pi.single j.val (1 : k) : Fin n → k))) := by
  apply le_antisymm
  · intro v hv
    rw [← Finset.univ_sum_single v]
    apply Submodule.sum_mem
    intro i _
    by_cases h : Pr (L i)
    · rw [single_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩)
    · rw [hv i h, Pi.single_zero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩ i hi
    have hne : i ≠ j.val := fun h => hi (h ▸ j.2)
    simp [hne]

theorem mulVec_single {k : Type} [Field k] {n : ℕ} (P : Matrix (Fin n) (Fin n) k) (j : Fin n) :
    P *ᵥ Pi.single j 1 = fun i => P i j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem map_levelSubspace_eq_span {k : Type} [Field k] {n : ℕ} (P : Matrix (Fin n) (Fin n) k) (L : Fin n → ℤ)
    (Pr : ℤ → Prop) : Submodule.map (Matrix.mulVecLin P) (LevelSpan₂ L Pr) =
      Submodule.span k (Set.range (fun j : {j // Pr (L j)} => fun i => P i j.val)) := by
  rw [Lv_eq_span_range_single, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply, mulVec_single]

theorem disjoint_levelSubspace_not {k : Type} [Field k] {n : ℕ} (L : Fin n → ℤ) (Pr : ℤ → Prop) :
    Disjoint (LevelSpan₂ L Pr : Submodule k (Fin n → k)) (LevelSpan₂ L (fun a => ¬ Pr a)) := by
  rw [Submodule.disjoint_def]
  intro x h1 h2
  funext i
  by_cases h : Pr (L i)
  · exact h2 i (fun h' => h' h)
  · exact h1 i h

end LevelSubspaceSpan
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement Module
namespace FlagAdaptedFormBasis

theorem basF_holds : AdaptedLevelZeroBasisExists := by
  intro k _ n l A B hAB hB
  classical
  obtain ⟨s1, hs1A, -, hAs1, hs1⟩ := exists_linearIndepOn_id_extension (linearIndepOn_empty k id)
    (Set.empty_subset (A : Set (Fin n → k)))
  obtain ⟨s2, hs2B, hs12, hBs2, hs2⟩ := exists_linearIndepOn_id_extension hs1
    (t := (B : Set (Fin n → k))) (fun x hx => hAB (hs1A hx))
  obtain ⟨s3, hs3E, hs23, hEs3, hs3⟩ := exists_linearIndepOn_id_extension hs2
    (t := ((LevelSpan₂ l (· = 0) : Submodule k (Fin n → k)) : Set (Fin n → k))) (fun x hx => hB (hs2B hx))
  let v3 : s3 → (Fin n → k) := fun x => x.val
  let v1 : {i : Fin n // ¬ l i = 0} → (Fin n → k) := fun i => Pi.single i.val 1
  have hv3 : LinearIndependent k v3 := hs3
  have hv1 : LinearIndependent k v1 := by
    have h := (Pi.basisFun k (Fin n)).linearIndependent.comp
      (Subtype.val : {i : Fin n // ¬ l i = 0} → Fin n) Subtype.val_injective
    convert h using 1
    funext i
    simp [v1]
  have hsp3 : Submodule.span k (Set.range v3) ≤ LevelSpan₂ l (· = 0) :=
    Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hs3E x.2)
  have hsp1 : Submodule.span k (Set.range v1) ≤ LevelSpan₂ l (fun a => ¬ a = 0) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ j hj
    have hne : j ≠ i.val := fun h => hj (h ▸ i.2)
    simp [v1, hne]
  have hli : LinearIndependent k (Sum.elim v3 v1) :=
    hv3.sum_type hv1 (Disjoint.mono hsp3 hsp1 (LevelSubspaceSpan.disjoint_levelSubspace_not l (· = 0)))
  have htop : ⊤ ≤ Submodule.span k (Set.range (Sum.elim v3 v1)) := by
    intro v _
    rw [← Finset.univ_sum_single v]
    apply Submodule.sum_mem
    intro i _
    by_cases h : l i = 0
    · have hi : Pi.single i (v i) ∈ (LevelSpan₂ l (· = 0) : Submodule k (Fin n → k)) := by
        intro j hj
        have hne : j ≠ i := fun h' => hj (h' ▸ h)
        simp [hne]
      exact Submodule.span_mono (by rintro _ hx; exact ⟨Sum.inl ⟨_, hx⟩, rfl⟩) (hEs3 hi)
    · rw [LevelSubspaceSpan.single_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr ⟨i, h⟩, rfl⟩)
  let b0 := Basis.mk hli htop
  have hfin : Finite s3 := by
    have _ := FiniteDimensional.fintypeBasisIndex b0
    exact Finite.of_injective (Sum.inl : s3 → s3 ⊕ {i // ¬ l i = 0}) Sum.inl_injective
  let _ : Fintype s3 := Fintype.ofFinite s3
  have hc1 : Fintype.card s3 + Fintype.card {i : Fin n // ¬ l i = 0} = n := by
    rw [← Fintype.card_sum, ← Module.finrank_eq_card_basis b0]
    simp
  have hc2 : Fintype.card {i : Fin n // l i = 0} + Fintype.card {i : Fin n // ¬ l i = 0} = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (fun i : Fin n => l i = 0))]
    simp
  obtain ⟨σ⟩ : Nonempty ({i : Fin n // l i = 0} ≃ s3) := Fintype.card_eq.mp (by omega)
  let τ : Fin n ≃ s3 ⊕ {i : Fin n // ¬ l i = 0} :=
    (Equiv.sumCompl (fun i : Fin n => l i = 0)).symm.trans (Equiv.sumCongr σ (Equiv.refl _))
  let b1 := b0.reindex τ.symm
  have hsp : ∀ j (h : l j = 0), (Equiv.sumCompl (fun i : Fin n => l i = 0)).symm j = Sum.inl ⟨j, h⟩ :=
    fun j h => (Equiv.symm_apply_eq _).mpr (by simp)
  have hsn : ∀ j (h : ¬ l j = 0), (Equiv.sumCompl (fun i : Fin n => l i = 0)).symm j = Sum.inr ⟨j, h⟩ :=
    fun j h => (Equiv.symm_apply_eq _).mpr (by simp)
  have hb1z : ∀ j (h : l j = 0), b1 j = (σ ⟨j, h⟩ : Fin n → k) := by
    intro j h
    simp [b1, b0, τ, Basis.reindex_apply, hsp j h, v3]
  have hb1n : ∀ j (h : ¬ l j = 0), b1 j = Pi.single j 1 := by
    intro j h
    simp [b1, b0, τ, Basis.reindex_apply, hsn j h, v1]
  let e : Fin n → ℤ := fun i => if h : l i = 0 then
    (if (σ ⟨i, h⟩ : Fin n → k) ∈ s1 then -1 else if (σ ⟨i, h⟩ : Fin n → k) ∈ s2 then 0 else 1) else 0
  let P : GL (Fin n) k := ⟨(Pi.basisFun k (Fin n)).toMatrix b1, b1.toMatrix (Pi.basisFun k (Fin n)),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hP : ∀ i j, P.val i j = b1 j i := fun i j => by simp [P, Basis.toMatrix_apply]
  have hrng : ∀ (Pr : ℤ → Prop) (s : Set (Fin n → k)), s ⊆ s3 →
      (∀ j (h : l j = 0), Pr (refinedLevel l e j) ↔ (σ ⟨j, h⟩ : Fin n → k) ∈ s) →
      (∀ j, ¬ l j = 0 → ¬ Pr (refinedLevel l e j)) →
      Set.range (fun j : {j // Pr (refinedLevel l e j)} => fun i => P.val i j.val) = s := by
    intro Pr s hs h0 hn
    ext x
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      have hl : l j = 0 := by
        by_contra h
        exact hn j h hj
      have hx : (fun i => P.val i j) = b1 j := funext (fun i => hP i j)
      simp only
      rw [hx, hb1z j hl]
      exact (h0 j hl).mp hj
    · intro hx
      obtain ⟨t, ht⟩ : ∃ t, σ t = ⟨x, hs hx⟩ := ⟨σ.symm ⟨x, hs hx⟩, by simp⟩
      have ht' : (σ ⟨t.val, t.2⟩ : Fin n → k) = x := by rw [Subtype.coe_eta, ht]
      refine ⟨⟨t.val, (h0 t.val t.2).mpr (by rw [ht']; exact hx)⟩, ?_⟩
      funext i
      simp only
      rw [hP, hb1z t.val t.2, ht']
  refine ⟨P, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi
    rw [hP]
    by_cases hj : l j = 0
    · rw [hb1z j hj]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [if_neg hne]
      exact hs3E (σ ⟨j, hj⟩).2 i hi
    · rw [hb1n j hj]
      simp [Pi.single_apply]
  · intro i j hj
    rw [hP, hb1n j hj]
    simp [Pi.single_apply]
  · intro i hi
    simp [e, hi]
  · intro i
    simp only [e]
    split_ifs <;> norm_num
  · rw [LevelSubspaceSpan.map_levelSubspace_eq_span, hrng (· = -1) s1 (hs12.trans hs23) ?_ ?_]
    · exact le_antisymm (Submodule.span_le.mpr hs1A) (fun x hx => hAs1 hx)
    · intro j h
      by_cases h1 : (σ ⟨j, h⟩ : Fin n → k) ∈ s1 <;> by_cases h2 : (σ ⟨j, h⟩ : Fin n → k) ∈ s2 <;>
        simp [refinedLevel, e, h, h1, h2]
    · intro j h
      simp only [refinedLevel, e, dif_neg h]
      omega
  · rw [LevelSubspaceSpan.map_levelSubspace_eq_span, hrng (fun a => a = -1 ∨ a = 0) s2 hs23 ?_ ?_]
    · exact le_antisymm (Submodule.span_le.mpr hs2B) (fun x hx => hBs2 hx)
    · intro j h
      by_cases h1 : (σ ⟨j, h⟩ : Fin n → k) ∈ s1
      · simp [refinedLevel, e, h, h1, hs12 h1]
      · by_cases h2 : (σ ⟨j, h⟩ : Fin n → k) ∈ s2 <;> simp [refinedLevel, e, h, h1, h2]
    · intro j h
      simp only [refinedLevel, e, dif_neg h]
      omega

end FlagAdaptedFormBasis
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement LevelFiltration Module
namespace GradedFormPerp

theorem gradedForm_transpose {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (hY : Yᵀ = Y) : (gradedForm l Y)ᵀ = gradedForm l Y := by
  ext i j
  simp only [Matrix.transpose_apply, gradedForm]
  rw [add_comm (l j)]
  split_ifs
  · exact congrFun (congrFun hY i) j
  · rfl

theorem dotProduct_grdF_mulVec_comm {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (hY : Yᵀ = Y) (x y : Fin n → k) : x ⬝ᵥ gradedForm l Y *ᵥ y = y ⬝ᵥ gradedForm l Y *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gradedForm_transpose l Y hY, dotProduct_comm]

theorem mem_levelPerp {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (U : Submodule k (Fin n → k)) (x : Fin n → k) :
    x ∈ LevelZeroOrthogonal l Y U ↔ x ∈ LevelSpan₂ l (· = 0) ∧ ∀ y ∈ U, x ⬝ᵥ gradedForm l Y *ᵥ y = 0 := Iff.rfl

theorem perp_anti {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    {U1 U2 : Submodule k (Fin n → k)} (h : U1 ≤ U2) : LevelZeroOrthogonal l Y U2 ≤ LevelZeroOrthogonal l Y U1 :=
  fun _ hx => ⟨hx.1, fun y hy => hx.2 y (h hy)⟩

theorem perp_bot {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k) :
    LevelZeroOrthogonal l Y ⊥ = LevelSpan₂ l (· = 0) := by
  ext x
  rw [mem_levelPerp]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun y hy => ?_⟩
    rw [Submodule.mem_bot] at hy
    rw [hy, Matrix.mulVec_zero, dotProduct_zero]

theorem le_perp_perp {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (hY : Yᵀ = Y) {U : Submodule k (Fin n → k)} (hU : U ≤ LevelSpan₂ l (· = 0)) :
    U ≤ LevelZeroOrthogonal l Y (LevelZeroOrthogonal l Y U) :=
  fun x hx => ⟨hU hx, fun y hy => by rw [dotProduct_grdF_mulVec_comm l Y hY]; exact hy.2 x hx⟩

theorem perp_dim {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (hY : Yᵀ = Y) (hdet : (gradedForm l Y).det ≠ 0) {U : Submodule k (Fin n → k)} (hU : U ≤ LevelSpan₂ l (· = 0)) :
    finrank k (LevelZeroOrthogonal l Y U) + finrank k U = finrank k (LevelSpan₂ l (· = 0) : Submodule k (Fin n → k)) := by
  let B := Matrix.toBilin' (gradedForm l Y)
  have hB : B.Nondegenerate := (Matrix.nondegenerate_of_det_ne_zero hdet).toBilin'
  have horth : finrank k (B.orthogonal U) = n - finrank k U := by
    rw [LinearMap.BilinForm.finrank_orthogonal hB]
    simp
  have hPL : LevelZeroOrthogonal l Y U = LevelSpan₂ l (· = 0) ⊓ B.orthogonal U := by
    ext x
    rw [mem_levelPerp, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
    simp only [B, Matrix.toBilin'_apply']
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun y hy => by rw [dotProduct_grdF_mulVec_comm l Y hY]; exact h2 y hy⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun y hy => by rw [dotProduct_grdF_mulVec_comm l Y hY]; exact h2 y hy⟩
  have hsup : LevelSpan₂ l (· = 0) ⊔ B.orthogonal U = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (fun i => if l i = 0 then v i else 0) + (fun i => if l i = 0 then 0 else v i) := by
      funext i
      simp only [Pi.add_apply]
      split_ifs <;> simp
    rw [hv]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · intro i hi
      simp [hi]
    · rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      simp only [B, Matrix.toBilin'_apply']
      refine gradedForm_eq_zero_of_levels (P := (· = 0)) (R := (· ≠ 0)) l Y (fun a b ha hb => by omega) y _ (hU hy) ?_
      intro i hi
      have hi' : l i = 0 := not_not.mp hi
      simp [hi']
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LevelSpan₂ l (· = 0) : Submodule k (Fin n → k))
    (B.orthogonal U)
  rw [hsup, finrank_top, ← hPL, horth] at h
  have hle : finrank k U ≤ n := by
    have := Submodule.finrank_le U
    simpa using this
  simp only [finrank_fin_fun] at h
  omega

theorem perp_perp {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (hY : Yᵀ = Y) (hdet : (gradedForm l Y).det ≠ 0) {U : Submodule k (Fin n → k)} (hU : U ≤ LevelSpan₂ l (· = 0)) :
    LevelZeroOrthogonal l Y (LevelZeroOrthogonal l Y U) = U := by
  have h1 := perp_dim l Y hY hdet hU
  have h2 := perp_dim l Y hY hdet (U := LevelZeroOrthogonal l Y U) (fun _ hx => hx.1)
  exact (Submodule.eq_of_le_of_finrank_le (le_perp_perp l Y hY hU) (by omega)).symm

end GradedFormPerp
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement LevelZeroBasisChange GradedFlagQuotient
namespace LevelZeroPiece

theorem mem_map_mulVecLin_iff {k : Type} [Field k] {n : ℕ} (P : GL (Fin n) k) (S : Submodule k (Fin n → k))
    (x : Fin n → k) : x ∈ Submodule.map (Matrix.mulVecLin P.val) S ↔ P⁻¹.val *ᵥ x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Matrix.mulVecLin_apply, qq]
    exact hy
  · intro h
    exact ⟨P⁻¹.val *ᵥ x, h, by rw [Matrix.mulVecLin_apply, qq']⟩

theorem refinedLevelSubspace_le_levelZero {k : Type} [Field k] {n : ℕ} (l e : Fin n → ℤ) (he0 : ∀ i, l i ≠ 0 → e i = 0)
    (Pr : ℤ → Prop) (hPr : ∀ a, Pr a → -1 ≤ a ∧ a ≤ 1) :
    (LevelSpan₂ (refinedLevel l e) Pr : Submodule k (Fin n → k)) ≤ LevelSpan₂ l (· = 0) := by
  intro v hv i hi
  apply hv i
  intro hp
  have h1 := hPr _ hp
  simp only [refinedLevel, he0 i hi] at h1
  exact hi (by omega)

theorem mulVec_mem_levelZero {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : GL (Fin n) k) (hB : IsIdentityOffLevelZero l P.val)
    (v : Fin n → k) (hv : v ∈ (LevelSpan₂ l (· = 0) : Submodule k (Fin n → k))) :
    P.val *ᵥ v ∈ (LevelSpan₂ l (· = 0) : Submodule k (Fin n → k)) := by
  intro i hi
  simp [Matrix.mulVec, dotProduct, hB.1 i _ hi, hv i hi]

theorem refinedLevelSubspace_le_of_two_le {k : Type} [Field k] {n : ℕ} (l e : Fin n → ℤ) (he0 : ∀ i, l i ≠ 0 → e i = 0)
    (he1 : ∀ i, -1 ≤ e i ∧ e i ≤ 1) (a : ℤ) (ha : 2 ≤ a) :
    (LevelSpan₂ (refinedLevel l e) (· = a) : Submodule k (Fin n → k)) ≤ LevelSpan₂ l (· = a / 2) := by
  intro v hv i hi
  apply hv i
  intro h
  simp only [refinedLevel] at h
  by_cases hl : l i = 0
  · have := he1 i
    omega
  · rw [he0 i hl] at h
    exact hi (by omega)

theorem key_hi {k : Type} [Field k] {n : ℕ} (l e : Fin n → ℤ) (he0 : ∀ i, l i ≠ 0 → e i = 0)
    (he1 : ∀ i, -1 ≤ e i ∧ e i ≤ 1) (P : GL (Fin n) k) (hB : IsIdentityOffLevelZero l P.val)
    (A : Matrix (Fin n) (Fin n) k) (a : ℤ) (ha : 2 ≤ a) (v : Fin n → k)
    (hv : v ∈ (LevelSpan₂ (refinedLevel l e) (· = a) : Submodule k (Fin n → k))) :
    grd (refinedLevel l e) (P⁻¹.val * A * P.val) *ᵥ v = grd l A *ᵥ v := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hvj : v j = 0
  · simp [hvj]
  have hj : refinedLevel l e j = a := by
    by_contra h
    exact hvj (hv j h)
  have hlj : l j ≠ 0 := by
    intro h0
    have := he1 j
    simp only [refinedLevel, h0] at hj
    omega
  simp only [refinedLevel, he0 j hlj] at hj
  congr 1
  simp only [grd]
  by_cases hij : l i = l j
  · have hli : l i ≠ 0 := hij ▸ hlj
    have h2 : refinedLevel l e i = refinedLevel l e j := by simp only [refinedLevel, he0 i hli, he0 j hlj, hij]
    rw [if_pos h2, if_pos hij, conj_nz l P hB A i j hli hlj]
  · have h2 : refinedLevel l e i ≠ refinedLevel l e j := by
      simp only [refinedLevel, he0 j hlj]
      by_cases hli : l i = 0
      · have := he1 i
        rw [hli]
        omega
      · rw [he0 i hli]
        omega
    rw [if_neg h2, if_neg hij]

theorem conj_graded_sub_mem_levelSubspace {k : Type} [Field k] {n : ℕ} (l e : Fin n → ℤ) (he0 : ∀ i, l i ≠ 0 → e i = 0)
    (he1 : ∀ i, -1 ≤ e i ∧ e i ≤ 1) (P : GL (Fin n) k) (hB : IsIdentityOffLevelZero l P.val) (A : Matrix (Fin n) (Fin n) k) (v : Fin n → k)
    (hv : v ∈ (LevelSpan₂ (refinedLevel l e) (· = 1) : Submodule k (Fin n → k))) :
    (P⁻¹.val * grd l A * P.val) *ᵥ v - grd (refinedLevel l e) (P⁻¹.val * A * P.val) *ᵥ v ∈
      (LevelSpan₂ (refinedLevel l e) (fun a => a = -1 ∨ a = 0) : Submodule k (Fin n → k)) := by
  intro i hi
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hvj : v j = 0
  · simp [hvj]
  have hj : refinedLevel l e j = 1 := by
    by_contra h
    exact hvj (hv j h)
  have hlj : l j = 0 := by
    by_contra h0
    simp only [refinedLevel, he0 j h0] at hj
    omega
  rw [← sub_mul]
  by_cases hli : l i = 0
  · have hi1 : refinedLevel l e i = refinedLevel l e j := by
      have := he1 i
      simp only [refinedLevel, hli] at hi ⊢
      simp only [refinedLevel, hlj] at hj
      omega
    simp only [grd]
    rw [if_pos hi1, conj_graded_apply_of_levelZero l P hB A i j hli hlj, sub_self, zero_mul]
  · have hi1 : refinedLevel l e i ≠ refinedLevel l e j := by
      simp only [refinedLevel, he0 i hli, hlj] at hj ⊢
      omega
    rw [conj_graded_apply_eq_zero l P hB A i j hli hlj]
    simp [grd, hi1]

theorem eq_zero_of_mem_levelOne_of_mem_lower {k : Type} [Field k] {n : ℕ} (L : Fin n → ℤ) (w : Fin n → k)
    (h1 : w ∈ (LevelSpan₂ L (· = 1) : Submodule k (Fin n → k)))
    (h2 : w ∈ (LevelSpan₂ L (fun a => a = -1 ∨ a = 0) : Submodule k (Fin n → k))) : w = 0 := by
  funext i
  by_cases h : L i = 1
  · exact h2 i (by rw [h]; omega)
  · exact h1 i h

end LevelZeroPiece
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement LevelZeroBasisChange GradedFlagQuotient GradedFormPerp LevelZeroPiece
namespace GradedPieceIrreducible

theorem vIrrF_of (hPI : PerpInvF) : RefinedPositiveLevelsIrreducible := by
  intro k _ n Γ _ θ χ r X hθ hX hd hχ hinv Q l V P e hS a ha
  obtain ⟨hG, hBad, hmin, hVpI, hAd⟩ := hS
  obtain ⟨hVE, hVI, hViso, hVne⟩ := hBad
  obtain ⟨hP1, hP2, he0, he1, hmapV, hmapVp⟩ := hAd
  have hB : IsIdentityOffLevelZero l P.val := ⟨hP1, hP2⟩
  have hY : (Q.valᵀ * X * Q.val)ᵀ = Q.valᵀ * X * Q.val := by
    simp [Matrix.transpose_mul, hX, Matrix.mul_assoc]
  have hdet := hG.2.2.1
  have hirr := hG.2.2.2
  intro U' hU' hU'a
  have hU2 : ∀ g, ∀ v ∈ U', grd (refinedLevel l e) (P⁻¹.val * (Q⁻¹ * r g * Q).val * P.val) *ᵥ v ∈ U' :=
    fun g v hv => by rw [← conj_mul_val]; exact hU' g v hv
  by_cases ha1 : a = 1
  swap
  · have ha2 : 2 ≤ a := by omega
    have hInv : Inv (fun g => grd l (Q⁻¹ * r g * Q).val) U' := fun g v hv => by
      rw [← key_hi l e he0 he1 P hB _ a ha2 v (hU'a hv)]
      exact hU2 g v hv
    rcases hirr (a / 2) (by omega) U' hInv (hU'a.trans (refinedLevelSubspace_le_of_two_le l e he0 he1 a ha2)) with h | h
    · left; exact h
    · right; exact le_antisymm hU'a ((refinedLevelSubspace_le_of_two_le l e he0 he1 a ha2).trans h.ge)
  subst ha1
  set Y := Q.valᵀ * X * Q.val with hYdef
  set E0 := (LevelSpan₂ l (· = 0) : Submodule k (Fin n → k)) with hE0
  set N0 := (LevelSpan₂ (refinedLevel l e) (fun a => a = -1 ∨ a = 0) : Submodule k (Fin n → k)) with hN0
  let U := Submodule.map (Matrix.mulVecLin P.val) (U' ⊔ N0)
  have hN0E : N0 ≤ E0 := refinedLevelSubspace_le_levelZero l e he0 _ (fun b h => by omega)
  have h1E : (LevelSpan₂ (refinedLevel l e) (· = 1) : Submodule k (Fin n → k)) ≤ E0 :=
    refinedLevelSubspace_le_levelZero l e he0 _ (fun b h => by omega)
  have hUE : U ≤ E0 := by
    rintro _ ⟨w, hw, rfl⟩
    exact mulVec_mem_levelZero l P hB w (sup_le (hU'a.trans h1E) hN0E hw)
  have hVpU : LevelZeroOrthogonal l Y V ≤ U := by
    rw [← hmapVp]
    exact Submodule.map_mono le_sup_right
  have hUinv : Inv (fun g => grd l (Q⁻¹ * r g * Q).val) U := by
    intro g x hx
    change x ∈ Submodule.map (Matrix.mulVecLin P.val) (U' ⊔ N0) at hx
    change _ ∈ Submodule.map (Matrix.mulVecLin P.val) (U' ⊔ N0)
    rw [mem_map_mulVecLin_iff] at hx ⊢
    obtain ⟨w1, hw1, w2, hw2, hw⟩ := Submodule.mem_sup.mp hx
    have hx' : x = P.val *ᵥ (w1 + w2) := by rw [hw, qq']
    have e1 : P⁻¹.val *ᵥ (grd l (Q⁻¹ * r g * Q).val *ᵥ x) =
        (P⁻¹.val * grd l (Q⁻¹ * r g * Q).val * P.val) *ᵥ w1 +
          P⁻¹.val *ᵥ (grd l (Q⁻¹ * r g * Q).val *ᵥ (P.val *ᵥ w2)) := by
      rw [hx']
      simp only [Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
    rw [e1]
    refine Submodule.add_mem _ ?_ ?_
    · have e2 : (P⁻¹.val * grd l (Q⁻¹ * r g * Q).val * P.val) *ᵥ w1 =
          grd (refinedLevel l e) (P⁻¹.val * (Q⁻¹ * r g * Q).val * P.val) *ᵥ w1 +
          ((P⁻¹.val * grd l (Q⁻¹ * r g * Q).val * P.val) *ᵥ w1 -
            grd (refinedLevel l e) (P⁻¹.val * (Q⁻¹ * r g * Q).val * P.val) *ᵥ w1) := by abel
      rw [e2]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hU2 g w1 hw1))
        (Submodule.mem_sup_right (conj_graded_sub_mem_levelSubspace l e he0 he1 P hB _ w1 (hU'a hw1)))
    · have h3 : P.val *ᵥ w2 ∈ LevelZeroOrthogonal l Y V := by
        rw [← hmapVp]
        exact ⟨w2, hw2, rfl⟩
      have h4 := hVpU (hVpI g _ h3)
      change _ ∈ Submodule.map (Matrix.mulVecLin P.val) (U' ⊔ N0) at h4
      rw [mem_map_mulVecLin_iff] at h4
      exact h4
  have hPU : Inv (fun g => grd l (Q⁻¹ * r g * Q).val) (LevelZeroOrthogonal l Y U) :=
    hPI k n Γ θ χ r X hθ hX hd hχ hinv Q l U hG hUE hUinv
  by_cases hW : V ⊓ LevelZeroOrthogonal l Y U = ⊥
  · right
    have h1 : LevelZeroOrthogonal l Y U ≤ V := by
      have h5 := perp_anti l Y hVpU
      rwa [perp_perp l Y hY hdet hVE] at h5
    have h2 : LevelZeroOrthogonal l Y U = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [← hW]
      exact Submodule.mem_inf.mpr ⟨h1 hx, hx⟩
    have h3 : U = E0 := by rw [← perp_perp l Y hY hdet hUE, h2, perp_bot]
    apply le_antisymm hU'a
    intro z hz
    have hz0 : P.val *ᵥ z ∈ U := by
      rw [h3]
      exact mulVec_mem_levelZero l P hB z (h1E hz)
    change _ ∈ Submodule.map (Matrix.mulVecLin P.val) (U' ⊔ N0) at hz0
    rw [mem_map_mulVecLin_iff, qq] at hz0
    obtain ⟨u, hu, w2, hw2, huw⟩ := Submodule.mem_sup.mp hz0
    have hwz : w2 = z - u := by rw [← huw]; abel
    have hw0 : w2 = 0 := eq_zero_of_mem_levelOne_of_mem_lower (refinedLevel l e) w2
      (by rw [hwz]; exact Submodule.sub_mem _ hz (hU'a hu)) hw2
    rw [← huw, hw0, add_zero]
    exact hu
  · left
    have hWbad : BadF r X Q l (V ⊓ LevelZeroOrthogonal l Y U) :=
      ⟨inf_le_left.trans hVE, fun g v hv => Submodule.mem_inf.mpr
        ⟨hVI g v (Submodule.mem_inf.mp hv).1, hPU g v (Submodule.mem_inf.mp hv).2⟩,
        fun x hx y hy => hViso x (Submodule.mem_inf.mp hx).1 y (Submodule.mem_inf.mp hy).1, hW⟩
    have hWeq : V ⊓ LevelZeroOrthogonal l Y U = V := Submodule.eq_of_le_of_finrank_le inf_le_left (hmin _ hWbad)
    have hVPU : V ≤ LevelZeroOrthogonal l Y U := inf_eq_left.mp hWeq
    have hUVp : U ≤ LevelZeroOrthogonal l Y V := fun x hx =>
      ⟨hUE hx, fun y hy => by rw [dotProduct_grdF_mulVec_comm l Y hY]; exact (hVPU hy).2 x hx⟩
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have h1 : P.val *ᵥ w ∈ LevelZeroOrthogonal l Y V := hUVp ⟨w, Submodule.mem_sup_left hw, rfl⟩
    rw [← hmapVp, mem_map_mulVecLin_iff, qq] at h1
    exact eq_zero_of_mem_levelOne_of_mem_lower (refinedLevel l e) w (hU'a hw) h1

end GradedPieceIrreducible
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity
namespace FlagRescalingStatements

theorem existsFlagGradedSemisimple_holds : ExistsFlagGradedSemisimple :=
  BlockTriangularFiltration.StableFlagAssembly.existsFlagGradedSemisimple_of BlockTriangularFiltration.GradedMatrixHom.gradedPartIsRepresentation_holds BlockTriangularFiltration.BlockSemisimplicity.irreducibleBlocksSemisimple_holds
    BlockTriangularFiltration.GradedFlagSemisimple.existsCompositionFlag_holds

theorem existsStableSelfDualFlag_of_compF (h : BlockTriangularFiltration.ExistsFormAdaptedFlag) : ExistsStableSelfDualFlag :=
  BlockTriangularFiltration.StableFlagAssembly.existsStableSelfDualFlag_of BlockTriangularFiltration.GradedMatrixHom.gradedPartIsRepresentation_holds BlockTriangularFiltration.BlockSemisimplicity.irreducibleBlocksSemisimple_holds h

end FlagRescalingStatements
end DeRhamReciprocity

namespace DeRhamReciprocity
namespace BlockTriangularFiltration
namespace FiltrationRefinement

theorem basF_holds : AdaptedLevelZeroBasisExists := FlagAdaptedFormBasis.basF_holds

theorem vIrrF_of_perp (h : PerpInvF) : RefinedPositiveLevelsIrreducible := GradedPieceIrreducible.vIrrF_of h

end FiltrationRefinement
end BlockTriangularFiltration
end DeRhamReciprocity

end
