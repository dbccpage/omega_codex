import Mathlib

noncomputable section

open Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {R S l m n : Type} [CommRing R] [CommRing S] {lam : l → ℕ} {μ : m → ℕ} {ν : n → ℕ}

variable (lam μ) in
def IsTri (A : Matrix l m R) : Prop := ∀ a b, μ b < lam a → A a b = 0

variable (lam μ) in
def grade : Matrix l m R →ₗ[R] Matrix l m R where
  toFun A := of fun a b => if lam a = μ b then A a b else 0
  map_add' A B := by ext a b; by_cases h : lam a = μ b <;> simp [h]
  map_smul' c A := by ext a b; by_cases h : lam a = μ b <;> simp [h]

theorem grade_apply (A : Matrix l m R) (a b) : grade lam μ A a b = if lam a = μ b then A a b else 0 := rfl

theorem grade_map (A : Matrix l m R) {f : R → S} (zero : f 0 = 0) : grade lam μ (A.map f) = (grade lam μ A).map f := by
  ext a b
  by_cases h : lam a = μ b <;> simp [grade_apply, h, zero]

theorem IsTri.map {A : Matrix l m R} (h : IsTri lam μ A) {f : R → S} (zero : f 0 = 0) : IsTri lam μ (A.map f) := fun a b hab => by
  rw [Matrix.map_apply, h a b hab, zero]

theorem IsTri.zero : IsTri lam μ (0 : Matrix l m R) := fun _ _ _ => rfl

theorem IsTri.add {A B : Matrix l m R} (h : IsTri lam μ A) (h' : IsTri lam μ B) : IsTri lam μ (A + B) := fun a b hab => by
  rw [Matrix.add_apply, h a b hab, h' a b hab, add_zero]

theorem IsTri.neg {A : Matrix l m R} (h : IsTri lam μ A) : IsTri lam μ (-A) := fun a b hab => by
  rw [Matrix.neg_apply, h a b hab, neg_zero]

theorem IsTri.sub {A B : Matrix l m R} (h : IsTri lam μ A) (h' : IsTri lam μ B) : IsTri lam μ (A - B) := fun a b hab => by
  rw [Matrix.sub_apply, h a b hab, h' a b hab, sub_zero]

theorem IsTri.smul {A : Matrix l m R} (h : IsTri lam μ A) (c : R) : IsTri lam μ (c • A) := fun a b hab => by
  rw [Matrix.smul_apply, h a b hab, smul_zero]

theorem isTri_grade (A : Matrix l m R) : IsTri lam μ (grade lam μ A) := fun a b hab => by
  rw [grade_apply, if_neg hab.ne']

theorem IsTri.mul [Fintype m] {A : Matrix l m R} {B : Matrix m n R} (h : IsTri lam μ A) (h' : IsTri μ ν B) : IsTri lam ν (A * B) := fun a c hac => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : μ b < lam a
  · rw [h a b hb, zero_mul]
  · rw [h' b c (by omega), mul_zero]

theorem IsTri.grade_mul [Fintype m] {A : Matrix l m R} {B : Matrix m n R} (h : IsTri lam μ A) (h' : IsTri μ ν B) :
    grade lam ν (A * B) = grade lam μ A * grade μ ν B := by
  ext a c
  rw [grade_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hac : lam a = ν c
  · rw [if_pos hac]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [grade_apply, grade_apply]
    rcases lt_trichotomy (lam a) (μ b) with hb | hb | hb
    · rw [h' b c (by omega), if_neg hb.ne, mul_zero, zero_mul]
    · rw [if_pos hb, if_pos (by omega)]
    · rw [h a b hb, ite_self, zero_mul, zero_mul]
  · rw [if_neg hac]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [grade_apply, grade_apply]
    by_cases hb : lam a = μ b
    · rw [if_neg (show ¬ μ b = ν c by omega), mul_zero]
    · rw [if_neg hb, zero_mul]

variable [Fintype n] [DecidableEq n]

theorem isTri_one : IsTri ν ν (1 : Matrix n n R) := fun a b hab =>
  Matrix.one_apply_ne fun e => by subst e; exact lt_irrefl _ hab

theorem grade_one : grade ν ν (1 : Matrix n n R) = 1 := by
  ext a b
  rw [grade_apply]
  split_ifs with h
  · rfl
  · exact (Matrix.one_apply_ne fun e => h (by rw [e])).symm

theorem IsTri.pow {A : Matrix n n R} (h : IsTri ν ν A) (j : ℕ) : IsTri ν ν (A ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact isTri_one
  | succ j ih => rw [pow_succ]; exact ih.mul h

theorem IsTri.grade_pow {A : Matrix n n R} (h : IsTri ν ν A) (j : ℕ) : grade ν ν (A ^ j) = grade ν ν A ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact grade_one
  | succ j ih => rw [pow_succ, pow_succ, (h.pow j).grade_mul h, ih]

theorem IsTri.charpoly_grade {A : Matrix n n R} (h : IsTri ν ν A) : (grade ν ν A).charpoly = A.charpoly := by
  have h1 : A.BlockTriangular ν := fun a b hab => h a b hab
  have h2 : (grade ν ν A).BlockTriangular ν := fun a b hab => isTri_grade A a b hab
  rw [h1.charpoly, h2.charpoly]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  ext a b
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply, grade_apply]
  rw [if_pos (a.2.trans b.2.symm)]

variable {k : Type} [Field k] {r : ℕ}

def IsAdapted (W : ℕ → Submodule k (Fin r → k)) (Q : GL (Fin r) k) (μ : Fin r → ℕ) : Prop :=
  ∀ (i : ℕ) (y : Fin r → k), Q.val *ᵥ y ∈ W i ↔ ∀ b, i < μ b → y b = 0

namespace Graded

theorem exists_set {V : Type} [AddCommGroup V] [Module k V] {W : ℕ → Submodule k V} (mono : Monotone W) (N : ℕ) :
    ∃ s : Set V, LinearIndepOn k id s ∧ s ⊆ W N ∧ ∀ i ≤ N, W i ≤ Submodule.span k (s ∩ W i) := by
  induction N with
  | zero =>
    obtain ⟨t, h1, -, h3, h4⟩ := exists_linearIndepOn_id_extension (K := k) (s := (∅ : Set V)) (t := W 0)
      (linearIndepOn_empty k id) (Set.empty_subset _)
    refine ⟨t, h4, h1, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [Set.inter_eq_left.2 h1]
    exact h3
  | succ N ih =>
    obtain ⟨s, hs, hW, hi⟩ := ih
    obtain ⟨t, h1, h2, h3, h4⟩ := exists_linearIndepOn_id_extension (K := k) (t := W (N + 1)) hs
      (fun x hx => mono (Nat.le_succ N) (hW hx))
    refine ⟨t, h4, h1, fun i hi' => ?_⟩
    rcases Nat.lt_or_eq_of_le hi' with h | rfl
    · exact (hi i (by omega)).trans (Submodule.span_mono (Set.inter_subset_inter_left _ h2))
    · rw [Set.inter_eq_left.2 h1]
      exact h3

theorem exists_basis {W : ℕ → Submodule k (Fin r → k)} (mono : Monotone W) {N : ℕ} (top : W N = ⊤) :
    ∃ B : Module.Basis (Fin r) k (Fin r → k), ∀ i x, x ∈ W i ↔ x ∈ Submodule.span k (B '' {b | B b ∈ W i}) := by
  obtain ⟨s, hs, -, hi⟩ := exists_set mono N
  have hi' : ∀ i, W i ≤ Submodule.span k (s ∩ W i) := fun i => by
    rcases le_total i N with h | h
    · exact hi i h
    · have : W i = W N := le_antisymm (by rw [top]; exact le_top) (mono h)
      rw [this]
      exact hi N le_rfl
  replace hs : LinearIndependent k (fun x : s => id (x : Fin r → k)) := hs
  have rg : Set.range (fun x : s => id (x : Fin r → k)) = s := Subtype.range_coe
  have sp : ⊤ ≤ Submodule.span k (Set.range fun x : s => id (x : Fin r → k)) := by
    rw [rg, ← top]
    exact (hi' N).trans (Submodule.span_mono Set.inter_subset_left)
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin r) k (Fin r → k), Set.range B = s :=
    ⟨(Module.Basis.mk hs sp).reindex ((Module.Basis.mk hs sp).indexEquiv (Pi.basisFun k (Fin r))), by
      rw [Module.Basis.range_reindex, Module.Basis.coe_mk, rg]⟩
  refine ⟨B, fun i x => ?_⟩
  have e : B '' {b | B b ∈ W i} = s ∩ W i := by
    rw [← hB, Set.inter_comm]
    exact Set.image_preimage_eq_inter_range (f := B) (t := (W i : Set (Fin r → k)))
  rw [e]
  exact ⟨fun hx => hi' i hx, fun hx => Submodule.span_le.2 Set.inter_subset_right hx⟩

theorem col_mem {W : ℕ → Submodule k (Fin r → k)} {Q μ} (h : IsAdapted W Q μ) (b : Fin r) :
    Q.val *ᵥ Pi.single b (1 : k) ∈ W (μ b) :=
  (h _ _).2 fun c hc => Pi.single_eq_of_ne (fun e => by subst e; exact lt_irrefl _ hc) _

end Graded

theorem exists_isAdapted {W : ℕ → Submodule k (Fin r → k)} (mono : Monotone W) {N : ℕ} (top : W N = ⊤) : ∃ Q μ, IsAdapted W Q μ := by
  classical
  obtain ⟨B, hB⟩ := Graded.exists_basis mono top
  have ex : ∀ b, ∃ i, B b ∈ W i := fun b => ⟨N, by rw [top]; trivial⟩
  letI := (Pi.basisFun k (Fin r)).invertibleToMatrix B
  refine ⟨unitOfInvertible ((Pi.basisFun k (Fin r)).toMatrix B), fun b => Nat.find (ex b), fun i y => ?_⟩
  have e1 : (⇑(B.repr (B.equivFun.symm y)) : Fin r → k) = y := by
    rw [← B.equivFun_apply, LinearEquiv.apply_symm_apply]
  have e2 : (Pi.basisFun k (Fin r)).toMatrix B *ᵥ y = B.equivFun.symm y := by
    have := Module.Basis.toMatrix_mulVec_repr (b := B) (b' := Pi.basisFun k (Fin r)) (B.equivFun.symm y)
    rw [e1] at this
    rw [this]
    ext a
    exact Pi.basisFun_repr k (Fin r) _ a
  have lev : ∀ b, i < Nat.find (ex b) ↔ B b ∉ W i := fun b => by
    rw [Nat.lt_find_iff]
    exact ⟨fun h => h i le_rfl, fun h j hj hm => h (mono hj hm)⟩
  show (Pi.basisFun k (Fin r)).toMatrix B *ᵥ y ∈ W i ↔ ∀ b, i < Nat.find (ex b) → y b = 0
  simp only [lev]
  rw [e2, hB i, B.mem_span_image]
  constructor
  · intro h b hb
    by_contra hy
    exact hb (h (show b ∈ (B.repr (B.equivFun.symm y)).support by rw [Finsupp.mem_support_iff, e1]; exact hy))
  · intro h b hb
    by_contra hm
    have hb' : b ∈ (B.repr (B.equivFun.symm y)).support := hb
    rw [Finsupp.mem_support_iff, e1] at hb'
    exact hb' (h b hm)

theorem IsAdapted.pos {W : ℕ → Submodule k (Fin r → k)} {Q μ} (h : IsAdapted W Q μ) (bot : W 0 = ⊥) (b) : 0 < μ b := by
  by_contra hb
  have h1 := Graded.col_mem h b
  rw [show μ b = 0 by omega, bot, Submodule.mem_bot] at h1
  have h2 : (Q⁻¹).val *ᵥ (Q.val *ᵥ Pi.single b (1 : k)) = 0 := by rw [h1, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h2
  simpa using congrFun h2 b

theorem IsAdapted.isTri {W : ℕ → Submodule k (Fin r → k)} {Q μ} (h : IsAdapted W Q μ) {T : Matrix (Fin r) (Fin r) k}
    (keeps : ∀ i, ∀ y ∈ W i, T *ᵥ y ∈ W i) : IsTri μ μ ((Q⁻¹).val * T * Q.val) := fun a b hab => by
  have h1 := keeps _ _ (Graded.col_mem h b)
  have h2 : T *ᵥ (Q.val *ᵥ Pi.single b (1 : k)) = Q.val *ᵥ (((Q⁻¹).val * T * Q.val) *ᵥ Pi.single b (1 : k)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [h2] at h1
  have h3 := (h _ _).1 h1 a hab
  rw [Matrix.mulVec_single_one] at h3
  exact h3

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
