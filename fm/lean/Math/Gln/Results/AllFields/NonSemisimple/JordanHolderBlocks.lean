import Gln.Results.AllFields.NonSemisimple.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.JordanHolder

set_option autoImplicit false

open Matrix Polynomial ReciprocityAllWeights.EtaleCohomologyOfVarieties

noncomputable section
namespace SectionsAndComplements.Close.Gs.Exact

theorem mem_of_exp_mem {A : Type} [Ring A] [Algebra ℚ A] {S : Subalgebra ℚ A} {a : A} (nil : IsNilpotent a) (h : IsNilpotent.exp a ∈ S) : a ∈ S := by
  obtain ⟨k, z⟩ := nil
  let W : ℚ[X] := ∑ i ∈ Finset.range (k + 1), (((i + 1).factorial : ℚ)⁻¹) • X ^ i
  have one : W.eval 0 = 1 := by simp [W, Finset.sum_range_succ', eval_finsetSum]
  have mem : aeval a (X * W) ∈ S := by
    have := sub_mem h S.one_mem
    rw [IsNilpotent.exp_eq_sum (k := k + 1 + 1) (pow_eq_zero_of_le (by omega) z), Finset.sum_range_succ'] at this
    simpa [W, Finset.mul_sum, pow_succ'] using this
  have all (j : ℕ) (le : j ≤ k + 1) : ∀ p : ℚ[X], aeval a (X ^ j * p) ∈ S := by
    induction le using Nat.decreasingInduction with
    | self => intro p; simp [pow_succ, z]
    | of_succ j _ ih =>
      intro p
      obtain ⟨q, e⟩ : X ∣ p - C (p.eval 0) * W ^ j := X_dvd_iff.2 (by simp [coeff_zero_eq_eval_zero, one])
      rw [show X ^ j * p = X ^ (j + 1) * q + C (p.eval 0) * (X * W) ^ j by linear_combination X ^ j * e, map_add, map_mul _ (C _), aeval_C, map_pow]
      exact add_mem (ih q) (mul_mem (S.algebraMap_mem _) (pow_mem mem j))
  simpa using all 1 (by omega) 1

section
variable {R l m n p q t : Type} [CommRing R] {lam : l → ℕ} {μ : m → ℕ} {ν : n → ℕ} {j : ℕ} {f : p → l} {g : q → m} {h : t → n}

structure Lists (lam : l → ℕ) (j : ℕ) (f : p → l) : Prop where
  inj : Function.Injective f
  iff : ∀ a, a ∈ Set.range f ↔ lam a = j

theorem Lists.eq (F : Lists lam j f) (a) : lam (f a) = j := (F.iff _).1 ⟨a, rfl⟩

theorem block_mul [Fintype m] [Fintype q] (F : Lists lam j f) (G : Lists μ j g) (H : Lists ν j h) {A : Matrix l m R} {B : Matrix m n R}
    (hA : IsTri lam μ A) (hB : IsTri μ ν B) : (A * B).submatrix f h = A.submatrix f g * B.submatrix g h := by
  ext a c
  refine (Fintype.sum_of_injective g G.inj _ (fun b => A (f a) b * B b (h c)) (fun b no => ?_) fun _ => rfl).symm
  rcases lt_or_gt_of_ne (mt (G.iff b).2 no) with lt | lt
  · rw [hA _ b (lt.trans_eq (F.eq a).symm), zero_mul]
  · rw [hB b _ ((H.eq c).trans_lt lt), mul_zero]

variable [DecidableEq l] [Fintype p]

def inc (R : Type) [CommRing R] (f : p → l) : Matrix l p R := (1 : Matrix l l R).submatrix id f

theorem inc_in (F : Lists lam j f) (y : p → R) (a) : (inc R f *ᵥ y) (f a) = y a := by
  classical simp [inc, mulVec, dotProduct, one_apply, F.inj.eq_iff]

theorem inc_out (F : Lists lam j f) (y : p → R) {a} (ne : lam a ≠ j) : (inc R f *ᵥ y) a = 0 :=
  Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (one_apply_ne fun e => ne ((F.iff a).1 ⟨b, e.symm⟩)) _

theorem inc_inj (F : Lists lam j f) : Function.Injective (inc R f).mulVec := fun y z e =>
  funext fun a => (inc_in F y a).symm.trans ((congrFun e _).trans (inc_in F z a))

theorem grade_inc [Fintype m] [DecidableEq m] (F : Lists lam j f) (G : Lists μ j g) (A : Matrix l m R) :
    grade lam μ A * inc R g = inc R f * A.submatrix f g := by
  ext a c
  have : (grade lam μ A * inc R g) a c = grade lam μ A a (g c) := by simp [inc, mul_apply, one_apply]
  rw [this, grade_apply, G.eq]
  split_ifs with e
  · obtain ⟨a, rfl⟩ := (F.iff a).2 e
    exact (inc_in F (fun b => A (f b) (g c)) a).symm
  · exact (inc_out F (fun b => A (f b) (g c)) e).symm

variable [Fintype l] [DecidableEq p] (F : Lists lam j f) {A B : Matrix l l R}
include F

theorem block_pow (hA : IsTri lam lam A) (k : ℕ) : (A ^ k).submatrix f f = A.submatrix f f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact submatrix_one f F.inj
  | succ k ih => rw [pow_succ, pow_succ, block_mul F F F (hA.pow k) hA, ih]

theorem block_nil (hA : IsTri lam lam A) (nil : IsNilpotent A) : IsNilpotent (A.submatrix f f) :=
  nil.imp fun k z => by rw [← block_pow F hA, z]; rfl

omit [DecidableEq l] [DecidableEq p] in
theorem block_rel (hA : IsTri lam lam A) (hB : IsTri lam lam B) {c : R} (e : A * B = c • (B * A)) :
    A.submatrix f f * B.submatrix f f = c • (B.submatrix f f * A.submatrix f f) := by
  rw [← block_mul F F F hA hB, ← block_mul F F F hB hA, e]
  rfl

omit F in
theorem tri_exp [Algebra ℚ R] (hA : IsTri lam lam A) : IsTri lam lam (IsNilpotent.exp A) := fun a b lt => by
  simp [IsNilpotent.exp, Matrix.sum_apply, fun k => hA.pow k a b lt]

theorem block_exp [Algebra ℚ R] (hA : IsTri lam lam A) (nil : IsNilpotent A) : (IsNilpotent.exp A).submatrix f f = IsNilpotent.exp (A.submatrix f f) := by
  obtain ⟨k, z⟩ := nil
  rw [IsNilpotent.exp_eq_sum z, IsNilpotent.exp_eq_sum (k := k) (by rw [← block_pow F hA, z]; rfl)]
  ext a b
  simp [Matrix.sum_apply, ← block_pow F hA]

omit F in
theorem tri_of_exp [Algebra ℚ R] (nil : IsNilpotent A) (h : IsTri lam lam (IsNilpotent.exp A)) : IsTri lam lam A := fun _ _ lt =>
  mem_of_exp_mem (S := blockTriangularSubalgebra ℚ R lam) nil (fun a b => h a b) lt

def blockHom {G : Type} [Monoid G] (φ : G →* Matrix l l R) (tri : ∀ g, IsTri lam lam (φ g)) : G →* Matrix p p R where
  toFun g := (φ g).submatrix f f
  map_one' := by rw [map_one]; exact submatrix_one f F.inj
  map_mul' a b := by rw [map_mul, block_mul F F F (tri a) (tri b)]
end

variable {E : Type} [Field E] {n s : ℕ} {d : Fin s → ℕ} (e e' : (Σ i, Fin (d i)) ≃ Fin n)
  {A : Matrix (Fin n) (Fin n) E} {B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) E}

def lev (a : Fin n) : ℕ := (e.symm a).1 + 1

def row (i : Fin s) (a : Fin (d i)) : Fin n := e ⟨i, a⟩

theorem lists {μ : Fin n → ℕ} {o : Fin s → ℕ} (inj : Function.Injective o) (h : ∀ a, μ a = o (e.symm a).1) (i) : Lists μ (o i) (row e i) := by
  refine ⟨e.injective.comp sigma_mk_injective, e.surjective.forall.2 fun ⟨i', a⟩ => ?_⟩
  rw [h, e.symm_apply_apply, inj.eq_iff]
  exact ⟨fun ⟨b, k⟩ => (congrArg Sigma.fst (e.injective k)).symm, fun k => by subst k; exact ⟨a, rfl⟩⟩

theorem lists_row (i : Fin s) : Lists (lev e) (i + 1) (row e i) :=
  lists e (o := fun i => i + 1) (fun _ _ k => Fin.ext (Nat.succ_injective k)) (fun _ => rfl) i

theorem blocks_iff : Blocks e A B ↔ IsTri (lev e) (lev e) A ∧ ∀ i, A.submatrix (row e i) (row e i) = B i :=
  and_congr ⟨fun h _ _ lt => h (Nat.lt_of_succ_lt_succ lt), fun h a b lt => h a b (Nat.succ_lt_succ lt)⟩ (forall_congr' fun _ => Matrix.ext_iff)

theorem renumber : ∃ P : GL (Fin n) E, ∀ A B, Blocks e' A B → Blocks e (P.val * A * P⁻¹.val) B := by
  let π := e.symm.trans e'
  refine ⟨⟨submatrix 1 π (Equiv.refl _), submatrix 1 (Equiv.refl _) π, by simp [submatrix_mul_equiv, -Equiv.coe_refl], by rw [submatrix_mul_equiv]; simp⟩, fun A B h => ?_⟩
  change Blocks e (submatrix 1 π (Equiv.refl _) * A * submatrix 1 (Equiv.refl _) π) B
  rw [one_submatrix_mul, mul_submatrix_one]
  exact ⟨fun a b lt => h.1 (by simpa [π] using lt), fun i a b => by simpa [π] using h.2 i a b⟩

theorem exists_numbering (ν : Fin n → Fin s) (h : ∀ i, Fintype.card {b // ν b = i} = d i) : ∃ e : (Σ i, Fin (d i)) ≃ Fin n, ∀ b, (e.symm b).1 = ν b :=
  ⟨(Equiv.sigmaCongrRight fun i => (Fintype.equivFinOfCardEq (h i)).symm).trans (Equiv.sigmaFiberEquiv ν), fun _ => rfl⟩

theorem charpoly_blocks (h : Blocks e A B) : A.charpoly = ∏ i, (B i).charpoly := by
  rw [Matrix.charpoly, h.1.charmatrix.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  have L := lists_row e i
  let c : Fin (d i) ≃ {a // (e.symm a).1 = i} := .ofBijective (fun a => ⟨row e i a, Fin.ext (Nat.succ_injective (L.eq a))⟩)
    ⟨fun _ _ k => L.inj (congrArg Subtype.val k), fun a => ((L.iff a).2 (congrArg (·.val + 1) a.2)).imp fun _ => Subtype.ext⟩
  rw [← charmatrix_toSquareBlock]
  exact (charpoly_reindex c.symm _).symm.trans (congrArg _ (Matrix.ext (h.2 i)))

open MainClauses.ArithmeticGeometry JordanHolder in
theorem exists_pieces {G : Type} [Group G] (ρ : G →* GL (Fin n) E) :
    ∃ (s : ℕ) (d : Fin s → ℕ) (e : _) (τ : ∀ i, _ →* GL (Fin (d i)) _), HasPieces e ρ τ ∧ ∀ i, IsIrreducible (τ i) ∧ IsSemisimple (τ i) := by
  obtain ⟨W, N, mono, bot, top, st, cov⟩ := exists_flag fun g => (ρ g).val
  obtain ⟨Q, μ, ad⟩ := exists_isAdapted mono top
  let φ := (Units.coeHom _).comp ((MulAut.conj Q⁻¹).toMonoidHom.comp ρ)
  have tri (g) : IsTri μ μ (φ g) := ad.isTri fun i => st i g
  let o := (Finset.univ.image μ).orderEmbOfFin rfl
  have onto (j) : j ∈ Set.range o ↔ j ∈ Set.range μ := by simp [o]
  choose ν hν using fun b => (onto (μ b)).2 ⟨b, rfl⟩
  obtain ⟨e, he⟩ := exists_numbering ν fun _ => rfl
  have L := lists e o.injective fun a => (hν a).symm.trans (congrArg o (he a).symm)
  refine ⟨_, _, e, fun i => (blockHom (L i) φ tri).toHomUnits, ⟨Q⁻¹, fun g => ⟨fun a b lt => tri g a b ?_, fun _ _ _ => rfl⟩⟩, fun i => ?_⟩
  · rw [← hν, ← hν, ← he, ← he]
    exact o.strictMono lt
  have irr : IsIrreducible (blockHom (L i) φ tri).toHomUnits := by
    obtain ⟨b, hb⟩ := (onto (o i)).1 ⟨i, rfl⟩
    refine ⟨(((L i).iff b).2 hb).choose.pos, fun X hX => ?_⟩
    refine (simple_level ad mono bot st cov (o i) (X.map (inc E (row e i)).mulVecLin) ?_ ?_).imp (fun z => ?_) fun z => top_unique fun y _ => ?_
    · rintro g _ ⟨y, m, rfl⟩
      refine ⟨_, hX g y m, ?_⟩
      simp only [mulVecLin_apply, mulVec_mulVec]
      rw [grade_inc (L i) (L i)]
      rfl
    · rintro _ ⟨y, -, rfl⟩ b ne
      exact inc_out (L i) y ne
    · exact Submodule.map_injective_of_injective (f := (inc E (row e i)).mulVecLin) (inc_inj (L i)) (z.trans (Submodule.map_bot _).symm)
    · obtain ⟨y', m, k⟩ := z.ge (show inc E (row e i) *ᵥ y ∈ level E μ (o i) from fun b ne => inc_out (L i) y ne)
      exact inc_inj (L i) k ▸ m
  refine ⟨irr, fun X hX => ?_⟩
  rcases irr.2 X hX with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, stable_bot (T := fun g => ((blockHom (L i) φ tri).toHomUnits g).val), isCompl_top_bot⟩

end SectionsAndComplements.Close.Gs.Exact
