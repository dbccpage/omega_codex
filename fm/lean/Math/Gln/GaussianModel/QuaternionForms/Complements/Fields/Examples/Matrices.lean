import Mathlib

noncomputable section
namespace QuaternionForms.Text.Examples
open Matrix Function
open scoped Kronecker

variable {K n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

def inflate [CommRing K] (e : m ≃ n × k) : Matrix n n K →+* Matrix m m K where
  toFun a := (a ⊗ₖ (1 : Matrix k k K)).submatrix e e
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp [add_kronecker, submatrix_add]
  map_mul' _ _ := by simp [← mul_kronecker_mul]

theorem inflate_apply [CommRing K] (e : m ≃ n × k) (a : Matrix n n K) (i j) :
    inflate e a i j = if (e i).2 = (e j).2 then a (e i).1 (e j).1 else 0 := by simp [inflate, one_apply]

class MatNorm (K : Type) [NormedField K] where
  err : ℝ
  Le {n : Type} [Fintype n] [DecidableEq n] : ℝ → Matrix n n K → Prop
  mono {n : Type} [Fintype n] [DecidableEq n] {s t} {a : Matrix n n K} : Le s a → t ≤ s → Le t a
  add {n : Type} [Fintype n] [DecidableEq n] {s} {a b : Matrix n n K} : Le s a → Le s b → Le (s - err) (a + b)
  mul {n : Type} [Fintype n] [DecidableEq n] {s t} {a b : Matrix n n K} : Le s a → Le t b → Le (s + t) (a * b)
  diagonal {n : Type} [Fintype n] [DecidableEq n] {s} {d : n → K} : (∀ j, ‖d j‖ ≤ Real.exp (-s)) → Le s (diagonal d)
  entry {n : Type} [Fintype n] [DecidableEq n] {s} {a : Matrix n n K} : Le s a → ∀ i j, ‖a i j‖ ≤ Real.exp (-s)
  perm {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) : Le 0 (σ.permMatrix K)
  inflate {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] (e : m ≃ n × k) {s}
    {a : Matrix n n K} : Le s a → Le s (inflate e a)
  smith {n : Type} [Fintype n] [DecidableEq n] (a : Matrix n n K) : ∃ (g h : (Matrix n n K)ˣ) (d : n → K),
    (Le 0 g.1 ∧ Le 0 (g⁻¹).1) ∧ (Le 0 h.1 ∧ Le 0 (h⁻¹).1) ∧ g * a * h = .diagonal d

section
variable [Field K]

def relRank (a : Matrix n n K) : ℝ := a.rank / Fintype.card n

def fraction (p : n → Prop) : ℝ := open Classical in (∑ j, if p j then 1 else 0) / Fintype.card n

omit [DecidableEq n] in
theorem fraction_eq (p : n → Prop) : fraction p = Nat.card {j // p j} / Fintype.card n := by
  classical simp [fraction, Fintype.card_subtype]

omit [DecidableEq n] in
theorem fraction_add_le {p q r : n → Prop} (h : ∀ j, p j → r j ∧ ¬q j) (k : ∀ j, q j → r j) : fraction p + fraction q ≤ fraction r := by
  simp only [fraction, ← add_div, ← Finset.sum_add_distrib]
  gcongr with j
  grind

omit [DecidableEq n] in
theorem fraction_mono {p q : n → Prop} (h : ∀ j, p j → q j) : fraction p ≤ fraction q := by
  simpa [fraction] using fraction_add_le (p := fun _ => False) (by simp) h

theorem relRank_diagonal (d : n → K) : relRank (diagonal d) = fraction (d · ≠ 0) := by
  classical rw [fraction_eq, relRank, rank_diagonal, Nat.card_eq_fintype_card]

theorem relRank_units {g h : Matrix n n K} (u : IsUnit g) (w : IsUnit h) (a) : relRank (g * a * h) = relRank a := by
  rw [isUnit_iff_isUnit_det] at u w
  rw [relRank, rank_mul_eq_left_of_isUnit_det _ _ w, rank_mul_eq_right_of_isUnit_det _ _ u, relRank]

theorem exists_diagonal (a : Matrix n n K) : ∃ g h d, IsUnit g ∧ IsUnit h ∧ a = g * diagonal d * h :=
  let ⟨_, _, d, e⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec a
  ⟨_, _, d, by simp [isUnit_iff_isUnit_det], by simp [isUnit_iff_isUnit_det], e⟩

theorem relRank_kronecker (e : m ≃ n × k) (a : Matrix n n K) (b : Matrix k k K) : relRank ((a ⊗ₖ b).submatrix e e) = relRank a * relRank b := by
  rw [relRank, rank_submatrix, Fintype.card_congr e, ← relRank]
  obtain ⟨g, h, d, u, w, rfl⟩ := exists_diagonal a
  obtain ⟨g', h', d', u', w', rfl⟩ := exists_diagonal b
  rw [mul_kronecker_mul, mul_kronecker_mul, relRank_units u w, relRank_units u' w', relRank_units (Matrix.IsUnit.kronecker u u') (Matrix.IsUnit.kronecker w w'),
    diagonal_kronecker_diagonal]
  simp only [relRank_diagonal, fraction, div_mul_div_comm, Finset.sum_mul_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  congr! 3; grind

theorem relRank_one [Nonempty n] : relRank (1 : Matrix n n K) = 1 := by simp [relRank]

theorem relRank_inflate [Nonempty k] (e : m ≃ n × k) (a : Matrix n n K) : relRank (inflate e a) = relRank a :=
  (relRank_kronecker e a 1).trans (by rw [relRank_one, mul_one])

omit [DecidableEq n] in
theorem relRank_add_le (a b : Matrix n n K) : relRank (a + b) ≤ relRank a + relRank b := by
  simp only [relRank, ← add_div]; gcongr; norm_cast
  rw [rank, mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le ..)).trans (Submodule.finrank_add_le_finrank_add_finrank ..)

omit [DecidableEq n] in
theorem relRank_add {e f : Matrix n n K} (i : e * e = e) (j : f * f = f) (p : e * f = 0) (q : f * e = 0) : relRank (e + f) = relRank e + relRank f := by
  refine (relRank_add_le ..).antisymm ?_
  simp only [relRank, ← add_div]; gcongr; norm_cast
  have d : e.mulVecLin.range ⊓ f.mulVecLin.range = ⊥ := bot_unique <| by
    rintro _ ⟨⟨x, rfl⟩, y, h⟩
    simpa [i, p] using congrArg (e *ᵥ ·) h.symm
  rw [rank, rank, ← Submodule.finrank_sup_add_finrank_inf_eq, d, finrank_bot]
  refine Submodule.finrank_mono (sup_le ?_ ?_) <;> rintro _ ⟨x, rfl⟩
  exacts [⟨e *ᵥ x, by simp [i, q]⟩, ⟨f *ᵥ x, by simp [j, p]⟩]

theorem exists_coordinates (V : Submodule K (n → K)) :
    ∃ I : Finset n, I.card + Module.finrank K V = Fintype.card n ∧ ∀ x ∈ V, (∀ j ∉ I, x j = 0) → x = 0 := by
  classical
  let b (j : n) := V.mkQ (Pi.basisFun K n j)
  obtain ⟨I, -, -, s, l⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K b) (Set.empty_subset .univ)
  lift I to Finset n using I.toFinite
  have t : Submodule.span K (Set.range b) = ⊤ := by
    rw [show b = V.mkQ ∘ Pi.basisFun K n from rfl, Set.range_comp, Submodule.span_image, Module.Basis.span_eq]; simp
  refine ⟨I, ?_, fun x m z => ?_⟩
  · have := Module.finrank_eq_card_basis (Module.Basis.mk l (t ▸ Submodule.span_le.2 (by rwa [Set.image_univ, Set.image_eq_range] at s)))
    simpa [this] using V.finrank_quotient_add_finrank
  · have e : ∑ j ∈ I, x j • b j = 0 := by
      rw [Finset.sum_subset I.subset_univ (by simp +contextual [z])]
      simp only [b, ← map_smul, ← map_sum]
      exact (Submodule.Quotient.mk_eq_zero V).2 (by convert m; exact (Pi.basisFun K n).sum_repr x)
    exact funext fun j => by_cases (linearIndepOn_finset_iff.1 l x e j) (z j)

theorem exists_filling (a : Matrix n n K) : ∃ (σ : Equiv.Perm n) (I : Finset n) (b : Matrix n n K),
    (a + σ.permMatrix K * diagonal fun j => if j ∈ I then 1 else 0) * b = 1 ∧ a * b * a = a := by
  obtain ⟨I, c, h⟩ := exists_coordinates a.mulVecLin.ker
  obtain ⟨J, d, k⟩ := exists_coordinates a.mulVecLin.range
  have r := a.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at r
  have e : {j // j ∈ J} ≃ {j // j ∈ Iᶜ} := Finset.equivOfCardEq (by rw [Finset.card_compl]; omega)
  refine ⟨e.extendSubtype, Iᶜ, ?_⟩
  have s := e.extendSubtype_not_mem
  generalize e.extendSubtype = σ at s
  generalize hp : σ.permMatrix K * _ = p
  have q x j : (p *ᵥ x) j = if σ j ∈ Iᶜ then x (σ j) else 0 := by rw [← hp, ← mulVec_mulVec, permMatrix_mulVec]; simp [mulVec_diagonal]
  have z x y (e : (a + p) *ᵥ x = a *ᵥ y) : p *ᵥ x = 0 := k _ ⟨y - x, by simp [mulVec_sub, ← e, add_mulVec]⟩ fun j m => by rw [q, ite_eq_right (s j m)]
  obtain ⟨b, i⟩ := IsUnit.exists_right_inv (a := a + p) <| mulVec_injective_iff_isUnit.1 <| (injective_iff_map_eq_zero (a + p).mulVecLin).2 fun x e => by
    rw [mulVecLin_apply] at e
    have z := z x 0 (by simpa)
    exact h x (by simpa [add_mulVec, z] using e) fun j m => by simpa [q, m] using congrFun z (σ.symm j)
  refine ⟨b, i, ext_iff_mulVec.2 fun y => ?_⟩
  have e : (a + p) *ᵥ (b * a) *ᵥ y = a *ᵥ y := by simp [← mul_assoc, i]
  rw [← e, add_mulVec, z _ _ e]; simp [mul_assoc]

end

variable [NormedField K] [MatNorm K] {s : ℝ} {a : Matrix n n K}

def IsSmith (a : Matrix n n K) (d : n → K) : Prop := ∃ g h : (Matrix n n K)ˣ,
  (MatNorm.Le 0 g.1 ∧ MatNorm.Le 0 (g⁻¹).1) ∧ (MatNorm.Le 0 h.1 ∧ MatNorm.Le 0 (h⁻¹).1) ∧ g * a * h = diagonal d

theorem exists_isSmith (a : Matrix n n K) : ∃ d, IsSmith a d := let ⟨g, h, d, e⟩ := MatNorm.smith a; ⟨d, g, h, e⟩

theorem isUnit_one_sub (h : MatNorm.Le s a) (p : 0 < s) : IsUnit (1 - a) := by
  have l (r : ℕ) : MatNorm.Le (r * s) (a ^ r) := by
    induction r with
    | zero => simpa using MatNorm.perm (K := K) (1 : Equiv.Perm n)
    | succ r k => simpa [add_mul, pow_succ] using MatNorm.mul k h
  have t : Filter.Tendsto (fun r : ℕ => a ^ r) .atTop (nhds 0) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    squeeze_zero_norm (fun r => MatNorm.entry (l r) i j) (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const p))
  obtain ⟨r, e⟩ := (((continuous_id.matrix_det.tendsto _).comp (t.const_sub 1)).eventually_ne (b₂ := 0) (by simp)).exists
  simp only [Function.comp_apply, id, ← mul_neg_geom_sum a, det_mul] at e
  exact (isUnit_iff_isUnit_det _).2 (left_ne_zero_of_mul e).isUnit

end QuaternionForms.Text.Examples
