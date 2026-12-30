import Gln.Results.AllFields.SplitGroups.Statement
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Existence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters Matrix ArthurParameters.Cartan
open scoped Nat
variable {ι κ n m : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {C : Cartan ι}

structure Pre (D : Datum C κ) (n : Type) [Fintype n] [DecidableEq n] where
  wt : n → κ → ℤ
  (e f : ι → Matrix n n ℤ)
  wt_e (i a b) : e i a b ≠ 0 → wt a = wt b + D.root i
  wt_f (i a b) : f i a b ≠ 0 → wt a = wt b - D.root i
  lie (i j) : e i * f j - f j * e i = if i = j then diagonal (wt · ⬝ᵥ D.coroot i) else 0
  dvd_e (i k a b) : (k ! : ℤ) ∣ (e i ^ k) a b
  dvd_f (i k a b) : (k ! : ℤ) ∣ (f i ^ k) a b
  exists_form : ∃ B : Matrix n n ℤ, B.PosDef ∧ ∀ i, (e i)ᵀ * B = B * f i

variable {D : Datum C κ}

def Pre.sum (P : Pre D n) (Q : Pre D m) : Pre D (n ⊕ m) where
  wt := Sum.elim P.wt Q.wt
  e i := fromBlocks (P.e i) 0 0 (Q.e i)
  f i := fromBlocks (P.f i) 0 0 (Q.f i)
  wt_e := by
    rintro i (a | a) (b | b) h <;> try exact (h rfl).elim
    exacts [P.wt_e i a b h, Q.wt_e i a b h]
  wt_f := by
    rintro i (a | a) (b | b) h <;> try exact (h rfl).elim
    exacts [P.wt_f i a b h, Q.wt_f i a b h]
  lie i j := by
    simp only [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [← sub_eq_add_neg, P.lie, Q.lie]
    split_ifs <;> ext (a | a) (b | b) <;> simp [diagonal_apply]
  dvd_e i := by simp [fromBlocks_diagonal_pow, P.dvd_e, Q.dvd_e]
  dvd_f i := by simp [fromBlocks_diagonal_pow, P.dvd_f, Q.dvd_f]
  exists_form := by
    obtain ⟨⟨B, p, h⟩, B', p', h'⟩ := And.intro P.exists_form Q.exists_form
    exact ⟨_, Chevalley.posDef_blocks p p', by simp [fromBlocks_transpose, fromBlocks_multiply, h, h']⟩

def Pre.line (χ : κ → ℤ) (h : ∀ i, χ ⬝ᵥ D.coroot i = 0) : Pre D Unit where
  wt _ := χ
  e _ := 0
  f _ := 0
  wt_e _ _ _ ne := (ne rfl).elim
  wt_f _ _ _ ne := (ne rfl).elim
  lie i j := by simp [h]
  dvd_e _ := Chevalley.Divided.zero.dvd
  dvd_f _ := Chevalley.Divided.zero.dvd
  exists_form := ⟨1, .one, by simp⟩

section
variable {p : m → Prop} [DecidablePred p] {X Y : Matrix m m ℤ}

omit [DecidableEq m] in
theorem corner_mul (h : ∀ a b c, p a → p b → X a c ≠ 0 → Y c b ≠ 0 → p c) :
    X.submatrix (Subtype.val : Subtype p → m) (Subtype.val : Subtype p → m) * Y.submatrix Subtype.val (Subtype.val : Subtype p → m) =
      (X * Y).submatrix Subtype.val Subtype.val := by
  ext a b
  simp only [submatrix_apply, mul_apply]
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun c no => by_contra fun ne => no ⟨⟨c, h a b c a.2 b.2 (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)⟩, rfl⟩) fun _ => rfl

theorem corner_pow (h : ∀ b c, p b → X c b ≠ 0 → p c) (k : ℕ) :
    X.submatrix (Subtype.val : Subtype p → m) (Subtype.val : Subtype p → m) ^ k =
      (X ^ k).submatrix (Subtype.val : Subtype p → m) (Subtype.val : Subtype p → m) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, submatrix_one _ Subtype.val_injective]
  | succ k ih => rw [pow_succ, pow_succ, ih, corner_mul (X := X ^ k) (Y := X) fun _ b c _ q _ ne => h b c q ne]

end

variable (D) in
def comb (c : ι → ℤ) : κ → ℤ := ∑ i, c i • D.root i

theorem comb_dot (c : ι → ℤ) (j) : comb D c ⬝ᵥ D.coroot j = (c ᵥ* C.A) j := by
  simp only [comb, sum_dotProduct, smul_dotProduct, D.pairing, smul_eq_mul]
  rfl

theorem comb_zero : comb D 0 = 0 := by simp [comb]

theorem comb_add (c : ι → ℤ) (i) : comb D (c + Pi.single i 1) = comb D c + D.root i := by
  simp only [comb, Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem vec_add (c : ι → ℤ) (i) : (c + Pi.single i 1) ᵥ* C.A = c ᵥ* C.A + C.A i := by
  rw [add_vecMul]
  congr 1
  ext j
  simp [vecMul]

theorem vec_sub (c : ι → ℤ) (i) : (c - Pi.single i 1) ᵥ* C.A = c ᵥ* C.A - C.A i := by
  rw [eq_sub_iff_add_eq, ← vec_add, sub_add_cancel]

section
variable (D) (F : Chevalley C m) (χ : κ → ℤ)

def Near (a : m) : Prop := ∃ c, F.wt a = (fun i => χ ⬝ᵥ D.coroot i) + c ᵥ* C.A

instance instDecidablePredNear : DecidablePred (Near D F χ) := Classical.decPred _

def nearWt (a : Subtype (Near D F χ)) : κ → ℤ := χ + comb D a.2.choose

variable {D F χ}

theorem nearWt_eq (a : Subtype (Near D F χ)) {c} (h : F.wt a = (fun i => χ ⬝ᵥ D.coroot i) + c ᵥ* C.A) : nearWt D F χ a = χ + comb D c := by
  rw [nearWt, C.vecMul_injective (add_left_cancel (a.2.choose_spec.symm.trans h))]

theorem nearWt_dot (a : Subtype (Near D F χ)) (i) : nearWt D F χ a ⬝ᵥ D.coroot i = F.wt a i := by
  obtain ⟨c, h⟩ := a.2
  rw [nearWt_eq a h, h, add_dotProduct, comb_dot]
  rfl

theorem nearWt_add {a b : Subtype (Near D F χ)} {i} (e : F.wt a = F.wt b + C.A i) : nearWt D F χ a = nearWt D F χ b + D.root i := by
  obtain ⟨c, h⟩ := b.2
  rw [nearWt_eq b h, nearWt_eq a (c := c + Pi.single i 1) (by rw [e, h, vec_add, add_assoc]), comb_add, add_assoc]

theorem near_iff {a b i} (e : F.wt a = F.wt b + C.A i) : Near D F χ a ↔ Near D F χ b :=
  ⟨fun ⟨c, h⟩ => ⟨c - Pi.single i 1, by rw [vec_sub, ← add_sub_assoc, ← h, e, add_sub_cancel_right]⟩,
    fun ⟨c, h⟩ => ⟨c + Pi.single i 1, by rw [vec_add, e, h, add_assoc]⟩⟩

theorem near_e {i a b} (ne : F.e i a b ≠ 0) : Near D F χ a ↔ Near D F χ b := near_iff (F.wt_e i a b ne)
theorem near_f {i a b} (ne : F.f i a b ≠ 0) : Near D F χ a ↔ Near D F χ b := (near_iff (eq_sub_iff_add_eq.1 (F.wt_f i a b ne)).symm).symm

variable (D F χ) in
def Pre.block : Pre D (Subtype (Near D F χ)) where
  wt := nearWt D F χ
  e i := (F.e i).submatrix Subtype.val Subtype.val
  f i := (F.f i).submatrix Subtype.val Subtype.val
  wt_e i a b ne := nearWt_add (F.wt_e i a b ne)
  wt_f i a b ne := eq_sub_iff_add_eq.2 (nearWt_add (eq_sub_iff_add_eq.1 (F.wt_f i a b ne)).symm).symm
  lie i j := by
    rw [corner_mul (p := Near D F χ) (X := F.e i) (Y := F.f j) fun _ _ _ p _ ne _ => (near_e ne).1 p,
      corner_mul (p := Near D F χ) (X := F.f j) (Y := F.e i) fun _ _ _ p _ ne _ => (near_f ne).1 p]
    ext a b
    refine (congrFun₂ (F.lie i j) a.1 b.1).trans ?_
    split_ifs
    · simp only [diagonal_apply, nearWt_dot, Subtype.val_inj]
    · rfl
  dvd_e i k a b := by rw [corner_pow (p := Near D F χ) (X := F.e i) fun _ _ p ne => (near_e ne).2 p]; exact F.dvd_e ..
  dvd_f i k a b := by rw [corner_pow (p := Near D F χ) (X := F.f i) fun _ _ p ne => (near_f ne).2 p]; exact F.dvd_f ..
  exists_form := by
    obtain ⟨B, p, h⟩ := F.exists_form
    refine ⟨_, p.submatrix Subtype.val_injective, fun i => ?_⟩
    rw [transpose_submatrix, corner_mul (p := Near D F χ) (X := (F.e i)ᵀ) (Y := B) fun _ _ _ p _ ne _ => (near_e ne).2 p,
      corner_mul (p := Near D F χ) (X := B) (Y := F.f i) fun _ _ _ _ p _ ne => (near_f ne).2 p, h]

end

attribute [-simp] zsmul_eq_mul nsmul_eq_mul in
theorem small_induction {P : (ι → ℤ) → Prop} (zero : P 0) (small : ∀ μ, C.IsSmall μ → P μ)
    (step : ∀ μ (α : C.Root), P (μ - α.wt) → P α.wt → P μ) (μ) : P μ := by
  let N (μ : ι → ℤ) := ∑ β : C.Root, (μ ⬝ᵥ β.co) ^ 2
  have pos {μ} (ne : μ ≠ 0) : 0 < N μ := have ⟨i, h⟩ := Function.ne_iff.1 ne
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨C.simple i, by simpa [sq_pos_iff] using h⟩
  induction e : (N μ).toNat using Nat.strong_induction_on generalizing μ with | _ k ih
  obtain rfl | ne := eq_or_ne μ 0
  · exact zero
  by_cases! h : ∀ α : C.Root, 2 ≤ μ ⬝ᵥ α.co → μ = α.wt
  · exact small μ ⟨ne, h⟩
  obtain ⟨α, l, ne⟩ := h
  have q (k : ℤ) : N (μ - k • α.wt) = N μ + k * (N (μ - α.wt) - N μ + (k - 1) * N α.wt) := by
    simp only [N, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp; ring
  have r : N (α.refl.wt μ) = N μ := (Fintype.sum_bijective _ (MulAction.bijective α.refl) _ _ (by simp)).symm
  rw [Root.refl_wt, q, add_eq_left, mul_eq_zero, or_iff_right (by omega)] at r
  have p := pos (sub_ne_zero.2 ne)
  have p' := pos α.wt_ne_zero
  have : N (μ - α.wt) + N α.wt ≤ N μ := by nlinarith
  exact step μ α (ih _ (by omega) (μ - α.wt) rfl) (ih _ (by omega) α.wt rfl)

variable (D) in
def Reach (s : Set (κ → ℤ)) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (P : Pre D n), ∀ χ ∈ s, χ ∈ Submodule.span ℤ (Set.range P.wt)

theorem Reach.union {s t} (p : Reach D s) (q : Reach D t) : Reach D (s ∪ t) := by
  obtain ⟨⟨n, _, _, P, p⟩, m, _, _, Q, q⟩ := And.intro p q
  refine ⟨_, _, _, P.sum Q, ?_⟩
  rintro χ (h | h)
  · exact Submodule.span_mono (Set.range_subset_iff.2 fun a => by exact ⟨.inl a, rfl⟩) (p χ h)
  · exact Submodule.span_mono (Set.range_subset_iff.2 fun a => by exact ⟨.inr a, rfl⟩) (q χ h)

theorem reach_singleton (χ : κ → ℤ) : Reach D {χ} := by
  refine small_induction (C := C) (P := fun μ => ∀ χ : κ → ℤ, (fun i => χ ⬝ᵥ D.coroot i) = μ → Reach D {χ}) (fun χ e => ?_) (fun μ h χ e => ?_)
    (fun μ α p q χ e => ?_) _ χ rfl
  · exact ⟨_, _, _, .line χ (congrFun e), fun _ h => Submodule.subset_span ⟨(), h.symm⟩⟩
  · have near : C.standard.wt (.inl ⟨μ, h⟩) = (fun i => χ ⬝ᵥ D.coroot i) + (0 : ι → ℤ) ᵥ* C.A := by rw [e, zero_vecMul, add_zero]; rfl
    refine ⟨_, _, _, .block D C.standard χ, fun _ k => Submodule.subset_span ⟨⟨_, 0, near⟩, ?_⟩⟩
    exact (nearWt_eq _ near).trans (by rw [comb_zero, add_zero, k])
  · obtain ⟨c, root, -⟩ := α.exists_coeff
    obtain ⟨n, _, _, P, h⟩ := (p (χ - comb D c) (by ext i; rw [sub_dotProduct, comb_dot, ← root, ← e]; rfl)).union
      (q (comb D c) (by ext i; rw [comb_dot, root]))
    refine ⟨n, _, _, P, fun _ k => ?_⟩
    rw [k, ← sub_add_cancel χ (comb D c)]
    exact add_mem (h _ (.inl rfl)) (h _ (.inr rfl))

theorem reach_finite {s : Set (κ → ℤ)} (h : s.Finite) : Reach D s := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨_, _, _, .line 0 (by simp), by simp⟩
  | insert _ _ ih => exact (reach_singleton _).union ih

theorem groups : Groups := fun ι κ _ _ _ C D => by
  obtain ⟨n, _, _, P, h⟩ := reach_finite (D := D) (Set.finite_range (Pi.basisFun ℤ κ))
  exact ⟨n, _, _, ⟨⟨P.wt, top_le_iff.1 ((Pi.basisFun ℤ κ).span_eq.ge.trans (Submodule.span_le.2 h)), P.e, P.f, P.wt_e, P.wt_f, P.lie,
    P.dvd_e, P.dvd_f, P.exists_form⟩⟩⟩

end SectionsAndComplements.Close.SplitReductiveGroups
