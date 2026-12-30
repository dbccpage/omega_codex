import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Forms

noncomputable section
namespace GaussianFoundations.Points
open Variety Filter Polynomial Function
variable {k : Type} [Field k] [Ground k] {Y : Type} {β : Type*} [Variety k Y] {d e : Idx Y →₀ ℕ} {f g : Y → k}

instance M.infinite : Infinite (M k) := .of_surjective (pen · 1) fun x : k =>
  let ⟨y, h⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) two_pos; ⟨.mk x y h, rfl⟩

theorem IsForm.exists_polynomials [DecidableEq (Idx Y)] (h : IsForm d f) (p : Idx Y → M k) (j) : ∃ A B : k[X],
    f (proj.symm (update p j 0)) = A.coeff (d j) ∧ ∀ x y h, f (proj.symm (update p j (.mk x y h))) = A.eval x + y * B.eval x := by
  have := Fintype.ofFinite (Idx Y)
  let S : Submodule k (M k → k) := {
    carrier := {f | ∃ A B : k[X], f 0 = A.coeff (d j) ∧ ∀ x y h, f (.mk x y h) = A.eval x + y * B.eval x}
    zero_mem' := ⟨0, 0, by simp⟩
    add_mem' := fun ⟨A, B, z, e⟩ ⟨A', B', z', e'⟩ => ⟨A + A', B + B', by simp [z, z'], fun x y h => by simp [e, e']; ring⟩
    smul_mem' := fun c _ ⟨A, B, z, e⟩ => ⟨c • A, c • B, by simp [z], fun x y h => by simp [e]; ring⟩ }
  have mono m (hm : coordinateMonomialDegree m = d j) : coordinateMonomial m ∈ S := by
    obtain ⟨a, b, c⟩ := m
    obtain ⟨n, rfl | rfl⟩ := c.even_or_odd'
    · refine ⟨X ^ b * (X ^ 3 - X) ^ n, 0, ?_, fun x y h => by simp [coordinateMonomial, pow_mul, h]⟩
      by_cases z : a = 0 ∧ n = 0
      · simp [coordinateMonomial, z, ← hm, coordinateMonomialDegree]
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (b := b + n * 3) (by compute_degree!) (by simp only [coordinateMonomialDegree] at hm; omega))]
      simp [coordinateMonomial]; tauto
    · exact ⟨0, X ^ b * (X ^ 3 - X) ^ n, by simp [coordinateMonomial], fun x y h => by simp [coordinateMonomial, pow_succ y (2 * n), pow_mul, h]; ring⟩
  refine h.mem_of_monomials (A := S.comap (.funLeft k k fun q => proj.symm (update p j q))) fun m hm => ?_
  rw [Submodule.mem_comap]
  convert S.smul_mem (∏ l ∈ .univ \ {j}, coordinateMonomial (m l) (p l)) (mono _ (hm j)) using 1
  ext; simp [apply_update fun l => coordinateMonomial (k := k) (m l), Finset.prod_update_of_mem, mul_comm]

theorem IsForm.eventually_update_ne_zero [DecidableEq (Idx Y)] (h : IsForm d f) {p : Idx Y → M k} (n : f (proj.symm p) ≠ 0) (j) :
    ∀ᶠ q in cofinite, f (proj.symm (update p j q)) ≠ 0 := by
  obtain ⟨A, B, z, e⟩ := h.exists_polynomials p j
  have ne : A ^ 2 - (X ^ 3 - X) * B ^ 2 ≠ 0 := fun q => by
    obtain rfl | b := eq_or_ne B 0
    · obtain rfl : A = 0 := by simpa using q
      rw [← update_eq_self j p] at n
      revert n; cases p j using M.cases <;> simp [z, e]
    · have three : (X ^ 3 - X : k[X]).natDegree = 3 := by compute_degree!
      have := congrArg natDegree (sub_eq_zero.1 q)
      rw [natDegree_mul (ne_zero_of_natDegree_gt three.ge) (pow_ne_zero 2 b), three, natDegree_pow, natDegree_pow] at this; omega
  have fibre x : {q : M k | ∃ y h, q = .mk x y h}.Finite := by
    obtain ⟨y, h⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) two_pos
    refine (Set.toFinite {M.mk x y h, -M.mk x y h}).subset ?_
    rintro _ ⟨y', h', rfl⟩; simpa [sq_eq_sq_iff_eq_or_eq_neg] using h'.trans h.symm
  refine (((finite_setOfPred_isRoot ne).biUnion fun x _ => fibre x).insert 0).subset fun q m => ?_
  cases q using M.cases with | zero => exact .inl rfl | mk x y h => ?_
  refine .inr (Set.mem_biUnion (x := x) ?_ ⟨y, h, rfl⟩)
  simp [e] at m ⊢
  linear_combination (A.eval x - y * B.eval x) * m + B.eval x ^ 2 * h

theorem IsForm.eventually_ne_zero {d} {f : M k → k} (h : IsForm d f) {p} (n : f p ≠ 0) : ∀ᶠ q in cofinite, f q ≠ 0 :=
  let _ : DecidableEq (Idx (M k)) := inferInstanceAs (DecidableEq Unit)
  h.eventually_update_ne_zero (p := fun _ => p) n ()

theorem IsForm.exists_both_ne_zero (h : IsForm d f) (h' : IsForm e g) {p q} (n : f p ≠ 0) (n' : g q ≠ 0) : ∃ r, f r ≠ 0 ∧ g r ≠ 0 := by
  classical
  have := Fintype.ofFinite (Idx Y)
  suffices ∀ s : Finset (Idx Y), ∃ p q : Idx Y → M k, f (proj.symm p) ≠ 0 ∧ g (proj.symm q) ≠ 0 ∧ ∀ j ∈ s, p j = q j by
    obtain ⟨p, q, n, n', e⟩ := this .univ
    obtain rfl : p = q := funext (by simpa using e)
    exact ⟨_, n, n'⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨proj p, proj q, by simp [n, n']⟩
  | insert j s _ ih =>
    obtain ⟨p, q, n, n', e⟩ := ih
    obtain ⟨z, n, n'⟩ := ((h.eventually_update_ne_zero n j).and (h'.eventually_update_ne_zero n' j)).exists
    exact ⟨_, _, n, n', by clear * - e; grind⟩

theorem IsForm.exists_forall_ne_zero [Finite β] {f : β → Y → k} (h : ∀ b, ∃ d, IsForm d (f b)) (n : ∀ b, ∃ p, f b p ≠ 0) : ∃ p, ∀ b, f b p ≠ 0 := by
  have := Fintype.ofFinite β
  choose d h using h
  suffices ∀ s : Finset β, ∃ p, ∏ b ∈ s, f b p ≠ 0 by simpa [Finset.prod_eq_zero_iff] using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using Variety.nonempty Y
  | cons b s _ ih => simpa using (h b).exists_both_ne_zero (.prod fun b _ => h b) (n b).choose_spec ih.choose_spec

theorem IsForm.eq_zero_of_open (h : IsForm d f) (h' : IsForm e g) {q} (n : g q ≠ 0) (z : ∀ p, g p ≠ 0 → f p = 0) (p) : f p = 0 :=
  by_contra fun m => let ⟨r, a, b⟩ := h.exists_both_ne_zero h' m n; a (z r b)

end GaussianFoundations.Points
