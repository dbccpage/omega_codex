import Gln.GaussianModel.RankTwo.Leaf.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace RankTwoForms.Integers.Orbits.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Finset Polynomial
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker fwdDiff

def weight (t j q : ℕ) : Qbar := ∑ r ∈ range (j + 1) with r < t, j.choose r * ((-1) ^ (r - q) * r.choose q)

theorem weight_eq_zero {t j q} (h : t ≤ q ∨ j < q) : weight t j q = 0 :=
  sum_eq_zero fun r m => by simp only [Finset.mem_filter, mem_range] at m; simp [Nat.choose_eq_zero_of_lt (show r < q by omega)]

theorem sum_weight {t} (j) {f : Qbar[X]} (h : f.natDegree < t) : ∑ q ∈ range (j + 1), weight t j q * f.eval (q : Qbar) = f.eval (j : Qbar) := by
  have e := shift_eq_sum_fwdDiff_iter (1 : Qbar) f.eval j 0
  rw [← sum_filter_of_ne (p := (· < t)) fun r _ n => not_le.1 fun l => n (by rw [fwdDiff_iter_eq_zero_of_degree_lt (h.trans_le l)]; simp)] at e
  simp only [zero_add, nsmul_eq_mul, mul_one, fwdDiff_iter_eq_sum_shift] at e
  simp only [weight, sum_mul, e]; rw [Finset.sum_comm]
  refine sum_congr rfl fun r m => ?_
  rw [mul_sum, ← sum_subset (range_mono (mem_range.1 (Finset.mem_filter.1 m).1)) fun q _ n => by simp [Nat.choose_eq_zero_of_lt (by simpa using n : r < q)]]
  exact sum_congr rfl fun _ _ => by simp [mul_assoc]

theorem sum_taylor {t a b} (i j) (α : Qbar) (h : a + b < t) : ∑ q ∈ range (j + 1), weight t j q * ((taylor α (X ^ (i + j - q))).coeff a * (taylor α (X ^ q)).coeff b) =
    (taylor α (X ^ i)).coeff a * (taylor α (X ^ j)).coeff b := by
  let f : Qbar[X] := C (α ^ (i + j - a - b) / a.factorial / b.factorial) * ((descPochhammer Qbar a).comp (C ((i + j : ℕ) : Qbar) - X) * descPochhammer Qbar b)
  have e {q} (l : q ≤ j) : (taylor α (X ^ (i + j - q))).coeff a * (taylor α (X ^ q)).coeff b = f.eval (q : Qbar) := by
    have : f.eval (q : Qbar) = α ^ (i + j - a - b) * ((i + j - q).choose a * q.choose b) := by
      simp only [f, eval_mul, eval_C, eval_comp, eval_sub, eval_X, Nat.cast_choose_eq_descPochhammer_div, Nat.cast_sub (show q ≤ i + j by omega)]; ring
    simp only [this, taylor_X_pow, coeff_X_add_C_pow]
    by_cases! z : i + j - q < a ∨ q < b
    · obtain z | z := z <;> simp [Nat.choose_eq_zero_of_lt z]
    · rw [show i + j - a - b = i + j - q - a + (q - b) by omega]; ring
  rw [sum_congr rfl fun q m => congrArg _ (e (mem_range_succ_iff.1 m)), sum_weight, ← e le_rfl, Nat.add_sub_cancel]
  refine ((natDegree_C_mul_le ..).trans (natDegree_mul_le_of_le ?_ (descPochhammer_natDegree ..).le)).trans_lt h
  rw [natDegree_comp, ← neg_sub, natDegree_neg, natDegree_X_sub_C]; simp

variable {τ : Scale}

theorem adm_weight (t q : τ → ℕ) {j : τ → ℕ} (s : Short j) : Adm fun i => weight (t i) (j i) (q i) := by
  refine SumClosed.long_sum (Scale.Poly.mono ((s.add (.const 1)).elim fun C => ((Scale.Poly.const C).mul .N).mono) (.of_forall fun i => (card_filter_le ..).trans (card_range _).le)) fun x h => ?_
  obtain ⟨r, h⟩ := h.choice
  have k : Short r := s.mono (h.mono fun _ h => mem_range_succ_iff.1 (Finset.mem_filter.1 h.1).1)
  exact SumClosed.congr ((Adm.choose s r).mul ((Powers.adm (-1) (k.mono (.of_forall fun i => Nat.sub_le _ (q i)))).mul (.choose k q))) (h.mono fun _ => And.right)

variable {Q : Width τ} {ι ι' μ μ' : τ → Type} {κ κ' ν ν' : Type} [Finite κ] [Finite κ'] [Finite ν] [Finite ν'] {F : Lin}

@[simps] def space (A : Space Q ι κ) (B : Space Q ι' κ') : Space (Q.mul Q) (fun i => ι i × ι' i) (κ × κ') where
  emb i u := (((A.emb i u.1).1, (B.emb i u.2).1), finProdFinEquiv ((A.emb i u.1).2, (B.emb i u.2).2))
  inj := (A.inj.and B.inj).mono fun i h u w e => by
    have a := Prod.ext_iff.1 congr($e.1); have b := Prod.ext_iff.1 (finProdFinEquiv.injective congr($e.2))
    exact Prod.ext (h.1 (Prod.ext a.1 b.1)) (h.2 (Prod.ext a.2 b.2))

def Factors (𝒜 𝒜' : Acts Q Adm F) (ℬ : Acts (Q.mul Q) Adm F) : Prop :=
  ∀ a, Entries Adm a → ℬ.act (kron a fun _ => 1) = 𝒜.act a ∧ ℬ.act (kron (fun _ => 1) a) = 𝒜'.act a

namespace Factors
variable {𝒜 𝒜' : Acts Q Adm F} {ℬ : Acts (Q.mul Q) Adm F} (h : Factors 𝒜 𝒜' ℬ)
include h

theorem act_kron {a b} (p : Entries Adm a) (q : Entries Adm b) : ℬ.act (kron a b) = 𝒜.act a * 𝒜'.act b := by
  have k {a b} (p : Entries Adm a) (q : Entries Adm b) : Entries Adm (kron (Q := Q) a b) :=
    (p.kronecker q fun _ _ => Adm.mul).submatrix (fun _ => finProdFinEquiv.symm) fun _ => finProdFinEquiv.symm
  rw [← (h a p).1, ← (h b q).2, ← ℬ.act_mul (k p .one) (k .one q)]
  refine congrArg _ (funext fun i => Eq.trans ?_ (Matrix.submatrix_mul_equiv (a i ⊗ₖ 1) (1 ⊗ₖ b i) _ finProdFinEquiv.symm _).symm)
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]; rfl

theorem op_kronecker [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (μ i)] [∀ i, Fintype (μ' i)] (A : Space Q ι κ) (A' : Space Q ι' κ') (B : Space Q μ ν)
    (B' : Space Q μ' ν') {a b} (p : Entries Adm a) (q : Entries Adm b) (x) :
    ℬ.op (space A A') (space B B') (fun i => a i ⊗ₖ b i) x = (𝒜.op A B a).left ν' ((𝒜'.op A' B' b).right κ x) := by
  have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  have e k k' l l' : Space.part (space A A') (space B B') (fun i => a i ⊗ₖ b i) (k, k') (l, l') = kron (A.part B a k l) (A'.part B' b k' l') := by
    ext i u w
    obtain ⟨⟨u, u'⟩, rfl⟩ := (finProdFinEquiv (m := Q i) (n := Q i)).surjective u
    obtain ⟨⟨w, w'⟩, rfl⟩ := (finProdFinEquiv (m := Q i) (n := Q i)).surjective w
    trans A.part B a k l i u w * A'.part B' b k' l' i u' w'
    · simp only [Space.part, Matrix.of_apply, sum_mul_sum]
      refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (Fintype.sum_prod_type _).trans
        (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_))
      have j (x y) : @Eq (Fin (Q.mul Q i)) (finProdFinEquiv x) (finProdFinEquiv y) ↔ x = y := finProdFinEquiv.injective.eq_iff
      have s {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} {x y : Qbar} (h : p ↔ q ∧ r) :
          ite p (x * y) 0 = ite q x 0 * ite r y 0 := by split_ifs <;> simp_all
      refine s ?_
      simp only [space, Prod.ext_iff]; erw [j, j]; simp only [Prod.ext_iff]; tauto
    · change _ = (A.part B a k l i ⊗ₖ A'.part B' b k' l' i) (finProdFinEquiv.symm (finProdFinEquiv (u, u'))) (finProdFinEquiv.symm (finProdFinEquiv (w, w')))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  ext ⟨k, k'⟩
  simp only [Lin.Map.left_apply, Lin.Map.right_apply, Acts.op_apply, Fintype.sum_prod_type, e, h.act_kron (p.part ..) (q.part ..), Lin.Map.mul_apply]
  exact sum_congr rfl fun l _ => by rw [← Finset.sum_apply, ← map_sum]; exact congrArg (𝒜.act _ · ()) (by ext; simp)

end Factors

theorem mem_of_left_right [Tensor F] {T : F.Map κ ν} {S : F.Map κ' ν'} (i : Indep T.ker S.graph) {x} (h : T.left ν' (S.right κ x) = 0) :
    x ∈ T.ker.left κ' ⊔ S.ker.right κ := by
  have : S.right κ x ∈ (T.ker.tens S.graph).map (Mat.snd.right κ) := by
    rw [← tens_map i]
    exact mem_tens.2 ⟨fun k => by simpa [funext_iff] using fun j => congrFun h (j, k), fun k => mem_map_snd.2 ⟨fun j => x (k, j), by simp⟩⟩
  obtain ⟨y, m, e⟩ := Lin.Sub.mem_map.1 this
  have m := mem_tens.1 m
  refine Lin.Sub.mem_sup.2 ⟨fun p => y (p.1, .inl p.2), mem_left.2 fun k => m.1 (.inl k), _, ?_, add_sub_cancel ..⟩
  rw [← Lin.Map.preimage_right, right_bot, Lin.Map.mem_preimage, Lin.Sub.mem_bot, map_sub, ← e, sub_eq_zero]
  ext p; simp [Lin.Map.mem_graph.1 (m.2 p.1)]

variable (κ κ') in
theorem Factors.exists_reduce [Q.Linear] [Ranked F] {𝒜 𝒜' : Acts Q Adm F} {ℬ} (h : Factors 𝒜 𝒜' ℬ) {a b : ℝ} (t : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (l : a + b ≤ Nat.card κ) :
    ∃ E : F.Map (κ × κ') (κ × κ'), (∀ x, E x ∈ (𝒜'.polys κ' t).right κ) ∧ ∀ x ∈ (𝒜.polys κ a).tens (𝒜'.polys κ' b), ∀ α, ∀ s ≥ 0, ∀ s' ≥ 0, s + s' ≤ t →
      (𝒜.jet κ α s).left κ' ((𝒜'.jet κ' α s').right κ (x - E x)) = 0 := by
  have add {s s' t : ℝ} (p : 0 ≤ s) (q : 0 ≤ s') (l : s + s' ≤ t) i : Q.len s i + Q.len s' i ≤ Q.len t i := Nat.le_floor <| by
    push_cast; exact (add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))).trans (by rw [← add_mul]; gcongr)
  let E i : Matrix (Fin (Nat.card κ * Q i) × Fin (Nat.card κ' * Q i)) (Fin (Nat.card κ * Q i) × Fin (Nat.card κ' * Q i)) Qbar := .of fun u w =>
    if (w.1 < Q.len a i ∧ w.2 < Q.len b i) ∧ u.1.1 = w.1 + w.2 - u.2 then weight (Q.len t i) w.2 u.2 else 0
  have adm : Entries Adm E := .of_fun (α := Bool × ℕ × ℕ) (fun i k => if k.1 then weight (Q.len t i) k.2.1 k.2.2 else 0) (fun i k => k.2.1 ≤ Q.len (Nat.card κ') i)
    (.of_forall fun i u w => ⟨((w.1 < Q.len a i ∧ w.2 < Q.len b i) ∧ u.1.1 = w.1 + w.2 - u.2, w.2, u.2), by simp [Q.len_nat], by simp [E]⟩)
    fun k s => SumClosed.ite (fun _ => adm_weight _ _ ((Q.short_len _).mono s)) fun _ => SumClosed.zero
  let M := space (.monomials Q κ) (.monomials Q κ')
  have mul (T S : τ → Qbar[X] → Qbar[X]) i (u w : Fin (Nat.card κ * Q i) × Fin (Nat.card κ' * Q i)) : (operMatrix (Nat.card κ * Q ·) (Nat.card κ * Q ·) T i ⊗ₖ
      operMatrix (Nat.card κ' * Q ·) (Nat.card κ' * Q ·) S i * E i) u w = if w.1 < Q.len a i ∧ w.2 < Q.len b i then
      ∑ q ∈ range (w.2 + 1), weight (Q.len t i) w.2 q * ((T i (X ^ (w.1.1 + w.2.1 - q))).coeff u.1 * (S i (X ^ q)).coeff u.2) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    split_ifs with c
    · have := add a0 b0 l i; rw [Q.len_nat] at this
      rw [sum_subset (range_mono w.2.2) fun q _ n => by rw [weight_eq_zero (.inr (by simpa using n)), zero_mul], sum_range]
      refine sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_eq_single ⟨w.1 + w.2 - q, by omega⟩ fun p n => mul_eq_zero_of_right _ (ite_eq_right fun h => n (Fin.ext h.2))]
      simp [E, c, operMatrix, mul_comm]
    · simp [E, c]
  have op {T S} (p : IsOper Adm T) (q : IsOper Adm S) x := (h.op_kronecker (.monomials Q κ) (.monomials Q κ') (.monomials Q κ) (.monomials Q κ') p.block q.block x).symm
  have ent {T S} (p : IsOper Adm T) (q : IsOper Adm S) := (p.block (Q := Q) (k := fun i => Nat.card κ * Q i) (c := Nat.card κ)).kronecker
    (q.block (Q := Q) (k := fun i => Nat.card κ' * Q i) (c := Nat.card κ')) fun _ _ => Adm.mul
  refine ⟨ℬ.op M M E, fun x => mem_right.2 fun k => 𝒜'.mem_polys.2 ?_, fun x m α s s0 s' s0' l => ?_⟩
  · have c : IsOper Adm _ := .jet .zero (Q.len t)
    have : (𝒜.oper κ κ fun _ p => p).left κ' ((𝒜'.cut κ' t).right κ (ℬ.op M M E x)) =
        (𝒜.oper κ κ fun _ p => p).left κ' ((𝒜'.oper κ' κ' fun _ p => p).right κ (ℬ.op M M E x)) := by
      refine (op .id c _).trans (.trans ?_ (op .id .id _).symm)
      rw [ℬ.op_op M M M (ent .id c) adm, ℬ.op_op M M M (ent .id .id) adm]
      congr 2; ext i u w; rw [mul, mul]; congr 1
      refine sum_congr rfl fun q _ => ?_
      obtain z | z := le_or_gt (Q.len t i) q
      · simp [weight_eq_zero (.inl z)]
      · rw [taylor_zero, cut_eq_self (by simpa using z)]
    ext j; simpa using congrFun this (k, j)
  · have p := IsOper.jet (τ := τ) (.adm α) (Q.len s); have q := IsOper.jet (τ := τ) (.adm α) (Q.len s')
    rw [map_sub, map_sub, sub_eq_zero]
    have ca := IsOper.jet (τ := τ) (.adm 0) (Q.len a); have cb := IsOper.jet (τ := τ) (.adm 0) (Q.len b)
    have e : (𝒜.cut κ a).left κ' ((𝒜'.cut κ' b).right κ x) = x := by
      ext; simp [𝒜'.mem_polys.1 ((mem_tens.1 m).2 _), 𝒜.mem_polys.1 ((mem_tens.1 m).1 _)]
    refine (op p q x).trans (.trans ?_ (op p q _).symm)
    · conv_lhs => rw [e.symm.trans (op ca cb x)]
      rw [ℬ.op_op M M M (ent p q) adm, ℬ.op_op M M M (ent p q) (ent ca cb)]
      congr 2; ext i u w; rw [mul, ← Matrix.mul_kronecker_mul, operMatrix_mul (p.linear i), operMatrix_mul (q.linear i)]
      have cut n j : (X ^ j %ₘ X ^ n : Qbar[X]) = if j < n then X ^ j else 0 := by
        split_ifs with c; exacts [cut_eq_self (by simpa), (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow _ (by omega))]
      simp only [Matrix.kroneckerMap_apply, operMatrix, Matrix.of_apply, taylor_zero, cut_cut_eq]
      simp only [cut, coeff_modByMonic_X_pow, lt_min_iff, Fin.is_lt, true_and]
      by_cases c : u.1 < Q.len s i; swap; · simp [c]
      by_cases c' : u.2 < Q.len s' i; swap; · simp [c']
      simp only [c, c', ↓reduceIte, sum_taylor _ _ _ (show u.1.1 + u.2 < Q.len t i by have := add s0 s0' l i; omega), ite_and]
      split_ifs <;> simp

end RankTwoForms.Integers.Orbits.Diagonal
