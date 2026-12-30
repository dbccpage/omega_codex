import Gln.GaussianModel.RankTwo.Leaf.Heights.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Diagonal

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset Polynomial
open GaussianFoundations.Motives (Qbar)
open Integers.Jensen (diagCoeff diagCoeff_eq_zero sum_diagCoeff)
open scoped Kronecker TensorProduct

theorem sum_remainder (y : Qbar[X]) (x : Qbar) (e e' a b u v : ℕ) {j q : ℕ} (l : j < q) :
    ∑ k ∈ range q, ((C (diagCoeff (e' + e) j k : Qbar) * (X ^ a * y ^ (j - k))) %ₘ (X - C x) ^ e).coeff u * (X ^ (b + k) %ₘ (X - C (y.eval x)) ^ e').coeff v =
      (X ^ a %ₘ (X - C x) ^ e).coeff u * (X ^ (b + j) %ₘ (X - C (y.eval x)) ^ e').coeff v := by
  let A := AdjoinRoot ((X - C x) ^ e) ⊗[Qbar] AdjoinRoot ((X - C (y.eval x)) ^ e')
  obtain ⟨B, _, _, f, g, φ, f0, g0, val⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra Qbar B) (f g : Qbar[X] →ₐ[Qbar] B) (φ : B →ₗ[Qbar] Qbar),
      f ((X - C x) ^ e) = 0 ∧ g ((X - C (y.eval x)) ^ e') = 0 ∧
      ∀ p q, (p %ₘ (X - C x) ^ e).coeff u * (q %ₘ (X - C (y.eval x)) ^ e').coeff v = φ (f p * g q) :=
    let φ (x : Qbar) (e u : ℕ) := lcoeff Qbar u ∘ₗ AdjoinRoot.modByMonicHom ((monic_X_sub_C x).pow e)
    ⟨A, inferInstance, inferInstance, Algebra.TensorProduct.includeLeft.comp (AdjoinRoot.mkₐ _), Algebra.TensorProduct.includeRight.comp (AdjoinRoot.mkₐ _),
      LinearMap.mul' Qbar Qbar ∘ₗ TensorProduct.map (φ _ _ u) (φ _ _ v), by simp [-map_pow], by simp [-map_pow], by simp [φ, A]⟩
  have nil : f (C (y.eval x) - y) ^ e = 0 := by
    obtain ⟨r, h⟩ := (X_sub_C_dvd_sub_C_eval (p := y) (a := x)).neg_right
    rw [← neg_sub, h, ← map_pow, mul_pow, map_mul, f0, zero_mul]
  have := (Commute.all _ _).add_pow_add_eq_zero_of_pow_eq_zero ((map_pow ..).symm.trans g0) nil
  rw [map_sub, map_sub, ← algebraMap_eq, f.commutes, g.commutes, sub_add_sub_cancel] at this
  simp only [val, ← map_sum]; congr 1
  simp only [pow_add, map_mul, map_pow, ← sum_diagCoeff (pow_eq_zero_of_le (Nat.sub_le ..) this) l, mul_sum, map_intCast]
  exact sum_congr rfl fun _ _ => by ring

theorem sum_operMatrix {T : Qbar[X] → Qbar[X]} (h : IsLinearMap Qbar T) {n} {p : Qbar[X]} (l : p.natDegree < n) (u) :
    ∑ k : Fin n, (T (X ^ k.1)).coeff u * p.coeff k = (T p).coeff u := by
  conv_rhs => rw [p.as_sum_range' n l, Finset.sum_range, ← h.mk'_apply, map_sum]
  simp [← smul_X_eq_monomial, mul_comm]

variable {τ : Scale} {L : Lin} {Q : Width τ} {κ μ : Type} [Finite κ] [Finite μ] {P P' : Acts Q Adm L}

def Twice (P P' : Acts Q Adm L) : Prop := ∃ (ℬ : Acts (Q.mul Q) Adm L) (e : ∀ i, Fin (Q.mul Q i) ≃ Fin (Q i) × Fin (Q i)), ∀ a, Entries Adm a →
  (ℬ.act fun i => (a i ⊗ₖ 1).submatrix (e i) (e i)) = P.act a ∧ (ℬ.act fun i => (1 ⊗ₖ a i).submatrix (e i) (e i)) = P'.act a

theorem Polys.twice_perm [Tensor L] (P : Polys τ L) {g : Equiv.Perm Site} (d : Disjoint P.sites (g '' P.sites)) : Twice P.toActs (P.map (perm g).toHom) := by
  obtain ⟨g', ℬ, d', -, h⟩ := P.twice
  obtain ⟨k, f, f'⟩ := Site.exists_glue₂ P.countable (P.countable.image g') 1 (g * g'⁻¹) d' (by simpa [Set.image_image] using d)
  refine ⟨ℬ.map (perm k).toHom, fun _ => finProdFinEquiv.symm, fun a e => ⟨(congrArg (perm k).toHom.onMap (h a e).1).trans ?_,
    (congrArg (perm k).toHom.onMap (h a e).2).trans ?_⟩⟩ <;> apply Lin.Map.graph_injective
  · simpa using On.fixed (P.on e) f
  · simpa [perm_mul] using On.congr (P.on e) (g := k * g') (h := g) (by simpa using Set.forall_mem_image.1 f')

namespace Twice

theorem symm : Twice P P' → Twice P' P | ⟨ℬ, e, h⟩ => ⟨ℬ, fun i => (e i).trans (.prodComm ..), fun a m => by
  rw [← (h a m).1, ← (h a m).2]; constructor <;> congr 1 <;> ext <;> exact mul_comm ..⟩

variable (h : Twice P P') [Q.Linear]
include h

variable (κ μ) in
theorem exists_space : ∃ (ℬ : Acts (Q.mul Q) Adm L) (A : Space (Q.mul Q) (fun i => Fin (Nat.card κ * Q i) × Fin (Nat.card μ * Q i)) (κ × μ)),
    ∀ {S T}, IsOper Adm S → IsOper Adm T → ∀ x,
      (P.oper κ κ S).left μ ((P'.oper μ μ T).right κ x) =
        ℬ.op A A (fun i => operMatrix (Nat.card κ * Q ·) (Nat.card κ * Q ·) S i ⊗ₖ operMatrix (Nat.card μ * Q ·) (Nat.card μ * Q ·) T i) x := by
  classical
  obtain ⟨ℬ, e, h⟩ := h
  cases nonempty_fintype κ; cases nonempty_fintype μ
  have mul {a b} (m : Entries Adm a) (n : Entries Adm b) : (ℬ.act fun i => (a i ⊗ₖ b i).submatrix (e i) (e i)) = P.act a * P'.act b := by
    rw [← (h a m).1, ← (h b n).2, ← ℬ.act_mul ((m.kronecker (P' := Adm) .one fun _ _ => RingClosed.mul).submatrix ..)
      (((Entries.one (P := Adm)).kronecker n fun _ _ => RingClosed.mul).submatrix ..)]
    simp [← Matrix.mul_kronecker_mul]
  unfold Acts.oper
  generalize Space.monomials Q κ = A, Space.monomials Q μ = B
  refine ⟨ℬ, ⟨fun i p => (((A.emb i p.1).1, (B.emb i p.2).1), (e i).symm ((A.emb i p.1).2, (B.emb i p.2).2)), (A.inj.and B.inj).mono fun i h p q e =>
    Prod.ext (h.1 (by simp_all [Prod.ext_iff])) (h.2 (by simp_all [Prod.ext_iff]))⟩, fun s t x => funext fun p => ?_⟩
  simp only [Lin.Map.left_apply, Lin.Map.right_apply, Acts.op_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_fn, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun m _ => (congr($(mul (s.block.part A A p.1 k) (t.block.part B B p.2 m)) (fun _ => x (k, m)) ())).symm.trans ?_
  refine congrArg (ℬ.act · _ ()) ?_; ext i u v
  simp only [Space.part, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, sum_mul_sum, Fintype.sum_prod_type, ite_zero_mul_ite_zero]
  congr! 5
  simp only [Prod.ext_iff, Equiv.eq_symm_apply]; tauto

theorem tens_le [Ranked L] (a c : Qbar) {V b r ε ε' : ℝ} (V0 : 0 ≤ V) (b0 : 0 ≤ b) (r0 : 0 ≤ r) (e0 : 0 ≤ ε) (e0' : 0 ≤ ε') (fit : V + r ≤ Nat.card κ)
    (s : Finset Qbar) : (P.polys κ V).tens (P'.polys μ (b + r)) ≤ (P.polys κ (V + r)).tens (P'.polys μ (b + (ε' + ε))) ⊔
      s.inf fun x => (P.rem κ (Q.root x ε)).ker.left μ ⊔ (P'.rem μ (Q.root (a * x + c) ε')).ker.right κ := by
  obtain ⟨ℬ, A, op⟩ := h.exists_space κ μ
  have ent {S T : τ → _} (s : IsOper Adm S) (t : IsOper Adm T) := (s.block (Q := Q) (c := Nat.card κ) (k := fun i => Nat.card κ * Q i)).kronecker
    (P'' := Adm) (t.block (Q := Q) (c := Nat.card μ) (k := fun i => Nat.card μ * Q i)) fun _ _ => RingClosed.mul
  let f i (m n k : ℕ) : Qbar[X] := C (diagCoeff (Q.len ε' i + Q.len ε i) (n - Q.len b i) k : Qbar) * (X ^ m * (C a * X + C c) ^ (n - Q.len b i - k))
  let M (S T : τ → Qbar[X] → Qbar[X]) i : Matrix (Fin (Nat.card κ * Q i) × Fin (Nat.card μ * Q i)) (Fin (Nat.card κ * Q i) × Fin (Nat.card μ * Q i)) Qbar :=
    .of fun p q => if q.1 < Q.len V i ∧ q.2 < Q.len b i + Q.len r i then
      ∑ k ∈ range (q.2 - Q.len b i + 1), (S i (f i q.1 q.2 k)).coeff p.1 * (T i (X ^ (min q.2.1 (Q.len b i) + k))).coeff p.2 else 0
  have deg i m n k : (f i m n k).natDegree ≤ m + (n - Q.len b i) := (natDegree_C_mul_le ..).trans
    (natDegree_mul_le_of_le (natDegree_X_pow_le _) ((natDegree_pow_le_of_le _ natDegree_linear_le).trans (by omega)))
  have adm : Entries Adm (M (fun _ p => p) fun _ p => p) := by
    refine .of_fun (fun i (p : ℕ × ℕ × ℕ × ℕ) => if p.1 < Q.len V i ∧ p.2.1 < Q.len b i + Q.len r i then
      ∑ k ∈ range (p.2.1 - Q.len b i + 1), (f i p.1 p.2.1 k).coeff p.2.2.1 * (X ^ (min p.2.1 (Q.len b i) + k) : Qbar[X]).coeff p.2.2.2 else 0)
      (fun _ _ => True) (.of_forall fun i p q => ⟨(q.1, q.2, p.1, p.2), trivial, rfl⟩) fun p _ => SumClosed.ite (fun l => ?_) fun _ => SumClosed.zero
    have short {n : τ → ℕ} (e : ∀ i, n i ≤ (p i).2.1) : Short n := ((Q.short_len b).add (Q.short_len r)).mono (l.mono fun i l => (e i).trans l.2.le)
    have := (IsPoly.sum (R := Adm) (f := fun i k => f i (p i).1 (p i).2.1 k * C ((X ^ (min (p i).2.1 (Q.len b i) + k) : Qbar[X]).coeff (p i).2.2.2))
      (short fun i => Nat.sub_le _ (Q.len b i)) fun k s => .mul (.mul (.const ?_) (.mul (.X_pow ((Q.short_len V).mono (l.mono fun _ l => l.1.le)))
        (.pow (add_mem (mul_mem (by simp) (by simp)) (by simp)) (short (by omega))))) (.const ((IsPoly.X_pow ((short (by simp)).add s)).coeffs _))).coeffs
      fun i => (p i).2.2.1
    · simpa only [finsetSum_coeff, coeff_mul_C] using this
    · have := (IsPoly.sum (R := Adm) (f := fun i j => C (if j < Q.len ε' i + Q.len ε i then 1 else 0 : Qbar) *
        ((((p i).2.1 - Q.len b i).choose j : Qbar[X]) * (j.choose (k i) : Qbar[X]) * (-1) ^ (k i + j))) ((Q.short_len ε').add (Q.short_len ε)) fun j t =>
        .mul (.const (SumClosed.ite (fun _ => RingClosed.one) fun _ => SumClosed.zero))
          (.mul (.mul (.choose (short (by simp)) _) (.choose t _)) (.pow (neg_mem (one_mem _)) (s.add t)))).coeffs fun _ => 0
      simp +contextual only [sum_range_succ, lt_irrefl, mem_range.1, ite_true, ite_false] at this
      simpa [diagCoeff, coeff_zero_eq_eval_zero, eval_finsetSum] using this
  have comp {S T} (s : IsOper Adm S) (t : IsOper Adm T) x :
      (P.oper κ κ S).left μ ((P'.oper μ μ T).right κ (ℬ.op A A (M (fun _ p => p) fun _ p => p) x)) = ℬ.op A A (M S T) x := by
    rw [op s t, ℬ.op_op _ _ _ (ent s t) adm]
    congr 2; ext i p q
    simp only [M, Matrix.mul_apply, Matrix.of_apply]
    split_ifs with l; swap; simp
    simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k m => ?_
    have : Q.len V i + Q.len r i ≤ Nat.card κ * Q i := Nat.cast_le (α := ℝ).1 (by
      push_cast; grw [Width.len, Width.len, Nat.floor_le (by positivity), Nat.floor_le (by positivity), ← add_mul, fit])
    rw [← sum_operMatrix (s.linear i) (n := Nat.card κ * Q i) ((deg ..).trans_lt (by omega)),
      ← sum_operMatrix (t.linear i) (n := Nat.card μ * Q i) (by rw [natDegree_X_pow]; rw [mem_range] at m; omega), sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  have rat := Q.ratio_add (Q.ratio_len b0) (Q.ratio_add (Q.ratio_len e0') (Q.ratio_len e0))
  intro x m
  refine Lin.Sub.mem_sup.2 ⟨ℬ.op A A (M (fun _ p => p) fun _ p => p) x, ?_, _, mem_finsetInf.2 fun y _ => ?_, add_sub_cancel ..⟩
  · have cut n (p : Qbar[X]) (l : p.natDegree < n) := cut_eq_self (degree_le_natDegree.trans_lt (Nat.cast_lt.2 l))
    have e₁ : M (fun i p => p %ₘ X ^ (Q.len V i + Q.len r i)) (fun _ p => p) = M (fun _ p => p) fun _ p => p := by
      ext i p q
      exact ite_congr rfl (fun l => sum_congr rfl fun k _ => by dsimp only; rw [cut _ _ ((deg ..).trans_lt (by omega))]) fun _ => rfl
    have e₂ : M (fun _ p => p) (fun i p => p %ₘ X ^ (Q.len b i + (Q.len ε' i + Q.len ε i))) = M (fun _ p => p) fun _ p => p := by
      ext i p q
      refine if_congr .rfl (sum_congr rfl fun k _ => ?_) rfl
      obtain l | l := le_or_gt (Q.len ε' i + Q.len ε i) k
      · simp [f, diagCoeff_eq_zero (.inl l)]
      · dsimp only; rw [cut _ _ (by rw [natDegree_X_pow]; omega)]
    have c₁ := e₁ ▸ comp (.cut _) .id x
    have c₂ := e₂ ▸ comp .id (.cut _) x
    simp only [mem_tens, Acts.mem_polys, ← P.rem_X_pow (Q.ratio_add (Q.ratio_len V0) (Q.ratio_len r0)), ← P'.rem_X_pow rat, Acts.rem]
    exact ⟨fun k => funext fun i => by simpa using congrFun c₁ (i, k), fun i => funext fun k => by simpa using congrFun c₂ (i, k)⟩
  · have q := IsMonic.root (Q := Q) (.adm y) e0
    have q' := IsMonic.root (Q := Q) (.adm (a * y + c)) e0'
    have fix : (P.rem κ fun i => X ^ Q.len V i).left μ ((P'.rem μ fun i => X ^ (Q.len b i + Q.len r i)).right κ x) = x := by
      simp only [mem_tens, Acts.mem_polys] at m
      simp [← P.cut_eq, P'.rem_X_pow (Q.ratio_add (Q.ratio_len b0) (Q.ratio_len r0)), m.1, m.2]
    have zero : (P.rem κ (Q.root y ε)).left μ ((P'.rem μ (Q.root (a * y + c) ε')).right κ (x - ℬ.op A A (M (fun _ p => p) fun _ p => p) x)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      conv_lhs => rw [← fix]
      unfold Acts.rem
      rw [comp q.rem q'.rem, op q.rem q'.rem, op (.cut _) (.cut _), ℬ.op_op _ _ _ (ent q.rem q'.rem) (ent (.cut _) (.cut _))]
      congr 2; ext i p n
      rw [Matrix.mul_apply, sum_eq_single_of_mem n (mem_univ _) fun k _ e => by
        simp only [Ne, Prod.ext_iff, Fin.ext_iff, not_and_or] at e; rcases e with e | e <;> simp [operMatrix, coeff_modByMonic_X_pow, e]]
      have := sum_remainder (C a * X + C c) y (Q.len ε i) (Q.len ε' i) n.1 (min n.2.1 (Q.len b i)) p.1 p.2 (Nat.lt_succ_self (n.2 - Q.len b i))
      rw [show min n.2.1 (Q.len b i) + (n.2 - Q.len b i) = n.2 by omega, show eval y (C a * X + C c) = a * y + c by simp] at this
      simp only [M, f, Matrix.of_apply, Width.root, this]
      simp [operMatrix, coeff_modByMonic_X_pow, ← ite_and, and_comm]
    generalize x - _ = x at zero
    refine Lin.Sub.mem_sup.2 ⟨(P'.rem μ (Q.root (a * y + c) ε')).right κ x, ?_, _, ?_, add_sub_cancel ..⟩
    · rwa [← Lin.Map.preimage_left, left_bot, Lin.Map.mem_preimage]
    · rw [← Lin.Map.preimage_right, right_bot, Lin.Map.mem_preimage, map_sub]
      simp [P'.rem_rem q' q' (by simp)]

end Twice
end RankTwoForms.Leaf
