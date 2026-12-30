import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.Rescaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.Digits

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix Finset
open GaussianFoundations.TestsBoundedBy (even odd)
open Rate.Seed (dim dim_mono dim_nonneg)
open scoped RightActions

variable {F K β : Type} [OpField F] [OpField K]

abbrev Idx := ℕ × ℕ × ℕ

variable (F K) in
structure Family where
  sec : Idx → AddSubgroup F
  one_mem (δ) : 1 ∈ sec δ
  mul_mem {δ ε s t} : s ∈ sec δ → t ∈ sec ε → t * s ∈ sec (δ + ε)
  T : Set Site
  subset : T ⊆ .range odd
  n : Idx → ℕ
  act (q r : Idx) : F → Matrix (Fin (n r)) (Fin (n q)) K
  add {q δ r s t} : q + δ = r → s ∈ sec δ → t ∈ sec δ → act q r (s + t) = act q r s + act q r t
  mul {q δ r ε p s t} : q + δ = r → r + ε = p → s ∈ sec δ → t ∈ sec ε → act r p t * act q r s = act q p (t * s)
  lies {q δ r s S} : q + δ = r → s ∈ sec δ → Lies S s → ∀ a b, Lies (T ∪ even '' S) (act q r s a b)

variable {q r δ ε top τ : Idx} {s t : F} {μ k : ℕ} {x y c : K}

namespace Family
variable (M : Family F K)

abbrev len (q : Idx) : ℝ := Mx.rk (M.act q q 1)

theorem lies_one (q a b) : Lies M.T (M.act q q 1 a b) := by simpa using M.lies (S := ∅) (add_zero q) (M.one_mem 0) (lying F _).one_mem a b

structure IsMap (P : Matrix (Fin (M.n r)) (Fin (M.n q)) K) : Prop where
  lies (a b) : Lies (M.T ∪ .range even) (P a b)
  left : M.act r r 1 * P = P
  right : P * M.act q q 1 = P

theorem isMap (e : q + δ = r) (m : s ∈ M.sec δ) : M.IsMap (M.act q r s) := ⟨by simpa using M.lies e m (Nominal.lies s),
  by simpa using M.mul e (add_zero r) m (M.one_mem 0), by simpa using M.mul (add_zero q) e (M.one_mem 0) m⟩

end Family

structure Box (M : Family F K) (top : Idx) (μ k : ℕ) where
  U : Set Site
  free : U ⊆ .range odd \ M.T
  Z : RescalingMatrices (Iic top) (fun q => M.act q q 1) M.T U μ k

namespace Box
variable {M : Family F K} (B : Box M top μ k) {P : Matrix (Fin (M.n r)) (Fin (M.n q)) K}

theorem apart (h : M.IsMap P) (l : Lies B.U c) (a b) : P a b ⫫ c := (h.lies a b).apart l <| Set.disjoint_right.2 fun _ m =>
  not_or.2 ⟨(B.free m).2, Set.disjoint_right.1 Grand.Variety.disjoint_halves (B.free m).1⟩

theorem ext (h : ∀ q ≤ top, ∀ m, B.Z.part q m (x * 1) = B.Z.part q m (y * 1)) : x = y := B.Z.ext (by simpa using h)

theorem part_of (a : q ≤ top) (b : r ≤ top) (h : M.IsMap P) (m) : B.Z.part r m (B.Z.of q r P * x) = P *ᵥ B.Z.part q m x := by
  rw [RescalingMatrices.part_mul, B.Z.part_of (mem_Iic.2 a) (mem_Iic.2 b) (B.apart h B.Z.lies_u) h.left, RescalingMatrices.part, mulVec_smul]

theorem part_other {p} (h : p ≠ r) (m) : B.Z.part p m (B.Z.of q r P * x) = 0 := by rw [RescalingMatrices.part_mul, B.Z.part_of_other h, smul_zero]

theorem part_add (m) : B.Z.part q m (x + y) = B.Z.part q m x + B.Z.part q m y := add_smul ..

theorem part_zero (m) : B.Z.part q m 0 = 0 := zero_smul ..

theorem part_left (l : Lies (M.T ∪ B.U)ᶜ c) (m) : B.Z.part q m (c * x) = c • B.Z.part q m x :=
  funext fun a => ((B.Z.lies_v q m a).1.apart l disjoint_compl_right).commute.left_comm x

theorem act_part (a : q ≤ top) (m) : M.act q q 1 *ᵥ B.Z.part q m x = B.Z.part q m x := by
  have e := congrArg (B.Z.part q m) B.Z.total
  have h := M.isMap (add_zero q) (M.one_mem 0)
  rw [RescalingMatrices.part_sum, sum_eq_single_of_mem q (mem_Iic.2 a) fun r _ n => by simp [RescalingMatrices.part_sum, B.Z.part_other n.symm], RescalingMatrices.part_sum] at e
  rw [← one_mul x, RescalingMatrices.part_mul, mulVec_smul, ← e]; simp [B.Z.part_same (mem_Iic.2 a), mulVec_left (B.apart h B.Z.lies_u), h.left]

def pr (q : Idx) : K := B.Z.of q q (M.act q q 1)

theorem part_pr_mul (a : q ≤ top) (m) : B.Z.part q m (B.pr r * x) = if q = r then B.Z.part q m x else 0 := by
  split_ifs with e
  exacts [by rw [← e, pr, B.part_of a a (M.isMap (add_zero q) (M.one_mem 0)), B.act_part a], B.part_other e m]

theorem norm_of (a : q ≤ top) (b : r ≤ top) (h : M.IsMap P) : (∑ q ≤ top, M.len q) * ‖B.Z.of q r P‖ = Mx.rk P :=
  B.Z.norm_of (mem_Iic.2 a) (mem_Iic.2 b) (B.apart h B.Z.lies_u) h.left h.right

theorem part_sum_pr_mul (f : Idx → ℤ) (a : q ≤ top) (m) : B.Z.part q m ((∑ r ≤ top, B.pr r * f r) * x) = f q • B.Z.part q m x := by
  simp only [sum_mul, RescalingMatrices.part_sum, mul_assoc, B.part_pr_mul a, sum_ite_eq, mem_Iic, a, ite_true, B.part_left (intCast_mem (lying K _) _), Int.cast_smul_eq_zsmul]

def fn : (Idx → ℤ) →+* K := .mk' ⟨⟨fun f => ∑ r ≤ top, B.pr r * f r, B.ext fun q a m => by rw [B.part_sum_pr_mul _ a]; simp⟩,
  fun f g => B.ext fun q a m => by simp only [mul_assoc (Finset.sum ..), B.part_sum_pr_mul _ a]; exact mul_smul ..⟩ (by simp [mul_add, sum_add_distrib])

theorem part_fn (f) (a : q ≤ top) (m) : B.Z.part q m (B.fn f * x) = f q • B.Z.part q m x := B.part_sum_pr_mul f a m

theorem lies_of {S} (l : ∀ a b, Lies (M.T ∪ S) (P a b)) : Lies (M.T ∪ B.U ∪ S) (B.Z.of q r P) := by
  change ∑ m, ∑ a, B.Z.w r m a * ∑ b, P a b * B.Z.v q m b ∈ lying K _
  exact sum_mem fun m _ => sum_mem fun a _ => mul_mem ((B.Z.lies_v r m a).2.mono Set.subset_union_left) <| sum_mem fun b _ =>
    mul_mem ((l a b).mono (Set.union_subset_union_left _ Set.subset_union_left)) ((B.Z.lies_v q m b).1.mono Set.subset_union_left)

theorem lies_fn (f) : Lies (M.T ∪ B.U) (B.fn f) := (lying K _).sum_mem fun q _ =>
  mul_mem (by simpa using! B.lies_of (S := ∅) (by simpa using M.lies_one q)) (intCast_mem ..)

def shift (δ : Idx) (P : ∀ q, Matrix (Fin (M.n (q + δ))) (Fin (M.n q)) K) : K := ∑ q ∈ Iic top with q + δ ≤ top, B.Z.of q (q + δ) (P q)

theorem part_shift {P : ∀ q, Matrix (Fin (M.n (q + δ))) (Fin (M.n q)) K} (h : ∀ q, M.IsMap (P q)) (l : q + δ ≤ top) (m) : B.Z.part (q + δ) m (B.shift δ P * x) = P q *ᵥ B.Z.part q m x := by
  have a := le_self_add.trans l
  rw [shift, sum_mul, RescalingMatrices.part_sum, sum_eq_single_of_mem q (by simp [a, l]) fun r _ n => B.part_other (by simpa using n.symm) m, B.part_of a l (h q)]

theorem part_shift_zero {P} (n : ∀ q, q + δ ≠ r) (m) : B.Z.part r m (B.shift δ P * x) = 0 := by simp [shift, sum_mul, RescalingMatrices.part_sum, B.part_other (n _).symm]

theorem le_norm_shift {P : ∀ q, Matrix (Fin (M.n (q + δ))) (Fin (M.n q)) K} (h : ∀ q, M.IsMap (P q)) (l : τ + δ ≤ top) :
    ∑ q ≤ τ, Mx.rk (P q) ≤ (∑ q ≤ top, M.len q) * ‖B.shift δ P‖ := by
  have up {q} (m : q ∈ Iic τ) : q + δ ≤ top := (add_le_add (mem_Iic.1 m) le_rfl).trans l
  have e q r : B.pr r * B.Z.of q (q + δ) (P q) = if q + δ = r then B.Z.of q (q + δ) (P q) else 0 := B.ext fun p a m => by
    rw [mul_assoc, B.part_pr_mul a]
    split_ifs with u v v
    exacts [rfl, by rw [B.part_other (u ▸ Ne.symm v), zero_mul, part_zero], (B.part_other (v ▸ u) m).symm, by rw [zero_mul, part_zero]]
  rw [← sum_congr rfl fun q m => B.norm_of (le_self_add.trans (up m)) (up m) (h q), ← mul_sum]
  simp only [← dim_range]
  refine mul_le_mul_of_nonneg_left (sum_dim_le _ (fun q => left K (B.pr (q + δ))) ?_ (by rintro q - _ ⟨x, rfl⟩; simp [← mul_assoc, e])
    (by rintro q - r - n _ ⟨x, rfl⟩; simp [← mul_assoc, e, n])) (sum_nonneg fun _ _ => Mx.rk_nonneg _)
  rintro q k _ ⟨x, rfl⟩
  refine ⟨B.pr q * x, B.ext fun r a m => ?_⟩
  change B.Z.part r m (B.shift δ P * (_ * x) * 1) = B.Z.part r m (B.Z.of _ _ _ * x * 1)
  rw [mul_one, mul_one]
  by_cases! n : ∀ p, p + δ ≠ r
  · rw [B.part_shift_zero n, B.part_other (n q).symm]
  obtain ⟨p, rfl⟩ := n
  rw [B.part_shift h a, B.part_pr_mul (le_self_add.trans a)]
  split_ifs with u
  exacts [by rw [← u, B.part_of (le_self_add.trans a) a (h p)], by rw [B.part_other (by simpa using u), mulVec_zero]]

def op (δ : Idx) (s : F) : K := B.shift δ fun q => M.act q (q + δ) s

theorem part_op (h : s ∈ M.sec δ) (e : q + δ = r) (l : r ≤ top) (m) : B.Z.part r m (B.op δ s * x) = M.act q r s *ᵥ B.Z.part q m x := by
  subst e; exact B.part_shift (fun _ => M.isMap rfl h) l m

theorem eq_shift {P : ∀ q, Matrix (Fin (M.n (q + δ))) (Fin (M.n q)) K} (h : ∀ q, M.IsMap (P q)) (a : ∀ q, q + δ ≤ top → ∀ m, B.Z.part (q + δ) m (x * 1) = P q *ᵥ B.Z.part q m 1)
    (z : ∀ r ≤ top, (∀ q, q + δ ≠ r) → ∀ m, B.Z.part r m (x * 1) = 0) : x = B.shift δ P := B.ext fun r l m => by
  by_cases! n : ∀ p, p + δ ≠ r
  · rw [B.part_shift_zero n, z r l n]
  obtain ⟨p, rfl⟩ := n
  rw [B.part_shift h l, a p l]

theorem op_add (a : s ∈ M.sec δ) (b : t ∈ M.sec δ) : B.op δ s + B.op δ t = B.op δ (s + t) := B.eq_shift (fun _ => M.isMap rfl (add_mem a b))
  (fun q l m => by rw [add_mul, part_add, B.part_op a rfl l, B.part_op b rfl l, M.add rfl a b, add_mulVec])
  fun r _ n m => by simp only [add_mul, part_add, op, B.part_shift_zero n, add_zero]

theorem op_mul {γ} (a : s ∈ M.sec δ) (b : t ∈ M.sec ε) (e : δ + ε = γ) : B.op ε t * B.op δ s = B.op γ (t * s) := by
  subst e
  refine B.eq_shift (fun _ => M.isMap rfl (M.mul_mem a b)) (fun q l m => ?_) fun r l n m => ?_
  · rw [mul_assoc, B.part_op b (add_assoc ..) l, B.part_op a rfl (le_trans (by simp) l), mulVec_mulVec, M.mul rfl (add_assoc ..) a b]
  rw [mul_assoc]
  by_cases! k : ∀ p, p + ε ≠ r
  · exact B.part_shift_zero k m
  obtain ⟨p, rfl⟩ := k
  rw [B.part_op b rfl l, op, B.part_shift_zero fun q e => n q (by rw [← add_assoc, e]), mulVec_zero]

theorem op_const (a : s ∈ M.sec 0) (l : Lies (M.T ∪ B.U)ᶜ c) (e : ∀ q, M.act q q s = c • M.act q q 1) : B.op 0 s = c := B.ext fun q k m => by
  rw [B.part_op a (add_zero q) k, e, smul_mulVec, B.act_part k, B.part_left l]

theorem op_one : B.op 0 1 = 1 := B.op_const (M.one_mem 0) (lying K _).one_mem (by simp)

theorem fn_op (f) (a : s ∈ M.sec δ) : B.fn f * B.op δ s = B.op δ s * B.fn fun q => f (q + δ) := B.ext fun r l m => by
  rw [mul_assoc, mul_assoc, B.part_fn _ l]
  by_cases! n : ∀ p, p + δ ≠ r
  · simp only [op, B.part_shift_zero n, smul_zero]
  obtain ⟨p, rfl⟩ := n
  rw [B.part_op a rfl l, B.part_op a rfl l, B.part_fn _ (le_self_add.trans l), mulVec_smul]

theorem lies_op {S} (a : s ∈ M.sec δ) (l : Lies S s) : Lies (M.T ∪ B.U ∪ even '' S) (B.op δ s) := (lying K _).sum_mem fun _ _ => B.lies_of (M.lies rfl a l)

variable (τ) (E : Fin μ × Iic τ → K)

def push (δ : Idx) (l : Fin k) : K →ₗ[Kᵐᵒᵖ] Fin (M.n (τ + δ)) → K where
  toFun x := ∑ b, E b • B.Z.γ l • (M.act (b.2 + δ) (τ + δ) 1 *ᵥ B.Z.part (b.2 + δ) b.1 x)
  map_add' _ _ := by simp only [part_add, mulVec_add, smul_add, sum_add_distrib]
  map_smul' c x := by
    simp only [smul_sum, MulOpposite.smul_eq_mul_unop, RescalingMatrices.part_mul, mulVec_smul]
    exact sum_congr rfl fun _ _ => by ext; simp [mul_assoc]

variable {τ E}

theorem isMap_push (b : Iic τ) (δ) : M.IsMap (M.act (b + δ) (τ + δ) 1) :=
  let ⟨_, e⟩ := exists_add_of_le (add_le_add (mem_Iic.1 b.2) (le_refl δ)); M.isMap e.symm (M.one_mem _)

theorem push_op (o : ∀ b, Lies (M.T ∪ .range even)ᶜ (E b)) {γ} (a : s ∈ M.sec ε) (e : δ + ε = γ) (le : τ + γ ≤ top) (l) :
    B.push τ E γ l (B.op ε s * x) = M.act (τ + δ) (τ + γ) s *ᵥ B.push τ E δ l x := by
  have e' q : q + δ + ε = q + γ := by rw [add_assoc, e]
  have h := M.isMap (e' τ) a
  refine (sum_congr rfl fun b _ => ?_).trans (mulVec_sum ..).symm
  obtain ⟨c, k⟩ := exists_add_of_le (mem_Iic.1 b.2.2)
  have k δ : b.2 + δ + c = τ + δ := by rw [add_right_comm, ← k]
  rw [mulVec_left fun _ _ => (h.lies ..).apart (o b) disjoint_compl_right, mulVec_left (B.apart h (B.Z.lies_γ l).1), B.part_op a (e' _) (le_self_add.trans ((k γ).trans_le le)),
    mulVec_mulVec, mulVec_mulVec, M.mul (e' _) (k _) a (M.one_mem c), M.mul (k _) (e' _) (M.one_mem c) a, one_mul, mul_one]

theorem push_left (o : Lies (M.T ∪ B.U)ᶜ c) (δ l) : B.push τ E δ l (c * x) = B.push τ (E · * c) δ l x := sum_congr rfl fun b _ => by
  rw [B.part_left o, mulVec_left fun i j => ?_]
  · simp only [smul_smul, mul_assoc, (((B.Z.lies_γ l).1.mono Set.subset_union_right).apart o disjoint_compl_right).commute.eq]
  obtain ⟨_, e⟩ := exists_add_of_le (add_le_add (mem_Iic.1 b.2.2) (le_refl δ))
  exact ((M.lies (S := ∅) e.symm (M.one_mem _) (lying F _).one_mem i j).mono (by simp)).apart o disjoint_compl_right

theorem push_comm (o : Lies (M.T ∪ B.U)ᶜ c) (h : ∀ b, Commute (E b) c) (δ l) : B.push τ E δ l (c * x) = c • B.push τ E δ l x :=
  (B.push_left o δ l).trans ((sum_congr rfl fun b _ => by rw [← mul_smul c, ← (h b).eq]).trans smul_sum.symm)

theorem push_fn {f : Idx → ℤ} (le : τ + δ ≤ top) (h : ∀ b ≤ τ, f (b + δ) = 1) (l) : B.push τ E δ l (B.fn f * x) = B.push τ E δ l x := sum_congr rfl fun b _ => by
  rw [B.part_fn _ ((add_le_add (mem_Iic.1 b.2.2) le_rfl).trans le), h _ (mem_Iic.1 b.2.2), one_smul]

theorem mem_push (le : τ + δ ≤ top) (b v) : E b • (M.act (b.2 + δ) (τ + δ) 1 *ᵥ v) ∈ ⨆ l, (B.push τ E δ l).range := by
  convert Submodule.sum_mem_iSup fun l => LinearMap.mem_range_self (B.push τ E δ l) (B.Z.w (b.2 + δ) b.1 ⬝ᵥ B.Z.δ l • v)
  have h := isMap_push (M := M) b.2 δ
  have mem := mem_Iic.2 ((add_le_add (mem_Iic.1 b.2.2) le_rfl).trans le)
  rw [← one_smul K (_ *ᵥ v), ← B.Z.spans, sum_smul, smul_sum]
  refine sum_congr rfl fun l _ => ((Fintype.sum_eq_single b fun ⟨m, q⟩ n => ?_).trans ?_).symm
  · by_cases e : q = b.2
    · subst e; simp [B.Z.part_same mem, show m ≠ b.1 from fun e => n (by rw [e])]
    · simp [B.Z.part_other (show q + δ ≠ b.2 + δ by simpa using e)]
  rw [B.Z.part_same mem, ite_eq_left rfl, mulVec_left (B.apart h B.Z.lies_u), mulVec_mulVec, h.right, mulVec_left (B.apart h (B.Z.lies_γ l).2), mul_smul, mul_smul]

end Box
end FormsAsCovers.Summit.Transport.Seeds
