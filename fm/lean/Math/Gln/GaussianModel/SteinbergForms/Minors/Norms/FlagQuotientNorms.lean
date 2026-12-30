import Gln.GaussianModel.SteinbergForms.Minors.StandardChamber
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half Finset
open scoped NNReal MatrixGroups Matrix

variable [SteinbergRankThree.Datum] {m : ℕ}

variable (m) in
abbrev Row := Fin (m + 1) → ℚ_[ℓ]

structure IsNorm (C : ℝ≥0) (N : Row m → ℝ≥0) : Prop where
  add (a b) : N (a + b) ≤ N a ⊔ N b
  smul (c : ℚ_[ℓ]) (a) : N (c • a) = ‖c‖₊ * N a
  le (a) : N a ≤ C * ‖a‖₊
  ge (a) : ‖a‖₊ ≤ C * N a

def pivots (i : Fin (m + 1)) : Set (Row m) := {a | a i = 1 ∧ ∀ j < i, a j = 0}

def root (N : Row m → ℝ≥0) (i : Fin (m + 1)) : ℝ≥0 := ⨅ a : pivots i, N a

variable {C D : ℝ≥0} {N : Row m → ℝ≥0} {i : Fin (m + 1)} {a : Row m}

theorem single_mem_pivots (i : Fin (m + 1)) : Pi.single i 1 ∈ pivots i := ⟨by simp, fun _ l => by simp [l.ne]⟩

theorem ne_zero_of_pivots (h : a ∈ pivots i) : a ≠ 0 := by rintro rfl; simpa using h.1

theorem root_le (h : a ∈ pivots i) : root N i ≤ N a := ciInf_le' (fun a : pivots i => N a) ⟨a, h⟩

theorem exists_pivots (C) (i : Fin (m + 1)) : ∃ S : Finset (Row m), ↑S ⊆ pivots i ∧ ∀ N, IsNorm C N → ∃ a ∈ S, N a = root N i := by
  classical
  have k : IsClosed (pivots i) := by simp only [pivots, Set.ofPred_and, Set.ofPred_forall]; exact
    (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨S, s, n, cover⟩ := ((isCompact_closedBall (0 : Row m) (C * C : ℝ≥0)).inter_right k).finite_cover_balls (e := ((C * C + 1)⁻¹ : ℝ≥0)) (by positivity)
  have sub : ↑(insert (Pi.single i 1) n.toFinset) ⊆ pivots i := by simpa using Set.insert_subset (single_mem_pivots i) fun _ m => (s m).2
  refine ⟨_, sub, fun N h => ?_⟩
  obtain ⟨b, mem, min⟩ := exists_min_image (insert (Pi.single i 1) n.toFinset) N (by simp)
  have : Nonempty (pivots i) := ⟨b, sub mem⟩
  refine ⟨b, mem, le_antisymm (le_ciInf fun ⟨a, p⟩ => ?_) (root_le (sub mem))⟩
  have one : 1 ≤ C * N a := le_trans (by simpa [p.1] using nnnorm_le_pi_nnnorm a i) (h.ge a)
  have cancel {x} := le_of_mul_le_mul_left (b := x) (c := N a) (a0 := pos_of_mul_pos_left (one_pos.trans_le one) zero_le)
  obtain l | l := le_total ‖a‖₊ (C * C)
  · obtain ⟨c, m, d⟩ := Set.mem_iUnion₂.1 (cover ⟨mem_closedBall_zero_iff.2 l, p⟩)
    replace d : ‖c - a‖₊ < (C * C + 1)⁻¹ := mem_ball_iff_norm'.1 d
    grw [min c (by simp [m]), ← sub_add_cancel c a, h.add]
    exact max_le (cancel (by grw [h.le (c - a), d, ← one, ← mul_assoc]; exact mul_inv_le_one_of_le₀ (by simp) zero_le)) le_rfl
  · exact cancel (by grw [min _ (mem_insert_self ..), ← h.ge a, ← l, h.le]; simp [Pi.nnnorm_single])

namespace IsNorm
variable (h : IsNorm C N)
include h

theorem mono (l : C ≤ D) : IsNorm D N := ⟨h.1, h.2, fun _ => by grw [h.le, l], fun _ => by grw [h.ge, l]⟩

theorem sub (a b) : N (a - b) ≤ N a ⊔ N b := by simpa [h.smul, -neg_smul, neg_one_smul, sub_eq_add_neg] using (h.add a _).trans_eq (congrArg _ (h.smul (-1) b))

theorem sum {α : Type} {s : Finset α} {f : α → Row m} (l : ∀ a ∈ s, N (f a) ≤ D) : N (∑ a ∈ s, f a) ≤ D :=
  sum_induction f (N · ≤ D) (fun _ _ a b => (h.add ..).trans (max_le a b)) ((h.le 0).trans (by simp)) l

theorem pos (n : a ≠ 0) : 0 < N a := pos_of_mul_pos_right ((nnnorm_pos.2 n).trans_le (h.ge a)) zero_le

theorem exists_eq (i) : ∃ a ∈ pivots i, N a = root N i := let ⟨_, s, k⟩ := exists_pivots C i; (k N h).imp fun _ => .imp_left (@s _)

theorem root_pos (i) : 0 < root N i := let ⟨_, p, e⟩ := h.exists_eq i; e ▸ h.pos (ne_zero_of_pivots p)

theorem mul_root_le (z : ∀ j < i, a j = 0) : ‖a i‖₊ * root N i ≤ N a := by
  by_cases n : a i = 0
  · simp [n]
  grw [root_le (a := (a i)⁻¹ • a) ⟨by simp [n], by simp +contextual [z]⟩, ← h.smul, smul_inv_smul₀ n]

theorem exists_basis : ∃ E : SL(m + 1, ℚ_[ℓ]), (∀ i, N (E i) = root N i) ∧ ∀ c i, ‖c i‖₊ * root N i ≤ N (c ᵥ* E.1) := by
  choose E p e using h.exists_eq
  refine ⟨⟨.of E, by rw [Matrix.det_of_isUpperTriangular (by exact fun i => (p i).2)]; simp [(p _).1]⟩, e, fun c i => ?_⟩
  induction i using WellFoundedLT.induction with | _ i low => ?_
  have k (j) (l : j ≤ i) : (c ᵥ* Matrix.of E - ∑ k with k < i, c k • E k) j = if j = i then c i else 0 := by
    rw [Pi.sub_apply, Finset.sum_apply, sum_filter, Matrix.vecMul, dotProduct, ← sum_sub_distrib, Fintype.sum_eq_single i fun k n => ?_]
    · obtain rfl | l := l.eq_or_lt; exacts [by simp [(p j).1], by simp [l.ne, (p i).2 j l]]
    · obtain a | a := n.lt_or_gt; exacts [by simp [a], by simp [(p k).2 j (l.trans_lt a)]]
  have l := h.mul_root_le (i := i) fun j l => (k j l.le).trans (by simp [l.ne])
  simp only [k i le_rfl, ite_true] at l
  exact l.trans ((h.sub ..).trans (max_le le_rfl (h.sum fun j m => by rw [h.smul, e]; exact low j (by simpa using m))))

theorem exists_eq_mul (a) : ∃ (i : _) (c : ℚ_[ℓ]), N a = ‖c‖₊ * root N i := by
  obtain ⟨E, e, l⟩ := h.exists_basis
  obtain ⟨c, rfl⟩ : ∃ c, c ᵥ* E.1 = a := ⟨a ᵥ* (E⁻¹).1, by rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp⟩
  obtain ⟨i, k⟩ := Finite.exists_max fun i => ‖c i‖₊ * root N i
  exact ⟨i, c i, le_antisymm (Matrix.vecMul_eq_sum c E.1 ▸ h.sum fun j _ => by rw [h.smul, e]; exact k j) (l c i)⟩

theorem exists_perm_le (σ : SL(m + 1, ℚ_[ℓ])) {N'} (k : IsNorm D N') (e : ∀ a, N' a = N (a ᵥ* σ.1)) :
    ∃ (π : Equiv.Perm _) (c : Row m), ∏ i, root N i ≤ ∏ i, ‖c i‖₊ * root N i ∧ ∀ i, ‖c i‖₊ * root N i ≤ root N' (π i) := by
  obtain ⟨⟨E, -, l⟩, F, f, -⟩ := And.intro h.exists_basis k.exists_basis
  obtain ⟨A, a⟩ := mul_right_surjective E (F * σ)
  obtain ⟨π, -, p⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty univ_nonempty fun π : Equiv.Perm _ => π.sign • ∏ i, A (π i) i
  refine ⟨π, fun i => A (π i) i, ?_, fun i => (l (A (π i)) i).trans_eq (by rw [← f, e]; exact congr(N ($a (π i))))⟩
  rw [← Matrix.det_apply, A.2] at p
  rw [prod_mul_distrib]; exact le_mul_of_one_le_left zero_le (by simpa [← NNReal.coe_le_coe] using p)

theorem exists_perm (σ : SL(m + 1, ℚ_[ℓ])) {N'} (k : IsNorm D N') (e : ∀ a, N' a = N (a ᵥ* σ.1)) :
    ∃ π : Equiv.Perm _, ∀ i, ∃ c : ℚ_[ℓ], root N' (π i) = ‖c‖₊ * root N i := by
  obtain ⟨π, c, a, b⟩ := h.exists_perm_le σ k e
  obtain ⟨τ, d, p, q⟩ := k.exists_perm_le σ⁻¹ h fun a => by
    rw [e, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp
  refine ⟨π, fun i => ⟨c i, ((b i).eq_of_not_lt fun l => ?_).symm⟩⟩
  have pos := (prod_pos fun i _ => h.root_pos i).trans_le a
  refine (prod_lt_prod₀ (fun i m => pos_iff_ne_zero.2 (prod_ne_zero_iff.1 pos.ne' i m)) (fun i _ => b i) ⟨i, mem_univ i, l⟩).not_ge ?_
  grw [Equiv.prod_comp, p, ← a, ← Equiv.prod_comp τ (root N)]; exact prod_le_prod fun i _ => q i

end IsNorm
end SteinbergForms.Minors
