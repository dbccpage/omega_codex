import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TameLines
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Tiling

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {V : Type} [MulAction Γ V] {M : Mesh P Γ V} {f e : V → V → V → ℝ} {u v : V}

theorem Mesh.IsCochain.sum_eq (h : M.IsCochain f) (k : M.IsCochain e) {N : Finset V} {β : V → V → ℝ} (symm : ∀ a b, β a b = β b a)
    (unit : ∀ n ∈ M.units, ∀ a, ∑ b ∈ N, n b * β a b = 0)
    (meet : ∀ a ∈ N, ∀ b ∈ N, β a b ≠ 0 → ∃ z, 0 < M.hat u z ∧ 0 < M.hat v z ∧ 0 < M.hat a z ∧ 0 < M.hat b z) :
    ∑ a ∈ N, ∑ b ∈ N, f u a b * e u a b * β a b = ∑ a ∈ N, ∑ b ∈ N, f v a b * e v a b * β a b := by
  let G a := f u v a • e u a + e u v a • f v a
  have zero : ∑ a ∈ N, ∑ b ∈ N, G a b * β a b = 0 := Finset.sum_eq_zero fun a m => by
    obtain ⟨l, s, e⟩ : G a ∈ M.affine {z | 0 < M.hat u z ∧ 0 < M.hat v z ∧ 0 < M.hat a z} :=
      add_mem (Submodule.smul_mem _ _ (affine_congr (k.affine u a) (fun _ h => ⟨h.1, h.2.2⟩) (by simp)))
        (Submodule.smul_mem _ _ (affine_congr (h.affine v a) (fun _ h => h.2) (by simp)))
    trans ∑ b ∈ N, l b * β a b
    · exact Finset.sum_congr rfl fun b n => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun o => let ⟨z, p, q, r, s⟩ := meet a m b n o; e z ⟨p, q, r⟩ b s)
    clear e
    induction s using Submodule.span_induction with
    | mem _ s => obtain ⟨n, s, rfl⟩ := s; exact unit n s a
    | zero => simp
    | add _ _ _ _ x y => simp [add_mul, Finset.sum_add_distrib, x, y]
    | smul _ _ _ x => simp [mul_assoc, ← Finset.mul_sum, x]
  trans ∑ a ∈ N, ∑ b ∈ N, (f v a b * e v a b - G a b - G b a) * β a b
  · refine Finset.sum_congr rfl fun a m => Finset.sum_congr rfl fun b n => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun o => ?_)
    obtain ⟨z, p, q, r, s⟩ := meet a m b n o
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.swap v a b, k.swap u a b]
    linear_combination e u a b * h.cocycle p q r s + f v a b * k.cocycle p q r s
  · simp only [sub_mul, Finset.sum_sub_distrib, zero, sub_zero, sub_eq_self]; rw [Finset.sum_comm]; simpa only [symm] using zero

namespace Tiling

variable {T : Tiling Γ H V} {g : H} {z : P}

theorem IsColouring.hat_col (c : T.IsColouring M) (p : 0 < M.hat u z) (a : v ∈ M.star u) (g) : T.hat M (T.col g v) g z = M.hat v z := by
  classical
  rw [← M.interp_single]; exact M.interp_congr fun w q => by simp only [(c g u).eq_iff (M.mem_star.2 ⟨z, p, q⟩) a]

theorem IsColouring.sum_eq (c : T.IsColouring M) (h : M.IsCochain f) (k : M.IsCochain e) {β : Fin T.n → Fin T.n → ℝ} (symm : ∀ a b, β a b = β b a)
    (unit : ∀ (N : Finset V) (n : V → ℤ), ∀ l ∈ unitLogs P, (∀ z, 0 < M.hat u z → 0 < M.hat v z → ∑ b ∈ N, n b * T.hat M (T.col g b) g z = l z) →
      ∀ a, ∑ b ∈ N, n b * β a (T.col g b) = 0)
    (apart : ∀ a b, (∀ z, 0 < M.hat u z → 0 < M.hat v z → T.hat M a g z ⊓ T.hat M b g z = 0) → β a b = 0) :
    ∑ a ∈ M.star u, ∑ b ∈ M.star u, f u a b * e u a b * β (T.col g a) (T.col g b) =
      ∑ a ∈ M.star v, ∑ b ∈ M.star v, f v a b * e v a b * β (T.col g a) (T.col g b) := by
  classical
  let N := M.star u ∩ M.star v
  have mem {z a} (p : 0 < M.hat u z) (q : 0 < M.hat v z) (r : 0 < M.hat a z) : a ∈ N := Finset.mem_inter.2 ⟨M.mem_star.2 ⟨z, p, r⟩, M.mem_star.2 ⟨z, q, r⟩⟩
  have meet {w} (o : w = u ∨ w = v) {a b} (x : a ∈ M.star w) (y : b ∈ M.star w) (n : β (T.col g a) (T.col g b) ≠ 0) :
      ∃ z, 0 < M.hat u z ∧ 0 < M.hat v z ∧ 0 < M.hat a z ∧ 0 < M.hat b z := by
    contrapose! n
    refine apart _ _ fun z p q => ?_
    have r : 0 < M.hat w z := by rcases o with rfl | rfl <;> assumption
    rw [c.hat_col r x, c.hat_col r y]; have := n z p q; have := M.nonneg a z; have := M.nonneg b z; grind
  have cut w (o : w = u ∨ w = v) : ∑ a ∈ N, ∑ b ∈ N, f w a b * e w a b * β (T.col g a) (T.col g b) =
      ∑ a ∈ M.star w, ∑ b ∈ M.star w, f w a b * e w a b * β (T.col g a) (T.col g b) := by
    have s : N ⊆ M.star w := by rcases o with rfl | rfl <;> simp [N]
    simp only [← Finset.sum_product']
    refine Finset.sum_subset (Finset.product_subset_product s s) fun x m n => mul_eq_zero_of_right _ (by_contra fun k => n ?_)
    rw [Finset.mem_product] at m ⊢
    obtain ⟨z, p, q, r, s⟩ := meet o m.1 m.2 k
    exact ⟨mem p q r, mem p q s⟩
  rw [← cut u (.inl rfl), ← cut v (.inr rfl)]
  refine h.sum_eq k (fun _ _ => symm ..) (fun n m _ => unit N n _ m (fun z p q => ?_) _) fun a x b y =>
    meet (.inl rfl) (Finset.inter_subset_left x) (Finset.inter_subset_left y)
  rw [M.interp_eq fun _ _ => mem p q]; exact Finset.sum_congr rfl fun b m => by rw [c.hat_col p (Finset.inter_subset_left m)]

variable (T M) [IsLamination P Γ H]

def Refines (p : Polarisation P Γ) (T' : Tiling Γ H V) : Prop := ∀ g u v, M.Adj u v → ∀ F : (Fin T.n → ℝ) → ℝ,
  IsVertical Γ (fun g z => F (T.hat M · g z)) → ∀ l ∈ unitLogs P, (∀ z, 0 < M.hat u z → 0 < M.hat v z → F (T.hat M · g z) = l z) →
    (vert Γ fun g z => F (T.hat M · g z)).TrivialOn p {x | 0 < T'.hat M (T'.col g u) x.1 x.2 ∧ 0 < T'.hat M (T'.col g v) x.1 x.2}

variable {T M} in
theorem IsColouring.exists_refines (c : T.IsColouring M) (p : Polarisation P Γ) : ∃ T' : Tiling Γ H V, T'.IsColouring M ∧ T.Refines M p T' := by
  lamination_instances P Γ H
  choose R r using M.bounded
  obtain ⟨S, k, h⟩ := M.exists_colouring fun v => (fine_trivialOn H p (R v)).and ((M.star v).eventually_all.2 fun w _ => (T.step w).fine)
  have refines {g w g' w'} (e : S.col g w = S.col g' w') : T.col g w = T.col g' w' := by
    obtain ⟨γ, m, x⟩ := S.col_eq.1 e
    obtain ⟨δ, n, y⟩ := (S.col_eq (g := g') (w := w')).1 rfl
    rw [← T.col_smul γ, ← T.col_smul δ g', x, y, (h _).2 _ (by simp) _ m _ n]
  refine ⟨S, k, fun g u v a F t l i e => ?_⟩
  obtain ⟨γ, m, x⟩ := (S.col_eq (g := g) (w := u)).1 rfl
  obtain ⟨triv, same⟩ := x ▸ h (S.col g u)
  refine (triv _ (tame_vert ..) _ (comp_mem_unitLogs i (LeafAction.isFn γ⁻¹))).of_orbit fun ⟨g', z⟩ ⟨b, d⟩ => ?_
  obtain ⟨u', b, p⟩ := (S.hat_pos M).1 b
  obtain ⟨v', d, q⟩ := (S.hat_pos M).1 d
  obtain ⟨δ, n, y⟩ := x ▸ S.col_eq.1 b
  rw [← M.hat_smul δ] at p q; rw [y] at p
  replace same {w} (q : 0 < M.hat w (δ • z)) := same w (M.mem_star.2 ⟨_, p, q⟩) _ m _ n
  rw [c (γ • g) (γ • u) (M.mem_star.2 ⟨_, p, q⟩) (M.mem_star.2 (M.adj_smul.2 a)) (by simpa [same q] using refines d)] at q
  refine ⟨δ, n, r _ _ p, ?_⟩
  rw [log_vert t]
  refine (congrArg F (funext fun c => ?_)).trans (e _ (by simpa [← M.hat_smul γ u]) (by simpa [← M.hat_smul γ v]))
  rw [← (T.isVertical M c).smul γ g, smul_inv_smul]; exact M.interp_congr fun w q => by rw [same q]; rfl

end Tiling

end SteinbergRankThree.Bundles
