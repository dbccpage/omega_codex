import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Simplices.Panels
import Mathlib.LinearAlgebra.Matrix.Transvection

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Pointwise Matrix
open Function Set Filter Hs

variable [Datum]

namespace Vertex

variable {u v w : Vertex} {S : Set Vertex}

open Matrix in
theorem mem_subgroup_of_rotation_of_panel_stabiliser {H : Subgroup (GL (Fin 3) ℚ_[ℓ])} (r : rotationAt ℓ ∈ H)
    (h : ∀ k, corner k 0 = corner 1 0 → corner k 2 = corner 1 2 → k ∈ H) (g) : g ∈ H := by
  let M := H.toSubmonoid.map (Units.coeHom _)
  suffices g.1 ∈ M from let ⟨k, m, e⟩ := this; Units.ext e ▸ m
  have of {m n} (a : m ∈ M) (e : m = n) : n ∈ M := e ▸ a
  have int (m : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (k : ((∀ i j, ‖m i j‖ ≤ 1) ∧ ‖m.det‖ = 1) ∧ ‖m 0 2‖ < 1 ∧ ‖m 1 2‖ < 1) : m ∈ M :=
    have q := (mem_maximalAt (k := .mkOfDetNeZero m (norm_ne_zero_iff.1 (by simp [k.1.2])))).2 k.1
    ⟨_, h _ (by simp [corner_zero, (mem_maximalAt_iff_origin.1 q).1]) ((corner_two_iff q).2 k.2), rfl⟩
  have n := NeZero.ne (ℓ : ℚ_[ℓ])
  have ρ : !![0, 0, (ℓ : ℚ_[ℓ]); 1, 0, 0; 0, 1, 0] ∈ M := ⟨_, r, rfl⟩
  have ρ' : !![0, 1, 0; 0, 0, 1; (ℓ : ℚ_[ℓ])⁻¹, 0, 0] ∈ M :=
    ⟨_, H.inv_mem r, Units.inv_eq_of_mul_eq_one_right (by simp [val_rotationAt, one_fin_three, n])⟩
  clear_value M
  have σ := int !![0, 1, 0; 1, 0, 0; 0, 0, 1] (by simp [Fin.forall_fin_succ, det_fin_three])
  have τ : !![1, 0, 0; 0, 0, 1; 0, 1, 0] ∈ M := of (mul_mem (mul_mem ρ σ) ρ') (by simp [n])
  have s {m} (a : m ∈ M) := mul_mem (mul_mem σ a) σ
  have t {m} (a : m ∈ M) := mul_mem (mul_mem τ a) τ
  have p (k : ℤ) : !![(ℓ : ℚ_[ℓ]) ^ k, 0, 0; 0, 1, 0; 0, 0, 1] ∈ M := by
    induction k with
    | zero => exact of M.one_mem (by simp [one_fin_three])
    | succ k a => exact of (mul_mem a (mul_mem (mul_mem ρ τ) σ)) (by simp [zpow_add_one₀ n])
    | pred k a => exact of (mul_mem a (mul_mem (mul_mem σ τ) ρ')) (by simp [zpow_sub_one₀ n])
  have d {c : ℚ_[ℓ]} (z : c ≠ 0) : !![c, 0, 0; 0, 1, 0; 0, 0, 1] ∈ M := by
    obtain ⟨u, k, e, rfl⟩ : ∃ (u : ℚ_[ℓ]) (k : ℤ), ‖u‖ = 1 ∧ u * (ℓ : ℚ_[ℓ]) ^ k = c := ⟨_, c.valuation,
      by rw [norm_div, Padic.norm_p_zpow, ← Padic.norm_eq_zpow_neg_valuation z, div_self (by simpa)], div_mul_cancel₀ _ (zpow_ne_zero _ n)⟩
    exact of (mul_mem (int !![u, 0, 0; 0, 1, 0; 0, 0, 1] (by simp [Fin.forall_fin_succ, det_fin_three, e])) (p k)) (by simp)
  refine diagonal_transvection_induction_of_det_ne_zero (· ∈ M) _ g.det_ne_zero (fun D z => ?_) (fun ⟨i, j, k, c⟩ => ?_) fun _ _ _ _ => mul_mem
  · have d (i) : _ := d (Finset.prod_ne_zero_iff.1 (det_diagonal (d := D) ▸ z) i (by simp))
    exact of (mul_mem (mul_mem (d 0) (s (d 1))) (t (s (d 2)))) (by rw [eta_fin_three (diagonal D)]; simp)
  have a : !![1, 0, 0; c, 1, 0; 0, 0, 1] ∈ M := by
    rcases eq_or_ne c 0 with rfl | z
    · exact d one_ne_zero
    exact of (mul_mem (mul_mem (d (inv_ne_zero z)) (int !![1, 0, 0; 1, 1, 0; 0, 0, 1] (by simp [Fin.forall_fin_succ, det_fin_three]))) (d z))
      (by simp [z])
  rw [TransvectionStruct.toMatrix_mk, eta_fin_three (transvection i j c), transvection]
  fin_cases i <;> fin_cases j <;> simp at k ⊢
  exacts [by simpa using s a, by simpa using t (s a), a, by simpa using s (t (s a)), by simpa using t a, by simpa using s (t a)]

theorem gallery {p : Vertex → Vertex → Vertex → Prop} (a : ∀ u v w, p u v w → p v w u) (b : ∀ u v w, p u v w → p v u w)
    (c : ∀ u v w x, IsChamber u v w → IsChamber u v x → p u v w → p u v x) (h : IsChamber u v w) (k : p u v w) :
    ∀ u v w, IsChamber u v w → p u v w := by
  let P (s) := p (corner s 2) (corner s 0) (corner s 1)
  let H : Subgroup (GL (Fin 3) ℚ_[ℓ]) :=
    { carrier := {g | ∀ s, P (s * g) ↔ P s}
      one_mem' := by simp
      mul_mem' := fun a b s => by rw [← mul_assoc, b, a]
      inv_mem' := fun a s => by rw [← a, inv_mul_cancel_right] }
  have all : ∀ g, g ∈ H := by
    refine mem_subgroup_of_rotation_of_panel_stabiliser (fun s => ?_) fun k x y s => ?_
    · simp only [P, corner_rotation]; exact ⟨fun h => a _ _ _ (a _ _ _ h), a _ _ _⟩
    have i := (isChamber_corner s).rotate.rotate
    have j := (isChamber_corner (s * k)).rotate.rotate
    simp only [P, ← smul_corner s k, x, y, ← corner_eq_smul] at j ⊢
    exact ⟨c _ _ _ _ j i, c _ _ _ _ i j⟩
  have e {u v w} (h : IsChamber u v w) : p u v w ↔ P 1 := by
    obtain ⟨s, e⟩ | ⟨s, e⟩ := h.exists_corner <;> rw [← all s 1] <;> simp only [P, one_mul, e]
    exacts [⟨fun h => a _ _ _ (a _ _ _ h), a _ _ _⟩, ⟨fun h => b _ _ _ (a _ _ _ h), fun h => b _ _ _ (a _ _ _ h)⟩]
  exact fun _ _ _ i => (e i).2 ((e h).1 k)

theorem exists_common_orth {F : Finset Vertex} (h : ∀ u ∈ F, ∀ v ∈ F, spread u.pt v.pt ≤ ℓ) :
    ∃ γ : GL (Fin 3) ℚ_[ℓ], ∀ v ∈ F, (γ • pt v).Orth := by
  let Φ (γ) := ∏ v ∈ F, ‖logForm γ (pt v)‖₊
  let N (a) := ∏ v ∈ F, ‖(pt v).form a‖₊
  have B : BddAbove (range Φ) := ⟨∏ v ∈ F, canon (pt v), forall_mem_range.2 fun γ => by dsimp only [Φ]; gcongr; exact logForm_le ..⟩
  have pos : 0 < ⨆ γ, Φ γ := (Finset.prod_pos fun v _ => logForm_pos 1 _).trans_le (le_ciSup B 1)
  obtain ⟨γ, l⟩ := exists_lt_of_lt_ciSup (div_lt_self pos one_lt_ell)
  refine ⟨γ, fun v m a i => ?_⟩
  rw [nnnorm_vec_smul, nnnorm_form_smul, ← mul_div_assoc, div_le_div_iff_of_pos_right (factor_pos ..), ← nnnorm_smul, ← map_smul]
  by_contra! k
  have n : a i ≠ 0 := fun e => by simp [e] at k
  have d : (γ.1.updateRow i (a ᵥ* γ.1)).det = a i * γ.1.det := by rw [Matrix.vecMul_eq_sum, Matrix.det_updateRow_sum, smul_eq_mul]
  obtain ⟨δ, e⟩ : ∃ δ : GL (Fin 3) ℚ_[ℓ], δ.1 = γ.1.updateRow i (a ᵥ* γ.1) := ⟨.mkOfDetNeZero _ (d ▸ mul_ne_zero n γ.det_ne_zero), rfl⟩
  have z : a ᵥ* γ.1 ≠ 0 := by simpa [e] using row_ne_zero δ i
  have q : Φ δ * N (a ᵥ* γ.1) = Φ γ * N (a i • γ i) := by
    simp only [Φ, N, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [nnnorm_logForm, e, d, Fin.prod_univ_succAbove _ i, Matrix.updateRow_self, Matrix.updateRow_ne (Fin.succAbove_ne i _), map_smul,
      nnnorm_smul, nnnorm_mul]
    have : ‖(pt w).form (a ᵥ* γ.1)‖₊ ≠ 0 := by simpa
    field_simp
  generalize a ᵥ* γ.1 = b, a i • γ i = c at k q z
  have g : N b * ℓ ≤ N c := by
    simp only [N, ← Finset.prod_erase_mul _ _ m, mul_assoc]
    gcongr (∏ w ∈ _, ?_) * ?_ with w j
    swap; exact form_mul_ell_le k
    have := spread_le_iff.1 (h w (Finset.mem_of_mem_erase j) v m) b c
    grw [← form_mul_ell_le k] at this
    exact le_of_mul_le_mul_right (this.trans_eq (by ring)) (mul_pos (by simpa) ell_pos)
  replace q := q.ge
  grw [← g] at q
  rw [← mul_assoc, mul_right_comm] at q
  exact l.not_ge ((le_div_iff₀ ell_pos).2 ((le_of_mul_le_mul_right q (Finset.prod_pos fun _ _ => by simpa)).trans (le_ciSup B δ)))

theorem isSimplex_iff_spread : IsSimplex S ↔ ∀ u ∈ S, ∀ v ∈ S, spread u.pt v.pt ≤ ℓ := by
  refine ⟨fun ⟨s, l⟩ u a v b => ?_, fun h => ?_⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (l a) (l b)
    simpa using spread_le_of_mem_chamber (pt_corner_mem s i) (pt_corner_mem s j)
  obtain rfl | ⟨u, m⟩ := S.eq_empty_or_nonempty
  · exact ⟨1, empty_subset _⟩
  obtain ⟨R, k⟩ := exists_region (pt u)
  lift S to Finset Vertex using (finite_pt_mem (R + 1)).subset fun v n => mem_region_iff_height.2 <| by
    grw [height_le_spread (pt u), h u m v n, mem_region_iff_height.1 k, pow_succ']
  obtain ⟨γ, o⟩ := exists_common_orth h
  have p := Finset.card_pos.2 ⟨u, m⟩
  choose r e using fun i => IsAlgClosed.exists_pow_nat_eq (∏ v ∈ S, (γ • pt v).vec i) p
  have n (i) : r i ≠ 0 := ne_zero_pow p.ne' (by simp [e, Finset.prod_eq_zero_iff])
  obtain ⟨z, q, a, b, -⟩ := exists_orth 0 (n 0) (n 1)
  have e : ∀ i, ‖z.vec i‖₊ ^ S.card = ∏ v ∈ S, ‖(γ • pt v).vec i‖₊
    | 0 => by rw [a, ← nnnorm_pow, e, nnnorm_prod]
    | 1 => by rw [b, ← nnnorm_pow, e, nnnorm_prod]
    | 2 => by simp
  refine isSimplex_iff_hat.2 ⟨γ⁻¹ • z, fun v m => ?_⟩
  rw [hat_pos_iff, ← spread_smul γ, smul_inv_smul]
  have pos {y z : Hs} {i j} := mul_pos (vec_pos y i) (vec_pos z j)
  obtain ⟨⟨i, j⟩, l⟩ := Finite.exists_max fun (i, j) => ‖(γ • pt v).vec i‖₊ * ‖z.vec j‖₊ / (‖z.vec i‖₊ * ‖(γ • pt v).vec j‖₊)
  refine ((o v m).spread_le q fun i j => (div_le_iff₀ pos).1 (l (i, j))).trans_lt ((div_lt_iff₀ pos).2 (lt_of_pow_lt_pow_left₀ S.card (by simp) ?_))
  simp only [mul_pow, e]
  simp only [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_lt_prod₀ (fun _ _ => pos)
    (fun w n => by simpa using spread_le_iff.1 ((spread_smul γ ..).trans_le (h v m w n)) (Pi.single i 1) (Pi.single j 1))
    ⟨v, m, lt_mul_left pos one_lt_ell⟩

end Vertex
end SteinbergRankThree.Half
