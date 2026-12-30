import Gln.GaussianModel.SteinbergForms.Definite.Cells.StableSubspacePairing
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

noncomputable section

namespace SteinbergForms.Definite.Cells

open Polynomial Finset
open scoped MatrixGroups Matrix

variable [Base] {x : SL(n, ℚ_[ℓ])} {A B : Lat} {a : Vec} {f : ℚ_[ℓ][X]}

theorem isUnit_of_aeval {b : Mat ℚ_[ℓ]} (d : f ∣ b.charpoly) (h : IsUnit (aeval b f)) : IsUnit f := by
  rw [isUnit_iff_degree_eq_zero]
  by_contra z
  let K := AlgebraicClosure ℚ_[ℓ]
  obtain ⟨r, e⟩ := IsAlgClosed.exists_root (f.map (algebraMap _ K)) (by rwa [degree_map])
  have p : r ∈ spectrum K (b.map (algebraMap _ K)) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by rw [Matrix.charpoly_map]; exact e.dvd (Polynomial.map_dvd _ d))
  refine (spectrum.zero_mem_iff K).1 (spectrum.subset_polynomial_aeval _ _ ⟨r, p, e⟩) ?_
  have := h.map (Algebra.ofId ℚ_[ℓ] K).mapMatrix
  rw [← aeval_algHom_apply] at this
  rwa [aeval_map_algebraMap]

theorem exists_proper (sep : x.1.charpoly.Separable) (red : ¬Irreducible x.1.charpoly) : ∃ W, IsProper W ∧ ∀ y, Commute y x → move y W = W := by
  obtain ⟨f, g, p, q, e⟩ := (irreducible_or_factor (not_isUnit_of_natDegree_pos x.1.charpoly (by simp))).resolve_left red
  let W : Lat := (aeval x.1 f).vecMulLinear.ker.restrictScalars _
  have mem {a} : a ∈ W ↔ a ᵥ* aeval x.1 f = 0 := Iff.rfl
  refine ⟨W, ⟨by simp +contextual [mem, Matrix.smul_vecMul], ?_, fun t => q ?_⟩, fun y c => SetLike.ext fun a => ?_⟩
  · obtain ⟨a, z, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (show (aeval x.1 f).det = 0 by
      simpa [Matrix.isUnit_iff_isUnit_det] using mt (isUnit_of_aeval ⟨g, e⟩) p)
    exact W.ne_bot_iff.2 ⟨a, h, z⟩
  · have z : aeval x.1 f = 0 := Matrix.ext fun i j => by simpa using congrFun (mem.1 (t.ge (x := Pi.single i 1) trivial)) j
    obtain ⟨u, v, c⟩ := (e ▸ sep).isCoprime
    exact isUnit_of_aeval (Dvd.intro_left f e.symm) (.of_mul_eq_one_right (aeval x.1 v) (by simpa [z] using congrArg (aeval x.1) c))
  · have k : Commute y.1 (aeval x.1 f) := Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ_[ℓ] _) (congrArg Subtype.val c.eq)
    rw [mem_move, mem, mem, Matrix.vecMul_vecMul, k.eq, ← Matrix.vecMul_vecMul]
    exact ⟨Matrix.eq_zero_of_vecMul_eq_zero (by simp), by simp +contextual only [Matrix.zero_vecMul, implies_true]⟩

theorem norm_coeff_le (h : Irreducible f) (monic : f.Monic) (e : ‖f.coeff 0‖ = 1) (i) : ‖f.coeff i‖ ≤ 1 := by
  have := Fact.mk h
  have := monic.finite_adjoinRoot
  have s := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[ℓ] _ (AdjoinRoot.root f)
  rw [spectralNorm, AdjoinRoot.minpoly_root h.ne_zero, monic.leadingCoeff, inv_one, C_1, mul_one, e, Real.one_rpow] at s
  exact (spectralValue_le_one_iff monic).1 s.le i

theorem IsFull.inf (p : IsFull A) (q : IsFull B) : IsFull (A ⊓ B) := by
  obtain ⟨j, h⟩ := p.exists_le q
  refine (p.shift (-max j 0)).between p (le_inf (shift_le (by omega) A) ?_) inf_le_left
  exact ((shift _).monotone h).trans ((shift_shift ..).trans_le (shift_le (by omega) B))

variable (h : Irreducible x.1.charpoly)
include h

theorem exists_stable : ∃ A, IsFull A ∧ move x A = A := by
  let A := (range n).inf' (by simp) fun i => move (x ^ i) (std 0)
  have mem {a} : a ∈ A ↔ ∀ i < n, a ᵥ* x.1 ^ i ∈ std 0 := by simp only [A, inf'_eq_inf, Submodule.mem_finsetInf, mem_move, mem_range, Matrix.SpecialLinearGroup.coe_pow]
  have full : IsFull A := inf'_induction _ _ (fun _ p _ => p.inf) fun _ _ => isFull_move ..
  have le : A ≤ move x A := fun a p => mem_move.2 <| mem.2 fun i lt => by
    rw [Matrix.vecMul_vecMul, ← pow_succ']
    obtain e | lt := (Nat.add_one_le_of_lt lt).eq_or_lt
    swap; exact mem.1 p _ lt
    have c := x.1.aeval_self_charpoly
    rw [aeval_eq_sum_range, sum_range_succ, x.1.charpoly_monic.coeff_natDegree, one_smul, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at c
    rw [e, eq_neg_of_add_eq_zero_right c, Matrix.vecMul_neg, Matrix.vecMul_sum]
    refine neg_mem (sum_mem fun i q => ?_)
    rw [Matrix.vecMul_smul]
    exact smul_mem (norm_coeff_le h x.1.charpoly_monic (by simpa using (congrArg norm x.1.det_eq_sign_charpoly_coeff).symm) i) (mem.1 p i (mem_range.1 q))
  clear_value A
  obtain ⟨k, y, rfl⟩ := id full
  exact ⟨_, full, (le.eq_of_not_lt fun c => by simpa using full.deg_lt (move_move x y _ ▸ isFull_move ..) c).symm⟩

theorem det_rows (z : a ≠ 0) : (Matrix.of fun i : Fin n => a ᵥ* x.1 ^ i.1).det ≠ 0 := fun e => by
  obtain ⟨v, ne, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
  let g := (degreeLTEquiv ℚ_[ℓ] n).symm v
  have k : a ᵥ* aeval x.1 g.1 = 0 := by
    rw [← e, Matrix.vecMul_eq_sum v, show g.1 = ∑ i : Fin n, monomial i.1 (v i) from rfl, map_sum, Matrix.vecMul_sum]
    exact sum_congr rfl fun i _ => by rw [aeval_monomial, ← Algebra.smul_def, Matrix.vecMul_smul]; rfl
  obtain ⟨p, q, c⟩ := h.coprime_iff_not_dvd.2 <| not_dvd_of_degree_lt (q := g.1) (by simpa [g] using ne) <| by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact mem_degreeLT.1 g.2
  have := congr(a ᵥ* aeval x.1 $c)
  rw [mul_comm q, map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, ← Matrix.vecMul_vecMul, k] at this
  simp [z.symm] at this

theorem exists_bound : ∃ k, ∀ A, move x A = A → ∀ a ∈ (std 0 \ std (-n) : Set Vec), a ∈ A → std k ≤ A := by
  let R (a : Vec) : Mat ℚ_[ℓ] := .of fun i => a ᵥ* x.1 ^ i.1
  have c : Continuous R := continuous_pi fun _ => continuous_id.matrix_vecMul continuous_const
  have d {a} (p : a ∉ std (-n)) : (R a).det ≠ 0 := det_rows h fun e => p (by simp [e])
  obtain ⟨C, le⟩ := (((isCompact_std 0).diff (isOpen_std (-n))).prod (isCompact_std 0)).exists_bound_of_continuousOn (f := fun a => a.2 ᵥ* (R a.1)⁻¹) fun a p =>
    ((continuous_fst.matrix_vecMul continuous_snd).continuousAt.comp (continuousAt_snd.prodMk ((continuousAt_matrix_inv _
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (d p.1.2))).comp (c.comp continuous_fst).continuousAt))).continuousWithinAt
  obtain ⟨j, lt⟩ := pow_unbounded_of_one_lt C one_lt
  refine ⟨-(n * j), fun A e a p q => (shift j).le_iff_le.1 fun b s => ?_⟩
  rw [shift_std, neg_add_cancel] at s
  have r (i : ℕ) : a ᵥ* x.1 ^ i ∈ A := by
    induction i with
    | zero => simpa
    | succ i p => rwa [pow_succ, ← Matrix.vecMul_vecMul, ← mem_move, e]
  rw [mem_shift, ← Matrix.vecMul_one b, ← Matrix.nonsing_inv_mul _ (d p.2).isUnit, ← Matrix.vecMul_vecMul, Matrix.vecMul_eq_sum _ (R a), Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [smul_smul]
  refine smul_mem ?_ (r i)
  rw [norm_mul, Padic.norm_p_zpow, zpow_neg, zpow_natCast]
  exact inv_mul_le_one_of_le₀ ((norm_le_pi_norm _ i).trans ((le (a, b) ⟨p, s⟩).trans lt.le)) (by positivity)

omit h in
theorem finite_between (j k : ℤ) : (Set.Icc (std j) (std k)).Finite := by
  obtain ⟨T, c⟩ := (isCompact_std k).elim_finite_subcover (fun t : Vec => (· - t) ⁻¹' std j) (fun t => (isOpen_std j).preimage (continuous_sub_right t))
    fun a _ => Set.mem_iUnion.2 ⟨a, by simp⟩
  have le {A B : Lat} (p : A ∈ Set.Icc (std j) (std k)) (q : std j ≤ B) (e : (T ∩ A : Set Vec) = ↑T ∩ ↑B) : A ≤ B := fun a r => by
    obtain ⟨t, u, v⟩ := Set.mem_iUnion₂.1 (c (p.2 r))
    exact (B.sub_mem_iff_left (e.le ⟨u, (A.sub_mem_iff_right r).1 (p.1 v)⟩).2).1 (q v)
  exact .of_injOn (f := fun A : Lat => (T ∩ A : Set Vec)) (fun _ _ => Set.inter_subset_left) (fun _ p _ q e => (le p q.1 e).antisymm (le q p.1 e.symm)) T.finite_toSet.powerset

theorem finite_fixed : (fixed x).Finite := by
  obtain ⟨k, b⟩ := exists_bound h
  have le {σ τ} (p : σ ∈ fixed x) (q : IsCell τ) (e : Set.Icc (std k) (std 0) ∩ σ = Set.Icc (std k) (std 0) ∩ τ) : σ ⊆ τ := fun A r => by
    have f := p.1.full r
    obtain ⟨i, s⟩ := f.exists_le (isFull_std 0)
    obtain ⟨j, u, v⟩ := Int.exists_greatest_of_bdd (P := (shift · A ≤ std 0)) ⟨-deg A / n, fun j s => Int.le_ediv_of_mul_le n_pos <| by
      linarith [(f.shift j).deg_le (isFull_std 0) s, f.deg_shift j, deg_std 0]⟩ ⟨-i, by simpa using (shift (-i)).monotone s⟩
    obtain ⟨a, s, t⟩ := SetLike.not_le_iff_exists.1 fun s : shift j A ≤ std (-n) => (lt_add_one j).not_ge <| v _ <| by
      simpa only [shift_shift, shift_std, mul_one, neg_add_cancel] using (shift 1).monotone s
    exact q.shift_iff.1 (e.le ⟨⟨b _ (p.2 _ (p.1.shift_mem r j)) a ⟨u s, t⟩ s, u⟩, p.1.shift_mem r j⟩).2
  exact .of_injOn (f := (Set.Icc (std k) (std 0) ∩ ·)) (fun _ _ => Set.inter_subset_left) (fun _ p _ q e => (le p q.1 e).antisymm (le q p.1 e.symm)) (finite_between k 0).powerset

end SteinbergForms.Definite.Cells
