import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.ColumnModules
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Integers
import Gln.GaussianModel.MaassForms.AdicConstants.SmithNormalForm
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.ProperSpace

noncomputable section

namespace SteinbergRankThree.Half.Coef
open Matrix

theorem exists_basis_dvd {R n : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype n] (N : Submodule R (n → R)) :
    ∃ (b : Module.Basis n R (n → R)) (d : n → R), ∀ x, x ∈ N ↔ ∀ u, d u ∣ b.repr x u := by
  obtain ⟨k, s⟩ := N.smithNormalForm (Pi.basisFun R n)
  refine ⟨s.bM, Function.extend s.f s.a 0, fun x => ⟨fun h u => ?_, fun h => s.bM.sum_repr x ▸ sum_mem fun u _ => ?_⟩⟩
  · obtain ⟨j, rfl⟩ | m := em (u ∈ Set.range s.f)
    · rw [s.f.injective.extend_apply, s.repr_apply_embedding_eq_repr_smul ⟨x, h⟩, map_smul]; simp
    · simp [s.repr_eq_zero_of_notMem_range ⟨x, h⟩ m]
  · obtain ⟨c, e⟩ := h u
    obtain ⟨j, rfl⟩ | m := em (u ∈ Set.range s.f)
    · rw [e, s.f.injective.extend_apply, mul_comm, mul_smul, ← s.snf]; exact N.smul_mem _ (s.bN j).2
    · simp [e, Function.extend_apply' _ _ _ m]

variable [Datum] {𝕜 : Coef} {m n : Type} [Fintype n] {M : Submodule 𝕜.int (n → Cl)} {r δ : Cl}

theorem exists_smith (a : Matrix m n Cl) (Z : Submodule 𝕜.int (m → Cl)) :
    ∃ (y : Matrix m n Cl) (d : n → 𝕜.int), 𝕜.columns y = 𝕜.columns a ∧ ∀ x : n → 𝕜.int, (y *ᵥ fun u => x u) ∈ Z ↔ ∀ u, d u ∣ x u := by
  let f := Fintype.linearCombination 𝕜.int a.col
  obtain ⟨b, d, h⟩ := exists_basis_dvd (Z.comap f)
  refine ⟨(of (f ∘ b))ᵀ, d, ?_, fun x => ?_⟩
  · change Submodule.span _ (.range (f ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Fintype.range_linearCombination]; rfl
  · have := h (∑ u, x u • b u)
    rw [b.repr_sum_self, Submodule.mem_comap] at this
    rw [← this, ← sum_smul_col]; simp only [map_sum, map_smul]; rfl

theorem columns_inf [DecidableEq n] {y : Matrix m n Cl} {d : n → 𝕜.int} {Z : Submodule 𝕜.int (m → Cl)}
    (h : ∀ x : n → 𝕜.int, (y *ᵥ fun u => x u) ∈ Z ↔ ∀ u, d u ∣ x u) : 𝕜.columns (y * diagonal fun u => (d u : Cl)) = 𝕜.columns y ⊓ Z := by
  have e (x : n → 𝕜.int) : ((y * diagonal fun u => (d u : Cl)) *ᵥ fun u => x u) = y *ᵥ fun u => (d * x) u := by
    rw [← mulVec_mulVec]; congr 1; ext; simp [mulVec_diagonal]
  refine (le_inf (columns_mul_le (.diagonal fun u => (d u).2)) fun v k => ?_).antisymm fun v k => ?_
  · obtain ⟨x, i, rfl⟩ := mem_columns.1 k
    exact e (fun u => ⟨_, i u⟩) ▸ (h _).2 fun _ => dvd_mul_right ..
  · obtain ⟨x, i, rfl⟩ := mem_columns.1 k.1
    choose c k using (h fun u => ⟨_, i u⟩).1 k.2
    exact mem_columns.2 ⟨_, fun u => (c u).2, (e c).trans (by simp only [Pi.mul_apply, ← k])⟩

theorem exists_columns (h : M ≤ 𝕜.cube n r) (k : r ∈ 𝕜) : ∃ a : Matrix n n Cl, 𝕜.columns a = M := by
  classical
  obtain ⟨y, d, e, s⟩ := exists_smith (r • 1 : Matrix n n Cl) M
  exact ⟨_, (columns_inf s).trans (by rwa [e, columns_smul_one k, inf_eq_right])⟩

theorem exists_inverse [DecidableEq n] {a : Matrix n n Cl} (h : 𝕜.cube n δ ≤ 𝕜.columns a) (k : δ ∈ 𝕜) (z : δ ≠ 0) :
    ∃ b : Matrix n n Cl, 𝕜.columns b ≤ 𝕜.cube n δ⁻¹ ∧ a * b = 1 := by
  obtain ⟨c, i, e⟩ := columns_le_columns.1 ((columns_smul_one k).trans_le h)
  exact ⟨δ⁻¹ • c, (columns_le_cube' (inv_mem k) (inv_ne_zero z)).2 (by simpa [z]), by simp [e, z]⟩

theorem entries_inverse_mul [DecidableEq n] {a b : Matrix n n Cl} {c : Matrix n m Cl} (e : a * b = 1) (h : 𝕜.columns c ≤ 𝕜.columns a) :
    Entries 𝕜.int (b * c) := by
  obtain ⟨c, i, rfl⟩ := columns_le_columns.1 h
  rwa [← Matrix.mul_assoc, mul_eq_one_comm.1 e, Matrix.one_mul]

theorem exists_threshold [Fintype m] {a : Matrix m n Cl} (h : Entries 𝕜 a) :
    ∃ c : Matrix n m Cl, Entries 𝕜.int c ∧ Entries 𝕜.int (c * a) ∧ Entries 𝕜.int (a * c) ∧ Entries 𝕜.int (a - a * c * a) := by
  classical
  obtain ⟨a, rfl⟩ : ∃ b : Matrix m n 𝕜.field, b.map (algebraMap 𝕜.field Cl) = a := ⟨of fun u v => ⟨_, h u v⟩, rfl⟩
  obtain ⟨-, P, h, -⟩ := Maass.Adic.exists_pivots (LinearMap.range (fromRows (1 : Matrix n n 𝕜.field) a).mulVecLin)
  obtain ⟨p, b, q, r, rfl⟩ : ∃ p b q r, fromBlocks p b q r = P := ⟨_, _, _, _, fromBlocks_toBlocks P⟩
  have one : p + b * a = 1 := ext_iff_mulVec.2 fun x => funext fun u => by
    simpa [fromBlocks_mulVec, add_mulVec, -mulVec_mulVec, ← mulVec_mulVec] using congrFun (h.fix _ ⟨x, rfl⟩) (.inl u)
  have low : a * p = q := ext_iff_mulVec.2 fun x => by
    obtain ⟨y, k⟩ := h.mem (Sum.elim x 0)
    simp [fromBlocks_mulVec, Sum.elim_eq_iff] at k; rw [← mulVec_mulVec, ← k.1, k.2]
  have low' : a * b = r := ext_iff_mulVec.2 fun x => by
    obtain ⟨y, k⟩ := h.mem (Sum.elim 0 x)
    simp [fromBlocks_mulVec, Sum.elim_eq_iff] at k; rw [← mulVec_mulVec, ← k.1, k.2]
  have i (u v) : (fromBlocks p b q r u v).1 ∈ 𝕜.int := ⟨Subtype.prop _, h.norm_le u v⟩
  refine ⟨b.map (algebraMap 𝕜.field Cl), fun u v => i (.inl u) (.inr v), ?_⟩
  simp only [← Matrix.map_mul]
  rw [Matrix.mul_assoc, eq_sub_of_add_eq' one, Matrix.mul_sub, low, low']
  simp only [Matrix.map_sub _ (map_sub _), Matrix.mul_one, sub_sub_cancel, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨.sub .one fun u v => i (.inl u) (.inl v), fun u v => i (.inr u) (.inr v), fun u v => i (.inr u) (.inl v)⟩

theorem isCompact_le (𝕜 : Coef) (r : ℝ) : IsCompact {c : Cl | c ∈ 𝕜 ∧ ‖c‖ ≤ r} := by
  let V := 𝕜.field.toSubmodule
  have : FiniteDimensional ℚ_[ℓ] V := 𝕜.finite
  have := FiniteDimensional.proper ℚ_[ℓ] V
  convert (isCompact_closedBall (0 : V) r).image continuous_subtype_val
  exact Set.ext fun c => ⟨fun h => ⟨⟨c, h.1⟩, mem_closedBall_zero_iff.2 h.2, rfl⟩, fun ⟨c, h, e⟩ => e ▸ ⟨c.2, mem_closedBall_zero_iff.1 h⟩⟩

theorem isCompact_columns (𝕜 : Coef) (a : Matrix m n Cl) : IsCompact (𝕜.columns a : Set (m → Cl)) := by
  convert (isCompact_pi_infinite fun _ : n => 𝕜.isCompact_le 1).image (f := (a *ᵥ ·)) (by fun_prop)
  exact Set.ext fun _ => mem_columns

theorem exists_factors [DecidableEq n] (k : ∀ v ∈ M, ∀ u, v u ∈ 𝕜) (o : 𝕜.cube n δ ≤ M) (hδ : δ ∈ 𝕜) (hr : r ∈ 𝕜) (z : δ ≠ 0) (l : ‖δ‖ ≤ ‖r‖) :
    ∃ y t w : Matrix n n Cl, 𝕜.columns y = M ⊓ 𝕜.cube n r ∧ (∀ v ∈ M, ∀ u, ‖(t *ᵥ v) u‖ ≤ 1) ∧ 𝕜.columns t ≤ 𝕜.cube n δ⁻¹ ∧
      𝕜.columns w ≤ 𝕜.cube n r⁻¹ ∧ y * (t + w) = 1 := by
  have z' : r ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 z).trans_le l)
  obtain ⟨y, e⟩ := exists_columns (inf_le_right (a := M)) hr
  obtain ⟨T, b, one⟩ := exists_inverse (e ▸ le_inf o (cube_mono l) : _ ≤ 𝕜.columns y) hδ z
  have c : IsCompact {w : Matrix n n Cl | ∀ u v, w u v ∈ 𝕜 ∧ ‖w u v‖ ≤ ‖r⁻¹‖} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => 𝕜.isCompact_le _
  obtain ⟨w, s, h⟩ := c.inter_iInter_nonempty (fun p : M × n => {w | ‖((T - w) *ᵥ p.1) p.2‖ ≤ 1})
    (fun _ => isClosed_le (by fun_prop) continuous_const) fun F => by
    let a : Matrix n F Cl := of fun u p => p.1.1.1 u
    have m : 𝕜.columns a ≤ M := columns_le.2 fun p => p.1.1.2
    obtain ⟨c, h₁, h₂, h₃, h₄⟩ := exists_threshold (Entries.smul (a := a) (fun u p => k _ p.1.1.2 u) (inv_mem hr))
    have i {κ : Type} {x : Matrix F κ Cl} (h : Entries 𝕜.int x) (h' : Entries 𝕜.int (r⁻¹ • a * x)) : Entries 𝕜.int (T * (a * x)) :=
      entries_inverse_mul one (e ▸ le_inf ((columns_mul_le h).trans m) ((columns_le_cube' hr z').2 (by simpa using h')))
    classical
    refine ⟨T * (r⁻¹ • a * c), columns_le_cube.1 ((columns_le_cube' (inv_mem hr) (inv_ne_zero z')).2 (by simpa [z'] using i h₁ h₃)),
      Set.mem_iInter₂.2 fun p m => ?_⟩
    have := i (Entries.one.sub h₂) (by simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using h₄)
    replace : Entries 𝕜.int ((T - T * (r⁻¹ • a * c)) * a) := by simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using this
    exact this.norm_le p.2 ⟨p, m⟩
  replace s := columns_le_cube.2 s
  refine ⟨y, T - w, w, e, fun v m u => Set.mem_iInter.1 h (⟨v, m⟩, u), columns_le.2 fun u => ?_, s, by simpa⟩
  exact Submodule.sub_mem _ (columns_le.1 b u) (cube_mono (by simp only [norm_inv]; gcongr) (columns_le.1 s u))

theorem mem_sup_cube {x : n → Cl} (k : ∀ v ∈ M, ∀ u, v u ∈ 𝕜) (hx : ∀ u, x u ∈ 𝕜) (hδ : δ ∈ 𝕜) (z : δ ≠ 0)
    (h : ∀ q ∈ 𝕜.cube n δ⁻¹, (∀ v ∈ M, ‖q ⬝ᵥ v‖ ≤ 1) → ‖q ⬝ᵥ x‖ ≤ 1) : x ∈ M ⊔ 𝕜.cube n δ := by
  classical
  obtain ⟨r, l⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (max ‖x‖ ‖δ‖)
  rw [← norm_algebraMap' Cl r, max_lt_iff] at l
  obtain ⟨y, t, w, e, p, b, s, one⟩ := exists_factors (M := M ⊔ 𝕜.cube n δ) ((Submodule.forall_mem_sup ..).2 fun a h b h' u => add_mem (k a h u) (h' u).1)
    le_sup_right hδ (𝕜.algebraMap_mem r) z l.2.le
  rw [columns_le_cube] at b s
  refine (e.le (mem_columns.2 ⟨t *ᵥ x + w *ᵥ x, fun u => add_mem ⟨?_, ?_⟩ ⟨?_, ?_⟩, by rw [← add_mulVec, mulVec_mulVec, one, one_mulVec]⟩)).1
  · exact Entries.mulVec (fun u v => (b u v).1) hx u
  · exact h _ (b u) fun v m => p v (Submodule.mem_sup_left m) u
  · exact Entries.mulVec (fun u v => (s u v).1) hx u
  · refine (Maass.Adic.norm_dotProduct_le (norm_nonneg _) (norm_nonneg _) (fun v => (s u v).2) fun v => (norm_le_pi_norm x v).trans l.1.le).trans ?_
    rw [norm_inv]; exact inv_mul_le_one

end SteinbergRankThree.Half.Coef
