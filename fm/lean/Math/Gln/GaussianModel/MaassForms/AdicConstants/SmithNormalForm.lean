import Gln.GaussianModel.MaassForms.AdicConstants.Defs

namespace Maass.Adic
open Matrix Module IsUltrametricDist

variable {E : Type} [NormedField E] {m n : Type} [Fintype m] [Fintype n] {Y Z : Submodule E (n → E)} {p q : Matrix n n E}

theorem IsProj.mul_eq (h : IsProj Z q) (h' : IsProj Y p) (l : Y ≤ Z) : q * p = p :=
  ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, h.fix _ (l (h'.mem x))]

theorem exists_column (a : Matrix m n E) : ∃ x : n → E, (∀ v, ‖x v‖ ≤ 1) ∧ ∀ u v, ‖a u v‖ ≤ ‖a *ᵥ x‖ := by
  classical
  cases isEmpty_or_nonempty n; simp
  obtain ⟨w, h⟩ := Finite.exists_max fun v => ‖a.col v‖
  exact ⟨Pi.single w 1, fun v => by rw [Pi.single_apply]; split <;> simp, fun u v => (norm_le_pi_norm (a.col v) u).trans (by simpa using h v)⟩

variable [IsUltrametricDist E]

theorem norm_mulVec_le {a : Matrix m n E} {r : ℝ} (p : 0 ≤ r) (h : ∀ u v, ‖a u v‖ ≤ r) (x) : ‖a *ᵥ x‖ ≤ r * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u => norm_dotProduct_le p (norm_nonneg x) (h u) (norm_le_pi_norm x)

variable [DecidableEq n]

variable (E) in
def coords (s : Finset n) : Matrix n n E := diagonal fun u => if u ∈ s then 1 else 0

theorem exists_pivots (Y : Submodule E (n → E)) :
    ∃ (s : Finset n) (p : Matrix n n E), IsProj Y p ∧ s.card = finrank E Y ∧ coords E s * p = coords E s ∧ p * coords E s = p := by
  obtain ⟨s, rule, least⟩ := exists_minimal_of_wellFoundedLT (fun s : Finset n => ∀ x ∈ Y, ∀ r ≥ 0, (∀ u ∈ s, ‖x u‖ ≤ r) → ∀ u, ‖x u‖ ≤ r) ⟨.univ, by simp⟩
  let f : Y →ₗ[E] s → E := LinearMap.funLeft E E Subtype.val ∘ₗ Y.subtype
  have same {x y} (a : x ∈ Y) (b : y ∈ Y) (e : ∀ u ∈ s, x u = y u) : x = y :=
    funext fun u => by simpa [sub_eq_zero] using rule _ (sub_mem a b) 0 le_rfl (by simpa [sub_eq_zero]) u
  have inj : Function.Injective f := fun x y e => Subtype.ext (same x.2 y.2 fun u m => congrFun e ⟨u, m⟩)
  have onto : Function.Surjective f := by
    rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
    intro φ z
    obtain ⟨c, rfl⟩ := (dotProductEquiv E s).surjective φ
    rw [LinearEquiv.map_eq_zero_iff]; ext o
    have : Nonempty s := ⟨o⟩
    obtain ⟨w, big⟩ := Finite.exists_max fun u => ‖c u‖
    refine norm_le_zero_iff.1 ((big o).trans (not_lt.1 fun pos => Finset.notMem_erase w.1 s (least (fun x m r p l => rule x m r p fun u i => ?_) (s.erase_subset w.1) w.2)))
    obtain rfl | ne := eq_or_ne u w; swap; exact l u (by simp [*])
    have e : ∑ u, c u * x u = 0 := congr($z ⟨x, m⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at e
    rw [← mul_le_mul_iff_right₀ pos, ← norm_mul, eq_neg_of_add_eq_zero_left e, norm_neg]
    exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun u k => by grw [norm_mul, big u, l u (by simpa using k)]
  let e := LinearEquiv.ofBijective f ⟨inj, onto⟩
  obtain ⟨p, mem, res⟩ : ∃ p : Matrix n n E, (∀ x, p *ᵥ x ∈ Y) ∧ ∀ x, ∀ u ∈ s, (p *ᵥ x) u = x u :=
    ⟨LinearMap.toMatrix' (Y.subtype ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.funLeft E E Subtype.val), by simp, fun x u m => by
      rw [LinearMap.toMatrix'_mulVec]; exact congrFun (e.apply_symm_apply fun u => x u) ⟨u, m⟩⟩
  refine ⟨s, p, ⟨fun u v => ?_, mem, fun x m => same (mem x) m (res x)⟩, by simpa using e.finrank_eq.symm, ext_iff_mulVec.2 fun x => ?_, ext_iff_mulVec.2 fun x => ?_⟩
  · simpa using rule _ (mem (Pi.single v 1)) 1 zero_le_one (fun u m => by rw [res _ u m, Pi.single_apply]; split <;> simp) u
  · ext u; rw [← mulVec_mulVec]; simp +contextual [coords, mulVec_diagonal, res, -mulVec_mulVec]
  · rw [← mulVec_mulVec]; exact same (mem _) (mem _) fun u m => by rw [res _ u m, res _ u m]; simp [coords, mulVec_diagonal, m]

theorem exists_threshold (a : Matrix m n E) :
    ∃ (Y : _) (p : Matrix n n E) (b : Matrix n m E), IsProj Y p ∧ (∀ u v, ‖(a * p) u v‖ ≤ 1) ∧ (∀ u v, ‖b u v‖ ≤ 1) ∧ p + b * a = 1 := by
  classical
  obtain ⟨s, P, h, -, e, e'⟩ := exists_pivots (LinearMap.range (fromRows (1 : Matrix n n E) a).mulVecLin)
  obtain ⟨p, b, q, r, rfl⟩ : ∃ p b q r, fromBlocks p b q r = P := ⟨_, _, _, _, fromBlocks_toBlocks P⟩
  have one : p + b * a = 1 := ext_iff_mulVec.2 fun x => funext fun u => by
    simpa [fromBlocks_mulVec, add_mulVec, -mulVec_mulVec, ← mulVec_mulVec] using congrFun (h.fix _ ⟨x, rfl⟩) (.inl u)
  have low : a * p = q := ext_iff_mulVec.2 fun x => by
    obtain ⟨y, k⟩ := h.mem (Sum.elim x 0)
    simp [fromBlocks_mulVec, Sum.elim_eq_iff] at k; rw [← mulVec_mulVec, ← k.1, k.2]
  have zero : b * q = 0 := ext fun u w => Finset.sum_eq_zero fun v _ => by
    have x := congr($e (.inr v) (.inl w)); have y := congr($e' (.inl u) (.inr v))
    by_cases m : Sum.inr v ∈ s <;> simp [coords, m] at x y; exacts [by simp [x], by simp [← y]]
  have idem : p * p = p := by simpa [add_mul, Matrix.mul_assoc, low, zero] using congr($one * p)
  exact ⟨LinearMap.range p.mulVecLin, p, b, ⟨fun u v => h.norm_le (.inl u) (.inl v), fun x => ⟨x, rfl⟩, by simp [idem]⟩,
    low ▸ fun u v => h.norm_le (.inr u) (.inl v), fun u v => h.norm_le (.inl u) (.inr v), one⟩

theorem exists_basis {Λ : Set (n → E)} (b : Bornology.IsBounded Λ) (o : ∀ u, ∃ c ≠ 0, Pi.single u c ∈ Λ) :
    ∃ (a : Matrix n n E) (e : n → n → E), (∀ u, e u ∈ Λ) ∧ (∀ x, ∑ u, (a *ᵥ x) u • e u = x) ∧ ∀ x ∈ Λ, ∀ u, ‖(a *ᵥ x) u‖ ≤ 2 := by
  obtain ⟨r, b⟩ := b.exists_norm_le
  let S := (fun e : Matrix n n E => ‖e.det‖) '' {e | ∀ u, e u ∈ Λ}
  have bdd : BddAbove S := ⟨_, Set.forall_mem_image.2 fun e m =>
    det_le (abv := NormedField.toAbsoluteValue E) fun u v => (norm_le_pi_norm (e u) v).trans (b _ (m u))⟩
  choose c ne o using o
  have mem : ‖(diagonal c).det‖ ∈ S := ⟨_, fun u => (congrArg (· ∈ Λ) (row_diagonal c u)).mpr (o u), rfl⟩
  have pos : 0 < sSup S := lt_csSup_of_lt bdd mem (norm_pos_iff.2 (by simp [Finset.prod_eq_zero_iff, ne]))
  obtain ⟨_, ⟨e, m, rfl⟩, l : _ < ‖e.det‖⟩ := exists_lt_of_lt_csSup ⟨_, mem⟩ (half_lt_self pos)
  have d : 0 < ‖e.det‖ := by linarith
  refine ⟨e.det⁻¹ • eᵀ.adjugate, e, m, fun x => ?_, fun x k u => ?_⟩ <;> rw [smul_mulVec, ← cramer_eq_adjugate_mulVec]
  · rw [← vecMul_eq_sum, ← mulVec_transpose, mulVec_smul, mulVec_cramer, det_transpose, inv_smul_smul₀ (norm_pos_iff.1 d)]
  have : ‖(e.updateRow u x).det‖ ≤ sSup S := le_csSup bdd ⟨_, fun v => by obtain rfl | n := eq_or_ne v u <;> simp [updateRow_ne, *, m _], rfl⟩
  rw [Pi.smul_apply, cramer_transpose_apply, norm_smul, norm_inv, inv_mul_le_iff₀ d]; linarith

end Maass.Adic
