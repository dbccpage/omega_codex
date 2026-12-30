import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

namespace Sharp
variable {s : ℕ}

theorem exists_submatrix {u : G k n} (hu : u ∈ Uni k n) {f : Fin r → Fin n} (hf : StrictMono f) :
    ∃ u' ∈ Uni k r, ∀ i j, u' i j = u (f i) (f j) := by
  obtain ⟨tri, one⟩ := mem_Uni.1 hu
  have tri' : (u.1.submatrix f f).BlockTriangular id := fun i j h => tri (hf h)
  exact ⟨GeneralLinearGroup.mk'' (u.1.submatrix f f) (by simp [det_of_isUpperTriangular tri', one]),
    mem_Uni.2 ⟨tri', fun i => one _⟩, fun _ _ => rfl⟩

theorem lower_eq_zero (e : r + s = n) {u : G k n} (hu : u ∈ Uni k n) (i j) : u (split e (.inr i)) (split e (.inl j)) = 0 :=
  (mem_Uni.1 hu).1 (by simp only [id, Fin.lt_def, val_split_inl, val_split_inr]; omega)

theorem lower_blocks (e : r + s = n) {u a : G k n} {h x g} (hu : u ∈ Uni k n) (ha : u * block e h x g = a) :
    ∃ u' ∈ Uni k s, (∀ i j, (u' * g : G k s) i j = a (split e (.inr i)) (split e (.inr j))) ∧
      ∀ i j, (u'.1 * x) i j = a (split e (.inr i)) (split e (.inl j)) := by
  obtain ⟨u', hu', eq⟩ := exists_submatrix hu (f := fun i => split e (.inr i)) fun i j h => by
    simp only [Fin.lt_def, val_split_inr] at h ⊢; omega
  subst ha
  refine ⟨u', hu', fun i j => ?_, fun i j => ?_⟩ <;>
    simp [mul_apply, sum_split e, lower_eq_zero e hu, eq]

theorem upper_block (e : r + s = n) {u a : G k n} {h x g} (hu : u ∈ Uni k n) (ha : u * block e h x g = a) :
    ∃ u' ∈ Uni k r, ∀ i j, (h⁻¹ * u' : G k r) i j = (a⁻¹ : G k n) (split e (.inl i)) (split e (.inl j)) := by
  subst ha
  rw [_root_.mul_inv_rev, block_inv]
  replace hu := inv_mem hu
  generalize u⁻¹ = u at hu
  generalize h⁻¹ = h
  obtain ⟨u', hu', eq⟩ := exists_submatrix hu (f := fun i => split e (.inl i)) fun i j h => by
    simpa only [Fin.lt_def, val_split_inl] using h
  exact ⟨u', hu', fun i j => by simp [mul_apply (M := (block e _ _ _).1), mul_apply (M := h.1), sum_split e, lower_eq_zero e hu, eq]⟩

theorem det_inv_mul (g : G k n) : (g⁻¹).1.det * g.1.det = 1 := by rw [← det_mul, Units.inv_mul, det_one]

theorem inv_eq_adjugate (g : G k n) : (g⁻¹).1 = (g⁻¹).1.det • g.1.adjugate :=
  Units.inv_eq_of_mul_eq_one_left (by rw [Matrix.smul_mul, adjugate_mul, smul_smul, det_inv_mul, one_smul])

theorem exists_compact_of_det {A : Set (Matrix (Fin n) (Fin n) (Adele k))} {D : Set (Adele k)} (hA : IsCompact A)
    (hD : IsCompact D) : ∃ C : Set (G k n), IsCompact C ∧ ∀ g : G k n, g.1 ∈ A → (g⁻¹).1.det ∈ D → g ∈ C :=
  ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (hA.prod ((hD.prod hA).image
    (MulOpposite.continuous_op.comp (continuous_fst.smul continuous_snd.matrix_adjugate)))),
    fun g h h' => ⟨h, (_, _), ⟨h', h⟩, congrArg MulOpposite.op (inv_eq_adjugate g).symm⟩⟩

variable (e : r + (m + 1) = n)

theorem block_mul_shear (a : G k r) (y) : block e a 0 1 * shear e y = block e a (.of (Fin.snoc y 0)) 1 := by
  simp [shear, block_mul]

theorem shear_mul_block (a : G k r) (y : Fin m → Fin r → Adele k) :
    shear e y * block e a 0 1 = block e a 0 1 * shear e fun i => y i ᵥ* a.1 := by
  rw [block_mul_shear, shear, block_mul, block_inj]
  refine ⟨by simp, Matrix.ext fun i j => ?_, by simp⟩
  induction i using Fin.lastCases <;> simp [mul_apply, vecMul, dotProduct]

theorem mul_shear {p : G k (m + 1)} (hp : p ∈ MirabolicSubgroup₄ k (m + 1)) (y : Fin m → Fin r → Adele k) :
    block e 1 0 p * shear e y = shear e (fun i j => ∑ l, p i.castSucc l.castSucc * y l j) * block e 1 0 p := by
  rw [shear, shear, block_mul, block_mul, block_inj]
  refine ⟨rfl, Matrix.ext fun i j => ?_, by simp⟩
  have (l : Fin m) : p (Fin.last m) l.castSucc = 0 := (hp _ _ rfl).trans (one_apply_ne (Fin.castSucc_lt_last l).ne')
  rw [Units.val_one, Units.val_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero, mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> simp [this]

theorem det_submatrix_of_mem_mirabolic {p : G k (m + 1)} (hp : p ∈ MirabolicSubgroup₄ k (m + 1)) : (p.1.submatrix Fin.castSucc Fin.castSucc).det = p.1.det := by
  rw [det_succ_row p.1 (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · simp [hp (Fin.last m) _ rfl]
  · intro j _ h
    simp [hp (Fin.last m) _ rfl, h.symm]
  · simp

theorem block_eq_shear_mul (h : G k r) (x : Matrix (Fin (m + 1)) (Fin r) (Adele k)) (g : G k (m + 1)) :
    block e h x g = shear e (fun i => x i.castSucc ᵥ* (h⁻¹).1) * frame e h (x (Fin.last m)) g := by
  rw [shear_mul_frame]
  simp only [vecMul_vecMul, Units.inv_mul, vecMul_one]
  exact congrArg (block e h · g) (Fin.snoc_init_self x).symm

theorem exists_compact_shear {C : Set (G k n)} (hC : IsCompact C) : ∃ (C' : Set (G k r)) (Y : Set (Fin m → Fin r → Adele k)),
    IsCompact C' ∧ IsCompact Y ∧ ∀ a y, ∀ u ∈ Uni k n, u * (block e a 0 1 * shear e y) ∈ C →
      y ∈ Y ∧ ∃ u ∈ Uni k r, u * a ∈ C' := by
  let f (i) := split e (.inl i)
  let f' (i) := split e (.inr i)
  obtain ⟨C', hC', mem⟩ := exists_compact_of_det (hC.image (Units.continuous_coe_inv.matrix_submatrix f f))
    (hC.image Units.continuous_val.matrix_det)
  have cont : Continuous fun c : G k n => (c.1.submatrix f' f').adjugate * c.1.submatrix f' f :=
    (Units.continuous_val.matrix_submatrix f' f').matrix_adjugate.matrix_mul (Units.continuous_val.matrix_submatrix f' f)
  refine ⟨C'⁻¹, _, hC'.inv, hC.image (continuous_pi fun i : Fin m => continuous_pi fun j => cont.matrix_elem i.castSucc j),
    fun a y u hu hc => ?_⟩
  rw [block_mul_shear] at hc
  generalize eq : u * block e a (.of (Fin.snoc y 0)) 1 = c at hc
  constructor
  · obtain ⟨u', hu', e1, e2⟩ := lower_blocks e hu eq
    have e1 : c.1.submatrix f' f' = u'.1 := Matrix.ext fun i j => by simpa using (e1 i j).symm
    have e2 : c.1.submatrix f' f = _ := Matrix.ext fun i j => (e2 i j).symm
    refine ⟨c, hc, funext₂ fun i j => ?_⟩
    simp [e1, e2, ← Matrix.mul_assoc, adjugate_mul, det_of_mem_Uni hu']
  · obtain ⟨u', hu', e1⟩ := upper_block e hu eq
    refine ⟨u'⁻¹, inv_mem hu', ?_⟩
    rw [Set.mem_inv, _root_.mul_inv_rev, inv_inv]
    refine mem _ ⟨c, hc, Matrix.ext fun i j => (e1 i j).symm⟩ ⟨c, hc, ?_⟩
    simp only [← eq, _root_.mul_inv_rev, inv_inv, Units.val_mul, det_mul, det_block, det_of_mem_Uni hu,
      det_of_mem_Uni (inv_mem hu'), Units.val_one, det_one, mul_one]

theorem exists_finite_shear (hF : CompactMod (Uni k n) F) {C : Set (G k n)} (hC : IsCompact C) :
    ∃ (s : Finset (Cosets (⊤ : Subgroup (G k r)))) (Y : Set (Fin m → Fin r → Adele k)), IsCompact Y ∧ ∀ g ∈ C,
      (∀ a, ∀ y ∉ Y, F (block e a 0 1 * shear e y * g) = 0) ∧ ∀ c ∉ s, ∀ y, F (block e c.out.1 0 1 * shear e y * g) = 0 := by
  obtain ⟨C₀, hC₀, h₀⟩ := hF
  obtain ⟨C', Y, hC', hY, h⟩ := exists_compact_shear e (hC₀.mul hC.inv)
  obtain ⟨M, hM⟩ := exists_card_cosets_le hC'
  refine ⟨(Set.finite_of_encard_le_coe (hM ⊤ 1)).toFinset, Y, hY, fun g hg => ?_⟩
  have key (a y) (ne : F (block e a 0 1 * shear e y * g) ≠ 0) : y ∈ Y ∧ ∃ u ∈ Uni k r, u * a ∈ C' := by
    obtain ⟨u, hu, mem⟩ := h₀ _ ne
    exact h a y u hu ⟨_, mem, g⁻¹, by simpa, by group⟩
  exact ⟨fun a y hy => not_not.1 fun ne => hy (key a y ne).1, fun c hc y => not_not.1 fun ne => hc (by simpa using (key _ y ne).2)⟩

end Sharp

end AutomorphicGLn.Family
