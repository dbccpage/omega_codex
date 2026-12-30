import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.Height

noncomputable section

open NumberField Matrix Filter Real
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm eA φK)
open AutomorphicRepresentationsGL (dK)

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k l N : ℕ} {μ ν : ℝ} {g κ r : G K n}

namespace Geometry

theorem dual_twice {R : Type} [CommRing R] (g : GL (Fin n) R) : dual (dual g) = g := Units.ext rfl

theorem dual_of_rat (γ : GL (Fin n) K) : dual (rat K γ) = rat K (dual γ) := Units.ext rfl

theorem norm_entry_le (x : Matrix (Fin n) (Fin n) (Adele K)) (i j : Fin n) : ‖(x i j).1‖ ≤ archNorm x :=
  (Finset.single_le_sum (f := fun j => ‖(x i j).1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    ((le_norm_self _).trans (norm_le_pi_norm (fun i => ∑ j, ‖(x i j).1‖) i))

theorem entry_of_displacement (h : displacement g = 0) (i j : Fin n) : (g.val i j).1 = if i = j then 1 else 0 := by
  have : (g.val i j).1 = ((1 : Matrix _ _ (Adele K)) i j).1 :=
    sub_eq_zero.1 (norm_le_zero_iff.1 ((norm_entry_le (g.val - 1) i j).trans h.le))
  rw [this, one_apply]; split_ifs <;> rfl

end Geometry

open Geometry

theorem SlopesLE.mono (h : SlopesLE μ g) (le : μ ≤ ν) : SlopesLE ν g :=
  fun ξ ne => (exp_le_exp.2 (neg_le_neg le)).trans (h ξ ne)

theorem SlopesGE.mono (h : SlopesGE μ g) (le : ν ≤ μ) : SlopesGE ν g := SlopesLE.mono h (neg_le_neg le)

theorem slopesGE_dual : SlopesGE μ (dual g) ↔ SlopesLE (-μ) g := by rw [SlopesGE, dual_twice]

theorem slopesLE_dual : SlopesLE μ (dual g) ↔ SlopesGE (-μ) g := by rw [SlopesGE, neg_neg]

theorem SlopesLE.rat_mul (h : SlopesLE μ g) (γ : GL (Fin n) K) : SlopesLE μ (rat K γ * g) := fun ξ ne => by
  refine (h (ξ ᵥ* γ.val) fun e => ne (eq_zero_of_vecMul_eq_zero γ.det_ne_zero e)).trans_eq ?_
  rw [Units.val_mul, ← vecMul_vecMul]
  congr 2; funext i
  exact (φK K).map_vecMul ..

@[simp] theorem slopesLE_rat_mul (γ : GL (Fin n) K) : SlopesLE μ (rat K γ * g) ↔ SlopesLE μ g :=
  ⟨fun h => by simpa using h.rat_mul γ⁻¹, (·.rat_mul γ)⟩

@[simp] theorem slopesGE_rat_mul (γ : GL (Fin n) K) : SlopesGE μ (rat K γ * g) ↔ SlopesGE μ g := by
  rw [SlopesGE, map_mul, dual_of_rat, slopesLE_rat_mul, SlopesGE]

theorem SlopesLE.of_mul {c : ℝ} (h : SlopesLE μ (g * κ)) (hN : N ≠ 0) (hc : 0 < c)
    (int : ∀ v i j, ‖at_ v (N • κ.val i j)‖ ≤ 1) (arch : ∀ j, ∑ i, ‖(κ.val i j).1‖ ≤ c) :
    SlopesLE (μ + dK K * log (N * c)) g := fun ξ ne => by
  rw [neg_add', exp_sub, exp_nat_mul, exp_log (by positivity), div_le_iff₀' (by positivity)]
  refine (h ξ ne).trans ?_
  rw [Units.val_mul, ← vecMul_vecMul]
  exact height_vecMul_le (((IsPrimitive.of_rat ne).vecMul g).vecMul κ) hN hc.le int arch

private theorem SlopesLE.mul_aux (h : SlopesLE μ g) (hN : n ≤ N) (int : ∀ v i j, ‖at_ v (N • (κ⁻¹).val i j)‖ ≤ 1)
    (arch : ∀ i j, ‖((κ⁻¹).val i j).1‖ ≤ N) : SlopesLE (μ + 3 * dK K * log N) (g * κ) := by
  rcases n.eq_zero_or_pos with rfl | pos
  · exact fun ξ ne => (ne (Subsingleton.elim ..)).elim
  have : 0 < N := by omega
  refine (SlopesLE.of_mul (μ := μ) (κ := κ⁻¹) (c := N * N) (by simpa) this.ne' (by positivity) int fun j => ?_).mono ?_
  · refine (Finset.sum_le_sum fun i _ => arch i j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr
  · rw [← pow_three, log_pow]; push_cast; linarith

theorem SlopesLE.mul_ball (h : SlopesLE μ g) (hκ : κ ∈ ball K n N) (hN : n ≤ N) :
    SlopesLE (μ + 3 * dK K * log N) (g * κ) :=
  h.mul_aux hN hκ.2.1 fun i j => (norm_entry_le _ i j).trans hκ.2.2

theorem SlopesGE.mul_ball (h : SlopesGE μ g) (hκ : κ ∈ ball K n N) (hN : n ≤ N) :
    SlopesGE (μ - 3 * dK K * log N) (g * κ) := by
  rw [SlopesGE, map_mul]
  exact (SlopesLE.mul_aux (κ := dual κ) h hN (fun v i j => hκ.1.1 v j i)
    fun i j => (norm_entry_le κ.val j i).trans hκ.1.2).mono (by linarith)

theorem SlopesLE.of_mul_ball (h : SlopesLE μ (g * κ)) (hκ : κ ∈ ball K n N) (hN : n ≤ N) :
    SlopesLE (μ + 3 * dK K * log N) g := by
  simpa using h.mul_ball (κ := κ⁻¹) hκ.symm hN

theorem SlopesGE.of_mul_ball (h : SlopesGE μ (g * κ)) (hκ : κ ∈ ball K n N) (hN : n ≤ N) :
    SlopesGE (μ - 3 * dK K * log N) g := by
  simpa using h.mul_ball (κ := κ⁻¹) hκ.symm hN

theorem SlopesLE.of_mul_integral (h : SlopesLE μ (g * r)) (int : IsIntegral r.val) (one : displacement r = 0) :
    SlopesLE μ g := by
  simpa using h.of_mul one_ne_zero one_pos (fun v i j => by simpa using int v i j) fun j => by
    simp [entry_of_displacement one, apply_ite]

theorem SlopesLE.mul_dual_integral (h : SlopesLE μ g) (int : IsIntegral r.val) (one : displacement r = 0) :
    SlopesLE μ (g * dual r) := by
  have eq (i j) : ((dual r)⁻¹).val i j = r.val j i := rfl
  simpa using SlopesLE.of_mul (μ := μ) (g := g * dual r) (κ := (dual r)⁻¹) (by simpa) one_ne_zero one_pos
    (fun v i j => by rw [eq, one_smul]; exact int v j i) fun j => by
      simp only [eq, entry_of_displacement one]; simp [apply_ite]

theorem SlopesGE.mul_integral (h : SlopesGE μ g) (int : IsIntegral r.val) (one : displacement r = 0) :
    SlopesGE μ (g * r) := by
  rw [SlopesGE, map_mul]; exact SlopesLE.mul_dual_integral h int one

theorem SlopesGE.of_mul_dual_integral (h : SlopesGE μ (g * dual r)) (int : IsIntegral r.val)
    (one : displacement r = 0) : SlopesGE μ g := by
  rw [SlopesGE, map_mul, dual_twice] at h; exact h.of_mul_integral int one

private theorem slopesLE_of_blockTriangular {α : Type} [LinearOrder α] {b : Fin n → α} (inj : b.Injective)
    (tri : g.val.BlockTriangular b) (unit : ∀ i, IsUnit (g.val i i)) (h : ∀ i, -LogIdeleNorm (g.val i i) ≤ μ) :
    SlopesLE μ g := fun ξ ne => by
  obtain ⟨i, hi, first⟩ := Set.exists_min_image {i | ξ i ≠ 0} b (Set.toFinite _) (Function.ne_iff.1 ne)
  have eq : ((fun i => φK K (ξ i)) ᵥ* g.val) i = φK K (ξ i) * g.val i i := Fintype.sum_eq_single i fun j e => by
    by_cases hj : ξ j = 0
    · simp [hj]
    · exact mul_eq_zero_of_right _ (tri ((first j hj).lt_of_ne (inj.ne e.symm)))
  have u := (Ne.isUnit hi).map (φK K)
  refine le_trans ?_ (exp_logIdeleNorm_le_height i (eq ▸ u.mul (unit i)))
  rw [eq, logIdeleNorm_mul₃ u (unit i), logIdelicNorm_rat hi, exp_le_exp]
  linarith [h i]

theorem Geometry.diag_of_mul {R : Type} [CommRing R] {a b : Matrix (Fin n) (Fin n) R} (ha : a.BlockTriangular id)
    (hb : b.BlockTriangular id) (i : Fin n) : (a * b) i i = a i i * b i i :=
  Fintype.sum_eq_single i fun _ e => e.lt_or_gt.elim (fun h => mul_eq_zero_of_left (ha h) _)
    fun h => mul_eq_zero_of_right _ (hb h)

theorem Geometry.triangular_inv {R : Type} [CommRing R] {g : GL (Fin n) R} (h : g.val.BlockTriangular id) :
    (g⁻¹).val.BlockTriangular id ∧ ∀ i, g.val i i * (g⁻¹).val i i = 1 := by
  let := g.invertible
  have inv : (g⁻¹).val.BlockTriangular id := by simpa using blockTriangular_inv_of_blockTriangular h
  exact ⟨inv, fun i => by rw [← diag_of_mul h inv, Units.mul_inv, one_apply_eq]⟩

theorem slopesLE_of_triangular (tri : g.val.BlockTriangular id) (h : ∀ i, -LogIdeleNorm (g.val i i) ≤ μ) : SlopesLE μ g :=
  slopesLE_of_blockTriangular Function.injective_id tri (fun i => .of_mul_eq_one _ ((triangular_inv tri).2 i)) h

theorem slopesGE_of_triangular (tri : g.val.BlockTriangular id) (h : ∀ i, μ ≤ -LogIdeleNorm (g.val i i)) : SlopesGE μ g :=
  slopesLE_of_blockTriangular (g := dual g) OrderDual.toDual.injective (triangular_inv tri).1.transpose
    (fun i => .of_mul_eq_one_right _ ((triangular_inv tri).2 i))
    fun i => neg_le_neg ((h i).trans (logIdelicNorm_of_mul_eq_one ((triangular_inv tri).2 i)).ge)

theorem Geometry.upper_entry {R : Type} [CommRing R] (x : Fin n → Fin n → R) (i j : Fin n) :
    (upper x).val i j = if i < j then x i j else if i = j then 1 else 0 := rfl

theorem Geometry.triangular_upper {R : Type} [CommRing R] (x : Fin n → Fin n → R) : (upper x).val.BlockTriangular id :=
  fun i j (h : j < i) => by simp [upper_entry, h.not_gt, h.ne']

theorem slopesLE_upper_mul (x : Fin n → Fin n → Adele K) (tri : g.val.BlockTriangular id)
    (h : ∀ i, -LogIdeleNorm (g.val i i) ≤ μ) : SlopesLE μ (upper x * g) :=
  slopesLE_of_triangular ((triangular_upper x).mul tri) fun i => by
    simpa [diag_of_mul (triangular_upper x) tri, upper_entry] using h i

theorem slopesGE_upper_mul (x : Fin n → Fin n → Adele K) (tri : g.val.BlockTriangular id)
    (h : ∀ i, μ ≤ -LogIdeleNorm (g.val i i)) : SlopesGE μ (upper x * g) :=
  slopesGE_of_triangular ((triangular_upper x).mul tri) fun i => by
    simpa [diag_of_mul (triangular_upper x) tri, upper_entry] using h i

theorem slopes_of_upper_mul_mem_ball {x : Fin n → Fin n → Adele K} (h : upper x * g ∈ ball K n N) (hN : n ≤ N) :
    SlopesLE (3 * dK K * log N) g ∧ SlopesGE (-(3 * dK K * log N)) g := by
  obtain ⟨tri, one⟩ := triangular_inv (triangular_upper x)
  have zero (i) : -LogIdeleNorm (((upper x)⁻¹).val i i) = 0 := by
    rw [logIdelicNorm_of_mul_eq_one (one i)]; simp [upper_entry, LocalHarmonicAnalysis.FlathNumberField.lgK.one]
  exact ⟨by simpa using (slopesLE_of_triangular tri fun i => (zero i).le).mul_ball h hN,
    by simpa using (slopesGE_of_triangular tri fun i => (zero i).ge).mul_ball h hN⟩

def IsExtension (g : G K n) (q : G K k) (s : G K l) : Prop :=
  ∃ (σ : Fin k ⊕ Fin l ≃ Fin n) (x : _), g.val.submatrix σ σ = fromBlocks q.val x 0 s.val

namespace IsExtension

variable {q : G K k} {s : G K l}

protected theorem dual (h : IsExtension g q s) : IsExtension (dual g) (dual s) (dual q) := by
  obtain ⟨σ, x, h⟩ := h
  have inv : (g⁻¹).val.submatrix σ σ = fromBlocks (q⁻¹).val (-(q.val⁻¹ * x * s.val⁻¹)) 0 (s⁻¹).val := by
    simp only [coe_units_inv]
    rw [← inv_submatrix_equiv, h, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (by simp)]
  refine ⟨(Equiv.sumComm _ _).trans σ, (-(q.val⁻¹ * x * s.val⁻¹))ᵀ, Matrix.ext fun i j => ?_⟩
  refine (congrFun₂ inv j.swap i.swap).trans ?_
  cases i <;> cases j <;> rfl

theorem degree_eq (h : IsExtension g q s) : degree g = degree q + degree s := by
  obtain ⟨σ, x, h⟩ := h
  simp only [degree_eq_neg_logIdeleNorm_det]
  rw [← det_submatrix_equiv_self σ, h, det_fromBlocks_zero₂₁, logIdeleNorm_mul₃ (isUnits_det_units q) (isUnits_det_units s), neg_add]

private theorem row {σ : Fin k ⊕ Fin l ≃ Fin n} {x} (h : g.val.submatrix σ σ = fromBlocks q.val x 0 s.val)
    (y : Fin n → Adele K) (j) : (y ᵥ* g.val) (σ j) = Sum.elim ((fun i => y (σ (.inl i))) ᵥ* q.val)
      ((fun i => y (σ (.inl i))) ᵥ* x + (fun i => y (σ (.inr i))) ᵥ* s.val) j := by
  have e (i) : g.val (σ i) (σ j) = fromBlocks q.val x 0 s.val i j := congrFun₂ h i j
  simp only [vecMul, dotProduct]
  rw [← σ.sum_comp]
  cases j <;> simp [e, vecMul, dotProduct]

theorem slopesLE (h : IsExtension g q s) (hq : SlopesLE μ q) (hs : SlopesLE μ s) : SlopesLE μ g := fun ξ ne => by
  obtain ⟨σ, x, h⟩ := h
  by_cases top : (fun i => ξ (σ (.inl i))) = 0
  · have zero (i) : ξ (σ (.inl i)) = 0 := congrFun top i
    have bot : (fun i => ξ (σ (.inr i))) ≠ 0 := fun e =>
      ne (funext (σ.surjective.forall.2 (Sum.forall.2 ⟨zero, congrFun e⟩)))
    exact (hs _ bot).trans (height_le_of_entries ((IsPrimitive.of_rat bot).vecMul s) fun j =>
      .inr ⟨σ (.inr j), by rw [row h]; simp [zero, ← Pi.zero_def]⟩)
  · exact (hq _ top).trans (height_le_of_entries ((IsPrimitive.of_rat top).vecMul q) fun j =>
      .inr ⟨σ (.inl j), by rw [row h]; rfl⟩)

theorem slopesGE (h : IsExtension g q s) (hq : SlopesGE μ q) (hs : SlopesGE μ s) : SlopesGE μ g := h.dual.slopesLE hs hq

theorem slopesLE_sub (h : IsExtension g q s) (hg : SlopesLE μ g) : SlopesLE μ s := fun ξ ne => by
  obtain ⟨σ, x, h⟩ := h
  have ne' : (fun i => Sum.elim (0 : Fin k → K) ξ (σ.symm i)) ≠ 0 := fun e => ne (funext fun i => by simpa using congrFun e (σ (.inr i)))
  refine (hg _ ne').trans (height_le_of_entries ((IsPrimitive.of_rat ne').vecMul g) (σ.surjective.forall.2 ?_))
  rintro (j | j)
  · exact .inl (by rw [row h]; simp [← Pi.zero_def])
  · exact .inr ⟨j, by rw [row h]; simp [← Pi.zero_def]⟩

theorem slopesGE_quotient (h : IsExtension g q s) (hg : SlopesGE μ g) : SlopesGE μ q := h.dual.slopesLE_sub hg

end IsExtension

theorem Geometry.levi_blocks {R : Type} [CommRing R] (m : GL (Fin k) R × GL (Fin l) R) :
    (levi m).val.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks m.1.val 0 0 m.2.val := by
  change ((fromBlocks m.1.val 0 0 m.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).submatrix _ _ = _
  simp

theorem Geometry.radical_entry {R : Type} [CommRing R] (x : Fin n → Fin n → R) (i j : Fin n) :
    (radical k x).val i j = (if i = j then 1 else 0) + if i.val < k ∧ k ≤ j.val then x i j else 0 := by
  rw [radical, upper_entry]
  split_ifs <;> first | omega | simp

theorem Geometry.radical_blocks {R : Type} [CommRing R] (x : Fin (k + l) → Fin (k + l) → R) :
    (radical k x).val.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks 1 (of fun i j => x (i.castAdd l) (j.natAdd k)) 0 1 := by
  ext i j
  simp only [submatrix_apply, radical_entry, Equiv.apply_eq_iff_eq]
  rcases i with i | i <;> rcases j with j | j <;> simp [one_apply, j.2.not_ge]

theorem Geometry.dual_of_levi {R : Type} [CommRing R] (m : GL (Fin k) R × GL (Fin l) R) :
    dual (levi m) = levi (dual m.1, dual m.2) := Units.ext <| by
  change ((fromBlocks (m.1⁻¹).val 0 0 (m.2⁻¹).val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᵀ = _
  rw [transpose_submatrix, fromBlocks_transpose]; rfl

theorem isExtension_radical_mul_levi (x : Fin (k + l) → Fin (k + l) → Adele K) (m : G K k × G K l) :
    IsExtension (radical k x * levi m) m.1 m.2 :=
  ⟨finSumFinEquiv, (of fun i j => x (i.castAdd l) (j.natAdd k)) * m.2.val, by
    rw [Units.val_mul, ← submatrix_mul_equiv _ _ _ finSumFinEquiv, levi_blocks, radical_blocks, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rfl⟩

theorem isExtension_dual_radical_mul_levi (x : Fin (k + l) → Fin (k + l) → Adele K) (m : G K k × G K l) :
    IsExtension (dual (radical k x) * levi m) m.2 m.1 := by
  simpa only [map_mul, dual_of_levi, dual_twice] using (isExtension_radical_mul_levi x (dual m.1, dual m.2)).dual

variable (K) in
def lines (t : Fin n → ℝ) : G K n := LocalHarmonicAnalysis.FlathNumberField.aT fun i => -t i / dK K

theorem lines_val (t : Fin n → ℝ) : (lines K t).val = diagonal fun i => eA (-t i / dK K) := rfl

theorem lines_add (s t : Fin n → ℝ) : lines K (s + t) = lines K s * lines K t := by
  rw [lines, lines, lines, ← LocalHarmonicAnalysis.FlathNumberField.aT_add]; congr 1; ext i; simp only [Pi.add_apply]; ring

@[simp] theorem lines_zero : lines K (0 : Fin n → ℝ) = 1 := by simpa using lines_add (K := K) (0 : Fin n → ℝ) 0

theorem lines_neg (t : Fin n → ℝ) : lines K (-t) = (lines K t)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← lines_add])

theorem dual_lines (t : Fin n → ℝ) : dual (lines K t) = lines K (-t) := Units.ext <| by
  change ((lines K t)⁻¹).valᵀ = _
  rw [← lines_neg, lines_val, diagonal_transpose]

theorem lines_const (ν : ℝ) :
    lines K (fun _ : Fin n => ν) = GeneralLinearGroup.scalar (Fin n) (LocalHarmonicAnalysis.FlathNumberField.eU (-ν / dK K)) := Units.ext rfl

theorem lines_const_comm (ν : ℝ) (g : G K n) : lines K (fun _ => ν) * g = g * lines K fun _ => ν :=
  Units.ext (scalar_commute _ (Commute.all _) g.val)

theorem lines_append (s : Fin k → ℝ) (t : Fin l → ℝ) : lines K (Fin.append s t) = levi (lines K s, lines K t) := by
  refine Units.ext ((reindex finSumFinEquiv finSumFinEquiv).symm.injective ?_)
  simp only [reindex_symm, reindex_apply, Equiv.symm_symm, levi_blocks, lines_val, submatrix_diagonal_equiv,
    fromBlocks_diagonal]
  congr 1; funext i; cases i <;> simp

theorem Geometry.logIdelicNorm_eA (ν : ℝ) : LogIdeleNorm (eA (-ν / dK K) : Adele K) = -ν := by
  have := one_le_fieldDegree K
  rw [logIdeleNorm_expIdele]; field_simp

@[simp] theorem degree_lines (t : Fin n → ℝ) : degree (lines K t) = ∑ i, t i := by
  rw [degree_eq_neg_logIdeleNorm_det, lines_val, det_diagonal, LocalHarmonicAnalysis.FlathNumberField.lgK.prod _ fun _ => LocalHarmonicAnalysis.FlathNumberField.e_unit _]
  simp [logIdelicNorm_eA]

theorem slopesLE_lines {t : Fin n → ℝ} : SlopesLE μ (lines K t) ↔ ∀ i, t i ≤ μ := by
  refine ⟨fun h i => ?_, fun h => slopesLE_of_triangular (blockTriangular_diagonal _) (by simpa [lines_val, logIdelicNorm_eA])⟩
  simpa [lines_val, vecMul_diagonal, logIdelicNorm_eA] using (h (Pi.single i 1) (by simp)).trans
    (height_le_exp_logIdeleNorm i (by simp [lines_val, vecMul_diagonal, LocalHarmonicAnalysis.FlathNumberField.e_unit]) fun j e => by
      simp [lines_val, vecMul_diagonal, e])

theorem slopesGE_lines {t : Fin n → ℝ} : SlopesGE μ (lines K t) ↔ ∀ i, μ ≤ t i := by
  simp [SlopesGE, dual_lines, slopesLE_lines]

theorem slopesLE_scalar_mul (z : (Adele K)ˣ) :
    SlopesLE μ (GeneralLinearGroup.scalar (Fin n) z * g) ↔ SlopesLE (μ + LogIdeleNorm z.val) g := forall₂_congr fun ξ ne => by
  rw [show (GeneralLinearGroup.scalar (Fin n) z * g).val = z.val • g.val from (smul_eq_diagonal_mul ..).symm,
    vecMul_smul, height_smul ((IsPrimitive.of_rat ne).vecMul g) z.isUnit, neg_add', exp_sub, div_le_iff₀' (exp_pos _)]

theorem slopesLE_lines_const_mul : SlopesLE μ (lines K (fun _ => ν) * g) ↔ SlopesLE (μ - ν) g := by
  rw [lines_const, slopesLE_scalar_mul, sub_eq_add_neg]
  exact iff_of_eq (congrArg (fun t => SlopesLE (μ + t) g) (logIdelicNorm_eA ν))

theorem slopesGE_lines_const_mul : SlopesGE μ (lines K (fun _ => ν) * g) ↔ SlopesGE (μ - ν) g := by
  rw [SlopesGE, map_mul, dual_lines, Pi.neg_def, slopesLE_lines_const_mul, SlopesGE, neg_sub']

end FontaineMazurTheory.Automorphy
