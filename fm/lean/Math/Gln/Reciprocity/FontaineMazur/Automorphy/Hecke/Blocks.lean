import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Ideals

noncomputable section

open NumberField Matrix Finset RankinSelbergTheory.SphericalWhittaker

namespace FontaineMazurTheory.Automorphy.Hecke

section

variable {R S : Type} [CommRing R] [CommRing S] {k l n n' : ℕ}

def glue : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R ≃+* Matrix (Fin (k + l)) (Fin (k + l)) R :=
  (reindexAlgEquiv R R finSumFinEquiv).toRingEquiv

theorem glue_apply (A : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) (i j) : glue A i j = A (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

theorem det_glue (A : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) : (glue A).det = A.det := det_submatrix_equiv_self _ _

theorem levi_val (m : GL (Fin k) R × GL (Fin l) R) : (levi m).val = glue (fromBlocks m.1.val 0 0 m.2.val) := rfl

def shear (x : Matrix (Fin k) (Fin l) R) : GL (Fin (k + l)) R :=
  ⟨glue (fromBlocks 1 x 0 1), glue (fromBlocks 1 (-x) 0 1), by simp [← map_mul, fromBlocks_multiply],
    by simp [← map_mul, fromBlocks_multiply]⟩

theorem shear_val (x : Matrix (Fin k) (Fin l) R) : (shear x).val = glue (fromBlocks 1 x 0 1) := rfl

@[simp] theorem shear_zero : shear (0 : Matrix (Fin k) (Fin l) R) = 1 := Units.ext (by simp [shear_val])

theorem map_levi (φ : R →+* S) (m : GL (Fin k) R × GL (Fin l) R) :
    GeneralLinearGroup.map φ (levi m) = levi (GeneralLinearGroup.map φ m.1, GeneralLinearGroup.map φ m.2) :=
  GeneralLinearGroup.ext <| by simp [Fin.forall_fin_add, levi_val, glue_apply]

theorem map_shear (φ : R →+* S) (x : Matrix (Fin k) (Fin l) R) : GeneralLinearGroup.map φ (shear x) = shear (x.map φ) :=
  GeneralLinearGroup.ext <| by simp [Fin.forall_fin_add, shear_val, glue_apply, Matrix.one_apply]

theorem dual_levi (m : GL (Fin k) R × GL (Fin l) R) : dual (levi m) = levi (dual m.1, dual m.2) := GeneralLinearGroup.ext <| by
  simp only [val_dual, ← map_inv, levi_val]; simp [Fin.forall_fin_add, glue_apply]

theorem levi_mul_shear (m : GL (Fin k) R × GL (Fin l) R) (x : Matrix (Fin k) (Fin l) R) :
    levi m * shear x = shear (m.1.val * x * (m.2⁻¹).val) * levi m :=
  Units.ext (by simp [levi_val, shear_val, ← map_mul, fromBlocks_multiply])

theorem shear_eq_radical (x : Matrix (Fin k) (Fin l) R) : shear x = radical k (shear x).val := GeneralLinearGroup.ext fun i j => by
  change _ = if i < j then if i.val < k ∧ k ≤ j.val then (shear x).val i j else 0 else if i = j then 1 else 0
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [shear_val, glue_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, Fin.lt_def, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd] <;> split_ifs <;> first | rfl | omega

def renumber (σ : Fin n ≃ Fin n') : GL (Fin n') R →* GL (Fin n) R := Units.map (reindexAlgEquiv R R σ.symm).toMonoidHom

theorem renumber_apply (σ : Fin n ≃ Fin n') (g : GL (Fin n') R) (i j) : (renumber σ g).val i j = g.val (σ i) (σ j) := rfl

end

variable {K : Type} [Field K] [NumberField K] {v : Place K} {k l n n' : ℕ}

theorem levi_pair_mem_maximalCompact {x : Local v k} {y : Local v l} (hx : x ∈ RamanujanSelberg.KO v k) (hy : y ∈ RamanujanSelberg.KO v l) : levi (x, y) ∈ RamanujanSelberg.KO v (k + l) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
  exact ⟨levi (x, y), map_levi _ _⟩

theorem exists_renumber_eq (v : Place K) (σ : Fin n ≃ Fin n) : ∃ P ∈ RamanujanSelberg.KO v n, ∀ g, renumber σ g = P * g * P⁻¹ := by
  refine ⟨⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix, ?_, ?_⟩, mem_maximalCompact_iff_integral_inv.2 ⟨fun i j => ?_, fun i j => ?_⟩, fun g => ?_⟩
  iterate 2 simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
  iterate 2 simp only [Units.inv_mk, PEquiv.toMatrix_apply]; split_ifs <;> simp
  ext i j; simp [renumber_apply, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]

private theorem sum_hermite {F : Local v (k + l) → ℂ} (left : ∀ x g, F (shear x * g) = F g) (μ : Fin k → ℕ) (ν : Fin l → ℕ) :
    ∑ h ∈ HeckeCosetRepresentatives₆ v (Fin.append μ ν), F h = root v ^ (2 * l * ∑ i, μ i) * ∑ x ∈ HeckeCosetRepresentatives₆ v μ, ∑ y ∈ HeckeCosetRepresentatives₆ v ν, F (levi (x, y)) := by
  let X := Fintype.piFinset fun i : Fin k => Fintype.piFinset fun _ : Fin l => TT v (μ i)
  have card : (#X : ℂ) = root v ^ (2 * l * ∑ i, μ i) := by
    have (m : ℕ) : (#(TT v m) : ℂ) = (root v ^ 2) ^ m := by rw [root_sq]; exact_mod_cast (ex_T v m).choose_spec.1
    simp only [X, Fintype.card_piFinset, Nat.cast_prod, this, prod_const, card_univ, Fintype.card_fin, mul_sum, ← prod_pow_eq_pow_sum, Nat.cast_pow]
    exact prod_congr rfl fun _ _ => by ring
  obtain ⟨P, hP, val⟩ : ∃ P : (Fin k → Fin l → v.adicCompletion K) × Local v k × Local v l → Local v (k + l),
      (∀ p, F (P p) = F (levi p.2)) ∧ ∀ p, (P p).val = glue (fromBlocks p.2.1.val (.of p.1) 0 p.2.2.val) :=
    ⟨fun p => shear (Matrix.of p.1 * (p.2.2⁻¹).val) * levi p.2, fun _ => left _ _, fun p => by
      simp [levi_val, shear_val, ← map_mul, fromBlocks_multiply]⟩
  have lt (i : Fin k) (j : Fin l) : i.castAdd l < j.natAdd k := by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have mem (p) : P p ∈ HeckeCosetRepresentatives₆ v (Fin.append μ ν) ↔ p ∈ X ×ˢ HeckeCosetRepresentatives₆ v μ ×ˢ HeckeCosetRepresentatives₆ v ν := by
    simp [mem_Hs, IsHermiteNormalForm, val, X, Fin.forall_fin_add, glue_apply, lt, (lt _ _).not_gt, (Fin.strictMono_castAdd l).lt_iff_lt, forall_and]
    tauto
  rw [← sum_nbij P (fun p => (mem p).2) (fun p _ q _ e => ?_) (fun h hh => ?_) fun p _ => (hP p).symm]
  · simp [sum_product, card]
  · obtain ⟨a, b, -, c⟩ := fromBlocks_inj.1 (glue.injective ((val p).symm.trans (e ▸ val q)))
    exact Prod.ext b (Prod.ext (Units.ext a) (Units.ext c))
  obtain ⟨A, hA⟩ := glue.surjective h.val
  have zero : A.toBlocks₂₁ = 0 := Matrix.ext fun i j => by simpa [← hA, glue_apply, toBlocks₂₁] using (mem_Hs.1 hh).1 _ _ (lt j i)
  rw [← fromBlocks_toBlocks A, zero] at hA
  have det := h.det_ne_zero
  rw [← hA, det_glue, det_fromBlocks_zero₂₁, mul_ne_zero_iff] at det
  have e : P (A.toBlocks₁₂, .mkOfDetNeZero _ det.1, .mkOfDetNeZero _ det.2) = h := Units.ext ((val _).trans hA)
  exact ⟨_, (mem _).1 (e.symm ▸ hh), e⟩

private theorem sum_append (f : (Fin (k + l) → ℕ) → ℂ) (m : ℕ) : ∑ μ ∈ piAntidiag univ m, f μ =
    ∑ p ∈ antidiagonal m, ∑ μ ∈ piAntidiag univ p.1, ∑ ν ∈ piAntidiag univ p.2, f (Fin.append μ ν) := by
  rw [← sum_fiberwise_of_maps_to (t := antidiagonal m) (g := fun μ => (∑ i, μ (Fin.castAdd l i), ∑ i, μ (Fin.natAdd k i)))
    (by simp [Fin.sum_univ_add])]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_product']
  refine (sum_equiv (Fin.appendEquiv k l) (fun x => ?_) fun _ _ => rfl).symm
  simp +contextual [Fin.sum_univ_add, Prod.ext_iff, mem_antidiagonal.1 hp]

def Splits (s : ℝ) (F : Local v (k + l) → ℂ) : Prop := ∀ m, act (complete v (k + l) m) F 1 =
  ∑ p ∈ antidiagonal m, Real.exp (s * (l * p.1 - k * p.2) * Real.log (RamanujanSelberg.q v) / 2) *
    act (complete v k p.1) (fun x => act (complete v l p.2) (fun y => F (levi (x, y))) 1) 1

private theorem act_complete' {F : Local v n → ℂ} (hF : Fixed (RamanujanSelberg.KO v n) F) (m : ℕ) : act (complete v n m) F 1 =
    Real.exp (-((n : ℝ) - 1) / 2 * (m * Real.log (RamanujanSelberg.q v))) * ∑ μ ∈ piAntidiag univ m, ∑ h ∈ HeckeCosetRepresentatives₆ v μ, F h := by
  have (h : Local v n) : F (rep (h : _ ⧸ RamanujanSelberg.KO v n)) = F h := hF.eq (mk_rep _)
  simp [complete_eq, sum_layerCosets, this]

theorem splits_upper {F : Local v (k + l) → ℂ} (hF : Fixed (RamanujanSelberg.KO v (k + l)) F) (left : ∀ x g, F (shear x * g) = F g) :
    Splits 1 F := fun m => by
  have fix₁ (c) (hc : c ∈ RamanujanSelberg.KO v k) (x y) : F (levi (x * c, y)) = F (levi (x, y)) := by
    simpa [← map_mul] using hF _ (levi_pair_mem_maximalCompact hc (one_mem _)) (levi (x, y))
  have fix₂ (x) : Fixed (RamanujanSelberg.KO v l) fun y => F (levi (x, y)) := fun c hc y => by
    simpa [← map_mul] using hF _ (levi_pair_mem_maximalCompact (one_mem _) hc) (levi (x, y))
  rw [act_complete' hF, sum_append, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [act_complete' fun c hc x => by simp only [fix₁ c hc]]
  simp only [act_complete' (fix₂ _), sum_hermite left]
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun μ hμ => ?_
  rw [← mul_sum, ← mul_sum, sum_comm, (mem_piAntidiag.1 hμ).1, root_eq_exp, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← mem_antidiagonal.1 hp]
  simp only [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; push_cast; ring

theorem splits_lower {F : Local v (k + l) → ℂ} (hF : Fixed (RamanujanSelberg.KO v (k + l)) F) (left : ∀ x g, F (dual (shear x) * g) = F g) :
    Splits (-1) F := fun m => by
  have move {n'} (σ : Fin (k + l) ≃ Fin n') : Fixed (RamanujanSelberg.KO v n') (fun g => F (renumber σ g)) ∧
      act (complete v n' m) (fun g => F (renumber σ g)) 1 = act (complete v (k + l) m) F 1 := by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
    obtain ⟨P, hP, e⟩ := exists_renumber_eq v σ
    simp only [e, hF _ (inv_mem hP)]
    exact ⟨hF.left P, by rw [← act_left, mul_one, ← one_mul P, complete_mem F hF P hP]⟩
  obtain ⟨fix, eq⟩ := move finAddFlip
  have flip (x : Local v k) (y : Local v l) : renumber finAddFlip (levi (y, x)) = levi (x, y) :=
    GeneralLinearGroup.ext <| by simp [renumber_apply, Fin.forall_fin_add, levi_val, glue_apply]
  have flip' (x : Matrix (Fin l) (Fin k) (v.adicCompletion K)) : renumber finAddFlip (shear x) = dual (shear (-xᵀ)) :=
    GeneralLinearGroup.ext <| by simp [renumber_apply, Fin.forall_fin_add, shear, glue_apply, Matrix.one_apply, eq_comm]
  rw [← eq, splits_upper fix (fun x g => by simp only [map_mul, flip', left]) m, ← Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun p _ => ?_
  rw [act_swap]
  simp only [flip, Prod.fst_swap, Prod.snd_swap]
  congr 3; ring

end FontaineMazurTheory.Automorphy.Hecke
