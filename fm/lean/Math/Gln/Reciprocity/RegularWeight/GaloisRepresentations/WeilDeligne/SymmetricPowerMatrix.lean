import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.AlignedDiagonalPoints
section

open scoped Matrix
open Polynomial

namespace PhiModuleTheory.G.SymmetricPowerMatrixProperties
noncomputable section
variable {A : Type} [CommRing A]

def firstColumnLinearForm (x : Matrix (Fin 2) (Fin 2) A) : A[X] := C (x 0 0) + C (x 1 0) * X
def secondColumnLinearForm (x : Matrix (Fin 2) (Fin 2) A) : A[X] := C (x 0 1) + C (x 1 1) * X

theorem symMat_apply (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) (i j : Fin (k + 1)) :
    DeRhamReciprocity.F.symMat k x i j = (firstColumnLinearForm x ^ (k - j.val) * secondColumnLinearForm x ^ j.val).coeff i.val := rfl

def homog (u0 u1 : A[X]) (a : ℕ) (g : A[X]) : A[X] :=
  ∑ i ∈ Finset.range (a + 1), C (g.coeff i) * u0 ^ (a - i) * u1 ^ i

theorem homog_lin (u0 u1 : A[X]) {a : ℕ} {g : A[X]} (hg : g.natDegree ≤ a) (c d : A) :
    homog u0 u1 (a + 1) (g * (C c + C d * X)) = homog u0 u1 a g * (C c * u0 + C d * u1) := by
  have e : g * (C c + C d * X) = g * C c + g * C d * X := by ring
  have h1 : ∑ i ∈ Finset.range (a + 1 + 1), C ((g * C c).coeff i) * u0 ^ (a + 1 - i) * u1 ^ i =
      homog u0 u1 a g * (C c * u0) := by
    rw [Finset.sum_range_succ, coeff_mul_C, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero,
      zero_mul, zero_mul, add_zero, homog, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : a + 1 - i = a - i + 1 := by have := Finset.mem_range.1 hi; omega
    rw [coeff_mul_C, this, map_mul]; ring
  have h2 : ∑ i ∈ Finset.range (a + 1 + 1), C ((g * C d * X).coeff i) * u0 ^ (a + 1 - i) * u1 ^ i =
      homog u0 u1 a g * (C d * u1) := by
    rw [Finset.sum_range_succ', coeff_mul_X_zero, map_zero, zero_mul, zero_mul, add_zero, homog, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_X, coeff_mul_C, map_mul, show a + 1 - (i + 1) = a - i by omega]; ring
  rw [e, mul_add (homog u0 u1 a g), ← h1, ← h2, homog, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_add, map_add]; ring

theorem lin_deg (c d : A) : (C c + C d * X).natDegree ≤ 1 := by compute_degree

theorem homog_pow (u0 u1 : A[X]) (y : Matrix (Fin 2) (Fin 2) A) (j m : ℕ) :
    (firstColumnLinearForm y ^ m * secondColumnLinearForm y ^ j).natDegree ≤ m + j ∧
    homog u0 u1 (m + j) (firstColumnLinearForm y ^ m * secondColumnLinearForm y ^ j) =
      (C (y 0 0) * u0 + C (y 1 0) * u1) ^ m * (C (y 0 1) * u0 + C (y 1 1) * u1) ^ j := by
  have da : (firstColumnLinearForm y).natDegree ≤ 1 := lin_deg _ _
  have db : (secondColumnLinearForm y).natDegree ≤ 1 := lin_deg _ _
  induction j with
  | zero =>
    induction m with
    | zero => simp [homog]
    | succ m ih =>
      simp only [pow_zero, mul_one] at ih ⊢
      refine ⟨?_, ?_⟩
      · rw [pow_succ]; exact (natDegree_mul_le).trans (by omega)
      · rw [pow_succ]
        have := homog_lin u0 u1 ih.1 (y 0 0) (y 1 0)
        rw [ih.2] at this
        exact this.trans (by ring)
  | succ j ih =>
    refine ⟨?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]; exact (natDegree_mul_le).trans (by omega)
    · rw [pow_succ, ← mul_assoc]
      have := homog_lin u0 u1 ih.1 (y 0 1) (y 1 1)
      rw [ih.2] at this
      exact this.trans (by ring)

theorem lin_mul (x y : Matrix (Fin 2) (Fin 2) A) :
    firstColumnLinearForm (x * y) = C (y 0 0) * firstColumnLinearForm x + C (y 1 0) * secondColumnLinearForm x ∧
      secondColumnLinearForm (x * y) = C (y 0 1) * firstColumnLinearForm x + C (y 1 1) * secondColumnLinearForm x := by
  simp only [firstColumnLinearForm, secondColumnLinearForm, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]; constructor <;> ring

theorem symMat_mul (k : ℕ) (x y : Matrix (Fin 2) (Fin 2) A) :
    DeRhamReciprocity.F.symMat k (x * y) = DeRhamReciprocity.F.symMat k x * DeRhamReciprocity.F.symMat k y := by
  ext i j
  have hj : j.val ≤ k := Nat.lt_succ_iff.1 j.2
  obtain ⟨-, h⟩ := homog_pow (firstColumnLinearForm x) (secondColumnLinearForm x) y j.val (k - j.val)
  rw [Nat.sub_add_cancel hj] at h
  rw [symMat_apply, (lin_mul x y).1, (lin_mul x y).2, ← h, homog, Matrix.mul_apply, finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range (fun l => (C ((firstColumnLinearForm y ^ (k - j.val) * secondColumnLinearForm y ^ j.val).coeff l) *
      firstColumnLinearForm x ^ (k - l) * secondColumnLinearForm x ^ l).coeff i.val)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, coeff_C_mul, symMat_apply, symMat_apply, mul_comm]

theorem symMat_one (k : ℕ) : DeRhamReciprocity.F.symMat k (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  rw [symMat_apply, show firstColumnLinearForm (1 : Matrix (Fin 2) (Fin 2) A) = 1 by simp [firstColumnLinearForm],
    show secondColumnLinearForm (1 : Matrix (Fin 2) (Fin 2) A) = X by simp [secondColumnLinearForm], one_pow, one_mul, coeff_X_pow,
    Matrix.one_apply]
  simp [Fin.ext_iff]

theorem symMat_map {B : Type} [CommRing B] (f : A →+* B) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) :
    DeRhamReciprocity.F.symMat k (x.map f) = (DeRhamReciprocity.F.symMat k x).map f := by
  ext i j
  rw [Matrix.map_apply, symMat_apply, symMat_apply, ← coeff_map]
  simp [firstColumnLinearForm, secondColumnLinearForm, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]

def symPowerGL (k : ℕ) (W : GL (Fin 2) A) : GL (Fin (k + 1)) A :=
  ⟨DeRhamReciprocity.F.symMat k W.val, DeRhamReciprocity.F.symMat k W⁻¹.val, by rw [← symMat_mul, W.mul_inv, symMat_one],
    by rw [← symMat_mul, W.inv_mul, symMat_one]⟩

theorem symPowerGL_val (k : ℕ) (W : GL (Fin 2) A) : (symPowerGL k W).val = DeRhamReciprocity.F.symMat k W.val := rfl

theorem symMat_diag (k : ℕ) (d0 d1 : A) :
    DeRhamReciprocity.F.symMat k (Matrix.diagonal ![d0, d1]) =
      Matrix.diagonal fun j : Fin (k + 1) => d0 ^ (k - j.val) * d1 ^ j.val := by
  ext i j
  rw [symMat_apply, show firstColumnLinearForm (Matrix.diagonal ![d0, d1]) = C d0 by simp [firstColumnLinearForm],
    show secondColumnLinearForm (Matrix.diagonal ![d0, d1]) = C d1 * X by simp [secondColumnLinearForm], mul_pow, ← C_pow, ← C_pow,
    ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, Matrix.diagonal_apply]
  simp only [Fin.ext_iff, eq_comm]
  split_ifs with hh <;> simp [hh]

theorem symMat_tri (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) (h : x 1 0 = 0) :
    (DeRhamReciprocity.F.symMat k x).BlockTriangular id ∧
      ∀ j : Fin (k + 1), DeRhamReciprocity.F.symMat k x j j = x 0 0 ^ (k - j.val) * x 1 1 ^ j.val := by
  have ha : firstColumnLinearForm x = C (x 0 0) := by simp [firstColumnLinearForm, h]
  have db : (secondColumnLinearForm x).natDegree ≤ 1 := lin_deg _ _
  refine ⟨fun i j hij => ?_, fun j => ?_⟩
  · rw [symMat_apply, ha, ← C_pow, coeff_C_mul]
    refine mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt ?_)
    refine (natDegree_pow_le).trans_lt ?_
    have : j.val < i.val := hij
    nlinarith
  · rw [symMat_apply, ha, ← C_pow, coeff_C_mul]
    have := coeff_pow_of_natDegree_le (n := 1) (m := j.val) db
    rw [mul_one] at this
    rw [this]; simp [secondColumnLinearForm]

theorem symMat_cont {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] (k : ℕ) :
    Continuous (DeRhamReciprocity.F.symMat k : Matrix (Fin 2) (Fin 2) B → _) := by
  let U : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) B) := fun i j => MvPolynomial.X (i, j)
  have e : ∀ x : Matrix (Fin 2) (Fin 2) B,
      DeRhamReciprocity.F.symMat k x = (DeRhamReciprocity.F.symMat k U).map (MvPolynomial.eval fun z => x z.1 z.2) := fun x => by
    rw [← symMat_map]; congr 1; ext i j; exact (MvPolynomial.eval_X (f := fun z : Fin 2 × Fin 2 => x z.1 z.2) (i, j)).symm
  rw [show (DeRhamReciprocity.F.symMat k : Matrix (Fin 2) (Fin 2) B → _) = fun x =>
    (DeRhamReciprocity.F.symMat k U).map (MvPolynomial.eval fun z => x z.1 z.2) from funext e]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun z => continuous_id.matrix_elem z.1 z.2)

end
end PhiModuleTheory.G.SymmetricPowerMatrixProperties
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace PhiModuleTheory.G.PurePairMonodromyZero
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem maxGenEigenspace_bot {Φ : Matrix (Fin n) (Fin n) (Qp p)} {α : Qp p} (h : ¬ Φ.charpoly.IsRoot α) :
    Module.End.maxGenEigenspace (Matrix.toLin' Φ) α = ⊥ := by
  by_contra hne
  apply h
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  have hu : Module.End.HasUnifEigenvalue (Matrix.toLin' Φ) α ⊤ := hne
  exact hu.lt (by norm_num)

theorem wt_bot (ι : Qp p ≃+* ℂ) {Φ : Matrix (Fin n) (Fin n) (Qp p)} {c : ℝ}
    (h : ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 ≠ c) : SemistableCompatibility.weightSpace₃ ι Φ c = ⊥ := by
  refine iSup₂_eq_bot.2 fun α hα => maxGenEigenspace_bot fun hr => h α hr hα

theorem wt_top (ι : Qp p ≃+* ℂ) {Φ : Matrix (Fin n) (Fin n) (Qp p)} {c : ℝ}
    (h : ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = c) : SemistableCompatibility.weightSpace₃ ι Φ c = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' Φ)]
  refine iSup_le fun α => ?_
  by_cases hr : Φ.charpoly.IsRoot α
  · exact le_iSup₂_of_le (f := fun α (_ : α ∈ {α : Qp p | ‖ι α‖ ^ 2 = c}) =>
      Module.End.maxGenEigenspace (Matrix.toLin' Φ) α) α (h α hr) le_rfl
  · rw [maxGenEigenspace_bot hr]; exact bot_le

theorem purePair_zero_of_norm_roots (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) (w : ℤ) {Φ : Matrix (Fin n) (Fin n) (Qp p)}
    (h : ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = q ^ w) : SemistableCompatibility.PurePair ι q w Φ 0 := by
  have inj := zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne'
  refine ⟨eq_top_iff.2 (le_iSup_of_le 0 (by rw [add_zero, wt_top ι h])), fun i => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, add_zero, sub_zero]
    exact Set.bijOn_id _
  · have hne : ∀ j : ℤ, j ≠ 0 → SemistableCompatibility.weightSpace₃ ι Φ (q ^ (w + j)) = ⊥ := fun j hj =>
      wt_bot ι fun α hr e => hj (by have := inj ((h α hr).symm.trans e); simp at this; omega)
    rw [hne _ (by exact_mod_cast hi.ne'), show w - (i : ℤ) = w + (-(i : ℤ)) by ring,
      hne _ (by simp; omega), Submodule.bot_coe, Set.bijOn_singleton, zero_pow hi.ne',
      Matrix.zero_mulVec]

end
end PhiModuleTheory.G.PurePairMonodromyZero
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace PhiModuleTheory.G.EigenvectorPurity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section
variable {R : Matrix (Fin n) (Fin n) (Qp p)}

theorem eig_mem {x : Fin n → Qp p} {μ : Qp p} (h : R *ᵥ x = μ • x) :
    x ∈ Module.End.maxGenEigenspace (Matrix.toLin' R) μ :=
  Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, h]))

theorem disjoint_maxGenEigenspace_toLin {μ ν : Qp p} (h : μ ≠ ν) :
    Disjoint (Module.End.maxGenEigenspace (Matrix.toLin' R) μ) (Module.End.maxGenEigenspace (Matrix.toLin' R) ν) :=
  (Module.End.independent_maxGenEigenspace (Matrix.toLin' R)).pairwiseDisjoint h

theorem mem_disj {μ ν : Qp p} (h : μ ≠ ν) {x : Fin n → Qp p}
    (h1 : x ∈ Module.End.maxGenEigenspace (Matrix.toLin' R) μ)
    (h2 : x ∈ Module.End.maxGenEigenspace (Matrix.toLin' R) ν) : x = 0 :=
  (Submodule.disjoint_def.1 (disjoint_maxGenEigenspace_toLin h)) x h1 h2

end

section
variable {R N : Matrix (Fin n) (Fin n) (Qp p)} {u v : Fin n → Qp p} {μ ν : Qp p}

theorem exists_eq_smul_left_of_mem_maxGenEigenspace (hne : μ ≠ ν) (hRv : R *ᵥ v = μ • v) (hRu : R *ᵥ u = ν • u)
    (hsp : ∀ x, ∃ s t : Qp p, x = s • v + t • u) {x : Fin n → Qp p}
    (hx : x ∈ Module.End.maxGenEigenspace (Matrix.toLin' R) μ) : ∃ s : Qp p, x = s • v := by
  obtain ⟨s, t, rfl⟩ := hsp x
  refine ⟨s, ?_⟩
  have h1 : t • u ∈ Module.End.maxGenEigenspace (Matrix.toLin' R) μ := by
    have := Submodule.sub_mem _ hx (Submodule.smul_mem _ s (eig_mem hRv))
    simpa using this
  rw [mem_disj hne h1 (Submodule.smul_mem _ t (eig_mem hRu)), add_zero]

theorem exists_eq_smul_right_of_mem_maxGenEigenspace (hne : μ ≠ ν) (hRv : R *ᵥ v = μ • v) (hRu : R *ᵥ u = ν • u)
    (hsp : ∀ x, ∃ s t : Qp p, x = s • v + t • u) {x : Fin n → Qp p}
    (hx : x ∈ Module.End.maxGenEigenspace (Matrix.toLin' R) ν) : ∃ t : Qp p, x = t • u := by
  obtain ⟨s, t, rfl⟩ := hsp x
  refine ⟨t, ?_⟩
  have h1 : s • v ∈ Module.End.maxGenEigenspace (Matrix.toLin' R) ν := by
    have := Submodule.sub_mem _ hx (Submodule.smul_mem _ t (eig_mem hRu))
    simpa using this
  rw [mem_disj hne (Submodule.smul_mem _ s (eig_mem hRv)) h1, zero_add]

theorem maxGenEigenspace_eq_bot_of_ne_of_ne (hRv : R *ᵥ v = μ • v) (hRu : R *ᵥ u = ν • u)
    (hsp : ∀ x, ∃ s t : Qp p, x = s • v + t • u) {α : Qp p} (h1 : α ≠ μ) (h2 : α ≠ ν) :
    Module.End.maxGenEigenspace (Matrix.toLin' R) α = ⊥ := by
  have hd := (iSupIndep_def.1 (Module.End.independent_maxGenEigenspace (Matrix.toLin' R))) α
  have ht : (⨆ (j) (_ : j ≠ α), Module.End.maxGenEigenspace (Matrix.toLin' R) j) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨s, t, rfl⟩ := hsp x
    refine Submodule.add_mem _ (Submodule.smul_mem _ s ?_) (Submodule.smul_mem _ t ?_)
    · exact (le_iSup₂_of_le (f := fun j (_ : j ≠ α) => Module.End.maxGenEigenspace (Matrix.toLin' R) j)
        μ (Ne.symm h1) le_rfl) (eig_mem hRv)
    · exact (le_iSup₂_of_le (f := fun j (_ : j ≠ α) => Module.End.maxGenEigenspace (Matrix.toLin' R) j)
        ν (Ne.symm h2) le_rfl) (eig_mem hRu)
  rw [ht] at hd
  exact disjoint_top.1 hd

theorem wt_le (ι : Qp p ≃+* ℂ) (hRv : R *ᵥ v = μ • v) (hRu : R *ᵥ u = ν • u)
    (hsp : ∀ x, ∃ s t : Qp p, x = s • v + t • u) (c : ℝ) :
    SemistableCompatibility.weightSpace₃ ι R c ≤ (⨆ (_ : ‖ι μ‖ ^ 2 = c), Module.End.maxGenEigenspace (Matrix.toLin' R) μ) ⊔
      (⨆ (_ : ‖ι ν‖ ^ 2 = c), Module.End.maxGenEigenspace (Matrix.toLin' R) ν) := by
  refine iSup₂_le fun α hα => ?_
  have hα' : ‖ι α‖ ^ 2 = c := hα
  by_cases h1 : α = μ
  · subst h1; exact le_sup_of_le_left (le_iSup_of_le hα' le_rfl)
  by_cases h2 : α = ν
  · subst h2; exact le_sup_of_le_right (le_iSup_of_le hα' le_rfl)
  rw [maxGenEigenspace_eq_bot_of_ne_of_ne hRv hRu hsp h1 h2]; exact bot_le

theorem wt_ge (ι : Qp p ≃+* ℂ) (μ : Qp p) :
    Module.End.maxGenEigenspace (Matrix.toLin' R) μ ≤ SemistableCompatibility.weightSpace₃ ι R (‖ι μ‖ ^ 2) :=
  le_iSup₂_of_le (f := fun α (_ : α ∈ {α : Qp p | ‖ι α‖ ^ 2 = ‖ι μ‖ ^ 2}) =>
    Module.End.maxGenEigenspace (Matrix.toLin' R) α) μ rfl le_rfl

end

theorem pure_eig (ι : Qp p ≃+* ℂ) {Q : ℝ} (hQ : 1 < Q) (w : ℤ) {R N : Matrix (Fin n) (Fin n) (Qp p)}
    {u v : Fin n → Qp p} {μ ν : Qp p} (hRv : R *ᵥ v = μ • v) (hRu : R *ᵥ u = ν • u) (hNv : N *ᵥ v = u)
    (hu0 : u ≠ 0) (hsp : ∀ x, ∃ s t : Qp p, x = s • v + t • u)
    (hμ : ‖ι μ‖ ^ 2 = Q ^ (w + 1)) (hν : ‖ι ν‖ ^ 2 = Q ^ (w - 1)) : SemistableCompatibility.PurePair ι Q w R N := by
  have inj := zpow_right_injective₀ (zero_lt_one.trans hQ) hQ.ne'
  have hne : μ ≠ ν := fun e => by
    rw [e] at hμ
    have := inj (hν.symm.trans hμ)
    omega
  have W1 : SemistableCompatibility.weightSpace₃ ι R (Q ^ (w + 1)) = Module.End.maxGenEigenspace (Matrix.toLin' R) μ := by
    refine le_antisymm ((wt_le ι hRv hRu hsp _).trans (sup_le (iSup_le fun _ => le_rfl) (iSup_le fun h => ?_))) ?_
    · have := inj (hν.symm.trans h); omega
    · rw [← hμ]; exact wt_ge ι μ
  have W2 : SemistableCompatibility.weightSpace₃ ι R (Q ^ (w - 1)) = Module.End.maxGenEigenspace (Matrix.toLin' R) ν := by
    refine le_antisymm ((wt_le ι hRv hRu hsp _).trans (sup_le (iSup_le fun h => ?_) (iSup_le fun _ => le_rfl))) ?_
    · have := inj (hμ.symm.trans h); omega
    · rw [← hν]; exact wt_ge ι ν
  have W0 : ∀ j : ℤ, j ≠ w + 1 → j ≠ w - 1 → SemistableCompatibility.weightSpace₃ ι R (Q ^ j) = ⊥ := fun j h1 h2 =>
    eq_bot_iff.2 ((wt_le ι hRv hRu hsp _).trans (sup_le (iSup_le fun h => absurd (inj (hμ.symm.trans h)).symm h1)
      (iSup_le fun h => absurd (inj (hν.symm.trans h)).symm h2)))
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun i => ?_⟩
  · obtain ⟨s, t, rfl⟩ := hsp x
    refine Submodule.add_mem _ (Submodule.smul_mem _ s (Submodule.mem_iSup_of_mem 1 ?_))
      (Submodule.smul_mem _ t (Submodule.mem_iSup_of_mem (-1) ?_))
    · rw [W1]; exact eig_mem hRv
    · rw [show w + -1 = w - 1 by ring, W2]; exact eig_mem hRu
  match i with
  | 0 =>
    simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, add_zero, sub_zero]
    exact Set.bijOn_id _
  | 1 =>
    simp only [Nat.cast_one, pow_one]
    rw [W1, W2]
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · obtain ⟨s, rfl⟩ := exists_eq_smul_left_of_mem_maxGenEigenspace hne hRv hRu hsp hx
      show N *ᵥ (s • v) ∈ _
      rw [Matrix.mulVec_smul, hNv]; exact Submodule.smul_mem _ _ (eig_mem hRu)
    · obtain ⟨s, rfl⟩ := exists_eq_smul_left_of_mem_maxGenEigenspace hne hRv hRu hsp hx
      obtain ⟨t, rfl⟩ := exists_eq_smul_left_of_mem_maxGenEigenspace hne hRv hRu hsp hy
      simp only [Matrix.mulVec_smul, hNv] at hxy
      rw [smul_left_injective (Qp p) hu0 hxy]
    · obtain ⟨t, rfl⟩ := exists_eq_smul_right_of_mem_maxGenEigenspace hne hRv hRu hsp hy
      exact ⟨t • v, Submodule.smul_mem _ _ (eig_mem hRv), by simp only [Matrix.mulVec_smul, hNv]⟩
  | k + 2 =>
    rw [W0 _ (by push_cast; omega) (by push_cast; omega), W0 _ (by push_cast; omega) (by push_cast; omega),
      Submodule.bot_coe, Set.bijOn_singleton, Matrix.mulVec_zero]

end
end PhiModuleTheory.G.EigenvectorPurity
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace PhiModuleTheory.G.JordanBlockTwo
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def jordanBlockTwoPadic : Matrix (Fin 2) (Fin 2) (Qp p) := (SemistableCompatibility.jordanBlock₂ 2).map (Int.castRingHom (Qp p))

theorem jordanBlockTwoPadic_eq : (jordanBlockTwoPadic : Matrix (Fin 2) (Fin 2) (Qp p)) = !![0, 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jordanBlockTwoPadic, SemistableCompatibility.jordanBlock₂]

def invConjTwo (Y : GL (Fin 2) (Qp p)) (R : Matrix (Fin 2) (Fin 2) (Qp p)) : Matrix (Fin 2) (Fin 2) (Qp p) :=
  Y⁻¹.val * R * Y.val

variable {R N : Matrix (Fin 2) (Fin 2) (Qp p)} {Y : GL (Fin 2) (Qp p)} {q : Qp p}

theorem conj_N (hY : N * Y.val = Y.val * jordanBlockTwoPadic) : Y⁻¹.val * N * Y.val = jordanBlockTwoPadic := by
  rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, Y.inv_mul, Matrix.one_mul]

theorem tri (hrel : q • (R * N) = N * R) (hY : N * Y.val = Y.val * jordanBlockTwoPadic) :
    invConjTwo Y R 1 0 = 0 ∧ invConjTwo Y R 1 1 = q * invConjTwo Y R 0 0 := by
  have hJ := conj_N hY
  have key : q • (invConjTwo Y R * jordanBlockTwoPadic) = jordanBlockTwoPadic * invConjTwo Y R := by
    rw [← hJ, invConjTwo]
    have e1 : Y⁻¹.val * R * Y.val * (Y⁻¹.val * N * Y.val) = Y⁻¹.val * (R * N) * Y.val := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Y.val, Y.mul_inv, Matrix.one_mul]
    have e2 : Y⁻¹.val * N * Y.val * (Y⁻¹.val * R * Y.val) = Y⁻¹.val * (N * R) * Y.val := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Y.val, Y.mul_inv, Matrix.one_mul]
    rw [e1, e2, ← hrel, Matrix.mul_smul, Matrix.smul_mul]
  rw [jordanBlockTwoPadic_eq] at key
  have k00 := congrFun (congrFun key 0) 0
  have k01 := congrFun (congrFun key 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at k00 k01
  exact ⟨k00.symm, k01.symm⟩

def columnGLTwo (Y : GL (Fin 2) (Qp p)) (k : Fin 2) : Fin 2 → Qp p := fun i => Y.val i k

theorem mul_eq_mul_invConjTwo : R * Y.val = Y.val * invConjTwo Y R := by
  rw [invConjTwo, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Y.mul_inv, Matrix.one_mul]

theorem mv_col (M : Matrix (Fin 2) (Fin 2) (Qp p)) (k : Fin 2) : M *ᵥ columnGLTwo Y k = fun i => (M * Y.val) i k := by
  funext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, columnGLTwo]

theorem mulVec_columnGLTwo_zero_eq_smul (hrel : q • (R * N) = N * R) (hY : N * Y.val = Y.val * jordanBlockTwoPadic) :
    R *ᵥ columnGLTwo Y 0 = invConjTwo Y R 0 0 • columnGLTwo Y 0 := by
  rw [mv_col, mul_eq_mul_invConjTwo]; funext i
  simp [Matrix.mul_apply, Fin.sum_univ_two, columnGLTwo, (tri hrel hY).1, mul_comm]

theorem mulVec_columnGLTwo_one_eq_add (hrel : q • (R * N) = N * R) (hY : N * Y.val = Y.val * jordanBlockTwoPadic) :
    R *ᵥ columnGLTwo Y 1 = invConjTwo Y R 0 1 • columnGLTwo Y 0 + (q * invConjTwo Y R 0 0) • columnGLTwo Y 1 := by
  rw [mv_col, mul_eq_mul_invConjTwo]; funext i
  simp [Matrix.mul_apply, Fin.sum_univ_two, columnGLTwo, (tri hrel hY).2]; ring

theorem nilpotent_mulVec_columnGLTwo_one (hY : N * Y.val = Y.val * jordanBlockTwoPadic) : N *ᵥ columnGLTwo Y 1 = columnGLTwo Y 0 := by
  rw [mv_col, hY, jordanBlockTwoPadic_eq]; funext i
  simp [Matrix.mul_apply, Fin.sum_univ_two, columnGLTwo]

theorem col_span (x : Fin 2 → Qp p) : x = (Y⁻¹.val *ᵥ x) 1 • columnGLTwo Y 1 + (Y⁻¹.val *ᵥ x) 0 • columnGLTwo Y 0 := by
  have e : x = Y.val *ᵥ (Y⁻¹.val *ᵥ x) := by rw [Matrix.mulVec_mulVec, Y.mul_inv, Matrix.one_mulVec]
  conv_lhs => rw [e]
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, columnGLTwo]; ring

theorem columnGLTwo_zero_ne_zero : columnGLTwo Y 0 ≠ 0 := fun h => by
  have e : Y⁻¹.val *ᵥ columnGLTwo Y 0 = fun i => (Y⁻¹.val * Y.val) i 0 := by
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, columnGLTwo]
  rw [h, Matrix.mulVec_zero, Y.inv_mul] at e
  have := congrFun e 0
  simp at this

theorem det_R (hrel : q • (R * N) = N * R) (hY : N * Y.val = Y.val * jordanBlockTwoPadic) :
    R.det = invConjTwo Y R 0 0 * (q * invConjTwo Y R 0 0) := by
  have e : (invConjTwo Y R).det = R.det := by
    rw [invConjTwo, Matrix.det_mul, Matrix.det_mul, mul_comm (Y⁻¹.val.det), mul_assoc, ← Matrix.det_mul, Y.inv_mul,
      Matrix.det_one, mul_one]
  rw [← e, Matrix.det_fin_two, (tri hrel hY).1, (tri hrel hY).2]; ring

end
end PhiModuleTheory.G.JordanBlockTwo
end
section

open scoped Matrix
open PadicHodge Polynomial PhiModuleTheory.G.EigenvectorPurity PhiModuleTheory.G.JordanBlockTwo

namespace PhiModuleTheory.G.RankTwoPurity
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {R N : Matrix (Fin 2) (Fin 2) (Qp p)} {Y : GL (Fin 2) (Qp p)} {q : Qp p}

theorem nilpotent_mulVec_columnGLTwo_zero (hY : N * Y.val = Y.val * jordanBlockTwoPadic) : N *ᵥ columnGLTwo Y 0 = 0 := by
  rw [mv_col, hY, jordanBlockTwoPadic_eq]; funext i
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pure2 (ι : Qp p ≃+* ℂ) (hQ : 1 < ‖ι q‖) (w : ℤ) (hrel : q • (R * N) = N * R)
    (hY : N * Y.val = Y.val * jordanBlockTwoPadic) (hdet : ‖ι R.det‖ = ‖ι q‖ ^ w) : SemistableCompatibility.PurePair ι ‖ι q‖ w R N := by
  set a := invConjTwo Y R 0 0 with ha
  set b := invConjTwo Y R 0 1 with hb
  have hQ0 : (0 : ℝ) < ‖ι q‖ := zero_lt_one.trans hQ
  have hn : ‖ι q‖ * ‖ι a‖ ^ 2 = ‖ι q‖ ^ w := by
    rw [← hdet, det_R hrel hY, map_mul, map_mul, norm_mul, norm_mul]; ring
  have hν : ‖ι a‖ ^ 2 = ‖ι q‖ ^ (w - 1) := by
    rw [zpow_sub_one₀ hQ0.ne', ← hn]; field_simp
  have hμ : ‖ι (q * a)‖ ^ 2 = ‖ι q‖ ^ (w + 1) := by
    rw [show w + 1 = (w - 1) + 2 by ring, zpow_add₀ hQ0.ne', ← hν, map_mul, norm_mul]
    norm_num; ring
  have a0 : a ≠ 0 := fun h => by
    have := zpow_pos hQ0 w
    rw [← hn, h, map_zero, norm_zero] at this; simp at this
  have q1 : q ≠ 1 := fun h => by rw [h, map_one, norm_one] at hQ; exact lt_irrefl _ hQ
  have hqa : q * a - a ≠ 0 := by
    rw [show q * a - a = (q - 1) * a by ring]; exact mul_ne_zero (sub_ne_zero.2 q1) a0
  set c := b / (q * a - a) with hc
  have hRv : R *ᵥ (columnGLTwo Y 1 + c • columnGLTwo Y 0) = (q * a) • (columnGLTwo Y 1 + c • columnGLTwo Y 0) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_columnGLTwo_one_eq_add hrel hY, mulVec_columnGLTwo_zero_eq_smul hrel hY]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : c * (q * a - a) = b := by rw [hc]; field_simp
    linear_combination (-columnGLTwo Y 0 i) * this
  have hNv : N *ᵥ (columnGLTwo Y 1 + c • columnGLTwo Y 0) = columnGLTwo Y 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, nilpotent_mulVec_columnGLTwo_one hY, nilpotent_mulVec_columnGLTwo_zero hY, smul_zero, add_zero]
  have hsp : ∀ x, ∃ s t : Qp p, x = s • (columnGLTwo Y 1 + c • columnGLTwo Y 0) + t • columnGLTwo Y 0 := fun x =>
    ⟨(Y⁻¹.val *ᵥ x) 1, (Y⁻¹.val *ᵥ x) 0 - (Y⁻¹.val *ᵥ x) 1 * c, by
      conv_lhs => rw [col_span (Y := Y) x]
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  exact pure_eig ι hQ w hRv (mulVec_columnGLTwo_zero_eq_smul hrel hY) hNv columnGLTwo_zero_ne_zero hsp hμ hν

end
end PhiModuleTheory.G.RankTwoPurity
end
section

open scoped Matrix
open PadicHodge Polynomial PhiModuleTheory.G.JordanBlockTwo

namespace PhiModuleTheory.G.NilpotentTwoByTwoJordanForm
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sq_zero {M : Matrix (Fin 2) (Fin 2) (Qp p)} (h : IsNilpotent M) : M * M = 0 := by
  have h1 : M.charpoly = X ^ 2 := by
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
    simpa [sub_eq_zero] using this
  have := Matrix.aeval_self_charpoly M
  rw [h1] at this
  simpa [sq] using this

theorem rank_pos {M : Matrix (Fin 2) (Fin 2) (Qp p)} (h0 : M ≠ 0) : 0 < M.rank := by
  rw [Nat.pos_iff_ne_zero, Matrix.rank, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h'
  apply h0
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) h'
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem rank_eq_one {M : Matrix (Fin 2) (Fin 2) (Qp p)} (h0 : M ≠ 0) (h : M * M = 0) : M.rank = 1 := by
  have := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
  have := rank_pos h0
  simp at *
  omega

theorem ranks {M : Matrix (Fin 2) (Fin 2) (Qp p)} (h0 : M ≠ 0) (h : M * M = 0) :
    ∀ i : ℕ, (M ^ i).rank = if i = 0 then 2 else if i = 1 then 1 else 0 := fun i => by
  match i with
  | 0 => simp [Matrix.rank_one]
  | 1 => simp [rank_eq_one h0 h]
  | k + 2 => simp [pow_add, sq, h, Matrix.rank_zero]

theorem jordanBlockTwoPadic_sq : (jordanBlockTwoPadic : Matrix (Fin 2) (Fin 2) (Qp p)) * jordanBlockTwoPadic = 0 := by
  rw [jordanBlockTwoPadic_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem jordanBlockTwoPadic_ne : (jordanBlockTwoPadic : Matrix (Fin 2) (Fin 2) (Qp p)) ≠ 0 := fun h => by
  have := congrFun (congrFun h 0) 1
  rw [jordanBlockTwoPadic_eq] at this; simp at this

theorem ex_Y (hW : SemistableCompatibility.T.WeilDeligneLaws p) {N : Matrix (Fin 2) (Fin 2) (Qp p)} (hn : IsNilpotent N) (h0 : N ≠ 0) :
    ∃ Y : GL (Fin 2) (Qp p), N * Y.val = Y.val * jordanBlockTwoPadic :=
  (hW.jordanForm (Qp p) 2 jordanBlockTwoPadic N ⟨2, by rw [sq, jordanBlockTwoPadic_sq]⟩).2.1 fun i => by
    rw [ranks jordanBlockTwoPadic_ne jordanBlockTwoPadic_sq, ranks h0 (sq_zero hn)]

end
end PhiModuleTheory.G.NilpotentTwoByTwoJordanForm
end
section

open scoped Matrix
open PadicHodge Polynomial PhiModuleTheory.G.JordanBlockTwo SemistableCompatibility.WeilGroupFrobeniusDegree

namespace PhiModuleTheory.G.DegreeDeterminantNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem deg_pow {g : Γ p} {a b : ℕ} (h : Deg g a b) (k : ℕ) : Deg (g ^ k) (a * k) (b * k) := by
  induction k with
  | zero => simpa using deg_one
  | succ k ih => rw [pow_succ, mul_add, mul_add, mul_one, mul_one]; exact deg_mul ih h

theorem deg_cancel {g : Γ p} {a b : ℕ} (k : ℕ) (h : Deg g (a + k) (b + k)) : Deg g a b := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (deg_down (by simpa [add_assoc] using h))

variable {H : Subgroup (Γ p)} {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}

theorem r_pow (hm : ∀ g ∈ H, ∀ h ∈ H, SemistableCompatibility.InWeilGroup g → SemistableCompatibility.InWeilGroup h → r (g * h) = r g * r h)
    (hI : ∀ g ∈ H, Deg g 0 0 → r g = 1) {g : Γ p} (hg : g ∈ H) {a b : ℕ} (hd : Deg g a b) (k : ℕ) :
    r (g ^ k) = r g ^ k := by
  induction k with
  | zero => simpa using hI 1 H.one_mem deg_one
  | succ k ih =>
    rw [pow_succ, hm _ (H.pow_mem hg k) _ hg ⟨_, _, deg_pow hd k⟩ ⟨_, _, hd⟩, ih, pow_succ]

theorem r_cmp (hm : ∀ g ∈ H, ∀ h ∈ H, SemistableCompatibility.InWeilGroup g → SemistableCompatibility.InWeilGroup h → r (g * h) = r g * r h)
    (hI : ∀ g ∈ H, Deg g 0 0 → r g = 1) {g g₀ : Γ p} (hg : g ∈ H) (hg₀ : g₀ ∈ H) {f f₀ : ℕ}
    (hd : Deg g 0 f) (hd₀ : Deg g₀ 0 f₀) : r g ^ f₀ = r g₀ ^ f := by
  have d1 := deg_pow hd f₀
  have d2 := deg_inv (deg_pow hd₀ f)
  have d3 : Deg (g ^ f₀ * (g₀ ^ f)⁻¹) 0 0 :=
    deg_cancel (f * f₀) (by simpa [mul_comm] using deg_mul d1 d2)
  have hh : g ^ f₀ * (g₀ ^ f)⁻¹ ∈ H := H.mul_mem (H.pow_mem hg _) (H.inv_mem (H.pow_mem hg₀ _))
  have e : g ^ f₀ = g ^ f₀ * (g₀ ^ f)⁻¹ * g₀ ^ f := by group
  rw [← r_pow hm hI hg hd, ← r_pow hm hI hg₀ hd₀, e, hm _ hh _ (H.pow_mem hg₀ _) ⟨_, _, d3⟩
    ⟨_, _, deg_pow hd₀ f⟩, hI _ hh d3, Matrix.one_mul]

theorem det_norm (ι : Qp p ≃+* ℂ) (w : ℤ) {A B : Matrix (Fin 2) (Fin 2) (Qp p)} {f f₀ : ℕ}
    (hcmp : A ^ f₀ = B ^ f) (hf0 : 0 < f₀) (hdet : ‖ι B.det‖ = ((p : ℝ) ^ f₀) ^ w) :
    ‖ι A.det‖ = ((p : ℝ) ^ f) ^ w := by
  have e := congrArg (fun M => ‖ι M.det‖) hcmp
  simp only [Matrix.det_pow, map_pow, norm_pow] at e
  rw [hdet] at e
  have key : ∀ m k : ℕ, (((p : ℝ) ^ m) ^ w) ^ k = (p : ℝ) ^ ((m : ℤ) * w * k) := fun m k => by
    rw [← zpow_natCast (p : ℝ) m, ← zpow_mul, ← zpow_natCast _ k, ← zpow_mul]
  refine (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (by positivity) _) hf0.ne').1 (e.trans ?_)
  rw [key, key]; congr 1; ring

theorem two_core (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) (w : ℤ) (ρ : LRep p 2) (N : Matrix (Fin 2) (Fin 2) (Qp p))
    (f₀ : ℕ) (g₀ : Γ p) (hWD : IsWeilDeligneRepOf H ρ r N) (hN0 : N ≠ 0) (hI : ∀ g ∈ H, Deg g 0 0 → r g = 1)
    (hg0 : g₀ ∈ H) (hf0 : 0 < f₀) (hd0 : Deg g₀ 0 f₀) (hdet : ‖ι (r g₀).det‖ = ((p : ℝ) ^ f₀) ^ w) :
    SemistableCompatibility.IsWeilDelignePure ι w H ρ ∧ SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) H ρ := by
  obtain ⟨hnil, -, hm, hrel, -⟩ := hW.str 2 H ρ r N hWD
  obtain ⟨Y, hY⟩ := PhiModuleTheory.G.NilpotentTwoByTwoJordanForm.ex_Y hW hnil hN0
  refine ⟨⟨r, N, hWD, fun g hg f hf hd => ?_⟩, ⟨fun g => Y⁻¹.val * r g * Y.val, ?_⟩⟩
  · have hq : ‖ι ((p : Qp p) ^ f)‖ = (p : ℝ) ^ f := by simp [map_pow, norm_pow]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hr := hrel g hg 0 f hd
    rw [pow_zero, one_smul] at hr
    have := PhiModuleTheory.G.RankTwoPurity.pure2 (Y := Y) ι (q := (p : Qp p) ^ f) (by rw [hq]; exact one_lt_pow₀ hp1 hf.ne') w
      hr hY (by rw [hq]; exact det_norm ι w (r_cmp hm hI hg hg0 hd hd0) hf0 hdet)
    rwa [hq] at this
  · have := hW.conj 2 H ρ r N Y hWD
    rw [conj_N hY] at this
    exact this

end
end PhiModuleTheory.G.DegreeDeterminantNorm
end
section

open Polynomial PadicHodge PadicHodge.Z SemistableCompatibility.WeilGroupFrobeniusDegree PhiModuleTheory.G.FrobeniusAtLevel PhiModuleTheory.G.DegreeDeterminantNorm
open scoped Classical

namespace PhiModuleTheory.G.FrobeniusDegreeOpen
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_frobenius_sub_pow_lt_one {g : Γ p} (h : ∀ z, IsFrobeniusPeriodic z → σF g z = z ^ p) (y : Fl p) : nF (σF g y - y ^ p) < 1 := by
  have h1 : nF (y - pi0 p y) < 1 := (pi0_spec y).1
  have hr : IsFrobeniusPeriodic (pi0 p y) := (pi0_spec y).2
  refine (tiltNorm_sub_le_max_sub_sub _ (σF g (pi0 p y)) _).trans_lt (max_lt ?_ ?_)
  · rw [← map_sub, tiltNorm_galois₃]; exact h1
  · rw [h _ hr, ← sub_pow_char, tiltNorm_pow₃]
    exact pow_lt_one₀ (tiltNorm_nonneg₄ _) (by rw [tiltNorm_sub_comm]; exact h1) (Fact.out : p.Prime).ne_zero

theorem deg_frob {g : Γ p} (h : ∀ z, IsFrobeniusPeriodic z → σF g z = z ^ p) : Deg g 1 0 := fun x hx => by
  obtain ⟨y, hy⟩ := untilt_surj (p := p) ⟨x, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩
  have := (tiltNorm_sub_lt_one_iff_untilt _ _).1 (norm_frobenius_sub_pow_lt_one h y)
  rw [untilt_σF, map_pow, hy] at this
  change ‖σC g x - (x : ℂ_[p]) ^ p‖ < 1 at this
  have e : σC g (x : ℂ_[p]) - (x : ℂ_[p]) ^ p = ((g x - x ^ p : Qp p) : ℂ_[p]) := by
    rw [σC_coe, PadicComplex.coe_eq, PadicComplex.coe_eq, PadicComplex.coe_eq, map_sub, map_pow]
  rw [e, PadicComplex.norm_extends] at this
  simpa using this

theorem ex_deg_open {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) :
    ∃ g ∈ U, ∃ f : ℕ, 0 < f ∧ Deg g 0 f := by
  obtain ⟨Fr, hFr⟩ := ex_frob (p := p)
  have d := deg_inv (deg_frob hFr)
  have : Finite (Γ p ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => ((Fr⁻¹ ^ k : Γ p) : Γ p ⧸ U))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨Fr⁻¹ ^ (k + 1), ?_, k + 1, k.succ_pos, by simpa using deg_pow d (k + 1)⟩
  have := QuotientGroup.eq.1 e
  rwa [show i + k + 1 = i + (k + 1) by ring, pow_add, inv_mul_cancel_left] at this

end
end PhiModuleTheory.G.FrobeniusDegreeOpen
end
