import Gln.GaussianModel.SteinbergForms.Deformation.Shells.FrobeniusKernels
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.FixedPoints
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Ball
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.RemainingPrimes
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticesCocompact

noncomputable section

namespace SteinbergForms.Deform.Shell

open Abelian SteinbergRankThree.Half Filter IsUltrametricDist Topology Matrix
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum] {ι : Type} [Fintype ι] {x : ι → Cl} {B : ℝ≥0} {ψ : Germ ι ι Cl}

def comb (A : Mat Cl) (r : Fin n → MvPowerSeries ι Cl) (j : Fin n) : MvPowerSeries ι Cl := ∑ l, A l j • r l

omit [Fintype ι] in
theorem comb_comb (A B) (r : Fin n → MvPowerSeries ι Cl) : comb B (comb A r) = comb (A * B) r := by
  ext1; simp only [comb, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]; exact Finset.sum_comm

omit [Fintype ι] in
@[simp] theorem comb_one (r : Fin n → MvPowerSeries ι Cl) : comb 1 r = r := by ext1; simp [comb, Matrix.one_apply]

theorem comb_near {r s : Fin n → MvPowerSeries ι Cl} (h : ∀ j, GaussLe 1 B (ψ.pull (r j) - s j)) (A j) :
    GaussLe 1 (‖A‖₊ * B) (ψ.pull (comb A r j) - comb A s j) := by
  simp only [comb, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  exact .sum fun l _ => ((h l).smul _).mono le_rfl (mul_le_mul_left (nnnorm_le_iff.1 le_rfl ..) _)

theorem exists_matL_near (i) (A : Mat ℚ_[ℓ]) (p : 0 < B) : ∃ δ, ‖baseChangeMatrixHom i δ - A.map (algebraMap _ Cl)‖₊ < B := by
  obtain ⟨δ, h⟩ := (atL i).denseRange_mat.exists_dist_lt A (NNReal.coe_pos.2 p)
  rw [dist_eq_norm'] at h
  exact ⟨δ, (nnnorm_lt_iff p).2 fun j k => by simpa [baseChangeMatrixHom_apply, ← map_sub] using (nnnorm_lt_iff p).1 h j k⟩

theorem IsEigen.bounds {i τ V} (h : IsEigen i τ V) : (∀ k, V.1 (.last m) k = 1) ∧ (∀ j k, ‖V.1 j k‖₊ = 1) ∧ ∀ j k, ‖V⁻¹.1 j k‖₊ = 1 := by
  choose y r e using h.col
  choose z s c o f using h.row
  exact ⟨by simp [e], by simp [e, Hs.nnnorm_vec_eq_one (r _)], fun j k => by rw [f]; simp [o, Hs.nnnorm_vec_eq_one (s _)]⟩

def wrap (B : Type) [DivisionRing B] [Algebra F B] [Cyclic B] (c : Fin n) : M := if c = .last m then algebraMap F M (Cyclic.param B) else 1

variable (ι) in
structure Dieudonne extends Frobenius ι where
  base : Pr → M →+* Cl
  base_eq {p : Pr} {i : Fin 2} : (∀ a, base p (algebraMap F M a) = algebraMap _ _ (embL i a)) ↔ p = lam i
  separated (p : Pr) : Separated (base p)
  elt : F
  π_eq (p : Pr) : π p = base p (algebraMap F M elt)
  Acts : D' → Germ ι ι Cl → Prop
  acts_int {δ : D'} {ψ : Germ ι ι Cl} : Acts δ ψ → ψ.IsInt
  acts_mul {δ ε : D'} {ψ χ : Germ ι ι Cl} : Acts δ ψ → Acts ε χ → Acts (δ * ε) (χ.comp ψ)
  acts_iterate (j : ℕ) : Acts (elt ^ j • 1) (φ.iterate j)
  acts_near : ∃ r < 1, ∀ j ψ, Acts (elt ^ j • 1) ψ → ∀ b, GaussLe 1 r (ψ b - .X b ^ toFrobenius.q ^ j)
  exists_acts (δ : D') : ∃ f : F, f ≠ 0 ∧ ∃ ψ, Acts (f • δ) ψ
  exists_lift (γ : Γ) : ∃ (j : ℕ) (ψ : _), Acts (elt ^ j • γ.1.1) ψ
  ρ : Pr → Fin n → D' →+* Mat Cl
  ρ_ofM (p : Pr) (k : Fin n) (x : M) : ρ p k (ofM x) = diagonal (chr (chr (base p) k) · x)
  pull (δ : D') : ∃ C, ∀ ψ, Acts δ ψ → ∀ p k c, GaussLe 1 C (ψ.pull (toFormal.L p (k + c) c) - comb (ρ p k δ) (fun c => toFormal.L p (k + c) c) c)
  balance (p : Pr) (k : ℤ) (δ : D') : ∃ t, ∀ c : Fin n,
    ‖ρ p (idx k) δ c (c + 1)‖₊ * lev (stair (kind p) (k + c + 1) - stair (kind p) (k + c)) = t * ‖base p (wrap D c)‖₊

def pivot (o : Option (Fin 2)) : Fin n := if o = some 0 then .last m else 0

theorem idx_sub (j k : Fin n) : idx (j - k) = j - k := eq_sub_of_add_eq (by simpa using (idx_add (j - k) k).symm)

namespace Dieudonne

variable (S : Dieudonne ι)

theorem exists_scaling (p) (k : ℤ) (o : Fin n) {σ : D' →+* Mat Cl} (h : ∀ x, σ (ofM x) = diagonal (chr (chr (S.base p) (idx k)) · x)) (δ) (u : ℝ)
    (w : ∀ c, ‖S.base p (wrap D c)‖₊ = ‖σ δ c (c + 1)‖₊ * lev (if c = .last m then dim (S.kind p) - n * u else 0)) :
    ∃ e : Fin n → Cl, e o = 1 ∧ (∀ δ j c, e j * S.ρ p (idx k) δ j c = σ δ j c * e c) ∧
      ∀ c : Fin n, ‖e c‖₊ = lev (stair (S.kind p) (k + o) - stair (S.kind p) (k + c) + (c - o) * u) := by
  obtain ⟨e, z, E⟩ := Separated.exists_diagonal (fun i j => by simpa only [chr_chr, add_right_inj] using S.separated p (idx k + i) (idx k + j)) (S.ρ_ofM p (idx k)) h
  choose f N using fun c => exists_lev (nnnorm_ne_zero_iff.2 (z c))
  obtain ⟨t, b⟩ := S.balance p k δ
  let g (c : Fin n) : ℝ := f (c + 1) + (stair (S.kind p) (k + c + 1) - stair (S.kind p) (k + c)) - f c - if c = .last m then dim (S.kind p) - n * u else 0
  have T (c) : lev (g c) = t := by
    have x := congr(‖$(E δ c (c + 1))‖₊)
    have y : ‖σ δ c (c + 1)‖₊ ≠ 0 := left_ne_zero_of_mul ((w c).symm.trans_ne (by unfold wrap; split_ifs <;> simp [Cyclic.param_ne_zero]))
    simp only [nnnorm_mul, N] at x
    unfold g; rw [lev_sub, lev_sub, lev_add, div_div, div_eq_iff (by simp), ← mul_right_inj' y, ← mul_assoc, ← x, mul_assoc, b, w]; ring
  replace T (c) : g c = g 0 := lev_inj.1 ((T c).trans (T 0).symm)
  generalize g 0 = v at T
  have L (c : Fin n) : f c + stair (S.kind p) (k + c) = f 0 + stair (S.kind p) k + c * v := by
    induction c using Fin.induction with
    | zero => simp
    | succ c a => have := T c.castSucc; simp [g, ← add_assoc] at this a ⊢; linarith
  obtain rfl : v = u := by
    have x := T (.last m); have y := L (.last m); have z := (isStair (S.kind p)).period k
    push_cast at z; simp [g, add_assoc, z] at x y
    exact mul_left_cancel₀ (m.cast_add_one_ne_zero (R := ℝ)) (by linarith)
  refine ⟨fun c => e c / e o, div_self (z o), fun δ j c => by rw [div_mul_eq_mul_div, E, mul_div_assoc], fun c => ?_⟩
  rw [nnnorm_div, N, N, ← lev_sub, lev_inj]; linarith [L c, L o]

theorem ρ_le {p} (h : S.kind p = none) (k) (γ : Γ) (j c) : ‖S.ρ p k γ.1.1 j c‖₊ ≤ 1 := by
  have r (i) : (chr (S.base p) (idx k)).comp (algebraMap F M) ≠ (algebraMap ℚ_[ℓ] Cl).comp (embL i) := fun e => by
    simp [S.base_eq.1 fun a => (chr_algebraMap ..).symm.trans (RingHom.congr_fun e a)] at h
  obtain ⟨e, -, E, N⟩ := S.exists_scaling p k 0 (σ := (chr (S.base p) (idx k)).mapMatrix.comp matM.toRingHom) (by simp [matM_ofM, chr_apply (chr _ _)]) Cyclic.gen 1
    fun c => by
      have := norm_param_rest r
      rw [← coe_nnnorm, ← coe_nnnorm, NNReal.coe_inj] at this
      have e : c + 1 = 0 ↔ c = .last m := by rw [← Fin.last_add_one, add_left_inj]
      by_cases l : c = .last m <;> simp_all [wrap, Cyclic.matM_gen, dim]
  have := congr(‖$(E γ.1.1 j c)‖₊)
  simp only [nnnorm_mul, N, h, stair] at this
  refine le_trans (b := ‖chr (S.base p) (idx k) (matM γ.1.1 j c)‖₊) ?_ (norm_matM_lattice_le_one r γ j c); simpa using this.le

theorem base_lam (i a) : S.base (S.lam i) (algebraMap F M a) = algebraMap _ _ (embL i a) := S.base_eq.2 rfl a

def V (i : Fin 2) : GL (Fin n) Cl := ((S.separated _).exists_eigen (S.base_lam i)).choose

theorem isEigen (i) : IsEigen i (S.base (S.lam i)) (S.V i) := Exists.choose_spec _

theorem V_le (i) : ‖(S.V i).1‖₊ ≤ 1 := nnnorm_le_iff.2 fun j k => ((S.isEigen i).bounds.2.1 j k).le

theorem V_inv_le (i) : ‖(S.V i)⁻¹.1‖₊ ≤ 1 := nnnorm_le_iff.2 fun j k => ((S.isEigen i).bounds.2.2 j k).le

theorem exists_rows (p) (k : Fin n) : ∃ P : GL (Fin n) Cl, (S.kind p = none → P = 1) ∧ ∀ i, p = S.lam i →
    (∀ δ, P.1 * S.ρ p (k - pivot i) δ = baseChangeMatrixHom i δ * P.1) ∧ ∃ e : Fin n → Cl, e (pivot i) = 1 ∧ (∀ j c, P.1 j c = (S.V i).1 j (k - pivot i + c) * e c) ∧
      ∀ c : Fin n, ‖e c‖₊ = lev (stair i k - stair i (k - pivot i + c) + (c - pivot i) * (1 - i.1)) := by
  obtain h | ⟨i, h⟩ := (S.kind p).eq_none_or_eq_some
  · exact ⟨1, fun _ => rfl, fun i e => by simp [e] at h⟩
  obtain rfl := S.kind_eq.1 h
  obtain ⟨σ, s⟩ : ∃ σ : D' →+* Mat Cl, ∀ δ j c, σ δ j c = ((S.V i)⁻¹.1 * baseChangeMatrixHom i δ * (S.V i).1) (k - pivot i + j) (k - pivot i + c) :=
    ⟨(reindexAlgEquiv Cl Cl (Equiv.addLeft (k - pivot i)).symm).toRingHom.comp ((MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (S.V i)⁻¹)).comp (baseChangeMatrixHom i)),
      fun _ _ _ => rfl⟩
  obtain ⟨δ, l⟩ := exists_matL_near i (single 0 0 1) one_pos
  have o (j c) : ‖((S.V i)⁻¹.1 * baseChangeMatrixHom i δ * (S.V i).1) j c‖₊ = 1 := by
    have := nnnorm_le_iff.1 (nnnorm_mul_le (nnnorm_mul_le (S.V_inv_le i) le_rfl (B := baseChangeMatrixHom i δ - (single 0 0 1).map (algebraMap ℚ_[ℓ] Cl))) (S.V_le i)) j c
    rw [mul_one, one_mul, mul_sub, sub_mul] at this
    exact eq_of_sub_lt (this.trans_lt l) (by simp [Matrix.mul_apply, single_apply, ite_and, (S.isEigen i).bounds, -coe_units_inv])
  obtain ⟨e, one, E, N⟩ := S.exists_scaling (S.lam i) (k - pivot i) (pivot i) (σ := σ)
    (fun x => by ext j c; rw [s, mul_assoc, (S.isEigen i).mul, Units.inv_mul_cancel_left]; simp [diagonal_apply, chr_chr, idx_sub]) δ (1 - i.1) fun c => by
      rw [s, o, one_mul, wrap, h]; split_ifs
      swap; · simp
      rw [S.base_lam, nnnorm_algebraMap']; ext
      obtain rfl | rfl := zero_or_one i <;> simp [dim, lev_neg, lev_one, norm_param_zero, norm_param_one]
  rw [idx_sub] at E; rw [h, sub_add_cancel] at N
  obtain ⟨P, hP⟩ : IsUnit ((S.V i).1.submatrix (Equiv.refl _) (Equiv.addLeft (k - pivot i)) * diagonal e) :=
    ((isUnit_submatrix_equiv _ _).2 (S.V i).isUnit).mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun c => .mk0 _ (nnnorm_ne_zero_iff.1 (by simp [N]))))
  replace hP (j c) : P.1 j c = (S.V i).1 j (k - pivot i + c) * e c := by rw [hP, mul_diagonal]; rfl
  refine ⟨P, by simp, fun j x => ?_⟩
  obtain rfl : i = j := by simpa using congrArg S.kind x
  refine ⟨fun δ => ?_, e, one, hP, N⟩
  ext j c
  trans ((S.V i).1 * ((S.V i)⁻¹.1 * baseChangeMatrixHom i δ * (S.V i).1)) j (k - pivot i + c) * e c
  · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Fintype.sum_equiv (.addLeft (k - pivot i)) _ _ fun l => by rw [hP, mul_assoc, E, s, ← mul_assoc]; rfl
  · rw [mul_assoc, Units.mul_inv_cancel_left]; simp only [Matrix.mul_apply, hP, Finset.sum_mul, mul_assoc]

def P (p : S.Pr) (k : Fin n) : GL (Fin n) Cl := (S.exists_rows p k).choose

def row (p : S.Pr) (k c : Fin n) : MvPowerSeries ι Cl := S.L p (k - pivot (S.kind p) + c) c

def Y (p : S.Pr) (k : Fin n) : Fin n → MvPowerSeries ι Cl := comb (S.P p k)⁻¹.1 (S.row p k)

def act (p : S.Pr) (k : Fin n) : D' →+* Mat Cl := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (S.P p k))).comp (S.ρ p (k - pivot (S.kind p)))

theorem act_apply (p k δ) : S.act p k δ = (S.P p k).1 * S.ρ p (k - pivot (S.kind p)) δ * (S.P p k)⁻¹.1 := rfl

@[simp] theorem act_lam (i k δ) : S.act (S.lam i) k δ = baseChangeMatrixHom i δ := by
  rw [act_apply, Units.mul_inv_eq_iff_eq_mul, S.kind_lam]; exact ((S.exists_rows _ k).choose_spec.2 i rfl).1 δ

theorem act_le {p} (h : S.kind p = none) (k) (γ : Γ) (j c) : ‖S.act p k γ.1.1 j c‖₊ ≤ 1 := by
  rw [act_apply, P, (S.exists_rows p k).choose_spec.1 h]; simpa using S.ρ_le h _ γ j c

theorem act_smul (p k) (f : F) (δ) : S.act p k (f • δ) = S.base p (algebraMap F M f) • S.act p k δ := by
  rw [act_apply, Algebra.smul_def f, ← (ofM (B := D')).commutes, map_mul, S.ρ_ofM]; simp [← smul_eq_diagonal_mul, act_apply]

theorem comb_Y (p k) : comb (S.P p k).1 (S.Y p k) = S.row p k := by rw [Y, comb_comb, Units.inv_mul, comb_one]

theorem pull_Y (δ) : ∃ C, ∀ ψ, S.Acts δ ψ → ∀ p k j, GaussLe 1 C (ψ.pull (S.Y p k j) - comb (S.act p k δ) (S.Y p k) j) := by
  obtain ⟨C, h⟩ := S.pull δ
  obtain ⟨K, l⟩ := Finite.exists_le fun a : S.Pr × Fin n => ‖(S.P a.1 a.2)⁻¹.1‖₊ * C
  refine ⟨K, fun ψ a p k j => ?_⟩
  rw [act_apply, ← comb_comb, ← comb_comb, comb_Y]; exact (comb_near (h ψ a p _) _ j).mono le_rfl (l (p, k))

theorem Y_mem (p k j) : S.Y p k j ∈ analytic ι := by unfold Y comb row; exact sum_mem fun _ _ => Subalgebra.smul_mem _ (S.L_mem ..) _

def mat (p : S.Pr) (k : ℕ) (x : ι → Cl) : Mat Cl := .of fun r j => S.π p ^ k * ev (S.Y p r j) x

theorem ev_comb (l : ‖x‖₊ < 1) (p k A r j) : S.π p ^ k * ev (comb A (S.Y p r) j) x = (S.mat p k x * A) r j := by
  rw [comb, ev_sum (fun _ _ => Subalgebra.smul_mem _ (S.Y_mem ..) _) l, Finset.mul_sum, Matrix.mul_apply]
  congr! 1; rw [ev_smul, mat, of_apply]; ring

theorem val_eq (l : ‖x‖₊ < 1) (p k r c) : S.val k x p (r - pivot (S.kind p) + c) c = (S.mat p k x * (S.P p r).1) r c := by rw [← S.ev_comb l, comb_Y]; rfl

theorem mat_eq (l : ‖x‖₊ < 1) (p k r j) : S.mat p k x r j = ∑ c, (S.P p r)⁻¹.1 c j * S.val k x p (r - pivot (S.kind p) + c) c := by
  rw [mat, of_apply, Y, comb, ev_sum (fun _ _ => Subalgebra.smul_mem _ (by exact S.L_mem ..) _) l, Finset.mul_sum]
  congr! 1; rw [ev_smul, mul_left_comm]; rfl

theorem val_rest (l : ‖x‖₊ < 1) {p} (h : S.kind p = none) (k r c) : S.val k x p (r + c) c = S.mat p k x r c := by
  have := S.val_eq l p k r c
  rw [P, (S.exists_rows p r).choose_spec.1 h] at this; simpa [h, pivot] using this

theorem val_lam (l : ‖x‖₊ < 1) (i : Fin 2) (k) (r c : Fin n) : ∃ e : Cl, (c = pivot i → e = 1) ∧ ‖e‖₊ = lev (stair i r - stair i (r - pivot i + c) + (c - pivot i) * (1 - i.1)) ∧
    S.val k x (S.lam i) (r - pivot i + c) c = e * (S.mat (S.lam i) k x * (S.V i).1) r (r - pivot i + c) := by
  obtain ⟨e, o, E, N⟩ := ((S.exists_rows _ r).choose_spec.2 i rfl).2
  refine ⟨e c, (· ▸ o), N c, ?_⟩
  have := S.val_eq l (S.lam i) k r c
  rw [S.kind_lam] at this; rw [this, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]; congr! 1; rw [P, E]; ring

theorem mat_ev (δ) (p : 0 < B) : ∀ᶠ k in atTop, ∀ ψ, S.Acts δ ψ → ∀ x, ‖x‖₊ < 1 → ∀ p r j, ‖S.mat p k (ψ.ev x) r j - (S.mat p k x * S.act p r δ) r j‖₊ ≤ B := by
  obtain ⟨C, h⟩ := S.pull_Y δ
  filter_upwards [S.eventually_π_le C p] with k s ψ a x l p r j
  have := (h ψ a p r j).ev_le l.le
  rw [ev_sub ((S.acts_int a).pull_mem (S.Y_mem ..)) (by exact sum_mem fun _ _ => Subalgebra.smul_mem _ (S.Y_mem ..) _) l, (S.acts_int a).ev_pull (S.Y_mem ..) l] at this
  grw [← S.ev_comb l, mat, of_apply, ← mul_sub, nnnorm_mul, this, s]

end Dieudonne

end SteinbergForms.Deform.Shell
