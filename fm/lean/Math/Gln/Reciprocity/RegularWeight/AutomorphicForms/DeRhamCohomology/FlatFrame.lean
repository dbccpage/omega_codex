import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.FrameCalculus
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Flow
section
open scoped Matrix Topology Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FlatFramePullback
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

theorem kron_apply (M : Matrix (Finset ι) (Finset ι) ℂ) (N : Matrix δ δ ℂ) (v : Finset ι × δ → ℂ) (P : Finset ι) (b : δ) :
    ((M ⊗ₖ N) *ᵥ v) (P, b) = ∑ Q, ∑ b', M P Q * N b b' * v (Q, b') := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

theorem sum_W_kronecker_mulVec (x u : G) (M : Matrix (Finset ι) (Finset ι) ℂ) (v : Finset ι × δ → ℂ) (a : δ) (P : Finset ι) :
    ∑ b, w.W x a b * ((M ⊗ₖ w.W u) *ᵥ v) (P, b) = ∑ Q, M P Q * ∑ b', w.W (x * u) a b' * v (Q, b') := by
  simp only [kron_apply, map_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem flt_pull (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (t : ℝ) (c : Frm G Gf ι δ) (a : δ) :
    flt w (pull w p D t c) a = p.pull D t (flt w c a) := by
  funext x P
  simp only [flt, pull, ParabolicData.pull]
  rw [sum_W_kronecker_mulVec, mul_inv_cancel_left]
  rfl

theorem flt_contractFlowGenerator (p : ParabolicData S) (c : Frm G Gf ι δ) (a : δ) :
    flt w (contractFlowGenerator p c) a = fun z => contr (p.xi z.1) *ᵥ flt w c a z := by
  funext x P
  have h := sum_W_kronecker_mulVec w x.1 1 (contr (p.xi x.1)) (c x) a P
  simp only [map_one, mul_one] at h
  simp only [flt, contractFlowGenerator]
  rw [h]
  rfl

theorem apply_eq_sum_inv_mul_flt (c : Frm G Gf ι δ) (x : G × Gf) (P : Finset ι) (b : δ) :
    c x (P, b) = ∑ a, w.W x.1⁻¹ b a * flt w c a x P := by
  have h : ∑ b', (w.W x.1⁻¹ * w.W x.1) b b' * c x (P, b') = c x (P, b) := by
    rw [← map_mul, inv_mul_cancel, map_one]
    simp [Matrix.one_apply]
  rw [← h]
  simp only [flt, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem flt_ext {c c' : Frm G Gf ι δ} (h : ∀ a, flt w c a = flt w c' a) : c = c' := by
  funext x q
  obtain ⟨P, b⟩ := q
  rw [apply_eq_sum_inv_mul_flt w c, apply_eq_sum_inv_mul_flt w c']
  simp only [h]

theorem W_cont (a b : δ) : Continuous fun x => w.W x a b :=
  UnitaryBaseChange.IsLocallySmoothRestriction.cont (L := S.toLG) (w.sm a b)

theorem flt_cont {X : Type} [TopologicalSpace X] {f : X → G × Gf} {c : Frm G Gf ι δ} (hf : Continuous fun z => (f z).1)
    (h : Continuous fun z => c (f z)) (a : δ) : Continuous fun z => flt w c a (f z) := by
  refine continuous_pi fun P => continuous_finsetSum _ fun b _ => ?_
  exact ((W_cont w a b).comp hf).mul ((continuous_apply _).comp h)

theorem continuous_of_continuous_flatFrame {X : Type} [TopologicalSpace X] {f : X → G × Gf} {c : Frm G Gf ι δ} (hf : Continuous fun z => (f z).1)
    (h : ∀ a, Continuous fun z => flt w c a (f z)) : Continuous fun z => c (f z) := by
  refine continuous_pi fun q => ?_
  obtain ⟨P, b⟩ := q
  simp only [apply_eq_sum_inv_mul_flt w c (f _) P b]
  refine continuous_finsetSum _ fun a _ => ?_
  exact ((W_cont w b a).comp hf.inv).mul ((continuous_apply P).comp (h a))

theorem pullback_eq_kronecker_mulVec (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (c : Frm G Gf ι δ) {x : G × Gf} {k : G}
    (h : LocallySymmetricDeRham.FlowLocalSections.Ch p x.1 k) (t : ℝ) : pull w p D t c x =
      (complexify₂ (Lam ((S.adp k)ᵀ * (D t)ᵀ * S.adp k)) ⊗ₖ w.W (k⁻¹ * S.ex p.A0 t * k)) *ᵥ c (x.1 * k⁻¹ * S.ex p.A0 t * k, x.2) := by
  simp only [pull]
  rw [LocallySymmetricDeRham.FlowLocalSections.pullbackMatrix_eq_of_isCompactComponent p hD h t, show p.flow t x = _ from LocallySymmetricDeRham.FlowLocalSections.flow_eq_of_isCompactComponent p h t x.2]
  have e : x.1⁻¹ * (x.1 * k⁻¹ * S.ex p.A0 t * k) = k⁻¹ * S.ex p.A0 t * k := by group
  simp only [e]

theorem pull_left (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) {c : Frm G Gf ι δ} {γ : G × Gf} (hγ : γ.1 ∈ p.P)
    (hc : ∀ x, c (γ * x) = c x) (t : ℝ) (x : G × Gf) : pull w p D t c (γ * x) = pull w p D t c x := by
  have h0 := LocallySymmetricDeRham.FlowLocalSections.ch_kk p x.1
  have h1 : LocallySymmetricDeRham.FlowLocalSections.Ch p (γ * x).1 (p.kk x.1) := LocallySymmetricDeRham.FlowLocalSections.isCompactComponent_mul_left p h0 hγ
  have e : ((γ * x).1 * (p.kk x.1)⁻¹ * S.ex p.A0 t * p.kk x.1, (γ * x).2) =
      γ * (x.1 * (p.kk x.1)⁻¹ * S.ex p.A0 t * p.kk x.1, x.2) :=
    Prod.ext (by simp [mul_assoc]) rfl
  rw [pullback_eq_kronecker_mulVec w p hD c h1 t, pullback_eq_kronecker_mulVec w p hD c h0 t, e, hc]

theorem contractFlowGenerator_left (p : ParabolicData S) {c : Frm G Gf ι δ} {γ : G × Gf} (hγ : γ.1 ∈ p.P)
    (hc : ∀ x, c (γ * x) = c x) (x : G × Gf) : contractFlowGenerator p c (γ * x) = contractFlowGenerator p c x := by
  simp only [contractFlowGenerator, hc]
  rw [show (γ * x).1 = γ.1 * x.1 from rfl, LocallySymmetricDeRham.FlowLocalSections.xi_left p x.1 hγ]

end FlatFramePullback
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PullbackContractionBound
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

theorem orth_entry {J : Type} [Fintype J] [DecidableEq J] {M : Matrix J J ℝ} (h : Mᵀ * M = 1) (i j : J) : |M i j| ≤ 1 := by
  have e : ∑ l, M l j * M l j = 1 := by
    have := congrFun (congrFun h j) j
    simpa [Matrix.mul_apply] using this
  have h2 : M i j * M i j ≤ ∑ l, M l j * M l j :=
    Finset.single_le_sum (f := fun l => M l j * M l j) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [e] at h2
  exact abs_le_one_iff_mul_self_le_one.2 h2

theorem semi_bound {J : Type} [Fintype J] [DecidableEq J] (E : ℝ → Matrix J J ℝ) (hc : Continuous E)
    (hm : ∀ s t, E (s + t) = E s * E t) : ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ i j, |E t i j| ≤ Real.exp (B * (1 + t)) := by
  have cf : Continuous fun t => ∑ i, ∑ j, |E t i j| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hc.matrix_elem i j).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) cf.continuousOn
  have hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, |E s i j| ≤ C := fun s hs i j => by
    have h1 : |E s i j| ≤ ∑ j, |E s i j| :=
      Finset.single_le_sum (f := fun j => |E s i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j, |E s i j| ≤ ∑ i, ∑ j, |E s i j| :=
      Finset.single_le_sum (f := fun i => ∑ j, |E s i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans ((le_abs_self _).trans (hC s hs)))
  set T : ℝ := (|C| + 1) * (Fintype.card J + 1) with hT
  have c0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have T1 : 1 ≤ T := by
    have : 0 ≤ |C| * (Fintype.card J + 1) + Fintype.card J := by positivity
    nlinarith
  have key : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, |E (n + s) i j| ≤ T ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro s hs i j
      simp only [Nat.cast_zero, zero_add, pow_one]
      have : |C| ≤ T := by rw [hT]; nlinarith [abs_nonneg C]
      exact (hA s hs i j).trans ((le_abs_self C).trans this)
    | succ n ih =>
      intro s hs i j
      have e : ((n + 1 : ℕ) : ℝ) + s = 1 + (n + s) := by push_cast; ring
      rw [e, hm, Matrix.mul_apply]
      have b1 : ∀ l, |E 1 i l * E (n + s) l j| ≤ |C| * T ^ (n + 1) := fun l => by
        rw [abs_mul]
        exact mul_le_mul ((hA 1 (by simp) i l).trans (le_abs_self C)) (ih s hs l j) (abs_nonneg _) (abs_nonneg _)
      calc |∑ l, E 1 i l * E (n + s) l j| ≤ ∑ l, |E 1 i l * E (n + s) l j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : J, |C| * T ^ (n + 1) := Finset.sum_le_sum fun l _ => b1 l
        _ = Fintype.card J * (|C| * T ^ (n + 1)) := by simp
        _ ≤ T * T ^ (n + 1) := by
          have : (Fintype.card J : ℝ) * |C| ≤ T := by rw [hT]; nlinarith [abs_nonneg C]
          have h3 : 0 ≤ T ^ (n + 1) := by positivity
          nlinarith
        _ = T ^ (n + 1 + 1) := by ring
  refine ⟨Real.log T, fun t ht i j => ?_⟩
  have hf := Nat.floor_le ht
  have hl := Nat.lt_floor_add_one t
  have := key ⌊t⌋₊ (t - ⌊t⌋₊) ⟨by linarith, by linarith⟩ i j
  rw [add_sub_cancel] at this
  refine this.trans ?_
  have T0 : 0 < T := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos T0]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg T1))
  push_cast
  linarith

theorem Lam_cont {D : ℝ → Matrix ι ι ℝ} (hD : Continuous D) : Continuous fun t => Lam (D t) := by
  refine continuous_matrix fun P Q => ?_
  simp only [Lam, Matrix.of_apply]
  split_ifs with h
  · exact (hD.matrix_submatrix _ _).matrix_det
  · exact continuous_const

theorem absorb (C R : ℝ) (hR : 0 ≤ R) : ∃ C' : ℝ, ∀ t : ℝ, 0 ≤ t → R * Real.exp (C * (1 + t)) ≤ Real.exp (C' * (1 + t)) := by
  refine ⟨C + Real.log (R + 1), fun t ht => ?_⟩
  rw [add_mul, Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
  have h2 : Real.log (R + 1) ≤ Real.log (R + 1) * (1 + t) := by nlinarith
  calc R ≤ R + 1 := by linarith
    _ = Real.exp (Real.log (R + 1)) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.2 h2

theorem norm_kronecker_mulVec_le (M : Matrix (Finset ι) (Finset ι) ℂ) (N : Matrix δ δ ℂ) (v : Finset ι × δ → ℂ) {x y : ℝ}
    (hx : ∀ P Q, ‖M P Q‖ ≤ x) (hy : ∀ a b, ‖N a b‖ ≤ y) (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    ‖(M ⊗ₖ N) *ᵥ v‖ ≤ (Fintype.card (Finset ι) * Fintype.card δ) * (x * y) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
  obtain ⟨P, b⟩ := q
  rw [FlatFramePullback.kron_apply]
  have h1 : ∀ Q b', ‖M P Q * N b b' * v (Q, b')‖ ≤ x * y * ‖v‖ := fun Q b' => by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hx P Q) (hy b b') (norm_nonneg _) x0) (norm_le_pi_norm v _) (norm_nonneg _) (by positivity)
  calc ‖∑ Q, ∑ b', M P Q * N b b' * v (Q, b')‖ ≤ ∑ Q, ∑ b', ‖M P Q * N b b' * v (Q, b')‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _Q : Finset ι, ∑ _b' : δ, x * y * ‖v‖ := Finset.sum_le_sum fun Q _ => Finset.sum_le_sum fun b' _ => h1 Q b'
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem lam_bound {D : ℝ → Matrix ι ι ℝ} (hc : Continuous D) (hm : ∀ s t, D (s + t) = D s * D t) :
    ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ k ∈ S.K, ∀ P Q, |Lam ((S.adp k)ᵀ * (D t)ᵀ * S.adp k) P Q| ≤ Real.exp (B * (1 + t)) := by
  obtain ⟨B, hB⟩ := semi_bound (fun t => Lam (D t)) (Lam_cont hc) fun s t => by simp only [hm, Lam_mul]
  obtain ⟨B', hB'⟩ := absorb B ((Fintype.card (Finset ι) : ℝ) * Fintype.card (Finset ι)) (by positivity)
  refine ⟨B', fun t ht k hk P Q => ?_⟩
  have ho : (Lam (S.adp k))ᵀ * Lam (S.adp k) = 1 := by
    rw [← Lam_transpose, ← Lam_mul, S.adjointP_orthogonal k hk, Lam_one]
  have e : Lam ((S.adp k)ᵀ * (D t)ᵀ * S.adp k) P Q =
      ∑ R, ∑ R', Lam (S.adp k) R P * Lam (D t) R' R * Lam (S.adp k) R' Q := by
    rw [Lam_mul, Lam_mul, Lam_transpose, Lam_transpose, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  refine le_trans ?_ (hB' t ht)
  rw [e]
  have h1 : ∀ R R', |Lam (S.adp k) R P * Lam (D t) R' R * Lam (S.adp k) R' Q| ≤ Real.exp (B * (1 + t)) := fun R R' => by
    rw [abs_mul, abs_mul]
    have a1 := orth_entry ho R P
    have a2 := orth_entry ho R' Q
    have a3 := hB t ht R' R
    calc _ ≤ 1 * Real.exp (B * (1 + t)) * 1 := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ R, ∑ R', |Lam (S.adp k) R P * Lam (D t) R' R * Lam (S.adp k) R' Q| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _R : Finset ι, ∑ _R' : Finset ι, Real.exp (B * (1 + t)) := Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun R' _ => h1 R R'
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem pull_bound (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (hc : Continuous D) (hm : ∀ s t, D (s + t) = D s * D t)
    (hW : ∃ C : ℝ, ∀ t, ∀ k ∈ S.K, ∀ k' ∈ S.K, ∀ a b, ‖w.W (k * S.ex p.A0 t * k') a b‖ ≤ Real.exp (C * (1 + |t|))) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → ∀ (c : Frm G Gf ι δ) x, ‖pull w p D t c x‖ ≤ Real.exp (C * (1 + t)) * ‖c (p.flow t x)‖ := by
  obtain ⟨B, hB⟩ := lam_bound (S := S) hc hm
  obtain ⟨C, hC⟩ := hW
  obtain ⟨C', hC'⟩ := absorb (B + C) ((Fintype.card (Finset ι) : ℝ) * Fintype.card δ) (by positivity)
  refine ⟨C', fun t ht c x => ?_⟩
  have h0 := LocallySymmetricDeRham.FlowLocalSections.ch_kk p x.1
  have hk : p.kk x.1 ∈ S.K := h0.1
  have e := FlatFramePullback.pullback_eq_kronecker_mulVec w p hD c h0 t
  have ef : p.flow t x = (x.1 * (p.kk x.1)⁻¹ * S.ex p.A0 t * p.kk x.1, x.2) := rfl
  rw [e, ef]
  refine (norm_kronecker_mulVec_le _ _ _ (x := Real.exp (B * (1 + t))) (y := Real.exp (C * (1 + t))) (fun P Q => ?_) (fun a b => ?_)
    (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
  · simpa [Matrix.map_apply] using hB t ht _ hk P Q
  · simpa [abs_of_nonneg ht] using hC t _ (inv_mem hk) _ hk a b
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.exp_add, ← add_mul]
    exact hC' t ht

theorem exists_norm_contractFlowGenerator_le (p : ParabolicData S) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (c : Frm G Gf ι δ) x, ‖contractFlowGenerator p c x‖ ≤ R * ‖c x‖ := by
  set X : ℝ := ∑ j, |p.a j| with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hxi : ∀ (x : G) i, |p.xi x i| ≤ X := fun x i => by
    have hk : p.kk x ∈ S.K := (LocallySymmetricDeRham.FlowLocalSections.ch_kk p x).1
    simp only [ParabolicData.xi, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have := orth_entry (S.adjointP_orthogonal _ hk) j i
    calc _ ≤ 1 * |p.a j| := by gcongr
      _ = _ := one_mul _
  have hE : ∀ (i : ι) (P Q : Finset ι), ‖eps ℂ i P Q‖ ≤ 1 := fun i P Q => by
    by_cases h : i ∉ Q ∧ P = insert i Q <;> simp [eps, h]
  have hM : ∀ (x : G) P Q, ‖contr (p.xi x) P Q‖ ≤ Fintype.card ι * X := fun x P Q => by
    simp only [contr, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖((p.xi x i : ℝ) : ℂ) * eps ℂ i Q P‖ ≤ X := fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ X * 1 := mul_le_mul (hxi x i) (hE i Q P) (norm_nonneg _) X0
        _ = X := mul_one _
    simpa using Finset.sum_le_card_nsmul _ _ _ this
  have h1 : ∀ a b : δ, ‖(1 : Matrix δ δ ℂ) a b‖ ≤ 1 := fun a b => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨(Fintype.card (Finset ι) * Fintype.card δ) * ((Fintype.card ι * X) * 1), by positivity, fun c x => ?_⟩
  exact norm_kronecker_mulVec_le _ _ _ (hM x.1) h1 (by positivity) zero_le_one

end PullbackContractionBound
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FlatFrameHomotopy
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

theorem flt_add (c c' : Frm G Gf ι δ) (a : δ) : flt w (c + c') a = flt w c a + flt w c' a := by
  funext x P
  simp [flt, mul_add, Finset.sum_add_distrib]

theorem flt_sub (c c' : Frm G Gf ι δ) (a : δ) : flt w (c - c') a = flt w c a - flt w c' a := by
  funext x P
  simp [flt, mul_sub, Finset.sum_sub_distrib]

theorem flt_zero (a : δ) : flt w (0 : Frm G Gf ι δ) a = 0 := by
  funext x P
  simp [flt]

theorem phiModuleDegree_flt {k : ℕ} {c : Frm G Gf ι δ} (h : HasFormDegree k c) (a : δ) : LocallySymmetricDeRham.HasDegree₂ k (flt w c a) := fun x P hP => by
  simp [flt, h x (P, _) hP]

theorem hasFormDegree_of_flatFrame {k : ℕ} {c : Frm G Gf ι δ} (h : ∀ a, LocallySymmetricDeRham.HasDegree₂ k (flt w c a)) : HasFormDegree k c := fun x q hq => by
  obtain ⟨P, b⟩ := q
  rw [FlatFramePullback.apply_eq_sum_inv_mul_flt w c x P b]
  simp [h _ x P hq]

theorem continuous_pullback_of_flatFrame (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (c : Frm G Gf ι δ) (y : Gf)
    (h : ∀ a, Continuous fun z : ℝ × G => p.pull D z.1 (flt w c a) (z.2, y)) :
    Continuous fun z : ℝ × G => pull w p D z.1 c (z.2, y) := by
  refine continuous_pi fun q => ?_
  obtain ⟨P, b⟩ := q
  have e : ∀ z : ℝ × G, pull w p D z.1 c (z.2, y) (P, b) =
      ∑ a, w.W z.2⁻¹ b a * p.pull D z.1 (flt w c a) (z.2, y) P := fun z => by
    rw [FlatFramePullback.apply_eq_sum_inv_mul_flt w (pull w p D z.1 c) (z.2, y) P b]
    simp only [FlatFramePullback.flt_pull]
  simp only [e]
  refine continuous_finsetSum _ fun a _ => ?_
  exact ((FlatFramePullback.W_cont w b a).comp continuous_snd.inv).mul ((continuous_apply P).comp (h a))

theorem evL {J : Type} (u : δ → ℂ) (P : J) [Fintype J] :
    ∃ Lf : (J × δ → ℂ) →L[ℂ] ℂ, ∀ v, Lf v = ∑ b, u b * v (P, b) := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ b, u b * v (P, b)
      map_add' := fun v v' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun z v => by simp [Finset.mul_sum, mul_left_comm] }, fun v => rfl⟩

theorem flt_htpy (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (R : ℝ) (c : Frm G Gf ι δ)
    (h : ∀ a y, Continuous fun z : ℝ × G => p.pull D z.1 (flt w (contractFlowGenerator p c) a) (z.2, y)) (a : δ) :
    flt w (htpy w p D R c) a = p.htpy D R (flt w c a) := by
  funext x P
  obtain ⟨x1, x2⟩ := x
  have cx : Continuous fun t : ℝ => (t, x1) := by fun_prop
  have c1 := (continuous_pullback_of_flatFrame w p D (contractFlowGenerator p c) x2 fun a => h a x2).comp cx
  have c2 := (h a x2).comp cx
  simp only [Function.comp_def] at c1 c2
  obtain ⟨Lf, e1⟩ := evL (w.W x1 a) P
  have e2 := Lf.intervalIntegral_comp_comm (c1.intervalIntegrable (μ := volume) 0 R)
  have e3 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset ι => ℂ) P).intervalIntegral_comp_comm
    (c2.intervalIntegrable (μ := volume) 0 R)
  have e4 : ∀ t, Lf (pull w p D t (contractFlowGenerator p c) (x1, x2)) = p.pull D t (flt w (contractFlowGenerator p c) a) (x1, x2) P := fun t => by
    rw [e1, ← FlatFramePullback.flt_pull]; rfl
  simp only [e4] at e2
  simp only [ContinuousLinearMap.proj_apply] at e3
  have e5 : flt w (htpy w p D R c) a (x1, x2) P = Lf (∫ t in (0 : ℝ)..R, pull w p D t (contractFlowGenerator p c) (x1, x2)) := by
    rw [e1]; rfl
  rw [e5, ← e2, e3]
  simp only [ParabolicData.htpy, FlatFramePullback.flt_contractFlowGenerator]

theorem eqv_bot {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι δ} (h : IsEquivariantForm w Γ L c) : IsEquivariantForm w ⊥ L c :=
  ⟨h.eqK, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], h.lev⟩

end FlatFrameHomotopy
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientNormGrowth
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

open DualCoefficientSmoothness
def nm (m : Matrix δ δ ℂ) : ℝ := ∑ a, ∑ b, ‖m a b‖
theorem matrixNorm_nonneg (m : Matrix δ δ ℂ) : 0 ≤ nm m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem ent_le (m : Matrix δ δ ℂ) (a b : δ) : ‖m a b‖ ≤ nm m :=
  (Finset.single_le_sum (f := fun b => ‖m a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖m a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
theorem matrixNorm_mul_le (m n : Matrix δ δ ℂ) : nm (m * n) ≤ nm m * nm n := by
  have h1 : ∀ a b, ‖(m * n) a b‖ ≤ (∑ e, ‖m a e‖) * ∑ e, ‖n e b‖ := fun a b => by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun e => ‖n e b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)) (norm_nonneg _)
  have h2 : nm n = ∑ b, ∑ e, ‖n e b‖ := Finset.sum_comm
  rw [h2, nm, nm, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
theorem continuous_matrixNorm_weightMatrix : Continuous fun x => nm (w.W x) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (smooth_W_apply w a b).cont.norm
theorem pow_bd (Z : S.g) {B : ℝ} (hB : 1 ≤ B) (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, nm (w.W (S.ex Z t)) ≤ B) (n : ℕ) :
    ∀ t : ℝ, |t| ≤ (n : ℝ) → nm (w.W (S.ex Z t)) ≤ B ^ (n + 1) := by
  induction n with
  | zero =>
    intro t ht
    have : t = 0 := abs_nonpos_iff.1 (by simpa using ht)
    subst this
    simpa using h 0 (by simp)
  | succ n ih =>
    intro t ht
    have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hs : |t * ((n : ℝ) / (n + 1))| ≤ (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / (n + 1))]
      push_cast at ht
      calc |t| * (n / (n + 1)) ≤ (n + 1) * (n / (n + 1)) := by gcongr
        _ = n := by field_simp
    have hu : t / ((n : ℝ) + 1) ∈ Set.Icc (-1 : ℝ) 1 := by
      push_cast at ht
      have h1 : |t / ((n : ℝ) + 1)| ≤ 1 := by rwa [abs_div, abs_of_pos p, div_le_one p]
      exact abs_le.1 h1
    have e : t = t * ((n : ℝ) / (n + 1)) + t / ((n : ℝ) + 1) := by field_simp
    rw [e, S.toLG.ex_add, map_mul, pow_succ B (n + 1)]
    exact (matrixNorm_mul_le _ _).trans (mul_le_mul (ih _ hs) (h _ hu) (matrixNorm_nonneg _) (by positivity))
theorem growth (Z : S.g) : ∃ C : ℝ, ∀ t, ∀ k ∈ S.K, ∀ k' ∈ S.K, ∀ a b, ‖w.W (k * S.ex Z t * k') a b‖ ≤ Real.exp (C * (1 + |t|)) := by
  have cz : Continuous fun t => nm (w.W (S.ex Z t)) := (continuous_matrixNorm_weightMatrix w).comp (S.toLG.ex_cont Z)
  obtain ⟨B0, h0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image cz.continuousOn
  obtain ⟨K0, hK⟩ := S.cpt.bddAbove_image (continuous_matrixNorm_weightMatrix w).continuousOn
  set B := max B0 1
  set D := max K0 1
  have hB : 1 ≤ B := le_max_right _ _
  have hD : 1 ≤ D := le_max_right _ _
  have lB : 0 ≤ Real.log B := Real.log_nonneg hB
  have lD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hz : ∀ t ∈ Set.Icc (-1 : ℝ) 1, nm (w.W (S.ex Z t)) ≤ B := fun t ht =>
    (h0 (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hq : ∀ k ∈ S.K, nm (w.W k) ≤ D := fun k hk => (hK (Set.mem_image_of_mem _ hk)).trans (le_max_left _ _)
  refine ⟨2 * Real.log B + 2 * Real.log D, fun t k hk k' hk' a b => ?_⟩
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, |t| ≤ n ∧ (n : ℝ) ≤ |t| + 1 :=
    ⟨⌈|t|⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (abs_nonneg t)).le⟩
  have h1 := pow_bd w Z hB hz n t hn
  have h2 : nm (w.W (k * S.ex Z t * k')) ≤ D * B ^ (n + 1) * D := by
    rw [map_mul, map_mul]
    refine (matrixNorm_mul_le _ _).trans (mul_le_mul ((matrixNorm_mul_le _ _).trans (mul_le_mul (hq k hk) h1 (matrixNorm_nonneg _) (by positivity))) (hq k' hk') (matrixNorm_nonneg _) (by positivity))
  refine (ent_le _ a b).trans (h2.trans ?_)
  have e : D * B ^ (n + 1) * D = Real.exp (((n : ℝ) + 1) * Real.log B + 2 * Real.log D) := by
    have e1 : Real.exp (((n : ℝ) + 1) * Real.log B) = B ^ (n + 1) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]
      exact_mod_cast Real.rpow_natCast B (n + 1)
    have e2 : Real.exp (2 * Real.log D) = D * D := by
      rw [two_mul, Real.exp_add, Real.exp_log (by positivity)]
    rw [Real.exp_add, e1, e2]; ring
  rw [e]
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ |t| := abs_nonneg t
  nlinarith [mul_nonneg lB this, mul_nonneg lD this, mul_le_mul_of_nonneg_right hn' lB]
end CoefficientNormGrowth
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open DualCoefficientSmoothness TwistedDerivativePairing FlatFrameDerivative CoefficientNormGrowth in
theorem flat_holds : Flat := by
  intro G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w _
  refine ⟨⟨dual w, dual_isDual w⟩, fun c => ⟨isSmoothForm_iff_frame (frW w) c, isSmoothForm_iff_frame (frH w) c,
    fun h a => ⟨flt_d w h a, dualFlatFrame_codifferential w h a⟩,
    fun L => ⟨eqv_iff w (frW w) (fun k _ x => map_mul _ _ _) L c, eqv_iff w (frH w) (fun k hk x => conjTranspose_W_mul_inv w hk x) L c⟩,
    fun c' x => pair_eq_sum_twv_mul_conj (w.W x.1) (w.W x.1⁻¹) (W_im w _) (c x) (c' x)⟩,
    fun F => ⟨ex_uniq (frW w) F, ex_uniq (frH w) F⟩, fun Z => growth w Z⟩
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientFlow
open FlatFramePullback PullbackContractionBound FlatFrameHomotopy

theorem vcFlow : LocallySymmetricDeRham.GeodesicActionProperties := LocallySymmetricDeRham.FlowProjection.flowC_of_flowTop_of_flowCartanHomotopy LocallySymmetricDeRham.flowTop_holds (LocallySymmetricDeRham.flowCartanHomotopy_holds LocallySymmetricDeRham.flowTop_holds)

theorem flowC_of (hf : Flat) : GeodesicAction := by
  intro G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG p
  obtain ⟨D, hD, hDc, hD0, hDa, -, hxi, hsm, hfl, -, hmain⟩ := vcFlow G A ι κ Gf S hLG p
  obtain ⟨-, hC, -, hWb⟩ := hf G A ι κ Gf δ S w hLG
  have hfS : ∀ c : Frm G Gf ι δ, IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (flt w c a) := fun c => (hC c).1
  have hfd : ∀ c : Frm G Gf ι δ, IsSmoothForm S c → ∀ a, flt w (dExt w c) a = LocallySymmetricDeRham.dExt S (flt w c a) :=
    fun c h a => ((hC c).2.2.1 h a).1
  have hfE : ∀ (c : Frm G Gf ι δ) L, IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (flt w c a) := fun c L => ((hC c).2.2.2.1 L).1
  refine ⟨D, hD, hxi, hsm, hfl, ?_, fun Γ L hΓ => ?_⟩
  · obtain ⟨C, hCb⟩ := pull_bound (Gf := Gf) w p hD hDc hDa (hWb p.A0)
    obtain ⟨R, R0, hR⟩ := exists_norm_contractFlowGenerator_le (S := S) (δ := δ) (Gf := Gf) p
    obtain ⟨C', hC'⟩ := absorb C (R + 1) (by linarith)
    refine ⟨C', fun t ht c x => ⟨?_, ?_⟩⟩
    · refine (hCb t ht c x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine le_trans ?_ (hC' t ht)
      nlinarith [Real.exp_pos (C * (1 + t))]
    · refine (hCb t ht _ x).trans ?_
      have h1 := hR c (p.flow t x)
      have h2 := hC' t ht
      have e0 := Real.exp_pos (C * (1 + t))
      calc _ ≤ Real.exp (C * (1 + t)) * ((R + 1) * ‖c (p.flow t x)‖) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) e0.le
            nlinarith [norm_nonneg (c (p.flow t x))]
        _ = ((R + 1) * Real.exp (C * (1 + t))) * ‖c (p.flow t x)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hB := hmain ⊥ L fun γ hγ => by rw [Subgroup.mem_bot.1 hγ]; exact one_mem _
  have toV : ∀ c : Frm G Gf ι δ, IsContinuousEquivariantForm w Γ L c → ∀ a, LocallySymmetricDeRham.IsContinuousForm S ⊥ L (flt w c a) := fun c h a =>
    ⟨(hfE c L).1 (eqv_bot w h.1) a, fun y =>
      flt_cont w (f := fun x : G => ((x, y) : G × Gf)) continuous_id (h.2 y) a⟩
  have ofV : ∀ c : Frm G Gf ι δ, (∀ a, LocallySymmetricDeRham.IsContinuousForm S ⊥ L (flt w c a)) → (∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) → IsContinuousEquivariantForm w Γ L c :=
    fun c h hi => by
      have e := (hfE c L).2 fun a => (h a).1
      exact ⟨⟨e.eqK, hi, e.lev⟩, fun y => continuous_of_continuous_flatFrame w (f := fun x : G => ((x, y) : G × Gf)) continuous_id fun a => (h a).2 y⟩
  have hcc : ∀ c : Frm G Gf ι δ, (∀ a, LocallySymmetricDeRham.IsContinuousForm S ⊥ L (flt w c a)) → ∀ a y,
      Continuous fun z : ℝ × G => p.pull D z.1 (flt w (contractFlowGenerator p c) a) (z.2, y) := fun c h a y => by
    rw [flt_contractFlowGenerator]
    exact (hB.1 _ (hB.1 _ (h a)).2.2.1).1 y
  have hctr : ∀ c : Frm G Gf ι δ, IsContinuousEquivariantForm w Γ L c → IsContinuousEquivariantForm w Γ L (contractFlowGenerator p c) := fun c h =>
    ofV _ (fun a => by rw [flt_contractFlowGenerator]; exact (hB.1 _ (toV c h a)).2.2.1)
      fun γ hγ x => contractFlowGenerator_left p (hΓ γ hγ) (h.1.inv γ hγ) x
  have hpull : ∀ (c : Frm G Gf ι δ) t, IsContinuousEquivariantForm w Γ L c → IsContinuousEquivariantForm w Γ L (pull w p D t c) := fun c t h =>
    ofV _ (fun a => by rw [flt_pull]; exact ((hB.1 _ (toV c h a)).2.1 t).1)
      fun γ hγ x => pull_left w p hD (hΓ γ hγ) (h.1.inv γ hγ) t x
  have hhtpy : ∀ (c : Frm G Gf ι δ) t, IsContinuousEquivariantForm w Γ L c → IsContinuousEquivariantForm w Γ L (htpy w p D t c) := fun c t h =>
    ofV _ (fun a => by
        rw [flt_htpy w p D t c (hcc c (toV c h))]
        exact ((hB.1 _ (toV c h a)).2.1 t).2)
      fun γ hγ x => by
        simp only [htpy]
        exact intervalIntegral.integral_congr fun s _ =>
          pull_left w p hD (hΓ γ hγ) ((hctr c h).1.inv γ hγ) s x
  refine ⟨fun c h => ⟨fun y => continuous_pullback_of_flatFrame w p D c y fun a => (hB.1 _ (toV c h a)).1 y,
    fun t => ⟨hpull c t h, hhtpy c t h⟩, hctr c h, fun k t hk => ⟨?_, ?_, fun k0 => ?_⟩⟩, fun c t h => ?_⟩
  · exact hasFormDegree_of_flatFrame w fun a => by
      rw [flt_pull]; exact ((hB.1 _ (toV c h a)).2.2.2 k t (phiModuleDegree_flt w hk a)).1
  · exact hasFormDegree_of_flatFrame w fun a => by
      rw [flt_htpy w p D t c (hcc c (toV c h))]; exact ((hB.1 _ (toV c h a)).2.2.2 k t (phiModuleDegree_flt w hk a)).2.1
  · exact flt_ext w fun a => by
      rw [flt_htpy w p D t c (hcc c (toV c h)), flt_zero]
      exact ((hB.1 _ (toV c h a)).2.2.2 k t (phiModuleDegree_flt w hk a)).2.2 k0
  have h0 : IsContinuousEquivariantForm w Γ L c := ⟨h.1, fun y => UnitaryBaseChange.IsLocallySmoothRestriction.cont (h.2 y)⟩
  have hV : ∀ a, LocallySymmetricDeRham.Form S ⊥ L (flt w c a) := fun a => ⟨(toV c h0 a).1, (hfS c).1 h.2 a⟩
  have hsp : IsSmoothForm S (pull w p D t c) := (hfS _).2 fun a => by rw [flt_pull]; exact (hB.2 _ t (hV a)).1.2
  have hsh : IsSmoothForm S (htpy w p D t c) := (hfS _).2 fun a => by
    rw [flt_htpy w p D t c (hcc c (toV c h0))]; exact (hB.2 _ t (hV a)).2.1.2
  have hdV : ∀ a, LocallySymmetricDeRham.IsContinuousForm S ⊥ L (flt w (dExt w c) a) := fun a => by
    rw [hfd c h.2 a]
    have := ((LocallySymmetricDeRham.calc_holds G A ι κ Gf S hLG ⊥ L).2.1 _ (hV a)).1
    exact ⟨this.1, fun y => UnitaryBaseChange.IsLocallySmoothRestriction.cont (this.2 y)⟩
  refine ⟨⟨(hpull c t h0).1, hsp⟩, ⟨(hhtpy c t h0).1, hsh⟩, ?_, ?_⟩
  · exact flt_ext w fun a => by
      rw [hfd _ hsp a, flt_pull, flt_pull, hfd c h.2 a]
      exact (hB.2 _ t (hV a)).2.2.1
  · exact flt_ext w fun a => by
      rw [flt_add, hfd _ hsh a, flt_htpy w p D t _ (hcc _ hdV), flt_htpy w p D t c (hcc c (toV c h0)), flt_sub, flt_pull,
        hfd c h.2 a]
      exact (hB.2 _ t (hV a)).2.2.2

end CoefficientFlow
theorem flowC_holds : GeodesicAction := CoefficientFlow.flowC_of flat_holds
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientSmoothing
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

theorem smooth_coefficientMatrix_entry (w : S.CoefficientSystem δ) (a b) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => w.W x a b := fun x => w.sm a b x
theorem wc (w : S.CoefficientSystem δ) : Continuous fun x => w.W x := continuous_matrix fun a b => (smooth_coefficientMatrix_entry w a b).cont
theorem kr {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ) (N : Matrix δ δ ℂ) (v : J × δ → ℂ) (p : J × δ) :
    ((M ⊗ₖ N) *ᵥ v) p = ∑ Q, ∑ e, M p.1 Q * N p.2 e * v (Q, e) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
theorem ig (w : S.CoefficientSystem δ) (h : Continuous Φ) (cs : HasCompactSupport Φ) {u : G → Finset ι × δ → ℂ} (hu : Continuous u) :
    Integrable (fun z => (complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ u z) μ := by
  have c1 : Continuous fun z => complexify₂ (Φ z) := continuous_matrix fun P Q =>
    Complex.continuous_ofReal.comp ((continuous_apply_apply P Q).comp h)
  have c2 : Continuous fun z => complexify₂ (Φ z) ⊗ₖ w.W z := continuous_matrix fun p q =>
    (c1.matrix_elem p.1 q.1).mul ((wc w).matrix_elem p.2 q.2)
  refine Continuous.integrable_of_hasCompactSupport (c2.matrix_mulVec hu)
    (HasCompactSupport.intro cs.isCompact fun z hz => ?_)
  have : Φ z = 0 := image_eq_zero_of_notMem_tsupport hz
  ext p
  simp [kr, this, complexify₂]
theorem cx (hc : ∀ y, Continuous fun x => c (x, y)) (x : G × Gf) : Continuous fun z => c (x.1 * z, x.2) :=
  (hc x.2).comp (continuous_const.mul continuous_id)
theorem ent_int {f : G → Finset ι × δ → ℂ} (hf : Integrable f μ) (p) : (∫ z, f z ∂μ) p = ∫ z, f z p ∂μ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset ι × δ => ℂ) p).integral_comp_comm hf).symm
theorem smoothing_apply_eq_integral (h : Continuous Φ) (cs : HasCompactSupport Φ) (hc : ∀ y, Continuous fun x => c (x, y)) (x p) :
    formSmoothing w μ Φ c x p = ∫ z, ∑ Q, ∑ e, complexify₂ (Φ z) p.1 Q * w.W z p.2 e * c (x.1 * z, x.2) (Q, e) ∂μ := by
  rw [formSmoothing, ent_int (ig w h cs (cx hc x))]
  simp only [kr]
theorem flatFrame_smoothing (h : Continuous Φ) (cs : HasCompactSupport Φ) (hc : ∀ y, Continuous fun x => c (x, y)) (a) :
    flt w (formSmoothing w μ Φ c) a = LocallySymmetricDeRham.smoothingOperator μ Φ (flt w c a) := by
  funext x
  funext P
  have hf : ∀ y, Continuous fun x => flt w c a (x, y) := fun y => continuous_pi fun P =>
    continuous_finset_sum _ fun b _ => ((continuous_apply_apply a b).comp (wc w)).mul
      ((continuous_apply _).comp (hc y))
  have e2 : LocallySymmetricDeRham.smoothingOperator μ Φ (flt w c a) x P = ∫ z, (complexify₂ (Φ z) *ᵥ flt w c a (x.1 * z, x.2)) P ∂μ :=
    LocallySymmetricDeRham.SmoothingOperatorForms.ent_int (LocallySymmetricDeRham.SmoothingOperatorForms.integrable_smoothing_integrand h cs hf x) P
  have ib : ∀ b, Integrable (fun z => ((complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ c (x.1 * z, x.2)) (P, b)) μ := fun b =>
    (ig w h cs (cx hc x)).eval (P, b) 
  rw [e2]
  simp only [flt, formSmoothing, ent_int (ig w h cs (cx hc x))]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum (μ := μ) Finset.univ fun b _ => (ib b).const_mul (w.W x.1 a b)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [kr]
  simp only [Matrix.mulVec, dotProduct, flt, map_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  ring
theorem flt_inv (c : Frm G Gf ι δ) (x P b) : c x (P, b) = ∑ a, w.W x.1⁻¹ b a * flt w c a x P := by
  simp only [flt, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul]
  have : ∀ e, ∑ a, w.W x.1⁻¹ b a * w.W x.1 a e = (1 : Matrix δ δ ℂ) b e := fun e => by
    rw [← Matrix.mul_apply, ← map_mul]; simp
  simp [this, Matrix.one_apply]
theorem flt_ext {u v : Frm G Gf ι δ} (h : ∀ a, flt w u a = flt w v a) : u = v := by
  funext x p
  obtain ⟨P, b⟩ := p
  rw [flt_inv (w := w) u, flt_inv (w := w) v]
  simp only [h]
theorem flt_one (c : Frm G Gf ι δ) (y a P) : flt w c a (1, y) P = c (1, y) (P, a) := by
  simp [flt, Matrix.one_apply]
theorem smoo_phiModuleDegree (h : EulerPoincareKernel S μ Φ) (hc : ∀ y, Continuous fun x => c (x, y)) {k} (hk : HasFormDegree k c) : HasFormDegree k (formSmoothing w μ Φ c) := by
  intro x p hp
  rw [smoothing_apply_eq_integral h.eulerPoincareKernel_smooth.cont h.cs' hc]
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans (integral_zero _ _)
  refine Finset.sum_eq_zero fun Q _ => Finset.sum_eq_zero fun e _ => ?_
  by_cases q : Q.card = k
  · have : Φ z p.1 Q = 0 := h.deg z _ _ (by omega)
    simp [this, complexify₂]
  · simp [hk _ (Q, e) q]
theorem compactSupport_formSmoothing (cs : HasCompactSupport Φ) (hc : HasCompactSupportModLattice Γ c) : HasCompactSupportModLattice Γ (formSmoothing w μ Φ c) := by
  obtain ⟨Q, cQ, hQ⟩ := hc
  refine ⟨(fun p : (G × Gf) × G => (p.1.1 * p.2⁻¹, p.1.2)) '' (Q ×ˢ tsupport Φ),
    (cQ.prod cs.isCompact).image (by fun_prop), fun x hx => ?_⟩
  have : ∃ z, (complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ c (x.1 * z, x.2) ≠ 0 := by
    by_contra e
    push Not at e
    exact hx (by simp [formSmoothing, e])
  obtain ⟨z, hz⟩ := this
  have z1 : z ∈ tsupport Φ := subset_tsupport _ fun e => hz (by ext p; simp [kr, e, complexify₂])
  have z2 : c (x.1 * z, x.2) ≠ 0 := fun e => hz (by simp [e])
  obtain ⟨γ, hγ, q, hq, e⟩ := hQ _ z2
  refine ⟨γ, hγ, _, ⟨(q, z), ⟨hq, z1⟩, rfl⟩, ?_⟩
  have e1 : x.1 * z = γ.1 * q.1 := congrArg Prod.fst e
  have e2 : x.2 = γ.2 * q.2 := congrArg Prod.snd e
  refine Prod.ext ?_ e2
  show x.1 = γ.1 * (q.1 * z⁻¹)
  rw [← mul_assoc, ← e1]; simp
theorem formSmoothing_smul_add (h : Continuous Φ) (cs : HasCompactSupport Φ) (hc : ∀ y, Continuous fun x => c (x, y))
    (hc' : ∀ y, Continuous fun x => c' (x, y)) (s : ℂ) : formSmoothing w μ Φ (s • c + c') = s • formSmoothing w μ Φ c + formSmoothing w μ Φ c' := by
  funext x
  simp only [formSmoothing, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
  refine (integral_add (f := fun z => s • ((complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ c (x.1 * z, x.2)))
    (g := fun z => (complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ c' (x.1 * z, x.2)) ((ig w h cs (cx hc x)).smul s) (ig w h cs (cx hc' x))).trans ?_
  rw [integral_smul]
end CoefficientSmoothing
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PairingCovariantDerivative
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {g : Glob G Gf}

open LocallySymmetricDeRham.SmoothingOperatorForms (pin rightTranslateFst dq IsLatticeInvariant TranslateProductBounded PI jc pi_of pairingIntegrable_of_dominated pairingIntegrable_sum_left pairingIntegral_sum_left pairingIntegral_sum_right eps_conj dI' hasDerivAt_pairingIntegral_left_translate pin_tr pin_conj)
theorem ol (hL : OpenLev L) : ∃ J : Subgroup Gf, IsOpen (J : Set Gf) ∧ ∀ c : Frm G Gf ι δ, IsEquivariantForm w Γ L c →
    ∀ x y, ∀ u ∈ J, c (x, y * u) = c (x, y) := by
  obtain ⟨-, J, o, -, h, e⟩ := hL
  refine ⟨J, o, fun c hc x y u hu => ?_⟩
  have := hc.lev ⟨u, h hu⟩ (x, y)
  simpa [e u hu] using this
theorem continuous_of_form (hL : OpenLev L) (hc : Form w Γ L c) : Continuous c := by
  obtain ⟨J, o, h⟩ := ol (w := w) (Γ := Γ) hL
  exact jc (fun y => (hc.2 y).cont) o (h c hc.1)
theorem continuous_of_form_zero (hL : OpenLev L) (hc : IsContinuousEquivariantForm w Γ L c) : Continuous c := by
  obtain ⟨J, o, h⟩ := ol (w := w) (Γ := Γ) hL
  exact jc hc.2 o (h c hc.1)
theorem continuous_rightDerivative_of_form (hL : OpenLev L) (hc : Form w Γ L c) (Z) : Continuous (rightDerivative S Z c) := by
  obtain ⟨J, o, h⟩ := ol (w := w) (Γ := Γ) hL
  refine jc (fun y => ((hc.2 y).smooth_rightLieDerivative Z).cont) o fun x y u hu => ?_
  simp only [rightDerivative, h c hc.1 _ y u hu]
theorem derivative_entry_eq_rightDerivative (hc : IsSmoothForm S c) (Z Q) : dq S Z (fun p => c p Q) = fun p => rightDerivative S Z c p Q :=
  funext fun p => ((hasDerivAt_pi.1 ((hc p.2).hR Z p.1)) Q).deriv
theorem invariant_rightDerivative (hc : IsLatticeInvariant g c) (Z) : IsLatticeInvariant g (rightDerivative S Z c) := fun γ hγ x => by
  simp only [rightDerivative]
  congr 1
  funext t
  have := hc γ hγ (x.1 * S.ex Z t, x.2)
  simpa [Prod.mul_def, mul_assoc] using this
theorem dominated_of_compactSupport {f w : Frm G Gf ι δ} (cf : Continuous f) (cw : Continuous w) (If : IsLatticeInvariant g f) (Iw : IsLatticeInvariant g w)
    (h : HasCompactSupportModLattice (latticeImage g) f ∨ HasCompactSupportModLattice (latticeImage g) w) : TranslateProductBounded f w := fun N cN => by
  rcases h with ⟨Q, cQ, hQ⟩ | ⟨Q, cQ, hQ⟩
  · have c1 : IsCompact ((fun p : (G × Gf) × G => (p.1.1 * p.2⁻¹, p.1.2)) '' (Q ×ˢ N)) :=
      (cQ.prod cN).image (by fun_prop)
    obtain ⟨B1, b1⟩ := cQ.exists_bound_of_continuousOn cf.continuousOn
    obtain ⟨B2, b2⟩ := c1.exists_bound_of_continuousOn cw.continuousOn
    refine ⟨|B1| * |B2|, fun x n hn => ?_⟩
    by_cases e : f (x.1 * n, x.2) = 0
    · simp [e]; positivity
    obtain ⟨γ, hγ, q, hq, E⟩ := hQ _ e
    have E1 : x.1 * n = γ.1 * q.1 := congrArg Prod.fst E
    have E2 : x.2 = γ.2 * q.2 := congrArg Prod.snd E
    have e3 : x = γ * (q.1 * n⁻¹, q.2) := Prod.ext (by
      show x.1 = γ.1 * (q.1 * n⁻¹)
      rw [← mul_assoc, ← E1]; simp) E2
    rw [E, If γ hγ q, e3, Iw γ hγ]
    exact mul_le_mul ((b1 q hq).trans (le_abs_self _)) ((b2 _ ⟨(q, n), ⟨hq, hn⟩, rfl⟩).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  · have c1 : IsCompact ((fun p : (G × Gf) × G => (p.1.1 * p.2, p.1.2)) '' (Q ×ˢ N)) :=
      (cQ.prod cN).image (by fun_prop)
    obtain ⟨B1, b1⟩ := c1.exists_bound_of_continuousOn cf.continuousOn
    obtain ⟨B2, b2⟩ := cQ.exists_bound_of_continuousOn cw.continuousOn
    refine ⟨|B1| * |B2|, fun x n hn => ?_⟩
    by_cases e : w x = 0
    · simp [e]; positivity
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hQ _ e
    have e3 : ((γ * q).1 * n, (γ * q).2) = γ * (q.1 * n, q.2) := Prod.ext (by simp [mul_assoc]) (by simp)
    rw [e3, If γ hγ, Iw γ hγ]
    exact mul_le_mul ((b1 _ ⟨(q, n), ⟨hq, hn⟩, rfl⟩).trans (le_abs_self _)) ((b2 q hq).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
theorem cpt_d (h : HasCompactSupportModLattice Γ c) (Z : S.g) : HasCompactSupportModLattice Γ (rightDerivative S Z c) := by
  obtain ⟨Q, cQ, hQ⟩ := h
  have ce : Continuous (S.ex Z) := S.toLG.ex_cont Z
  refine ⟨(fun p : (G × Gf) × ℝ => (p.1.1 * (S.ex Z p.2)⁻¹, p.1.2)) '' (Q ×ˢ Icc (-1) 1),
    (cQ.prod isCompact_Icc).image (by fun_prop), fun x hx => ?_⟩
  have : ∃ t ∈ Icc (-1 : ℝ) 1, c (x.1 * S.ex Z t, x.2) ≠ 0 := by
    by_contra e
    push Not at e
    refine hx ?_
    have : (fun t => c (x.1 * S.ex Z t, x.2)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t ht using e t ht
    simpa [rightDerivative] using this.deriv_eq
  obtain ⟨t, ht, e⟩ := this
  obtain ⟨γ, hγ, q, hq, E⟩ := hQ _ e
  have E1 : x.1 * S.ex Z t = γ.1 * q.1 := congrArg Prod.fst E
  have E2 : x.2 = γ.2 * q.2 := congrArg Prod.snd E
  refine ⟨γ, hγ, _, ⟨(q, t), ⟨hq, ht⟩, rfl⟩, Prod.ext ?_ E2⟩
  show x.1 = γ.1 * (q.1 * (S.ex Z t)⁻¹)
  rw [← mul_assoc, ← E1]; simp
theorem dominated_of_isBoundedForm {f w : Frm G Gf ι δ} (hf : IsBoundedForm f) (hw : IsBoundedForm w) : TranslateProductBounded f w := fun N _ => by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hw
  exact ⟨C * C', fun x n _ => mul_le_mul (hC _) (hC' x) (norm_nonneg _) ((norm_nonneg (f x)).trans (hC x))⟩
theorem dmE {f w : Frm G Gf ι δ} (h : TranslateProductBounded f w) (Q P) : TranslateProductBounded (fun p => f p Q) (fun p => w p P) := fun N cN => by
  obtain ⟨B, hB⟩ := h N cN
  exact ⟨B, fun x n hn => (mul_le_mul (norm_le_pi_norm _ Q) (norm_le_pi_norm _ P) (norm_nonneg _) (norm_nonneg _)).trans (hB x n hn)⟩

def ent (c : Frm G Gf ι δ) (p : Finset ι × δ) : G × Gf → ℂ := fun x => c x p
def twR (w : S.CoefficientSystem δ) (Z : S.g) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x p => rightDerivative S Z c x p + ∑ f, w.dW Z p.2 f * c x (p.1, f)
def twL (w : S.CoefficientSystem δ) (Z : S.g) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x p => -rightDerivative S Z c x p + ∑ f, (w.dW Z)ᴴ p.2 f * c x (p.1, f)
def bb (w : S.CoefficientSystem δ) (g : Glob G Gf) (z : G) (u v : Frm G Gf ι δ) (Q P : Finset ι) : ℂ :=
  ∑ d, ∑ e, w.W z d e * pin g (rightTranslateFst z (ent u (Q, e))) (ent v (P, d))
theorem pi_add {a b a' : G × Gf → ℂ} (h : PI g a a') (h' : PI g b a') : PI g (fun p => a p + b p) a' :=
  (Integrable.add h h').congr (.of_forall fun x => by simp [add_mul])
theorem pin_add {a b a' : G × Gf → ℂ} (h : PI g a a') (h' : PI g b a') :
    pin g (fun p => a p + b p) a' = pin g a a' + pin g b a' := by
  simp only [pin, add_mul]
  exact integral_add h h'
theorem pairingIntegrable_add_right {a b b' : G × Gf → ℂ} (h : PI g a b) (h' : PI g a b') : PI g a (fun p => b p + b' p) :=
  (Integrable.add h h').congr (.of_forall fun x => by simp [mul_add])
theorem pairingIntegral_add_right {a b b' : G × Gf → ℂ} (h : PI g a b) (h' : PI g a b') :
    pin g a (fun p => b p + b' p) = pin g a b + pin g a b' := by
  simp only [pin, map_add, mul_add]
  exact integral_add h h'
theorem pi_negR {a b : G × Gf → ℂ} (h : PI g a b) : PI g a (fun p => -b p) :=
  (Integrable.neg h).congr (.of_forall fun x => by simp)
theorem pin_negR (a b : G × Gf → ℂ) : pin g a (fun p => -b p) = -pin g a b := by
  simp only [pin, map_neg, mul_neg]
  exact integral_neg _
theorem pairingIntegrable_sum_right {R : Type} {s : Finset R} {m : R → ℂ} {a' : R → G × Gf → ℂ} {a : G × Gf → ℂ} (h : ∀ r ∈ s, PI g a (a' r)) :
    PI g a (fun p => ∑ r ∈ s, m r * a' r p) := by
  have := integrable_finsetSum s fun r hr => (h r hr).const_mul (conj (m r))
  refine this.congr (.of_forall fun x => ?_)
  simp [Finset.mul_sum, mul_left_comm]
structure MatrixCoefficientHypotheses (w : S.CoefficientSystem δ) (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) (c c' : Frm G Gf ι δ) : Prop where
  hL : OpenLev L
  f1 : Form w (latticeImage g) L c
  f2 : Form w (latticeImage g) L c'
  d0 : TranslateProductBounded c c'
  d1 : ∀ Z, TranslateProductBounded (rightDerivative S Z c) c'
  d2 : ∀ Z, TranslateProductBounded c (rightDerivative S Z c')
namespace MatrixCoefficientHypotheses
variable (h : MatrixCoefficientHypotheses w g L c c')
include h
theorem c1 (Q) : Continuous (ent c Q) := (continuous_apply Q).comp (continuous_of_form h.hL h.f1)
theorem c2 (Q) : Continuous (ent c' Q) := (continuous_apply Q).comp (continuous_of_form h.hL h.f2)
theorem c1' (Z Q) : Continuous (ent (rightDerivative S Z c) Q) := (continuous_apply Q).comp (continuous_rightDerivative_of_form h.hL h.f1 Z)
theorem c2' (Z Q) : Continuous (ent (rightDerivative S Z c') Q) := (continuous_apply Q).comp (continuous_rightDerivative_of_form h.hL h.f2 Z)
theorem i1 (Q) : IsLatticeInvariant g (ent c Q) := fun γ hγ x => congrFun (h.f1.1.inv γ hγ x) Q
theorem i2 (Q) : IsLatticeInvariant g (ent c' Q) := fun γ hγ x => congrFun (h.f2.1.inv γ hγ x) Q
theorem s1 (Q y) : IsLocallySmoothRestriction S.toLG fun x => ent c Q (x, y) := (h.f1.2 y).app Q
theorem s2 (Q y) : IsLocallySmoothRestriction S.toLG fun x => ent c' Q (x, y) := (h.f2.2 y).app Q
theorem e1 (Z Q) : dq S Z (ent c Q) = ent (rightDerivative S Z c) Q := derivative_entry_eq_rightDerivative h.f1.2 Z Q
theorem e2 (Z Q) : dq S Z (ent c' Q) = ent (rightDerivative S Z c') Q := derivative_entry_eq_rightDerivative h.f2.2 Z Q
theorem bR (Z z Q P) : HasDerivAt (fun t => pin g (rightTranslateFst (z * S.ex Z t) (ent c Q)) (ent c' P))
    (pin g (rightTranslateFst z (ent (rightDerivative S Z c) Q)) (ent c' P)) 0 := by
  have := dI' (g := g) (a := ent c Q) (a' := ent c' P) Z z (h.s1 Q) (h.c1 Q) (by rw [h.e1]; exact h.c1' Z Q) (h.c2 P)
    (dmE h.d0 Q P) (by rw [h.e1]; exact dmE (h.d1 Z) Q P)
  rwa [h.e1] at this
theorem bL (Z z Q P) : HasDerivAt (fun t => pin g (rightTranslateFst (S.ex Z t * z) (ent c Q)) (ent c' P))
    (-pin g (rightTranslateFst z (ent c Q)) (ent (rightDerivative S Z c') P)) 0 := by
  have := hasDerivAt_pairingIntegral_left_translate (g := g) (a := ent c Q) (a' := ent c' P) (h.i1 Q) (h.i2 P) Z z (h.s2 P) (h.c1 Q) (h.c2 P)
    (by rw [h.e2]; exact h.c2' Z P) (dmE h.d0 Q P) (by rw [h.e2]; exact dmE (h.d2 Z) Q P)
  rwa [h.e2] at this
theorem p1 (z Q P) : PI g (rightTranslateFst z (ent c Q)) (ent c' P) := pi_of (h.c1 Q) (h.c2 P) (dmE h.d0 Q P) z
theorem p1' (Z z Q P) : PI g (rightTranslateFst z (ent (rightDerivative S Z c) Q)) (ent c' P) := pi_of (h.c1' Z Q) (h.c2 P) (dmE (h.d1 Z) Q P) z
theorem p2' (Z z Q P) : PI g (rightTranslateFst z (ent c Q)) (ent (rightDerivative S Z c') P) := pi_of (h.c1 Q) (h.c2' Z P) (dmE (h.d2 Z) Q P) z
theorem pR (Z z p q) : PI g (rightTranslateFst z (ent (twR w Z c) p)) (ent c' q) :=
  pi_add (h.p1' Z z p q) (pairingIntegrable_sum_left (m := fun f => w.dW Z p.2 f) (a := fun f => rightTranslateFst z (ent c (p.1, f))) fun f _ => h.p1 z _ q)
theorem pairingIntegral_twistedRightDerivative (Z z p q) : pin g (rightTranslateFst z (ent (twR w Z c) p)) (ent c' q) =
    pin g (rightTranslateFst z (ent (rightDerivative S Z c) p)) (ent c' q) + ∑ f, w.dW Z p.2 f * pin g (rightTranslateFst z (ent c (p.1, f))) (ent c' q) := by
  rw [← pairingIntegral_sum_left (a := fun f => rightTranslateFst z (ent c (p.1, f))) fun f _ => h.p1 z _ q, ← pin_add (h.p1' Z z p q)
    (pairingIntegrable_sum_left (m := fun f => w.dW Z p.2 f) (a := fun f => rightTranslateFst z (ent c (p.1, f))) fun f _ => h.p1 z _ q)]
  rfl
theorem pL (Z z p q) : PI g (rightTranslateFst z (ent c p)) (ent (twL w Z c') q) :=
  pairingIntegrable_add_right (pi_negR (h.p2' Z z p q)) (pairingIntegrable_sum_right (m := fun f => (w.dW Z)ᴴ q.2 f) (a' := fun f => ent c' (q.1, f)) fun f _ => h.p1 z p _)
theorem pinL (Z z p q) : pin g (rightTranslateFst z (ent c p)) (ent (twL w Z c') q) =
    -pin g (rightTranslateFst z (ent c p)) (ent (rightDerivative S Z c') q) + ∑ f, w.dW Z f q.2 * pin g (rightTranslateFst z (ent c p)) (ent c' (q.1, f)) := by
  have hh : pin g (rightTranslateFst z (ent c p)) (ent (twL w Z c') q) = pin g (rightTranslateFst z (ent c p)) (fun x => -ent (rightDerivative S Z c') q x) +
      pin g (rightTranslateFst z (ent c p)) (fun x => ∑ f, (w.dW Z)ᴴ q.2 f * ent c' (q.1, f) x) := pairingIntegral_add_right (pi_negR (h.p2' Z z p q))
    (pairingIntegrable_sum_right (m := fun f => (w.dW Z)ᴴ q.2 f) (a' := fun f => ent c' (q.1, f)) fun f _ => h.p1 z p _)
  rw [hh, pin_negR, pairingIntegral_sum_right fun f _ => h.p1 z p _]
  simp [Matrix.conjTranspose_apply]
end MatrixCoefficientHypotheses
end PairingCovariantDerivative
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace BiequivariantKernelDerivative
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {g : Glob G Gf}

open CoefficientSmoothing PairingCovariantDerivative
open LocallySymmetricDeRham.SmoothingOperatorForms (pin rightTranslateFst dq IsLatticeInvariant TranslateProductBounded PI pairingIntegrable_sum_left pairingIntegral_sum_left pairingIntegral_sum_right eps_conj)
theorem hw (w : S.CoefficientSystem δ) (Z : S.g) (z : G) (d e) : HasDerivAt (fun t => w.W (z * S.ex Z t) d e) ((w.W z * w.dW Z) d e) 0 := by
  have e1 : (fun t => w.W (z * S.ex Z t) d e) = fun t => ∑ f, w.W z d f * w.W (S.ex Z t) f e := funext fun t => by
    rw [map_mul, Matrix.mul_apply]
  rw [e1, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun f _ => (w.hasDerivAtCoefficient Z f e).const_mul _
theorem hw' (w : S.CoefficientSystem δ) (Z : S.g) (z : G) (d e) : HasDerivAt (fun t => w.W (S.ex Z t * z) d e) ((w.dW Z * w.W z) d e) 0 := by
  have e1 : (fun t => w.W (S.ex Z t * z) d e) = fun t => ∑ f, w.W (S.ex Z t) d f * w.W z f e := funext fun t => by
    rw [map_mul, Matrix.mul_apply]
  rw [e1, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun f _ => (w.hasDerivAtCoefficient Z d f).mul_const _
theorem sw3 {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] (T : X → Y → V → ℂ) :
    ∑ d, ∑ e, ∑ f, T d e f = ∑ f, ∑ e, ∑ d, T d e f := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
theorem sum_comm_rotate_three_complex {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] (T : X → Y → V → ℂ) :
    ∑ d, ∑ e, ∑ f, T d e f = ∑ f, ∑ d, ∑ e, T d e f := by
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
theorem bbR (h : MatrixCoefficientHypotheses w g L c c') (Z z Q P) :
    HasDerivAt (fun t => bb w g (z * S.ex Z t) c c' Q P) (bb w g z (twR w Z c) c' Q P) 0 := by
  have e0 : z * S.ex Z 0 = z := by simp [S.toLG.ex_zero]
  have term : ∀ d e, HasDerivAt (fun t => w.W (z * S.ex Z t) d e * pin g (rightTranslateFst (z * S.ex Z t) (ent c (Q, e))) (ent c' (P, d)))
      ((w.W z * w.dW Z) d e * pin g (rightTranslateFst z (ent c (Q, e))) (ent c' (P, d)) +
        w.W z d e * pin g (rightTranslateFst z (ent (rightDerivative S Z c) (Q, e))) (ent c' (P, d))) 0 := fun d e => by
    have := (hw w Z z d e).mul (h.bR Z z (Q, e) (P, d))
    simp only [e0] at this
    exact this
  have H := HasDerivAt.fun_sum (u := Finset.univ) fun d _ => HasDerivAt.fun_sum (u := Finset.univ) fun e _ => term d e
  simp only [bb]
  refine H.congr_deriv (Finset.sum_congr rfl fun d _ => ?_)
  simp only [h.pairingIntegral_twistedRightDerivative, Matrix.mul_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  ring
theorem bbL (h : MatrixCoefficientHypotheses w g L c c') (Z z Q P) :
    HasDerivAt (fun t => bb w g (S.ex Z t * z) c c' Q P) (bb w g z c (twL w Z c') Q P) 0 := by
  have e0 : S.ex Z 0 * z = z := by simp [S.toLG.ex_zero]
  have term : ∀ d e, HasDerivAt (fun t => w.W (S.ex Z t * z) d e * pin g (rightTranslateFst (S.ex Z t * z) (ent c (Q, e))) (ent c' (P, d)))
      ((w.dW Z * w.W z) d e * pin g (rightTranslateFst z (ent c (Q, e))) (ent c' (P, d)) +
        w.W z d e * -pin g (rightTranslateFst z (ent c (Q, e))) (ent (rightDerivative S Z c') (P, d))) 0 := fun d e => by
    have := (hw' w Z z d e).mul (h.bL Z z (Q, e) (P, d))
    simp only [e0] at this
    exact this
  have H := HasDerivAt.fun_sum (u := Finset.univ) fun d _ => HasDerivAt.fun_sum (u := Finset.univ) fun e _ => term d e
  simp only [bb]
  refine H.congr_deriv ?_
  simp only [h.pinL, Matrix.mul_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]
  congr 1
  rw [sw3]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ => ?_
  ring
theorem exteriorDerivative_apply_entry (w : S.CoefficientSystem δ) (c : Frm G Gf ι δ) (p Q e) :
    dExt w c p (Q, e) = ∑ r : ι × Finset ι, eps ℂ r.1 Q r.2 * twR w (S.Y r.1) c p (r.2, e) := by
  rw [Fintype.sum_prod_type]
  simp only [dExt, Finset.sum_apply, Pi.add_apply, kr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp [twR, Matrix.one_apply, mul_add, Finset.mul_sum, mul_assoc]
theorem codifferential_apply_entry (w : S.CoefficientSystem δ) (c : Frm G Gf ι δ) (p P d) :
    dCod w c p (P, d) = ∑ r : ι × Finset ι, eps ℂ r.1 r.2 P * twL w (S.Y r.1) c p (r.2, d) := by
  rw [Fintype.sum_prod_type]
  simp only [dCod, Finset.sum_apply, Pi.add_apply, Pi.neg_apply, kr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [twL, w.herm]
  simp [Matrix.one_apply, mul_add, Finset.mul_sum, mul_assoc, Matrix.transpose_apply]
theorem bb_dExt_eq_sum (h : MatrixCoefficientHypotheses w g L c c') (z Q P) :
    bb w g z (dExt w c) c' Q P = ∑ r : ι × Finset ι, eps ℂ r.1 Q r.2 * bb w g z (twR w (S.Y r.1) c) c' r.2 P := by
  have a : ∀ e d, pin g (rightTranslateFst z (ent (dExt w c) (Q, e))) (ent c' (P, d)) =
      ∑ r : ι × Finset ι, eps ℂ r.1 Q r.2 * pin g (rightTranslateFst z (ent (twR w (S.Y r.1) c) (r.2, e))) (ent c' (P, d)) := fun e d => by
    rw [← pairingIntegral_sum_left fun r _ => h.pR _ z _ _]
    congr 1
    funext x
    exact exteriorDerivative_apply_entry w c _ Q e
  simp only [bb, a, Finset.mul_sum]
  rw [sum_comm_rotate_three_complex]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  ring
theorem bb_dCod_eq_sum (h : MatrixCoefficientHypotheses w g L c c') (z Q P) :
    bb w g z c (dCod w c') Q P = ∑ r : ι × Finset ι, eps ℂ r.1 r.2 P * bb w g z c (twL w (S.Y r.1) c') Q r.2 := by
  have a : ∀ e d, pin g (rightTranslateFst z (ent c (Q, e))) (ent (dCod w c') (P, d)) =
      ∑ r : ι × Finset ι, eps ℂ r.1 r.2 P * pin g (rightTranslateFst z (ent c (Q, e))) (ent (twL w (S.Y r.1) c') (r.2, d)) := fun e d => by
    have b := pairingIntegral_sum_right (g := g) (s := Finset.univ) (m := fun r : ι × Finset ι => eps ℂ r.1 r.2 P)
      (a' := fun r => ent (twL w (S.Y r.1) c') (r.2, d)) (a := rightTranslateFst z (ent c (Q, e))) fun r _ => h.pL _ z _ _
    simp only [eps_conj] at b
    rw [← b]
    congr 1
    funext x
    exact codifferential_apply_entry w c' _ P d
  simp only [bb, a, Finset.mul_sum]
  rw [sum_comm_rotate_three_complex]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  ring
theorem ent_ap (c : Frm G Gf ι δ) (p x) : ent c p x = c x p := rfl
theorem auxiliary_entry_zero_left (z) (v : Frm G Gf ι δ) (Q P) : bb w g z 0 v Q P = 0 := by
  simp [bb, pin, rightTranslateFst, ent_ap]
theorem bb_zero_right₂ (z) (u : Frm G Gf ι δ) (Q P) : bb w g z u 0 Q P = 0 := by
  simp [bb, pin, ent_ap]
theorem bb_twR_eq_twL (h : MatrixCoefficientHypotheses w g L c c') (Z Q P) : bb w g 1 (twR w Z c) c' Q P = bb w g 1 c (twL w Z c') Q P := by
  have a := bbR h Z 1 Q P
  have b := bbL h Z 1 Q P
  simp only [one_mul, mul_one] at a b
  exact a.unique b
theorem r1 {V : Type} (f : G × Gf → V) : rightTranslateFst 1 f = f := by
  funext p; simp [rightTranslateFst]
theorem tr_of {u v : Frm G Gf ι δ} (hp : ∀ p, PI g (ent u p) (ent v p)) : formInnerProduct g u v = ∑ Q, bb w g 1 u v Q Q := by
  have e1 : formInnerProduct g u v = ∑ p, pin g (ent u p) (ent v p) := by
    simp only [formInnerProduct, pin]
    rw [← integral_finsetSum _ fun p _ => hp p]
    rfl
  rw [e1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Q _ => ?_
  simp [bb, r1, Matrix.one_apply]
theorem formInnerProduct_dExt_eq_zero_of_dCod_eq_zero (h : MatrixCoefficientHypotheses w g L c c') (e : dCod w c' = 0) : formInnerProduct g (dExt w c) c' = 0 := by
  have hp : ∀ p, PI g (ent (dExt w c) p) (ent c' p) := fun p => by
    obtain ⟨Q, e⟩ := p
    have : ent (dExt w c) (Q, e) = fun x => ∑ r : ι × Finset ι, eps ℂ r.1 Q r.2 * rightTranslateFst 1 (ent (twR w (S.Y r.1) c) (r.2, e)) x :=
      funext fun x => by simpa [r1, ent_ap] using exteriorDerivative_apply_entry w c x Q e
    rw [this]
    exact pairingIntegrable_sum_left fun r _ => h.pR _ 1 _ _
  have z : ∀ R, ∑ r : ι × Finset ι, eps ℂ r.1 r.2 R * bb w g 1 c (twL w (S.Y r.1) c') R r.2 = 0 := fun R => by
    rw [← bb_dCod_eq_sum h, e]
    exact bb_zero_right₂ _ _ _ _
  rw [tr_of (w := w) hp]
  simp only [bb_dExt_eq_sum h, bb_twR_eq_twL h]
  simp only [Fintype.sum_prod_type] at z ⊢
  rw [sw3]
  exact Finset.sum_eq_zero fun R _ => z R
def bq (w : S.CoefficientSystem δ) (g : Glob G Gf) (c c' : Frm G Gf ι δ) (z : G) : Matrix (Finset ι) (Finset ι) ℂ := Matrix.of fun Q P => bb w g z c c' Q P
theorem sum_eps_mul_deriv_bq_eq_zero_of_closed (h : MatrixCoefficientHypotheses w g L c c') (e : dExt w c = 0) (x : G) :
    ∑ i, eps ℂ i * (Matrix.of fun P Q => deriv (fun t => bq w g c c' (x * S.ex (S.Y i) t) P Q) 0) = 0 := by
  ext Q P
  have := bb_dExt_eq_sum h x Q P
  rw [e, auxiliary_entry_zero_left, Fintype.sum_prod_type] at this
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun R _ => ?_
  congr 1
  exact (bbR h (S.Y i) x R P).deriv
theorem sum_deriv_bq_mul_eps_eq_zero_of_coclosed (h : MatrixCoefficientHypotheses w g L c c') (e : dCod w c' = 0) (x : G) :
    ∑ i, (Matrix.of fun P Q => deriv (fun t => bq w g c c' (S.ex (S.Y i) t * x) P Q) 0) * eps ℂ i = 0 := by
  ext Q P
  have := bb_dCod_eq_sum h x Q P
  rw [e, bb_zero_right₂, Fintype.sum_prod_type] at this
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun R _ => ?_
  rw [mul_comm]
  congr 1
  exact (bbL h (S.Y i) x Q R).deriv
end BiequivariantKernelDerivative
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace BiequivariantKernelTranslation
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {g : Glob G Gf}

open CoefficientSmoothing PairingCovariantDerivative BiequivariantKernelDerivative
open LocallySymmetricDeRham.SmoothingOperatorForms (pin rightTranslateFst dq IsLatticeInvariant TranslateProductBounded PI pairingIntegrable_of_dominated pairingIntegrable_sum_left pairingIntegral_sum_left pairingIntegral_sum_right pin_tr pin_sym ce smooth_pairingIntegral_translate exteriorPower_adp_mul_inv complexify_mul₄)
theorem eq_tr (hc : IsEquivariantForm w Γ L c) {k} (hk : k ∈ S.K) (x : G × Gf) :
    c (x.1 * k, x.2) = (complexify₂ (Lam (S.adp k⁻¹)) ⊗ₖ w.W k⁻¹) *ᵥ c x := by
  have := hc.eqK k hk x
  have l : Lam (S.adp k⁻¹) * Lam (S.adp k) = 1 := by simpa using exteriorPower_adp_mul_inv (S := S) (S.K.inv_mem hk)
  have o : complexify₂ (1 : Matrix (Finset ι) (Finset ι) ℝ) = 1 := by ext P Q; simp [complexify₂, Matrix.one_apply]; split_ifs <;> simp
  have o2 : w.W k⁻¹ * w.W k = 1 := by rw [← map_mul]; simp
  rw [← this, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← complexify_mul₄, l, o, o2, Matrix.one_kronecker_one, Matrix.one_mulVec]
theorem lam_tr {k} (hk : k ∈ S.K) (R P) :
    complexify₂ (Lam (S.adp k⁻¹)) R P = conj (complexify₂ (Lam (S.adp k)) P R) := by
  rw [S.adp_inv_eq_transpose hk, Lam_transpose]
  simp [complexify₂]
def tv (w : S.CoefficientSystem δ) (z : G) (c : Frm G Gf ι δ) (Q : Finset ι) (d : δ) : G × Gf → ℂ :=
  fun p => ∑ e, w.W z d e * rightTranslateFst z (ent c (Q, e)) p
theorem tv_mul_right (h : MatrixCoefficientHypotheses w g L c c') {k} (hk : k ∈ S.K) (z Q d) :
    tv w (z * k) c Q d = fun p => ∑ R, complexify₂ (Lam (S.adp k⁻¹)) Q R * tv w z c R d p := by
  funext p
  have m : ∀ f, ∑ e, w.W (z * k) d e * w.W k⁻¹ e f = w.W z d f := fun f => by
    rw [← Matrix.mul_apply, ← map_mul]; simp
  have t : ∀ e, rightTranslateFst (z * k) (ent c (Q, e)) p =
      ∑ R, ∑ f, complexify₂ (Lam (S.adp k⁻¹)) Q R * w.W k⁻¹ e f * rightTranslateFst z (ent c (R, f)) p := fun e => by
    have := congrFun (eq_tr h.f1.1 hk (p.1 * z, p.2)) (Q, e)
    rw [kr] at this
    simpa [rightTranslateFst, ent_ap, mul_assoc] using this
  simp only [tv, t, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← m f, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring
theorem bb_eq_sum_pin_tv (h : MatrixCoefficientHypotheses w g L c c') (z Q P) : bb w g z c c' Q P = ∑ d, pin g (tv w z c Q d) (ent c' (P, d)) := by
  refine Finset.sum_congr rfl fun d _ => ?_
  exact (pairingIntegral_sum_left fun e _ => h.p1 z _ _).symm
theorem frame_entry_pair_condition (h : MatrixCoefficientHypotheses w g L c c') (z Q d q) : PI g (tv w z c Q d) (ent c' q) := pairingIntegrable_sum_left fun e _ => h.p1 z _ _
theorem bq_mul_right_of_mem_K (h : MatrixCoefficientHypotheses w g L c c') {k} (hk : k ∈ S.K) (z : G) :
    bq w g c c' (z * k) = complexify₂ (Lam (S.adp k⁻¹)) * bq w g c c' z := by
  ext Q P
  simp only [bq, Matrix.of_apply, Matrix.mul_apply, bb_eq_sum_pin_tv h, tv_mul_right h hk]
  simp only [pairingIntegral_sum_left fun r _ => frame_entry_pair_condition h z r _ _, Finset.mul_sum]
  rw [Finset.sum_comm]
theorem bq_mul_left_of_mem_K (h : MatrixCoefficientHypotheses w g L c c') {k} (hk : k ∈ S.K) (z : G) :
    bq w g c c' (k * z) = bq w g c c' z * complexify₂ (Lam (S.adp k⁻¹)) := by
  ext Q P
  simp only [bq, Matrix.of_apply, Matrix.mul_apply]
  have u : ∀ f e, ∑ d, conj (w.W k d f) * w.W (k * z) d e = w.W z f e := fun f e => by
    have : (w.W k)ᴴ * w.W (k * z) = w.W z := by rw [map_mul, ← mul_assoc, w.unit k hk, one_mul]
    rw [← this, Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply]
  have t : ∀ e d, pin g (rightTranslateFst (k * z) (ent c (Q, e))) (ent c' (P, d)) =
      ∑ R, ∑ f, conj (complexify₂ (Lam (S.adp k)) P R) * conj (w.W k d f) * pin g (rightTranslateFst z (ent c (Q, e))) (ent c' (R, f)) := fun e d => by
    rw [← pin_tr ((h.i1 _).rightTranslate_latticeInvariant (k * z)) (h.i2 _) k⁻¹]
    have e1 : rightTranslateFst k⁻¹ (rightTranslateFst (k * z) (ent c (Q, e))) = rightTranslateFst z (ent c (Q, e)) := funext fun p => by simp [rightTranslateFst, mul_assoc]
    have e2 : rightTranslateFst k⁻¹ (ent c' (P, d)) = fun p => ∑ r : Finset ι × δ, (complexify₂ (Lam (S.adp k)) P r.1 * w.W k d r.2) * ent c' r p :=
      funext fun p => by
        have := congrFun (eq_tr h.f2.1 (S.K.inv_mem hk) p) (P, d)
        rw [kr] at this
        rw [Fintype.sum_prod_type]
        simpa [rightTranslateFst, ent_ap] using this
    rw [e1, e2, pairingIntegral_sum_right fun r _ => h.p1 z _ _, Fintype.sum_prod_type]
    simp
  simp only [bb, t, Finset.mul_sum]
  rw [sum_comm_rotate_three_complex]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [lam_tr hk, Finset.sum_mul]
  rw [sw3]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  rw [← u f e, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring
end BiequivariantKernelTranslation
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace BiequivariantKernelFubini
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {g : Glob G Gf}

open CoefficientSmoothing PairingCovariantDerivative BiequivariantKernelDerivative BiequivariantKernelTranslation
open LocallySymmetricDeRham.SmoothingOperatorForms (pin rightTranslateFst dq IsLatticeInvariant TranslateProductBounded PI pairingIntegrable_of_dominated pin_sym ce smooth_pairingIntegral_translate)
theorem smooth_pin_rightTranslate (h : MatrixCoefficientHypotheses w g L c c') (hcp : HasCompactSupportModLattice (latticeImage g) c ∨ HasCompactSupportModLattice (latticeImage g) c') (p q) :
    IsLocallySmoothRestriction S.toLG fun z => pin g (rightTranslateFst z (ent c p)) (ent c' q) := by
  obtain ⟨J, oJ, hJ⟩ := ol (w := w) (Γ := latticeImage g) h.hL
  rcases hcp with ⟨Q0, cQ, hQ⟩ | ⟨Q0, cQ, hQ⟩
  · have s := smooth_pairingIntegral_translate (S := S) (g := g) (h.i2 q) (h.i1 p) (h.c2 q) (h.c1 p) (h.s2 q) oJ
      (fun x y u hu => congrFun (hJ c' h.f2.1 x y u hu) q) cQ
      (fun r hr => hQ r fun e => hr (by simp [ent_ap, e]))
    have s2 := s.inv.comp (f := fun v : ℂ => conj v) Complex.conjCLE.contDiff
    have e : (fun z => pin g (rightTranslateFst z (ent c p)) (ent c' q)) = fun z => conj (pin g (rightTranslateFst z⁻¹ (ent c' q)) (ent c p)) :=
      funext fun z => pin_sym (h.i1 p) (h.i2 q) z
    rw [e]; exact s2
  · exact smooth_pairingIntegral_translate (S := S) (g := g) (h.i1 p) (h.i2 q) (h.c1 p) (h.c2 q) (h.s1 p) oJ
      (fun x y u hu => congrFun (hJ c h.f1.1 x y u hu) p) cQ
      (fun r hr => hQ r fun e => hr (by simp [ent_ap, e]))
theorem smooth_bq_entry (h : MatrixCoefficientHypotheses w g L c c') (hcp : HasCompactSupportModLattice (latticeImage g) c ∨ HasCompactSupportModLattice (latticeImage g) c') (Q P) :
    IsLocallySmoothRestriction S.toLG fun z => bq w g c c' z Q P := by
  show IsLocallySmoothRestriction S.toLG fun z => ∑ d, ∑ e, w.W z d e * pin g (rightTranslateFst z (ent c (Q, e))) (ent c' (P, d))
  exact IsLocallySmoothRestriction.sum _ fun d => IsLocallySmoothRestriction.sum _ fun e => (smooth_coefficientMatrix_entry w d e).mul (smooth_pin_rightTranslate h hcp _ _)
theorem trace_bq_one_eq_formInnerProduct (h : MatrixCoefficientHypotheses w g L c c') : (bq w g c c' 1).trace = formInnerProduct g c c' := by
  rw [tr_of (w := w) fun p => pairingIntegrable_of_dominated (h.c1 p) (h.c2 p) (dmE h.d0 p p)]
  rfl
def kf (w : S.CoefficientSystem δ) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (p q : Finset ι × δ) (z : G) : ℂ :=
  (Φ z p.1 q.1 : ℂ) * w.W z p.2 q.2
theorem kf_cont (hΦ : EulerPoincareKernel S μ Φ) (p q) : Continuous (kf w Φ p q) :=
  (Complex.continuous_ofReal.comp (hΦ.cont p.1 q.1)).mul ((wc w).matrix_elem p.2 q.2)
theorem kf_zero {z} (hz : z ∉ tsupport Φ) (p q) : kf w Φ p q z = 0 := by
  have : Φ z = 0 := image_eq_zero_of_notMem_tsupport hz
  simp [kf, this]
theorem fubini_inner_smoothing (h : MatrixCoefficientHypotheses w g L c c') (hΦ : EulerPoincareKernel S g.μG Φ) :
    formInnerProduct g (formSmoothing w g.μG Φ c) c' = ∫ z, ((Φ z).map Complex.ofReal * bq w g c c' z).trace ∂g.μG := by
  have := g.hG
  have s := hΦ.eulerPoincareKernel_smooth
  have cs := hΦ.cs'
  have cc := continuous_of_form h.hL h.f1
  have cc' := continuous_of_form h.hL h.f2
  let V : Finset ι × δ → Finset ι × δ → g.H × G → ℂ := fun p q x =>
    kf w Φ p q x.2 * (c ((g.e x.1).1 * x.2, (g.e x.1).2) q * conj (c' (g.e x.1) p))
  have cW : ∀ p q, Continuous (V p q) := fun p q =>
    ((kf_cont hΦ p q).comp continuous_snd).mul
      (((continuous_apply q).comp (cc.comp (((continuous_fst.comp (ce.comp continuous_fst)).mul continuous_snd).prodMk
        (continuous_snd.comp (ce.comp continuous_fst))))).mul
        (Complex.continuous_conj.comp ((continuous_apply p).comp (cc'.comp (ce.comp continuous_fst)))))
  obtain ⟨B, hB⟩ := h.d0 (tsupport Φ) cs.isCompact
  have iW : ∀ p q, Integrable (V p q) ((g.μ.restrict g.D).prod g.μG) := fun p q => by
    have i0 : Integrable (fun z => ‖kf w Φ p q z‖ * B) g.μG :=
      (((kf_cont hΦ p q).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.intro cs.isCompact fun z hz => by simp [kf_zero hz])).mul_const B)
    refine (i0.comp_snd _).mono' (cW p q).aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hz : x.2 ∈ tsupport Φ
    · have hb := hB (g.e x.1) x.2 hz
      have hb' : ‖c ((g.e x.1).1 * x.2, (g.e x.1).2) q‖ * ‖c' (g.e x.1) p‖ ≤ B :=
        (mul_le_mul (norm_le_pi_norm _ q) (norm_le_pi_norm _ p) (norm_nonneg _) (norm_nonneg _)).trans hb
      simp only [V, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
    · simp [V, kf_zero hz]
  have iz : ∀ x p q, Integrable (fun z => V p q (x, z)) g.μG := fun x p q =>
    ((cW p q).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro cs.isCompact fun z hz => by simp [V, kf_zero hz])
  have eP : ∀ x p, formSmoothing w g.μG Φ c (g.e x) p * conj (c' (g.e x) p) = ∑ q, ∫ z, V p q (x, z) ∂g.μG := fun x p => by
    rw [smoothing_apply_eq_integral s.cont cs (fun y => cc.comp (by fun_prop)), ← integral_mul_const,
      ← integral_finsetSum _ fun q _ => iz x p q]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [Fintype.sum_prod_type]
    simp only [V, kf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun e _ => ?_
    simp [complexify₂, mul_assoc]
  have r : ∀ p q z, ∫ x in g.D, V p q (x, z) ∂g.μ = kf w Φ p q z * pin g (rightTranslateFst z (ent c q)) (ent c' p) := fun p q z =>
    integral_const_mul (μ := g.μ.restrict g.D) (kf w Φ p q z) fun x => c ((g.e x).1 * z, (g.e x).2) q * conj (c' (g.e x) p)
  have iR : ∀ p q, Integrable (fun z => kf w Φ p q z * pin g (rightTranslateFst z (ent c q)) (ent c' p)) g.μG := fun p q => by
    simpa only [r] using (iW p q).integral_prod_right
  calc formInnerProduct g (formSmoothing w g.μG Φ c) c' = ∫ x in g.D, ∑ p, ∑ q, ∫ z, V p q (x, z) ∂g.μG ∂g.μ :=
        integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun p _ => eP x p)
    _ = ∑ p, ∑ q, ∫ x in g.D, ∫ z, V p q (x, z) ∂g.μG ∂g.μ := by
        rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (iW p q).integral_prod_left]
        exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => (iW p q).integral_prod_left
    _ = ∑ p, ∑ q, ∫ z, kf w Φ p q z * pin g (rightTranslateFst z (ent c q)) (ent c' p) ∂g.μG := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [integral_integral_swap (f := fun x z => V p q (x, z)) (iW p q)]
        simp only [r]
    _ = _ := by
        simp only [← integral_finsetSum _ fun q _ => iR _ q]
        rw [← integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => iR p q]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, bq, Matrix.of_apply, bb,
          Fintype.sum_prod_type, kf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
        ring
end BiequivariantKernelFubini
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SmoothingCommutationBounds
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

open CoefficientSmoothing
theorem fc (hc : ∀ y, Continuous fun x => c (x, y)) (a y) : Continuous fun x => flt w c a (x, y) := continuous_pi fun P =>
  continuous_finset_sum _ fun b _ => ((wc w).matrix_elem a b).mul ((continuous_apply _).comp (hc y))
theorem eqv_bot (hc : IsEquivariantForm w Γ L c) : IsEquivariantForm w ⊥ L c :=
  ⟨hc.eqK, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], hc.lev⟩
theorem continuous_dExt_of_isSmoothForm (hc : IsSmoothForm S c) (y) : Continuous fun x => dExt w c (x, y) := by
  have d : ∀ Z, Continuous fun x => rightDerivative S Z c (x, y) := fun Z => ((hc y).smooth_rightLieDerivative Z).cont
  exact continuous_finset_sum _ fun i _ => (continuous_const.matrix_mulVec (d _)).add
    (continuous_const.matrix_mulVec (hc y).cont)
def sh (g : G) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun p => c (g * p.1, p.2)
theorem smoothing_sh_comm (g : G) : formSmoothing w μ Φ (sh g c) = sh g (formSmoothing w μ Φ c) := by
  funext x
  simp [formSmoothing, sh, mul_assoc]
theorem dExt_leftShift (g : G) (u : Frm G Gf ι δ) (p) : dExt w (sh g u) p = dExt w u (g * p.1, p.2) := by
  simp only [dExt, rightDerivative, sh, mul_assoc]
section
variable (hs : ∀ c : Frm G Gf ι δ, IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (flt w c a))
  (hd : ∀ c : Frm G Gf ι δ, IsSmoothForm S c → ∀ a, flt w (dExt w c) a = LocallySymmetricDeRham.dExt S (flt w c a))
  (he : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (c : Frm G Gf ι δ), IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (flt w c a))
include hs in
theorem isSmoothForm_formSmoothing (h : EulerPoincareKernel S μ Φ) (hc : ∀ y, Continuous fun x => c (x, y)) : IsSmoothForm S (formSmoothing w μ Φ c) :=
  (hs _).2 fun a => by
    rw [flatFrame_smoothing h.eulerPoincareKernel_smooth.cont h.cs' hc]
    exact LocallySymmetricDeRham.SmoothingOperatorForms.isSmoothForm_smoothingOperator h.eulerPoincareKernel_smooth h.cs' (fc hc a)
include hs he in
theorem form_formSmoothing (h : EulerPoincareKernel S μ Φ) (hc : IsContinuousEquivariantForm w Γ L c) : Form w Γ L (formSmoothing w μ Φ c) := by
  have e : IsEquivariantForm w ⊥ L (formSmoothing w μ Φ c) := (he L _).2 fun a => by
    rw [flatFrame_smoothing h.eulerPoincareKernel_smooth.cont h.cs' hc.2]
    exact (LocallySymmetricDeRham.SmoothingOperatorForms.form_smoothingOperator h ⟨(he L c).1 (eqv_bot hc.1) a, fc hc.2 a⟩).1
  refine ⟨⟨e.eqK, fun γ hγ x => ?_, e.lev⟩, isSmoothForm_formSmoothing hs h hc.2⟩
  simp only [formSmoothing]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show _ *ᵥ _ = _ *ᵥ _
  rw [← hc.1.inv γ hγ (x.1 * z, x.2)]
  simp [Prod.mul_def, mul_assoc]
include hs hd in
theorem dExt_formSmoothing_comm (h : EulerPoincareKernel S μ Φ) (hc : IsSmoothForm S c) : dExt w (formSmoothing w μ Φ c) = formSmoothing w μ Φ (dExt w c) := by
  have k : ∀ y, Continuous fun x => c (x, y) := fun y => (hc y).cont
  refine flt_ext (w := w) fun a => ?_
  rw [hd _ (isSmoothForm_formSmoothing hs h k) a, flatFrame_smoothing h.eulerPoincareKernel_smooth.cont h.cs' k, LocallySymmetricDeRham.SmoothingOperatorForms.dExt_smoothingOperator h ((hs c).1 hc a), ← hd c hc a,
    flatFrame_smoothing h.eulerPoincareKernel_smooth.cont h.cs' (continuous_dExt_of_isSmoothForm hc)]
include hs hd in
theorem norm_formSmoothing_and_dExt_le (h : EulerPoincareKernel S μ Φ) : ∃ (Q : Set G) (C : ℝ), IsCompact Q ∧ ∀ (c : Frm G Gf ι δ), (∀ y, Continuous fun x => c (x, y)) →
    ∀ x B, (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B) → ‖formSmoothing w μ Φ c x‖ ≤ C * B ∧ ‖dExt w (formSmoothing w μ Φ c) x‖ ≤ C * B := by
  obtain ⟨Q0, C0, cQ, hb⟩ := LocallySymmetricDeRham.SmoothingOperatorForms.norm_smoothingOperator_le (Gf := Gf) h
  have cQ1 : IsCompact (insert 1 Q0) := cQ.insert 1
  have cf : Continuous fun q => ∑ a, ∑ b, ‖w.W q a b‖ :=
    continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ((wc w).matrix_elem a b).norm
  obtain ⟨M, hM⟩ := cQ1.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨insert 1 Q0, |C0| * |M|, cQ1, fun c hc x B hB => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 (mem_insert _ _))
  have ce : ∀ y, Continuous fun z => sh x.1 c (z, y) := fun y => (hc y).comp (continuous_const.mul continuous_id)
  have cb : 0 ≤ |C0| * |M| * B := by positivity
  have key : ∀ a, ‖LocallySymmetricDeRham.smoothingOperator μ Φ (flt w (sh x.1 c) a) (1, x.2)‖ ≤ |C0| * |M| * B ∧
      ‖LocallySymmetricDeRham.dExt S (LocallySymmetricDeRham.smoothingOperator μ Φ (flt w (sh x.1 c) a)) (1, x.2)‖ ≤ |C0| * |M| * B := fun a => by
    have bq : ∀ q ∈ Q0, ‖flt w (sh x.1 c) a (((1, x.2) : G × Gf).1 * q, ((1, x.2) : G × Gf).2)‖ ≤ |M| * B := fun q hq => by
      have qm : q ∈ insert 1 Q0 := mem_insert_of_mem _ hq
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun P => ?_
      have s1 : ∑ b, ‖w.W q a b‖ ≤ |M| := by
        have a1 : ∑ b, ‖w.W q a b‖ ≤ ∑ a, ∑ b, ‖w.W q a b‖ :=
          Finset.single_le_sum (f := fun a => ∑ b, ‖w.W q a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
        exact a1.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hM q qm).trans (le_abs_self _))))
      simp only [flt, sh, one_mul]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ b, ‖w.W q a b‖ * B := Finset.sum_le_sum fun b _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ (P, b)).trans (hB q qm)) (norm_nonneg _)
        _ = (∑ b, ‖w.W q a b‖) * B := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right s1 B0
    have b1 := hb (flt w (sh x.1 c) a) (fc ce a) (1, x.2) (|M| * B) bq
    have l : C0 * (|M| * B) ≤ |C0| * |M| * B := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    exact ⟨b1.1.trans l, b1.2.trans l⟩
  have u1 : IsSmoothForm S (formSmoothing w μ Φ (sh x.1 c)) := isSmoothForm_formSmoothing hs h ce
  have E1 : formSmoothing w μ Φ c x = formSmoothing w μ Φ (sh x.1 c) (1, x.2) := by rw [smoothing_sh_comm]; simp [sh]
  have E2 : dExt w (formSmoothing w μ Φ c) x = dExt w (formSmoothing w μ Φ (sh x.1 c)) (1, x.2) := by rw [smoothing_sh_comm, dExt_leftShift]; simp
  constructor
  · rw [E1]
    refine (pi_norm_le_iff_of_nonneg cb).2 fun p => ?_
    obtain ⟨P, a⟩ := p
    rw [← flt_one (w := w) (formSmoothing w μ Φ (sh x.1 c)), flatFrame_smoothing h.eulerPoincareKernel_smooth.cont h.cs' ce]
    exact (norm_le_pi_norm _ P).trans (key a).1
  · rw [E2]
    refine (pi_norm_le_iff_of_nonneg cb).2 fun p => ?_
    obtain ⟨P, a⟩ := p
    rw [← flt_one (w := w) (dExt w (formSmoothing w μ Φ (sh x.1 c))), hd _ u1, flatFrame_smoothing h.eulerPoincareKernel_smooth.cont h.cs' ce]
    exact (norm_le_pi_norm _ P).trans (key a).2
end
end SmoothingCommutationBounds
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SmoothingDerivativeBound
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

open CoefficientSmoothing SmoothingCommutationBounds BiequivariantKernelDerivative
theorem flt_bd {p : G × Gf} {B : ℝ} (hB : ‖c p‖ ≤ B) (a) : ‖flt w c a p‖ ≤ (∑ a, ∑ b, ‖w.W p.1 a b‖) * B := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans hB
  have s0 : 0 ≤ ∑ a, ∑ b, ‖w.W p.1 a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun P => ?_
  have s1 : ∑ b, ‖w.W p.1 a b‖ ≤ ∑ a, ∑ b, ‖w.W p.1 a b‖ :=
    Finset.single_le_sum (f := fun a => ∑ b, ‖w.W p.1 a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  simp only [flt]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ b, ‖w.W p.1 a b‖ * B := Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ (P, b)).trans hB) (norm_nonneg _)
    _ = (∑ b, ‖w.W p.1 a b‖) * B := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right s1 B0
theorem flt_d1 {u : Frm G Gf ι δ} (hu : IsSmoothForm S u) (Z : S.g) (y a) :
    LocallySymmetricDeRham.dRight S Z (flt w u a) (1, y) = fun P => ∑ b, w.dW Z a b * u (1, y) (P, b) + rightDerivative S Z u (1, y) (P, a) := by
  have hv : HasDerivAt (fun t => u ((1 : G) * S.ex Z t, y)) (rightDerivative S Z u (1, y)) 0 := (hu y).hR Z 1
  have e0 : (1 : G) * S.ex Z 0 = 1 := by simp [S.toLG.ex_zero]
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun P => ?_)
  have t : ∀ b, HasDerivAt (fun t => w.W ((1 : G) * S.ex Z t) a b * u ((1 : G) * S.ex Z t, y) (P, b))
      ((w.W 1 * w.dW Z) a b * u (1, y) (P, b) + w.W 1 a b * rightDerivative S Z u (1, y) (P, b)) 0 := fun b => by
    have := (hw w Z 1 a b).mul ((hasDerivAt_pi.1 hv) (P, b))
    simp only [e0] at this
    exact this
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => t b).congr_deriv ?_
  simp [Finset.sum_add_distrib, Matrix.one_apply]
theorem dRt_sh (g : G) (u : Frm G Gf ι δ) (Z : S.g) (p) : rightDerivative S Z (sh g u) p = rightDerivative S Z u (g * p.1, p.2) := by
  simp only [rightDerivative, sh, mul_assoc]
theorem bounded_rightDerivative_smoothing (hs : ∀ c : Frm G Gf ι δ, IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (flt w c a))
    (hd : ∀ c : Frm G Gf ι δ, IsSmoothForm S c → ∀ a, flt w (dExt w c) a = LocallySymmetricDeRham.dExt S (flt w c a))
    (h : EulerPoincareKernel S μ Φ) (hc : ∀ y, Continuous fun x => c (x, y)) (bc : IsBoundedForm c) (Z : S.g) : IsBoundedForm (rightDerivative S Z (formSmoothing w μ Φ c)) := by
  obtain ⟨B, hB⟩ := bc
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB (1, 1))
  have k1 : Continuous (UnitaryBaseChange.dL S.toLG Z Φ) := (h.eulerPoincareKernel_smooth.dL Z).cont
  have k2 : HasCompactSupport (UnitaryBaseChange.dL S.toLG Z Φ) := UnitaryBaseChange.cs_L h.cs' Z
  obtain ⟨C1, p1, b1⟩ := LocallySymmetricDeRham.SmoothingOperatorForms.exists_norm_smoothing_le (μ := μ) (Gf := Gf) k1 k2
  obtain ⟨Q, C2, -, b2⟩ := norm_formSmoothing_and_dExt_le hs hd (w := w) h
  have cf : Continuous fun q => ∑ a, ∑ b, ‖w.W q a b‖ :=
    continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ((wc w).matrix_elem a b).norm
  obtain ⟨M, hM⟩ := k2.isCompact.exists_bound_of_continuousOn cf.continuousOn
  let D : ℝ := ∑ a, ∑ b, ‖w.dW Z a b‖
  have D0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C1 * (|M| * B) + D * (|C2| * B), fun x => ?_⟩
  have ce : ∀ y, Continuous fun z => sh x.1 c (z, y) := fun y => (hc y).comp (continuous_const.mul continuous_id)
  have u1 : IsSmoothForm S (formSmoothing w μ Φ (sh x.1 c)) := isSmoothForm_formSmoothing hs h ce
  have E1 : rightDerivative S Z (formSmoothing w μ Φ c) x = rightDerivative S Z (formSmoothing w μ Φ (sh x.1 c)) (1, x.2) := by
    rw [smoothing_sh_comm, dRt_sh]; simp
  have bu : ‖formSmoothing w μ Φ (sh x.1 c) (1, x.2)‖ ≤ |C2| * B := by
    have e : formSmoothing w μ Φ (sh x.1 c) (1, x.2) = formSmoothing w μ Φ c x := by rw [smoothing_sh_comm]; simp [sh]
    rw [e]
    exact ((b2 c hc x B fun q _ => hB _).1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) B0)
  have p0 : 0 ≤ C1 * (|M| * B) + D * (|C2| * B) := by positivity
  rw [E1]
  refine (pi_norm_le_iff_of_nonneg p0).2 fun p => ?_
  obtain ⟨P, a⟩ := p
  have e1 := congrFun (flt_d1 (w := w) u1 Z x.2 a) P
  rw [flatFrame_smoothing h.eulerPoincareKernel_smooth.cont h.cs' ce, LocallySymmetricDeRham.SmoothingOperatorForms.dRight_smoothingOperator h.eulerPoincareKernel_smooth h.cs' (fc ce a) Z (1, x.2)] at e1
  have n1 : ‖LocallySymmetricDeRham.smoothingOperator μ (UnitaryBaseChange.dL S.toLG Z Φ) (flt w (sh x.1 c) a) (1, x.2) P‖ ≤ C1 * (|M| * B) := by
    refine (norm_le_pi_norm _ P).trans (b1 _ _ _ (fun q hq => ?_) (by positivity))
    have t := flt_bd (w := w) (c := sh x.1 c) (p := (1 * q, x.2)) (hB _) a
    refine t.trans (mul_le_mul_of_nonneg_right ?_ B0)
    simp only [one_mul]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hM q hq).trans (le_abs_self _)))
  have n2 : ‖∑ b, w.dW Z a b * formSmoothing w μ Φ (sh x.1 c) (1, x.2) (P, b)‖ ≤ D * (|C2| * B) := by
    refine (norm_sum_le _ _).trans ?_
    have s1 : ∑ b, ‖w.dW Z a b‖ ≤ D :=
      Finset.single_le_sum (f := fun a => ∑ b, ‖w.dW Z a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    calc _ ≤ ∑ b, ‖w.dW Z a b‖ * (|C2| * B) := Finset.sum_le_sum fun b _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ (P, b)).trans bu) (norm_nonneg _)
      _ = (∑ b, ‖w.dW Z a b‖) * (|C2| * B) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right s1 (by positivity)
  have e2 : rightDerivative S Z (formSmoothing w μ Φ (sh x.1 c)) (1, x.2) (P, a) =
      -LocallySymmetricDeRham.smoothingOperator μ (UnitaryBaseChange.dL S.toLG Z Φ) (flt w (sh x.1 c) a) (1, x.2) P -
        ∑ b, w.dW Z a b * formSmoothing w μ Φ (sh x.1 c) (1, x.2) (P, b) := by
    have e3 : (-LocallySymmetricDeRham.smoothingOperator μ (UnitaryBaseChange.dL S.toLG Z Φ) (flt w (sh x.1 c) a) (1, x.2)) P =
      -LocallySymmetricDeRham.smoothingOperator μ (UnitaryBaseChange.dL S.toLG Z Φ) (flt w (sh x.1 c) a) (1, x.2) P := rfl
    rw [e3] at e1
    rw [e1]
    ring
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add n1 n2
end SmoothingDerivativeBound
end AutomorphicCohomology
end
end
