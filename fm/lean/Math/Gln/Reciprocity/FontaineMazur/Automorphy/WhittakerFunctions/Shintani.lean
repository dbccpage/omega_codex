import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Global
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Unipotent
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Whittaker

open NumberField Filter Science.SphericalFunctions
open scoped Nat

namespace FontaineMazurTheory.Automorphy.Forms

open Hecke

variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {v : Place K}

private theorem norm_schur_le {l : Fin n → ℕ} (hl : Antitone l) (le : ∀ i, l i ≤ e) {z : Fin n → ℂ} {R : ℝ}
    (hR : 3 * n + 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖MvPolynomial.eval z (schurPolynomial ℂ l)‖ ≤ n ! * ((R ^ 2) ^ (e + n)) ^ n := by
  have R1 : 1 ≤ R := by linarith [n.cast_nonneg (α := ℝ)]
  have diff (P : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun t => MvPolynomial.eval (fun i => z i + i.val * t) P := by
    induction P using MvPolynomial.induction_on <;>
      simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, map_add, map_mul] <;> fun_prop
  refine le_of_eq_of_le (by simp) (Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (diff (schurPolynomial ℂ l)).diffContOnCl (fun t ht => ?_)
    (subset_closure (Metric.mem_ball_self (x := 0) (ε := 3 * R) (by positivity))))
  replace ht : ‖t‖ = 3 * R := by simpa using Metric.frontier_ball_subset_sphere ht
  have eq := congrArg (‖MvPolynomial.eval (fun i => z i + i.val * t) ·‖) (vandermonde_mul_schurPolynomial (A := ℂ) hl)
  simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_X, norm_mul, norm_prod, RingHom.map_det] at eq
  refine ((le_mul_of_one_le_left (norm_nonneg _) (Finset.one_le_prod₀ fun i _ => Finset.one_le_prod₀ fun j hj => ?_)).trans
    eq.le).trans ((Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := (R ^ 2) ^ (e + n)) fun i j => ?_).trans (by simp))
  · have lt : (i.val : ℝ) + 1 ≤ j.val := mod_cast Fin.lt_def.1 (Finset.mem_Ioi.1 hj)
    have h1 := norm_sub_norm_le (z j + j.val * t) (z i + i.val * t)
    have h2 := norm_add_le (z i) (i.val * t)
    have h3 := norm_le_add_norm_add' (z j) (j.val * t)
    rw [norm_mul, Complex.norm_natCast, ht] at h2 h3
    rw [norm_sub_rev]
    nlinarith [hz i, hz j]
  · change ‖MvPolynomial.eval (fun i => z i + i.val * t) (MvPolynomial.X i ^ (l j + (n - 1 - j.val)))‖ ≤ _
    have : ‖z i + i.val * t‖ ≤ R ^ 2 := by
      grw [norm_add_le, norm_mul, Complex.norm_natCast, ht, hz, i.2.le]; nlinarith
    grw [map_pow, MvPolynomial.eval_X, norm_pow, this]
    exact pow_le_pow_right₀ (one_le_pow₀ R1) (by have := le j; omega)

variable (v) in
private noncomputable def localPsi : AddChar (v.adicCompletion K) ℂ := Circle.coeHom.compAddChar (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)⁻¹

private theorem mem_range {x : v.adicCompletion K} : x ∈ (algebraMap (v.adicCompletionIntegers K) _).range ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨y, e⟩ => e ▸ Valued.toNormedField.norm_le_one_iff.2 y.2, fun h => ⟨⟨x, Valued.toNormedField.norm_le_one_iff.1 h⟩, rfl⟩⟩

theorem exists_norm_eq_pow {x : v.adicCompletion K} (h : 1 < ‖x‖) : ∃ e : ℕ, ‖x‖ = RamanujanSelberg.q v ^ (e + 1) := by
  have eq := norm_eq_zpow v (norm_pos_iff.1 (one_pos.trans h))
  obtain ⟨e, he⟩ := Int.eq_succ_of_zero_lt ((one_lt_zpow_iff_right₀ (one_lt_q v)).1 (eq ▸ h))
  exact ⟨e, by rw [eq, he]; norm_cast⟩

private theorem hasConductor (h : SymplecticTransfer.Unram v (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) :
    Science.SplitGroups.HasConductor (v.adicCompletionIntegers K) (localPsi v) := fun x => by
  have eq (y) : localPsi v y = 1 ↔ LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (-y) = 1 := Circle.coe_eq_one
  simp only [eq, mem_range]
  refine ⟨fun k => not_lt.1 fun lt => ?_, fun k a => h.1 _ ?_⟩
  · obtain ⟨y, le, ne⟩ := h.2
    obtain ⟨e, he⟩ := exists_norm_eq_pow lt
    obtain ⟨a, ha⟩ := (mem_range (x := -y / x)).2 <| by
      rw [norm_div, norm_neg, div_le_one (by positivity), he]
      exact le.trans (le_self_pow₀ (one_lt_q v).le e.succ_ne_zero)
    have := k a
    rw [ha, div_mul_cancel₀ _ (norm_pos_iff.1 (by positivity)), neg_neg] at this
    exact ne this
  · grw [norm_neg, norm_mul, k, mem_range.1 ⟨a, rfl⟩, mul_one]

private theorem single_unipotent {u : Local v n} (hu : u ∈ unipotent n _) :
    ∃ x, upper x = single v u ∧ psi K (-superSum x) = localPsi v (superSum u.val) := by
  have each {R : Type} [CommRing R] (f : Adele K →+* R) {u' : GL (Fin n) R} (mem : u' ∈ unipotent n R)
      (e : Matrix.GeneralLinearGroup.map f (single v u) = u') :
      Matrix.GeneralLinearGroup.map f (upper (single v u).val) = Matrix.GeneralLinearGroup.map f (single v u) ∧
        f (superSum (single v u).val) = superSum u'.val := by
    subst e
    exact ⟨(map_upper ..).trans (upper_val mem), map_superSum ..⟩
  have inf := each (RingHom.fst _ _) (one_mem _) (infinite_single u)
  have here := each (at_ v) hu (component_single u)
  have there {w} (ne : w ≠ v) := each (at_ w) (one_mem _) (component_single_ne ne u)
  refine ⟨(single v u).val, ext_components inf.1 fun w => ?_, ?_⟩
  · rcases eq_or_ne w v with rfl | ne
    exacts [here.1, (there ne).1]
  have : -superSum (single v u).val = (0, AutomorphicRepresentationsGL.upd v 0 (-superSum u.val)) := by
    refine Prod.ext (neg_eq_zero.2 (inf.2.trans superSum_one)) (AutomorphicRepresentationsGL.ext_ev fun w => (map_neg (at_ w) _).trans ?_)
    rcases eq_or_ne w v with rfl | ne
    · rw [here.2, AutomorphicRepresentationsGL.ev_update_self]
    · rw [(there ne).2, AutomorphicRepresentationsGL.ev_update_ne ne, superSum_one, neg_zero, map_zero]
  rw [this, psi, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update]
  simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI, localPsi]
  rfl

private theorem abs_exponent_le {x u k : Local v n} {l : Fin n → ℤ} (hu : u ∈ unipotent n _) (hk : k ∈ RamanujanSelberg.KO v n)
    (eq : x = u * torusAt v l * k) (h : ∀ i j, ‖x.val i j‖ ≤ RamanujanSelberg.q v ^ e) (h' : ∀ i j, ‖(x⁻¹).val i j‖ ≤ RamanujanSelberg.q v ^ e)
    (i : Fin n) : |l i| ≤ e := by
  have pos := q_pos v
  have h1 : ‖(x * k⁻¹).val i i‖ ≤ RamanujanSelberg.q v ^ e := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun j _ => (norm_mul_le_of_le (h i j) ((mem_maximalCompact_iff_integral_inv.1 hk).2 j i)).trans (mul_one _).le
  have h2 : ‖(k * x⁻¹).val i i‖ ≤ RamanujanSelberg.q v ^ e := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun j _ => (norm_mul_le_of_le ((mem_maximalCompact_iff_integral_inv.1 hk).1 i j) (h' j i)).trans (one_mul _).le
  rw [eq, mul_inv_cancel_right] at h1
  rw [eq, mul_inv_rev, mul_inv_cancel_left, mul_inv_rev] at h2
  simp only [Units.val_mul, torusAt, torus, Units.inv_mk, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mem_unipotent.1 hu i i le_rfl, mem_unipotent.1 (inv_mem hu) i i le_rfl, if_true, one_mul, mul_one, ← zpow_neg,
    Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif, inv_zpow', ← zpow_natCast, zpow_le_zpow_iff_right₀ (one_lt_q v)] at h1 h2
  exact abs_le.2 ⟨by omega, by omega⟩

theorem norm_single_mul_le {W : G K n → ℂ} {b : Fin n → ℂ} (wh : ∀ x g, W (upper x * g) = psi K (-superSum x) * W g)
    (eigen : IsEigenAt v b W) (unram : SymplecticTransfer.Unram v (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) (large : 3 * n + 1 ≤ RamanujanSelberg.q v) (large' : n ! ≤ RamanujanSelberg.q v)
    (hb : ∀ i, ‖b i‖ ≤ RamanujanSelberg.q v) (one : ‖∏ i, b i‖ = 1) {y : G K n} (hy : component v y = 1) {x : Local v n} (he : 0 < e)
    (h : ∀ i j, ‖x.val i j‖ ≤ RamanujanSelberg.q v ^ e) (h' : ∀ i j, ‖(x⁻¹).val i j‖ ≤ RamanujanSelberg.q v ^ e) :
    ‖W (single v x * y)‖ ≤ (RamanujanSelberg.q v ^ e) ^ (3 * n ^ 2 + 4 * n + 1) * ‖W y‖ := by
  have q1 := (one_lt_q v).le
  have ne (i) : b i ≠ 0 := Finset.prod_ne_zero_iff.1 (norm_ne_zero_iff.1 (one.trans_ne one_ne_zero)) i (Finset.mem_univ i)
  have mem {u : Local v n} (hu : u ∈ upperUnipotent _ n) : u ∈ unipotent n _ :=
    mem_unipotent.2 fun i j le => (mem_upperUnipotent.1 hu i j le).trans Matrix.one_apply
  have hW : Science.SphericalFunctions.IsWhittaker (v.adicCompletionIntegers K) (localPsi v) fun x => W (y * single v x) := by
    intro u hu k hk g
    obtain ⟨t, e₁, e₂⟩ := single_unipotent (mem hu)
    simp only [map_mul, ← mul_assoc, eigen.1 k hk, ← (commute_single hy u).eq]
    rw [← e₁, mul_assoc, wh, e₂]
    simp only [Finset.sum_filter]; rfl
  obtain ⟨l, ⟨u, hu, k, hk, eq⟩, -⟩ := iwasawa_decomposition (isUniformizer v) x
  have formula := casselman_shalika (isUniformizer v) (hasConductor unram) (α := fun i => .mk0 _ (ne i)) hW
    (fun r _ hr g => by
      have := eigen.2 _ (unif_unif v) r hr (y * single v g)
      rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℂ, diagonal_uniformizer_eq_torusAt, heckeAt] at this
      simp only [mul_assoc, ← map_mul] at this
      rw [sqrtCard_eq]
      exact this) l
  have bound := abs_exponent_le (mem hu) hk eq h h'
  rw [(commute_single hy x).eq, eq, show W _ = _ from hW u hu k hk _, norm_mul, show ‖localPsi v _‖ = 1 from Circle.norm_coe _,
    one_mul]
  beta_reduce
  by_cases anti : Antitone l
  swap
  · rw [formula.2 anti, norm_zero]; positivity
  have h1 : ‖root v ^ (-twoRho l)‖ ≤ RamanujanSelberg.q v ^ (n * (e * n)) := by
    have : -twoRho l ≤ (n * (e * n) : ℕ) := by
      refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs ..).trans
        ((Finset.sum_le_card_nsmul _ _ (e * n : ℤ) fun i _ => ?_).trans (by simp)))
      rw [abs_mul]; gcongr
      exacts [bound i, abs_le.2 ⟨by omega, by omega⟩]
    rw [norm_zpow, root, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (zpow_le_zpow_right₀ (Real.one_le_sqrt.2 q1) this).trans ?_
    rw [zpow_natCast]; gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have h2 : ‖schurLaurent l fun i => Units.mk0 _ (ne i)‖ ≤ n ! * ((RamanujanSelberg.q v ^ 2) ^ (2 * e + n)) ^ n := by
    rw [schurLaurent, hallLittlewoodLaurent_eq 0 anti _ (N := e) fun i => by linarith [(abs_le.1 (bound i)).1]]
    simp only [norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, Units.coe_prod, Units.val_mk0, one, one_zpow, one_mul]
    exact norm_schur_le (fun i j k => by have := anti k; omega) (fun i => by have := abs_le.1 (bound i); omega) large hb
  grw [formula.1 anti, sqrtCard_eq, norm_mul, norm_mul, h1, h2, large', map_one, mul_one]
  gcongr ?_ * _
  simp only [← pow_mul, ← pow_succ', ← pow_add]
  exact pow_le_pow_right₀ q1 (by nlinarith [Nat.mul_le_mul_left (n * n) he])

end FontaineMazurTheory.Automorphy.Forms
