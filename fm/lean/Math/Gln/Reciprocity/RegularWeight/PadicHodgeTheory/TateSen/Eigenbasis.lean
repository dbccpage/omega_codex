import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AverageBounds
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace EigenbasisFromEigenvectors
open PowerSeriesVectorOperators LevelUniqueness EigenbasisExistence CharacterPowerDensity

section
variable {F : Type} [Field F] {n : ℕ}

theorem eig_mat {W : Matrix (Fin n) (Fin n) F⟦X⟧} {u : Fˣ} {a : ℤ} {k : ℕ} (hu : NoRoot u)
    (hE : ∀ z, eqn W u a k z = 0) :
    ∃ (N : GL (Fin n) F⟦X⟧) (w : Fin n → ℤ), (∀ l, a ≤ w l ∧ w l < a + k) ∧
      ∀ l, Phi W u (fun i => N.val i l) = ((u ^ (-(w l)) : Fˣ) : F) • fun i => N.val i l := by
  obtain ⟨M, w, hM, hw, he⟩ := eig_basis hu hE
  choose v hv hv' using fun l => lift_eig hu hE (hw l).1 (hw l).2 (he l)
  let N : Matrix (Fin n) (Fin n) F⟦X⟧ := Matrix.of fun i l => v l i
  have hN : IsUnit N.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have e : (constantCoeff (R := F)).mapMatrix N = M := by
      ext i l
      have := congrFun (hv l) i
      simpa [coeffVector, N] using this
    rw [RingHom.map_det, e]
    exact hM
  refine ⟨Matrix.nonsingInvUnit N hN, w, hw, fun l => ?_⟩
  exact hv' l
end

variable {n : ℕ} {U : Subgroup (Γ p)} {γ : Γ p} {W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}

theorem small_gen (hW : IsPowerSeriesCocycle U γ epsL W) : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine hW.two.trans_lt ?_
  rw [PadicInt.norm_p, _root_.zpow_neg]
  exact inv_strictAnti₀ (by positivity) (by
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; nlinarith)

theorem noRoot (hW : IsPowerSeriesCocycle U γ epsL W) : NoRoot (epsL γ) := by
  intro i j h
  by_contra hne
  have hd : i - j ≠ 0 := sub_ne_zero.2 hne
  have h1 : epsL γ ^ (i - j) = 1 := by
    rw [_root_.zpow_sub, Units.ext h, mul_inv_cancel]
  have h2 : epsL γ ^ (i - j).natAbs = 1 := by
    rcases Int.natAbs_eq (i - j) with e | e
    · rw [e, zpow_natCast] at h1; simpa using h1
    · rw [e, _root_.zpow_neg, zpow_natCast, inv_eq_one] at h1; simpa using h1
  have h3 : algebraMap ℤ_[p] (Qp p) (chi γ ^ (i - j).natAbs - 1) = 0 := by
    rw [map_sub, map_pow, ← cyclotomicCharacter_val_eq_algebraMap, ← Units.val_pow_eq_pow_val, h2]; simp
  have h4 := norm_algebraMap_padicInt₆ (chi γ ^ (i - j).natAbs - 1)
  rw [h3, norm_zero] at h4
  exact pow_ne_one' (small_gen hW) hW.ne (Int.natAbs_ne_zero.2 hd) (sub_eq_zero.1 (norm_eq_zero.1 h4.symm))

theorem continuous_coe_cyclotomicCharacter : Continuous fun g : Γ p => (epsL g : Qp p) := by
  simpa using PadicHodge.W.cont_eps (p := p) 1

theorem EqAt_all (hW : IsPowerSeriesCocycle U γ epsL W) {v : Fin n → (Qp p)⟦X⟧} {w : ℤ} (e : EqAt W v w γ) {g : Γ p}
    (hg : g ∈ U) : EqAt W v w g := by
  obtain ⟨𝓕, m, h, hh, ht⟩ := dense_pts hW.op hW.mem hW.ne (small_gen hW) hW.gen hg
  have hhU : h ∈ U := (Subgroup.mem_iInf.1 hh 0).1
  have pts : ∀ r, EqAt W v w (γ ^ (m r) * h) := fun r =>
    EqAt_mul hW (pow_mem hW.mem _) hhU (EqAt_pow hW e _) (EqAt_inf hW v w hh)
  funext i
  ext c
  have e1 : ∀ g, coeff c (Phi (W g) (epsL g) v i) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal c,
      (epsL g : Qp p) ^ x.2 * ∑ j, coeff x.1 (W g i j) * coeffVector x.2 v j := fun g => by
    have := congrFun (cvec_Phi_eq_sum_antidiagonal (W g) (epsL g) c v) i
    simpa [coeffVector, coeffMatrix₂, mulVec, dotProduct, Finset.sum_apply] using this
  have hf : ContinuousOn (fun g => coeff c (Phi (W g) (epsL g) v i)) U := by
    simp only [e1]
    exact continuousOn_finsetSum _ fun x _ => (continuous_coe_cyclotomicCharacter.pow _).continuousOn.mul
      (continuousOn_finsetSum _ fun j _ => (hW.cont _ _ _).mul continuousOn_const)
  have hf' : Continuous fun g : Γ p => coeff c ((((epsL g ^ (-w) : (Qp p)ˣ) : Qp p) • v) i) := by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    exact (PadicHodge.W.cont_eps (-w)).mul continuous_const
  have t1 := ((hf.continuousAt (hW.op.mem_nhds hg)).tendsto).comp ht
  have t2 := (hf'.tendsto g).comp ht
  refine tendsto_nhds_unique t1 (t2.congr fun r => ?_)
  have := pts r
  rw [EqAt] at this
  simp only [Function.comp, this]

theorem isEigenbasis_of_forall_eqAt {N : GL (Fin n) (Qp p)⟦X⟧} {w : Fin n → ℤ}
    (h : ∀ l, ∀ g ∈ U, EqAt W (fun i => N.val i l) (w l) g) : IsEigenbasis U W N w := by
  intro g hg
  ext1 i l
  have e := congrFun (h l g hg) i
  rw [mul_diagonal]
  have e2 : (W g * N.val.map (rescale (epsL g : Qp p))) i l = Phi (W g) (epsL g) (fun i => N.val i l) i := rfl
  rw [e2, e, Pi.smul_apply, PowerSeries.smul_eq_C_mul, mul_right_comm, ← map_mul, ← Units.val_mul,
    ← _root_.zpow_add]
  simp

theorem eqAt_of_isEigenbasis {U' : Subgroup (Γ p)} {N : GL (Fin n) (Qp p)⟦X⟧} {w : Fin n → ℤ} (h : IsEigenbasis U' W N w)
    {g : Γ p} (hg : g ∈ U') (l : Fin n) : EqAt W (fun i => N.val i l) (w l) g := by
  funext i
  have e := congrFun (congrFun (h g hg) i) l
  rw [mul_diagonal] at e
  have e2 : (W g * N.val.map (rescale (epsL g : Qp p))) i l = Phi (W g) (epsL g) (fun i => N.val i l) i := rfl
  rw [e2] at e
  rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul, ← e, mul_left_comm, ← map_mul, ← Units.val_mul,
    ← _root_.zpow_add]
  simp

end EigenbasisFromEigenvectors

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FixedCoefficientsFinite
open PowerSeriesVectorOperators LevelUniqueness EigenbasisExistence CharacterPowerDensity EigenbasisFromEigenvectors

theorem fix_fin (Z : Subgroup (Γ p)) (hZ : IsOpen (Z : Set (Γ p))) (S : Finset (Qp p)) :
    ∃ Z' : Subgroup (Γ p), Z' ≤ Z ∧ IsOpen (Z' : Set (Γ p)) ∧ ∀ x ∈ S, ∀ z ∈ Z', z x = x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Z, le_rfl, hZ, by simp⟩
  | insert x S _ ih =>
    obtain ⟨Z', h1, h2, h3⟩ := ih
    refine ⟨Z' ⊓ MulAction.stabilizer (Γ p) x, inf_le_left.trans h1, ?_, ?_⟩
    · exact h2.inter (GaloisActionContinuity.stab_open x)
    · intro y hy z hz
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hz.2
      · exact h3 y hy z hz.1

variable {n : ℕ}

theorem map_fix {Z : Subgroup (Γ p)} {Y : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} (h : CoF Z Y) {z : Γ p} (hz : z ∈ Z) :
    Y.map (PowerSeries.map (z : Qp p →+* Qp p)) = Y := by
  ext i j c
  simpa using h z hz c i j

theorem unit_fix (z g : Γ p) : Units.map ((z : Qp p →+* Qp p) : Qp p →* Qp p) (epsL g) = epsL g :=
  Units.ext (by
    rw [Units.coe_map, cyclotomicCharacter_val_eq_algebraMap]
    exact galois_apply_algebraMap_padicInt z _)

theorem coef_fix {Y : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} {g : Γ p} {a : ℤ} {k : ℕ} {w : ℤ} {z : Γ p}
    (hu : NoRoot (epsL g)) (hE : ∀ y, eqn Y (epsL g) a k y = 0) (h1 : a ≤ w)
    (hY : Y.map (PowerSeries.map (z : Qp p →+* Qp p)) = Y) {v : Fin n → (Qp p)⟦X⟧}
    (hv : Phi Y (epsL g) v = ((epsL g ^ (-w) : (Qp p)ˣ) : Qp p) • v)
    (hl : ∀ m < k, ∀ i, z (coeff m (v i)) = coeff m (v i)) (m : ℕ) (i : Fin n) :
    z (coeff m (v i)) = coeff m (v i) := by
  set f : Qp p →+* Qp p := (z : Qp p →+* Qp p)
  have e1 : Phi Y (epsL g) (vmap f v) = ((epsL g ^ (-w) : (Qp p)ˣ) : Qp p) • vmap f v := by
    have h := Phi_map f Y (epsL g) v
    rw [hY, unit_fix, hv, powerSeriesVectorMap_smul, unit_map, unit_fix] at h
    exact h.symm
  have e2 : vmap f v - v = 0 := by
    refine lvl_uniq hu hE h1 (fun c hc => ?_) ?_
    · funext i
      simpa [coeffVector, vmap, sub_eq_zero, f] using hl c hc i
    · rw [Phi_sub, e1, hv, smul_sub]
  have e3 := congrFun (sub_eq_zero.1 e2) i
  simpa [vmap, f] using congrArg (coeff m) e3

end FixedCoefficientsFinite

open PowerSeriesVectorOperators LevelUniqueness EigenbasisExistence CharacterPowerDensity EigenbasisFromEigenvectors FixedCoefficientsFinite in
theorem eigenbasisOfEquations_holds (p : ℕ) [Fact p.Prime] : EigenbasisOfEquations p := by
  classical
  intro n U γ W a k Z hW hZ hC hE
  have hu := noRoot hW
  obtain ⟨N, w, hw, he⟩ := eig_mat hu hE
  obtain ⟨Z', h1, h2, h3⟩ := fix_fin Z hZ
    ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.range k).image fun x : Fin n × Fin n × ℕ =>
      coeff x.2.2 (N.val x.1 x.2.1))
  refine ⟨N, w, Z', hw, isEigenbasis_of_forall_eqAt fun l g hg => EqAt_all hW (he l) hg, h2, ?_⟩
  intro z hz c i l
  refine coef_fix hu hE (hw l).1 (map_fix (hC γ hW.mem) (h1 hz)) (he l) (fun m hm j => ?_) c i
  refine h3 _ ?_ z hz
  exact Finset.mem_image.2 ⟨(j, l, m), by simp [hm], rfl⟩

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GeometricSumInjectivity
open PowerSeriesVectorOperators LevelUniqueness EigenbasisExistence CharacterPowerDensity EigenbasisFromEigenvectors

def eps₂ (p : ℕ) : ℝ := (p : ℝ) ^ (-2 : ℤ)

theorem eps_pos : 0 < eps₂ p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact zpow_pos this _

theorem eps_lt : eps₂ p < (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [eps₂, _root_.zpow_neg]
  refine inv_strictAnti₀ (by positivity) ?_
  rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  nlinarith

theorem eps_le_one : eps₂ p ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (eps_lt (p := p)).le.trans (inv_le_one_of_one_le₀ hp1.le)

variable {n : ℕ}

theorem norm_prime {q : ℕ} (hq : q.Prime) : (p : ℝ)⁻¹ ≤ ‖(q : Qp p)‖ := by
  have e : (q : Qp p) = algebraMap ℤ_[p] (Qp p) (q : ℤ_[p]) := by simp
  rw [e, norm_algebraMap_padicInt₆]
  by_cases h : q = p
  · subst h; rw [PadicInt.norm_p]
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hq).2 (Ne.symm h))]
    exact inv_le_one_of_one_le₀ hp1.le

theorem entriesNormLe_add_square {r : ℝ} {A B : Matrix (Fin n) (Fin n) (Qp p)} (hA : EntriesNormLe₃ r A) (hB : EntriesNormLe₃ r B) : EntriesNormLe₃ r (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem entriesNormLe_mul_of_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {A B : Matrix (Fin n) (Fin n) (Qp p)} (hA : EntriesNormLe₃ r A)
    (hB : EntriesNormLe₃ r B) : EntriesNormLe₃ r (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l _ => ?_
  rw [norm_mul]
  calc ‖A i l‖ * ‖B l j‖ ≤ r * r := mul_le_mul (hA i l) (hB l j) (norm_nonneg _) h0
    _ ≤ r := mul_le_of_le_one_left h0 h1

theorem entriesNormLe_pow_sub_one₂ {A : Matrix (Fin n) (Fin n) (Qp p)} (hA : EntriesNormLe₃ (eps₂ p) (A - 1)) (m : ℕ) :
    EntriesNormLe₃ (eps₂ p) (A ^ m - 1) := by
  induction m with
  | zero => intro i j; simpa using eps_pos.le
  | succ m ih =>
    rw [show A ^ (m + 1) - 1 = (A ^ m - 1) * (A - 1) + ((A ^ m - 1) + (A - 1)) by
      rw [pow_succ]; noncomm_ring]
    exact entriesNormLe_add_square (entriesNormLe_mul_of_le_one eps_pos.le eps_le_one ih hA) (entriesNormLe_add_square ih hA)

theorem entriesNormLe_sum_square {ι : Type} (s : Finset ι) {r : ℝ} (h0 : 0 ≤ r) (f : ι → Matrix (Fin n) (Fin n) (Qp p))
    (h : ∀ i ∈ s, EntriesNormLe₃ r (f i)) : EntriesNormLe₃ r (∑ i ∈ s, f i) := fun a b => by
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => h i hi a b

def gsum (A : Matrix (Fin n) (Fin n) (Qp p)) (M : ℕ) : Matrix (Fin n) (Fin n) (Qp p) :=
  ∑ m ∈ Finset.range M, A ^ m

theorem matrixGeomSum_mul (A : Matrix (Fin n) (Fin n) (Qp p)) (a b : ℕ) :
    gsum A (a * b) = gsum (A ^ b) a * gsum A b := by
  induction a with
  | zero => simp [gsum]
  | succ a ih =>
    have e : gsum (A ^ b) (a + 1) = gsum (A ^ b) a + A ^ (a * b) := by
      rw [gsum, Finset.sum_range_succ, ← gsum, ← pow_mul, mul_comm b a]
    rw [Nat.succ_mul, gsum, Finset.sum_range_add, ← gsum, ih, e, add_mul]
    congr 1
    rw [gsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => pow_add _ _ _

theorem eq_zero_of_matrixGeomSum_prime_mulVec_eq_zero {q : ℕ} (hq : q.Prime) {A : Matrix (Fin n) (Fin n) (Qp p)} (hA : EntriesNormLe₃ (eps₂ p) (A - 1))
    {x : Fin n → Qp p} (hx : gsum A q *ᵥ x = 0) : x = 0 := by
  by_contra hne
  have hn : Nonempty (Fin n) := by
    by_contra hc
    exact hne (funext fun i => absurd ⟨i⟩ hc)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x i‖
  have hxi : 0 < ‖x i‖ := by
    by_contra hc
    exact hne (funext fun j => norm_eq_zero.1 (le_antisymm ((hi j).trans (not_lt.1 hc)) (norm_nonneg _)))
  set E : Matrix (Fin n) (Fin n) (Qp p) := ∑ m ∈ Finset.range q, (A ^ m - 1) with hE
  have hEs : EntriesNormLe₃ (eps₂ p) E := entriesNormLe_sum_square _ eps_pos.le _ fun m _ => entriesNormLe_pow_sub_one₂ hA m
  have e : gsum A q = E + (q : Qp p) • (1 : Matrix (Fin n) (Fin n) (Qp p)) := by
    rw [hE, Finset.sum_sub_distrib, gsum]; simp [Nat.cast_smul_eq_nsmul]
  have e2 : (E *ᵥ x) i + (q : Qp p) * x i = 0 := by
    have := congrFun hx i
    rw [e, add_mulVec, smul_mulVec, one_mulVec] at this
    simpa using this
  have e3 : ‖(E *ᵥ x) i‖ ≤ eps₂ p * ‖x i‖ := by
    show ‖∑ j, E i j * x j‖ ≤ _
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by have := eps_pos (p := p); positivity) fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hEs i j) (hi j) (norm_nonneg _) eps_pos.le
  have e4 : ‖(q : Qp p) * x i‖ = ‖(E *ᵥ x) i‖ := by
    rw [eq_neg_of_add_eq_zero_right e2, norm_neg]
  rw [norm_mul] at e4
  have e5 := norm_prime (p := p) hq
  have e6 := eps_lt (p := p)
  nlinarith

theorem eq_zero_of_matrixGeomSum_mulVec_eq_zero (M : ℕ) : M ≠ 0 → ∀ A : Matrix (Fin n) (Fin n) (Qp p), EntriesNormLe₃ (eps₂ p) (A - 1) →
    ∀ x : Fin n → Qp p, gsum A M *ᵥ x = 0 → x = 0 := by
  refine Nat.recOnMul ?_ ?_ ?_ ?_ M
  · exact fun h => absurd rfl h
  · intro _ A _ x hx
    simpa [gsum] using hx
  · intro q hq _ A hA x hx
    exact eq_zero_of_matrixGeomSum_prime_mulVec_eq_zero hq hA hx
  · intro a b ha hb hab A hA x hx
    have ha0 : a ≠ 0 := fun h => hab (by simp [h])
    have hb0 : b ≠ 0 := fun h => hab (by simp [h])
    rw [matrixGeomSum_mul, ← mulVec_mulVec] at hx
    exact hb hb0 A hA x (ha ha0 _ (by simpa using entriesNormLe_pow_sub_one₂ hA b) _ hx)

end GeometricSumInjectivity

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GeometricSumRigidity
open PowerSeriesVectorOperators LevelUniqueness EigenbasisExistence CharacterPowerDensity EigenbasisFromEigenvectors GeometricSumInjectivity

theorem unit_small {u : (Qp p)ˣ} (hu : ‖(u : Qp p) - 1‖ ≤ eps₂ p) (z : ℤ) :
    ‖((u ^ z : (Qp p)ˣ) : Qp p)‖ = 1 ∧ ‖((u ^ z : (Qp p)ˣ) : Qp p) - 1‖ ≤ eps₂ p := by
  have hlt : ‖(u : Qp p) - 1‖ < ‖(1 : Qp p)‖ := by
    rw [norm_one]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact hu.trans_lt (eps_lt.trans (inv_lt_one_of_one_lt₀ hp1))
  have h1 : ‖(u : Qp p)‖ = 1 := by
    rw [show (u : Qp p) = 1 + ((u : Qp p) - 1) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_one]
  have hz : ∀ z : ℤ, ‖((u ^ z : (Qp p)ˣ) : Qp p)‖ = 1 := fun z => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, h1, _root_.one_zpow]
  have hn : ∀ j : ℕ, ‖((u : Qp p)) ^ j - 1‖ ≤ eps₂ p := fun j => by
    rw [norm_sub_rev]
    exact (norm_pow_sub_le h1.le j).trans (by rwa [norm_sub_rev])
  refine ⟨hz z, ?_⟩
  rcases Int.natAbs_eq z with e | e
  · rw [e, zpow_natCast, Units.val_pow_eq_pow_val]; exact hn _
  · rw [e, _root_.zpow_neg, zpow_natCast]
    have e2 : (((u ^ z.natAbs)⁻¹ : (Qp p)ˣ) : Qp p) - 1 =
        (((u ^ z.natAbs)⁻¹ : (Qp p)ˣ) : Qp p) * -((u : Qp p) ^ z.natAbs - 1) := by
      have := (u ^ z.natAbs)⁻¹.mul_inv
      rw [inv_inv, Units.val_pow_eq_pow_val] at this
      linear_combination this
    have e3 := hz (-(z.natAbs : ℤ))
    rw [_root_.zpow_neg, zpow_natCast] at e3
    rw [e2, norm_mul, e3, one_mul, norm_neg]
    exact hn _

variable {n : ℕ}

theorem small_const {u : (Qp p)ˣ} (hu : ‖(u : Qp p) - 1‖ ≤ eps₂ p) {A : Matrix (Fin n) (Fin n) (Qp p)}
    (hA : EntriesNormLe₃ (eps₂ p) (A - 1)) (z : ℤ) :
    EntriesNormLe₃ (eps₂ p) (((u ^ z : (Qp p)ˣ) : Qp p) • A - 1) := by
  obtain ⟨h1, h2⟩ := unit_small hu z
  set c : Qp p := ((u ^ z : (Qp p)ˣ) : Qp p)
  have e : c • A - 1 = c • (A - 1) + (c - 1) • (1 : Matrix (Fin n) (Fin n) (Qp p)) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  refine entriesNormLe_add_square (fun i j => ?_) (fun i j => ?_)
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, h1, one_mul]; exact hA i j
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    by_cases h : i = j
    · subst h; simpa using h2
    · simpa [Matrix.one_apply_ne h] using eps_pos.le

def opT (W : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (u : (Qp p)ˣ) (c : Qp p) (v : Fin n → (Qp p)⟦X⟧) :
    Fin n → (Qp p)⟦X⟧ := c • Phi W u v

theorem iterate_smul_Phi_sub (W : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (u : (Qp p)ˣ) (c : Qp p) (m : ℕ)
    (v v' : Fin n → (Qp p)⟦X⟧) :
    (opT W u c)^[m] (v - v') = (opT W u c)^[m] v - (opT W u c)^[m] v' := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      opT, Phi_sub, smul_sub]
    rfl

theorem iterate_smul_Phi_eq_pow_smul (W : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (u : (Qp p)ˣ) (c : Qp p) (m : ℕ)
    (v : Fin n → (Qp p)⟦X⟧) : (opT W u c)^[m] v = (c ^ m) • (Phi W u)^[m] v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, opT, Phi_smul, smul_smul, pow_succ']

theorem level_and_coeffVector_iterate_smul_Phi (W : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (u : (Qp p)ˣ) (c : Qp p) {κ : ℕ}
    {y : Fin n → (Qp p)⟦X⟧} (h : Lvl κ y) (m : ℕ) :
    Lvl κ ((opT W u c)^[m] y) ∧
      coeffVector κ ((opT W u c)^[m] y) = (((c * (u : Qp p) ^ κ) • coeffMatrix₂ 0 W) ^ m) *ᵥ coeffVector κ y := by
  induction m with
  | zero => exact ⟨h, by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨Lvl_smul _ (Phi_Lvl W u ih.1), ?_⟩
    rw [opT, coeffVector_smul, Phi_lead W u ih.1, ih.2, pow_succ', ← mulVec_mulVec, smul_mulVec, smul_smul]

theorem matrixGeomSum_mulVec (A : Matrix (Fin n) (Fin n) (Qp p)) (M : ℕ) (x : Fin n → Qp p) :
    gsum A M *ᵥ x = ∑ m ∈ Finset.range M, (A ^ m) *ᵥ x := by
  induction M with
  | zero => simp [gsum]
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, gsum, Finset.sum_range_succ, add_mulVec, ← gsum]

theorem rigid {W : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} {u : (Qp p)ˣ} (hu : ‖(u : Qp p) - 1‖ ≤ eps₂ p)
    (hA : EntriesNormLe₃ (eps₂ p) (coeffMatrix₂ 0 W - 1)) (i : ℤ) {M : ℕ} (hM : M ≠ 0) {v : Fin n → (Qp p)⟦X⟧}
    (h : (Phi W u)^[M] v = (((u ^ (-i) : (Qp p)ˣ) : Qp p) ^ M) • v) :
    Phi W u v = ((u ^ (-i) : (Qp p)ˣ) : Qp p) • v := by
  set c : Qp p := ((u ^ i : (Qp p)ˣ) : Qp p) with hc
  set b : Qp p := ((u ^ (-i) : (Qp p)ˣ) : Qp p) with hb
  have hcb : c * b = 1 := by
    rw [hc, hb, ← Units.val_mul, ← _root_.zpow_add]; simp
  have hT : (opT W u c)^[M] v = v := by
    rw [iterate_smul_Phi_eq_pow_smul, h, smul_smul, ← mul_pow, hcb, one_pow, one_smul]
  set y := opT W u c v - v with hy
  have hs : ∑ m ∈ Finset.range M, (opT W u c)^[m] y = 0 := by
    have e : ∀ m, (opT W u c)^[m] y = (opT W u c)^[m + 1] v - (opT W u c)^[m] v := fun m => by
      rw [hy, iterate_smul_Phi_sub, ← Function.iterate_succ_apply]
    simp only [e]
    rw [Finset.sum_range_sub (fun m => (opT W u c)^[m] v), hT]
    simp
  have hl : ∀ κ, Lvl κ y := fun κ => by
    induction κ with
    | zero => exact fun m hm => absurd hm (Nat.not_lt_zero m)
    | succ κ ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
      · exact ih m h'
      · have e1 : coeffVector m (∑ j ∈ Finset.range M, (opT W u c)^[j] y) =
            gsum ((c * (u : Qp p) ^ m) • coeffMatrix₂ 0 W) M *ᵥ coeffVector m y := by
          rw [matrixGeomSum_mulVec, cvec_map_sum]
          exact Finset.sum_congr rfl fun j _ => (level_and_coeffVector_iterate_smul_Phi W u c ih j).2
        rw [hs] at e1
        refine eq_zero_of_matrixGeomSum_mulVec_eq_zero M hM _ ?_ _ (e1.symm.trans ?_)
        · have e2 : c * (u : Qp p) ^ m = ((u ^ (i + (m : ℤ)) : (Qp p)ˣ) : Qp p) := by
            rw [_root_.zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
          rw [e2]
          exact small_const hu hA _
        · funext j; simp [coeffVector]
  have hy0 : y = 0 := by
    funext j
    ext m
    simpa [coeffVector] using congrFun (hl (m + 1) m (by omega)) j
  have e3 : c • Phi W u v = v := sub_eq_zero.1 hy0
  calc Phi W u v = (b * c) • Phi W u v := by rw [mul_comm, hcb, one_smul]
    _ = b • v := by rw [mul_smul, e3]

end GeometricSumRigidity

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace EigenbasisAnnihilation
open PowerSeriesVectorOperators LevelUniqueness EigenbasisExistence CharacterPowerDensity EigenbasisFromEigenvectors GeometricSumInjectivity GeometricSumRigidity

variable {n : ℕ} {U : Subgroup (Γ p)} {γ : Γ p} {W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}

theorem Phi_iter (hW : IsPowerSeriesCocycle U γ epsL W) (m : ℕ) (v : Fin n → (Qp p)⟦X⟧) :
    (Phi (W γ) (epsL γ))^[m] v = Phi (W (γ ^ m)) (epsL (γ ^ m)) v := by
  induction m with
  | zero =>
    have := EqAt_inf hW v 0 (one_inf (U := U))
    simpa [EqAt] using this.symm
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Phi_mul hW hW.mem (pow_mem hW.mem _)]

theorem gen_small (hW : IsPowerSeriesCocycle U γ epsL W) : ‖(epsL γ : Qp p) - 1‖ ≤ eps₂ p := by
  have e : (epsL γ : Qp p) - 1 = algebraMap ℤ_[p] (Qp p) (chi γ - 1) := by
    rw [map_sub, map_one, cyclotomicCharacter_val_eq_algebraMap]
  rw [e, norm_algebraMap_padicInt₆]
  exact hW.two

theorem const_small (hW : IsPowerSeriesCocycle U γ epsL W) : EntriesNormLe₃ (eps₂ p) (coeffMatrix₂ 0 (W γ) - 1) := by
  have e : coeffMatrix₂ 0 (W γ) = (W γ).map constantCoeff := by
    ext i j; simp [coeffMatrix₂]
  rw [e]
  exact hW.sm γ hW.mem

theorem exists_pow {U' : Subgroup (Γ p)} (hU' : IsOpen (U' : Set (Γ p))) (γ : Γ p) :
    ∃ M : ℕ, M ≠ 0 ∧ γ ^ M ∈ U' := by
  have : Finite (Γ p ⧸ U') := Subgroup.quotient_finite_of_isOpen U' hU'
  obtain ⟨M, h1, _, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := U')) γ
  exact ⟨M, h1.ne', h2⟩

section
variable {F : Type} [Field F]

theorem xmul_map_smul (c : F) (j : ℕ) (v : Fin n → F⟦X⟧) : mulXPowVector j (c • v) = c • mulXPowVector j v := by
  funext i
  simp [mulXPowVector, PowerSeries.smul_eq_C_mul, mul_left_comm]

theorem kills {Y : Matrix (Fin n) (Fin n) F⟦X⟧} {u : Fˣ} {N : GL (Fin n) F⟦X⟧} {w : Fin n → ℤ}
    (he : ∀ l, Phi Y u (fun i => N.val i l) = ((u ^ (-(w l)) : Fˣ) : F) • fun i => N.val i l)
    {a : ℤ} {K κ : ℕ} (hb : ∀ l, ∀ d < κ, ∃ m < K, w l - (d : ℤ) = a + (m : ℤ))
    (v : Fin n → F⟦X⟧) : Lvl κ (opQ Y u a K v) := by
  obtain ⟨r, hr, e⟩ := trunc κ (N⁻¹.val *ᵥ v)
  have hv : v = N.val *ᵥ (N⁻¹.val *ᵥ v) := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]; simp
  have hs : ∀ (l : Fin n) (d : ℕ), N.val *ᵥ (Pi.single l (X ^ d) : Fin n → F⟦X⟧) = mulXPowVector d fun i => N.val i l := by
    intro l d
    funext i
    simp [mulXPowVector, mulVec_single, mul_comm]
  have hL : Lvl κ (N.val *ᵥ r) := by
    have e1 : N.val *ᵥ r = Phi N.val 1 r := by
      simp only [Phi]
      congr 1
      funext i
      simp
    rw [e1]
    exact Phi_Lvl _ _ hr
  rw [hv, e, mulVec_add, seriesShiftProduct_add]
  refine Lvl_add ?_ (level_seriesShiftProduct _ _ _ _ hL)
  have ht : N.val *ᵥ (∑ i : Fin n, ∑ d ∈ Finset.range κ,
      coeff d ((N⁻¹.val *ᵥ v) i) • (Pi.single i (X ^ d) : Fin n → F⟦X⟧)) =
      ∑ i : Fin n, ∑ d ∈ Finset.range κ, coeff d ((N⁻¹.val *ᵥ v) i) • mulXPowVector d fun j => N.val j i := by
    change N.val.mulVecLin _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mulVecLin_apply, mulVec_smul, hs]
  rw [ht, seriesShiftProduct_sum]
  refine Lvl_sum _ _ fun l _ => ?_
  rw [seriesShiftProduct_sum]
  refine Lvl_sum _ _ fun d hd => ?_
  rw [seriesShiftProduct_smul]
  refine Lvl_smul _ ?_
  obtain ⟨m, hm, hw⟩ := hb l d (Finset.mem_range.1 hd)
  have eig : Phi Y u (mulXPowVector d fun i => N.val i l) =
      ((u ^ (-(a + (m : ℤ))) : Fˣ) : F) • mulXPowVector d fun i => N.val i l := by
    rw [Phi_xmul_eq_smul, he, xmul_map_smul, smul_smul]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
    congr 2
    omega
  rw [seriesShiftProduct_of_eigenvector Y u a K eig, Finset.prod_eq_zero (Finset.mem_range.2 hm) (sub_self _), zero_smul]
  exact Lvl_zero κ
end

theorem cyclotomicCharacter_map_pow (g : Γ p) (m : ℕ) : epsL (g ^ m) = epsL g ^ m := by
  induction m with
  | zero => simpa using cyclotomicCharacter_map_one
  | succ m ih => rw [pow_succ, cyclotomicCharacter_map_mul, ih, pow_succ]

end EigenbasisAnnihilation

open PowerSeriesVectorOperators LevelUniqueness EigenbasisExistence CharacterPowerDensity EigenbasisFromEigenvectors GeometricSumInjectivity GeometricSumRigidity EigenbasisAnnihilation in
theorem equationsOfOpenEigenbasis_holds (p : ℕ) [Fact p.Prime] : EquationsOfOpenEigenbasis p := by
  intro n U U' γ W a k N w hW hU' hle hw hE z
  obtain ⟨M, hM, hγ⟩ := exists_pow hU' γ
  have he : ∀ l, Phi (W γ) (epsL γ) (fun i => N.val i l) =
      ((epsL γ ^ (-(w l)) : (Qp p)ˣ) : Qp p) • fun i => N.val i l := fun l => by
    refine rigid (gen_small hW) (const_small hW) (w l) hM ?_
    have h := eqAt_of_isEigenbasis hE hγ l
    rw [EqAt] at h
    rw [Phi_iter hW, h, cyclotomicCharacter_map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  rcases z with ⟨i, j⟩ | ⟨i, j, c, d⟩
  · have h := kills he (a := a) (K := k) (κ := 1) (fun l e he' => ⟨(w l - a).toNat, by
      have := hw l; omega, by have := hw l; omega⟩) (Pi.single i 1) 0 (by omega)
    exact congrFun h j
  · have h := kills he (a := a - k) (K := 2 * k) (κ := k) (fun l e he' => ⟨(w l - e - (a - k)).toNat, by
      have := hw l; omega, by have := hw l; omega⟩) (Pi.single i (X ^ (d : ℕ))) c c.2
    exact congrFun h j

end
end PhiModuleTheory.T
end
section

open PadicHodge Ideal Filter Topology

namespace PhiModuleTheory.T.PeriodRingTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem rD_p_pow (k : ℕ) : coeffAinfToBdRPlus p A ((p : AinfWithCoefficients p A) ^ k) = (p : BdRPlusWithCoefficients p A) ^ k := by simp

theorem adicNhd_zero (κ m : ℕ) : IsSmallInDeRham p A κ m 0 := ⟨0, 0, by simp⟩
theorem adicNhd_add {κ m : ℕ} {y y' : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (h' : IsSmallInDeRham p A κ m y') :
    IsSmallInDeRham p A κ m (y + y') := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨r', d', rfl⟩ := h'
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩
theorem adicNhd_neg {κ m : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) : IsSmallInDeRham p A κ m (-y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨-r, -d, by rw [map_neg]; ring⟩
theorem adicNhd_sub {κ m : ℕ} {y y' : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (h' : IsSmallInDeRham p A κ m y') :
    IsSmallInDeRham p A κ m (y - y') := by
  rw [sub_eq_add_neg]; exact adicNhd_add h (adicNhd_neg h')
theorem adicNhd_of_le {κ m κ' m' : ℕ} (hκ : κ ≤ κ') (hm : m ≤ m') {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ' m' y) :
    IsSmallInDeRham p A κ m y := by
  obtain ⟨r, d, rfl⟩ := h
  refine ⟨(p : AinfWithCoefficients p A) ^ (m' - m) * r, xiD p A ^ (κ' - κ) * d, ?_⟩
  rw [map_mul, rD_p_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hκ]
theorem adicNhd_prime_pow_mul_integral (κ m : ℕ) (r : AinfWithCoefficients p A) : IsSmallInDeRham p A κ m ((p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r) := ⟨r, 0, by simp⟩
theorem adicNhd_xi_pow_mul (κ m : ℕ) (d : BdRPlusWithCoefficients p A) : IsSmallInDeRham p A κ m (xiD p A ^ κ * d) := ⟨0, d, by simp⟩
theorem adicNhd_mul_integral {κ m : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (r : AinfWithCoefficients p A) :
    IsSmallInDeRham p A κ m (y * coeffAinfToBdRPlus p A r) := by
  obtain ⟨r', d, rfl⟩ := h
  exact ⟨r' * r, d * coeffAinfToBdRPlus p A r, by rw [map_mul]; ring⟩
theorem adicNhd_prime_pow_mul {κ m : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (n : ℕ) :
    IsSmallInDeRham p A κ (m + n) ((p : BdRPlusWithCoefficients p A) ^ n * y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨r, (p : BdRPlusWithCoefficients p A) ^ n * d, by ring⟩
theorem adicNhd_mul {κ m m' : ℕ} {y y' : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (h' : IsSmallInDeRham p A κ m' y') :
    IsSmallInDeRham p A κ (m + m') (y * y') := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨r', d', rfl⟩ := h'
  refine ⟨r * r', (p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r * d' + d * ((p : BdRPlusWithCoefficients p A) ^ m' * coeffAinfToBdRPlus p A r') +
    d * xiD p A ^ κ * d', ?_⟩
  rw [map_mul]; ring

theorem exists_adicNhd_mul_left (hA : Coef p A) (x : BdRPlusWithCoefficients p A) (κ m : ℕ) :
    ∃ c, ∀ y, IsSmallInDeRham p A κ (m + c) y → IsSmallInDeRham p A κ m (x * y) := by
  obtain ⟨c, r0, d0, e⟩ := (drs (p := p) A hA).bdd κ x
  refine ⟨c, fun y hy => ?_⟩
  obtain ⟨r, d, rfl⟩ := hy
  refine ⟨r0 * r, (p : BdRPlusWithCoefficients p A) ^ m * d0 * coeffAinfToBdRPlus p A r + x * d, ?_⟩
  have e' : (p : BdRPlusWithCoefficients p A) ^ c * x = coeffAinfToBdRPlus p A r0 + xiD p A ^ κ * d0 := by simpa using e
  rw [map_mul, pow_add]
  linear_combination (p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r * e'

theorem adicNhd_galoisAction (hA : Coef p A) (g : Γ p) {κ m : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) :
    IsSmallInDeRham p A κ m (gD A g y) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨u, hu⟩ := associated_gD_xiD (coord (p := p) A hA) (max (p := p) A hA) (drs (p := p) A hA) g
  have e : gD A g (xiD p A) = xiD p A * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).2 hu
  refine ⟨(mσ A g).R r, (↑u⁻¹ : BdRPlusWithCoefficients p A) ^ κ * gD A g d, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, gD_rD_eq_rD_galois, e, mul_pow]
  ring

def sg (κ m : ℕ) : AddSubgroup (BdRPlusWithCoefficients p A) where
  carrier := {y | IsSmallInDeRham p A κ m y}
  zero_mem' := adicNhd_zero κ m
  add_mem' := adicNhd_add
  neg_mem' := adicNhd_neg

theorem mem_adicNhdSubgroup_iff {κ m : ℕ} {y : BdRPlusWithCoefficients p A} : y ∈ sg κ m ↔ IsSmallInDeRham p A κ m y := Iff.rfl

theorem basis (hA : Coef p A) : RingSubgroupsBasis fun i : ℕ × ℕ => sg (p := p) (A := A) i.1 i.2 where
  inter i j := ⟨(Nat.max i.1 j.1, Nat.max i.2 j.2), fun y hy =>
    ⟨adicNhd_of_le (le_max_left _ _) (le_max_left _ _) hy, adicNhd_of_le (le_max_right _ _) (le_max_right _ _) hy⟩⟩
  mul i := ⟨i, by
    rintro _ ⟨y, hy, y', hy', rfl⟩
    exact adicNhd_of_le le_rfl (Nat.le_add_right _ _) (adicNhd_mul hy hy')⟩
  leftMul x i := by
    obtain ⟨c, hc⟩ := exists_adicNhd_mul_left hA x i.1 i.2
    exact ⟨(i.1, i.2 + c), fun y hy => hc y hy⟩
  rightMul x i := by
    obtain ⟨c, hc⟩ := exists_adicNhd_mul_left hA x i.1 i.2
    exact ⟨(i.1, i.2 + c), fun y hy => by
      show IsSmallInDeRham p A _ _ (y * x)
      rw [mul_comm]; exact hc y hy⟩

abbrev familyDeRhamRingTopology (hA : Coef p A) : TopologicalSpace (BdRPlusWithCoefficients p A) := (basis hA).topology

theorem nhds_basis (hA : Coef p A) (a : BdRPlusWithCoefficients p A) :
    (@nhds _ (familyDeRhamRingTopology hA) a).HasBasis (fun _ : ℕ × ℕ => True) fun i => {b | IsSmallInDeRham p A i.1 i.2 (b - a)} :=
  (basis hA).hasBasis_nhds a

theorem isTopRing (hA : Coef p A) : @IsTopologicalRing (BdRPlusWithCoefficients p A) (familyDeRhamRingTopology hA) _ :=
  (basis hA).toRingFilterBasis.isTopologicalRing

end
end PhiModuleTheory.T.PeriodRingTopology
end
section

open PadicHodge Ideal

namespace PhiModuleTheory.T.ThetaCoordinates
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

def tc : Ainf p →+* ℂ_[p] := (𝓞_ℂ_[p]).subtype.comp (θ p)
theorem tc_eq_theta (a : Ainf p) : tc a = (θ p a : ℂ_[p]) := rfl
theorem norm_theta_ainf_le_one₂ (a : Ainf p) : ‖tc a‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p a).2
theorem tc_xi_eq_zero : tc (xi p) = 0 := by rw [tc_eq_theta, θ_xi]; rfl
theorem padicComplex_prime_ne_zero : (p : ℂ_[p]) ≠ 0 := p_ne_zero

theorem J_le : J0 p ≤ (span {(p : PadicComplexIntegers₃ p)}).comap (θ p) := sup_le
  (span_le.2 fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; simp)
  (fun a ha => by simp [RingHom.mem_ker.1 ha])
theorem norm_tc_le_of_mem_J0_pow {N : ℕ} {a : Ainf p} (h : a ∈ J0 p ^ N) : ‖tc a‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
  have h1 : a ∈ (span {(p : PadicComplexIntegers₃ p)} ^ N).comap (θ p) :=
    ((Ideal.pow_right_mono J_le N).trans (le_comap_pow _ N)) (Ideal.pow_le_pow_right le_rfl h)
  exact (mem_span_p_pow_iff_norm_le N _).1 h1

theorem p_J : (p : Ainf p) ∈ J0 p := mem_sup_left (mem_span_singleton_self _)

theorem exists_ainf_lift_mem_ideal_pow (v : ℂ_[p]) (hv : ‖v‖ ≤ 1) : ∃ a : Ainf p, tc a = v ∧
    ∀ k : ℕ, ‖v‖ ≤ ‖(p : ℂ_[p])‖ ^ k → a ∈ J0 p ^ k := by
  classical
  by_cases h0 : v = 0
  · exact ⟨0, by simp [h0], fun _ _ => zero_mem _⟩
  have hex : ∃ B : ℕ, ‖(p : ℂ_[p])‖ ^ B < ‖v‖ :=
    exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) norm_p_lt
  set B := Nat.find hex with hB
  have hB0 : B ≠ 0 := fun e => by
    have := Nat.find_spec hex
    rw [← hB, e, pow_zero] at this
    linarith
  have hm : ‖v‖ ≤ ‖(p : ℂ_[p])‖ ^ (B - 1) := not_lt.1 (Nat.find_min hex (by omega))
  have hmem := (mem_span_p_pow_iff_norm_le (B - 1) ⟨v, (mem_padicComplexInt_iff_norm_le_one₃ _).2 hv⟩).2 hm
  rw [span_singleton_pow, mem_span_singleton'] at hmem
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨a', ha'⟩ := θ_surj (p := p) w
  refine ⟨(p : Ainf p) ^ (B - 1) * a', ?_, fun k hk => ?_⟩
  · have := congrArg Subtype.val hw
    rw [tc_eq_theta, map_mul, ha', map_pow, map_natCast]
    simpa [mul_comm] using this
  · have hkB : k ≤ B - 1 := by
      by_contra hc
      have h1 : ‖(p : ℂ_[p])‖ ^ k ≤ ‖(p : ℂ_[p])‖ ^ B :=
        pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le (by omega)
      linarith [Nat.find_spec hex]
    exact Ideal.pow_le_pow_right hkB (mul_mem_right _ _ (pow_mem_pow p_J _))

theorem cex (hA : Coef p A) : ∃ (I : Type) (e : I → A) (c : AinfWithCoefficients p A →+ I → Ainf p), T.IsCoord p A e c :=
  (coord (p := p) A hA).ex
def CoordinateIndexSet (hA : Coef p A) : Type := (cex hA).choose
def ex (hA : Coef p A) : CoordinateIndexSet hA → A := (cex hA).choose_spec.choose
def cx (hA : Coef p A) : AinfWithCoefficients p A →+ CoordinateIndexSet hA → Ainf p := (cex hA).choose_spec.choose_spec.choose
theorem hx (hA : Coef p A) : T.IsCoord p A (ex hA) (cx hA) := (cex hA).choose_spec.choose_spec.choose_spec
theorem hD (hA : Coef p A) : T.DeRhamRingEmbedding p A := drs (p := p) A hA
def pu (hA : Coef p A) : (BdRPlusWithCoefficients p A)ˣ := (hD hA).p_unit.unit
theorem coe_primeUnit (hA : Coef p A) : ((pu hA : (BdRPlusWithCoefficients p A)ˣ) : BdRPlusWithCoefficients p A) = p := rfl

variable {hA : Coef p A}
theorem ainfCoord_prime_pow_mul (k : ℕ) (r : AinfWithCoefficients p A) (i : CoordinateIndexSet hA) : cx hA ((p : AinfWithCoefficients p A) ^ k * r) i = (p : Ainf p) ^ k * cx hA r i := by
  have := (hx hA).lin ((p : Ainf p) ^ k) r i
  simpa using this
theorem ainfCoord_xi_mul (s : AinfWithCoefficients p A) (i : CoordinateIndexSet hA) : cx hA (iR p A (xi p) * s) i = xi p * cx hA s i := (hx hA).lin _ s i

theorem exists_xi_dvd_prime_pow_mul_sub_integral (hA : Coef p A) (y : BdRPlusWithCoefficients p A) : ∃ (k : ℕ) (r : AinfWithCoefficients p A), xiD p A ∣ (p : BdRPlusWithCoefficients p A) ^ k * y - coeffAinfToBdRPlus p A r := by
  obtain ⟨c, r, d, e⟩ := (hD hA).bdd 1 y
  exact ⟨c, r, ⟨d, by rw [e]; ring⟩⟩

def cr (hA : Coef p A) (y : BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) : ℂ_[p] :=
  ((p : ℂ_[p]) ^ (exists_xi_dvd_prime_pow_mul_sub_integral hA y).choose)⁻¹ * tc (cx hA (exists_xi_dvd_prime_pow_mul_sub_integral hA y).choose_spec.choose i)

theorem cr_eq_of_xiD_dvd (y : BdRPlusWithCoefficients p A) (k : ℕ) (r : AinfWithCoefficients p A) (h : xiD p A ∣ (p : BdRPlusWithCoefficients p A) ^ k * y - coeffAinfToBdRPlus p A r)
    (i : CoordinateIndexSet hA) : cr hA y i = ((p : ℂ_[p]) ^ k)⁻¹ * tc (cx hA r i) := by
  set k0 := (exists_xi_dvd_prime_pow_mul_sub_integral hA y).choose
  set r0 := (exists_xi_dvd_prime_pow_mul_sub_integral hA y).choose_spec.choose
  have h0 : xiD p A ∣ (p : BdRPlusWithCoefficients p A) ^ k0 * y - coeffAinfToBdRPlus p A r0 := (exists_xi_dvd_prime_pow_mul_sub_integral hA y).choose_spec.choose_spec
  have h1 : xiD p A ∣ coeffAinfToBdRPlus p A ((p : AinfWithCoefficients p A) ^ k0 * r - (p : AinfWithCoefficients p A) ^ k * r0) := by
    have e : coeffAinfToBdRPlus p A ((p : AinfWithCoefficients p A) ^ k0 * r - (p : AinfWithCoefficients p A) ^ k * r0) =
        (p : BdRPlusWithCoefficients p A) ^ k * ((p : BdRPlusWithCoefficients p A) ^ k0 * y - coeffAinfToBdRPlus p A r0) -
        (p : BdRPlusWithCoefficients p A) ^ k0 * ((p : BdRPlusWithCoefficients p A) ^ k * y - coeffAinfToBdRPlus p A r) := by
      simp only [map_sub, map_mul, map_pow, map_natCast]; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h _)
  obtain ⟨s, hs⟩ := (hD hA).int _ h1
  have h2 := congrArg (fun z => tc (z i)) (congrArg (cx hA) hs)
  simp only [map_sub, Pi.sub_apply, ainfCoord_prime_pow_mul, ainfCoord_xi_mul, map_mul, tc_xi_eq_zero, zero_mul, map_pow, map_natCast] at h2
  have hp : (p : ℂ_[p]) ≠ 0 := padicComplex_prime_ne_zero
  show ((p : ℂ_[p]) ^ k0)⁻¹ * tc (cx hA r0 i) = _
  field_simp
  linear_combination -h2

theorem cr_rD_eq_tc_cx (r : AinfWithCoefficients p A) (i : CoordinateIndexSet hA) : cr hA (coeffAinfToBdRPlus p A r) i = tc (cx hA r i) := by
  rw [cr_eq_of_xiD_dvd _ 0 r (by simp)]; simp

theorem cr_eq_zero_of_xiD_dvd {y : BdRPlusWithCoefficients p A} (h : xiD p A ∣ y) (i : CoordinateIndexSet hA) : cr hA y i = 0 := by
  rw [cr_eq_of_xiD_dvd y 0 0 (by simpa using h)]; simp

theorem thetaCoord_add (y y' : BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) : cr hA (y + y') i = cr hA y i + cr hA y' i := by
  obtain ⟨k, r, h⟩ := exists_xi_dvd_prime_pow_mul_sub_integral hA y
  obtain ⟨k', r', h'⟩ := exists_xi_dvd_prime_pow_mul_sub_integral hA y'
  have e : (p : BdRPlusWithCoefficients p A) ^ (k + k') * (y + y') - coeffAinfToBdRPlus p A ((p : AinfWithCoefficients p A) ^ k' * r + (p : AinfWithCoefficients p A) ^ k * r') =
      (p : BdRPlusWithCoefficients p A) ^ k' * ((p : BdRPlusWithCoefficients p A) ^ k * y - coeffAinfToBdRPlus p A r) +
      (p : BdRPlusWithCoefficients p A) ^ k * ((p : BdRPlusWithCoefficients p A) ^ k' * y' - coeffAinfToBdRPlus p A r') := by
    simp only [map_add, map_mul, map_pow, map_natCast]; ring
  rw [cr_eq_of_xiD_dvd _ _ _ (e ▸ dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right h' _)),
    cr_eq_of_xiD_dvd _ _ _ h, cr_eq_of_xiD_dvd _ _ _ h']
  simp only [map_add, Pi.add_apply, ainfCoord_prime_pow_mul, map_mul, map_pow, map_natCast]
  have hp : (p : ℂ_[p]) ≠ 0 := padicComplex_prime_ne_zero
  field_simp
  ring

theorem cr_map_neg (y : BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) : cr hA (-y) i = - cr hA y i := by
  have := thetaCoord_add (hA := hA) y (-y) i
  rw [add_neg_cancel, cr_eq_zero_of_xiD_dvd (dvd_zero _)] at this
  linear_combination -this
theorem thetaCoord_sub (y y' : BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) : cr hA (y - y') i = cr hA y i - cr hA y' i := by
  rw [sub_eq_add_neg, thetaCoord_add, cr_map_neg, sub_eq_add_neg]

theorem cr_inv_pow_mul_rD (N : ℕ) (r : AinfWithCoefficients p A) (i : CoordinateIndexSet hA) :
    cr hA ((↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ N * coeffAinfToBdRPlus p A r) i = ((p : ℂ_[p]) ^ N)⁻¹ * tc (cx hA r i) := by
  refine cr_eq_of_xiD_dvd _ N r ⟨0, ?_⟩ i
  rw [← coe_primeUnit hA, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul, sub_self, mul_zero]

end
end PhiModuleTheory.T.ThetaCoordinates
end
section

open PadicHodge Ideal PhiModuleTheory.T.ThetaCoordinates

namespace PhiModuleTheory.T.ThetaCoordinateSurjective
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {hA : Coef p A}

theorem cr_jD_mul (b : BdRPlus p) (y : BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) : cr hA (jD p A b * y) i = thD p b * cr hA y i := by
  obtain ⟨c, a, d, e⟩ := G.D_bdd (p := p) b 1
  obtain ⟨k, r, ⟨f, hf⟩⟩ := exists_xi_dvd_prime_pow_mul_sub_integral hA y
  have ej : (p : BdRPlusWithCoefficients p A) ^ c * jD p A b = coeffAinfToBdRPlus p A (iR p A a) + xiD p A * jD p A d := by
    have := congrArg (jD p A) e
    simpa [jD_aD_eq_rD_iR, G.jD_xB_eq_xiD, xiD] using this
  have h : xiD p A ∣ (p : BdRPlusWithCoefficients p A) ^ (c + k) * (jD p A b * y) - coeffAinfToBdRPlus p A (iR p A a * r) :=
    ⟨coeffAinfToBdRPlus p A (iR p A a) * f + jD p A d * ((p : BdRPlusWithCoefficients p A) ^ k * y), by
      rw [map_mul, pow_add]
      linear_combination ((p : BdRPlusWithCoefficients p A) ^ k * y) * ej + coeffAinfToBdRPlus p A (iR p A a) * hf⟩
  have et : (p : ℂ_[p]) ^ c * thD p b = tc a := by
    have := congrArg (thD p) e
    simpa [G.thetaBdR_ainfToBdRPlus, G.thetaBdR_xi, tc_eq_theta, θ_xi] using this
  rw [cr_eq_of_xiD_dvd _ _ _ h, cr_eq_of_xiD_dvd _ _ _ ⟨f, hf⟩, (hx hA).lin, map_mul, ← et]
  have hp : (p : ℂ_[p]) ≠ 0 := padicComplex_prime_ne_zero
  field_simp
  ring

theorem xi_dvd_galoisAction_xi (hA : Coef p A) (g : Γ p) : xiD p A ∣ gD A g (xiD p A) := by
  obtain ⟨u, hu⟩ := associated_gD_xiD (coord (p := p) A hA) (max (p := p) A hA) (hD hA) g
  exact ⟨↑u⁻¹, (Units.eq_mul_inv_iff_mul_eq u).2 hu⟩

theorem tc_galois_equivariant (g : Γ p) (a : Ainf p) : tc (σA g a) = σC g (tc a) := by
  rw [tc_eq_theta, θ_σA]; rfl

theorem cr_gD_equivariant (g : Γ p) (y : BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) : cr hA (gD A g y) i = σC g (cr hA y i) := by
  obtain ⟨k, r, ⟨f, hf⟩⟩ := exists_xi_dvd_prime_pow_mul_sub_integral hA y
  have h : xiD p A ∣ (p : BdRPlusWithCoefficients p A) ^ k * gD A g y - coeffAinfToBdRPlus p A ((mσ A g).R r) := by
    have := congrArg (gD A g) hf
    rw [map_sub, map_mul, map_pow, map_natCast, gD_rD_eq_rD_galois, map_mul] at this
    rw [this]; exact dvd_mul_of_dvd_left (xi_dvd_galoisAction_xi hA g) _
  rw [cr_eq_of_xiD_dvd _ _ _ h, cr_eq_of_xiD_dvd _ _ _ ⟨f, hf⟩, (hx hA).mor (mσ A g) rfl, show (mσ A g).f = σA g from rfl,
    tc_galois_equivariant, map_mul, map_inv₀, map_pow, map_natCast]

theorem exists_norm_thetaCoord_le (y : BdRPlusWithCoefficients p A) : ∃ B : ℝ, ∀ i : CoordinateIndexSet hA, ‖cr hA y i‖ ≤ B := by
  obtain ⟨k, r, h⟩ := exists_xi_dvd_prime_pow_mul_sub_integral hA y
  refine ⟨(‖(p : ℂ_[p])‖ ^ k)⁻¹, fun i => ?_⟩
  rw [cr_eq_of_xiD_dvd _ _ _ h, norm_mul, norm_inv, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_theta_ainf_le_one₂ _)

theorem finite_setOf_le_norm_cr (y : BdRPlusWithCoefficients p A) (ε : ℝ) (hε : 0 < ε) : {i : CoordinateIndexSet hA | ε ≤ ‖cr hA y i‖}.Finite := by
  obtain ⟨k, r, h⟩ := exists_xi_dvd_prime_pow_mul_sub_integral hA y
  have hp0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 padicComplex_prime_ne_zero
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε * ‖(p : ℂ_[p])‖ ^ k by positivity) (norm_p_lt (p := p))
  refine ((hx hA).null r N).subset fun i hi => ?_
  by_contra hc
  have h1 := norm_tc_le_of_mem_J0_pow (of_not_not hc)
  have hi' : ε ≤ ‖cr hA y i‖ := hi
  rw [cr_eq_of_xiD_dvd _ _ _ h, norm_mul, norm_inv, norm_pow] at hi'
  have h2 : ε * ‖(p : ℂ_[p])‖ ^ k ≤ ‖tc (cx hA r i)‖ := by
    rw [← le_div_iff₀ (by positivity), div_eq_inv_mul]; exact hi'
  linarith

theorem xiD_dvd_of_cr_eq_zero {y : BdRPlusWithCoefficients p A} (h : ∀ i : CoordinateIndexSet hA, cr hA y i = 0) : xiD p A ∣ y := by
  obtain ⟨k, r, ⟨f, hf⟩⟩ := exists_xi_dvd_prime_pow_mul_sub_integral hA y
  have h1 : ∀ i, xi p ∣ cx hA r i := fun i => by
    have := h i
    rw [cr_eq_of_xiD_dvd _ _ _ ⟨f, hf⟩, mul_eq_zero] at this
    refine (xi_dvd _).2 (Subtype.ext ?_)
    rcases this with h2 | h2
    · exact absurd h2 (inv_ne_zero (pow_ne_zero _ padicComplex_prime_ne_zero))
    · exact h2
  obtain ⟨s, hs⟩ := ((hx hA).dvd (mul_J c0_xi_ne) r).2 h1
  have e : y = (↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ k * ((p : BdRPlusWithCoefficients p A) ^ k * y) := by
    rw [← coe_primeUnit hA, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have e2 : (p : BdRPlusWithCoefficients p A) ^ k * y = xiD p A * (f + coeffAinfToBdRPlus p A s) := by
    rw [mul_add, ← hf, hs, map_mul]; unfold xiD; ring
  rw [e, e2]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem exists_cr_eq_of_finite_setOf_le_norm (b : CoordinateIndexSet hA → ℂ_[p]) (hb : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖b i‖}.Finite) :
    ∃ y : BdRPlusWithCoefficients p A, ∀ i, cr hA y i = b i := by
  classical
  have hp0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 padicComplex_prime_ne_zero
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ i, ‖b i‖ ≤ B := by
    obtain ⟨F, hF⟩ := (hb 1 one_pos).exists_finset
    refine ⟨1 + ∑ i ∈ F, ‖b i‖, by linarith [F.sum_nonneg fun i _ => norm_nonneg (b i)], fun i => ?_⟩
    by_cases hi : 1 ≤ ‖b i‖
    · have := F.single_le_sum (f := fun i => ‖b i‖) (fun i _ => norm_nonneg _) ((hF i).2 hi)
      linarith
    · linarith [F.sum_nonneg fun i _ => norm_nonneg (b i)]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by linarith [hB.1])) (norm_p_lt (p := p))
  have hv : ∀ i, ‖(p : ℂ_[p]) ^ N * b i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow]
    calc ‖(p : ℂ_[p])‖ ^ N * ‖b i‖ ≤ B⁻¹ * B :=
          mul_le_mul hN.le (hB.2 i) (norm_nonneg _) (inv_nonneg.2 (by linarith [hB.1]))
      _ = 1 := inv_mul_cancel₀ (by linarith)
  choose a ha hJ using fun i => exists_ainf_lift_mem_ideal_pow ((p : ℂ_[p]) ^ N * b i) (hv i)
  obtain ⟨r, hr⟩ := (hx hA).surj a fun k => by
    refine (hb (‖(p : ℂ_[p])‖ ^ k / ‖(p : ℂ_[p])‖ ^ N) (by positivity)).subset fun i hi => ?_
    by_contra hc
    have h1 : ¬ ‖(p : ℂ_[p]) ^ N * b i‖ ≤ ‖(p : ℂ_[p])‖ ^ k := fun h => hi (hJ i k h)
    rw [norm_mul, norm_pow, not_le] at h1
    have hc' : ‖b i‖ < ‖(p : ℂ_[p])‖ ^ k / ‖(p : ℂ_[p])‖ ^ N := not_le.1 hc
    rw [lt_div_iff₀ (by positivity)] at hc'
    linarith
  refine ⟨(↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ N * coeffAinfToBdRPlus p A r, fun i => ?_⟩
  rw [cr_inv_pow_mul_rD, hr, ha]
  field_simp [pow_ne_zero N padicComplex_prime_ne_zero]

theorem tc_algebraMap_padicInt (z : ℤ_[p]) : tc (algebraMap ℤ_[p] (Ainf p) z) = algebraMap ℤ_[p] ℂ_[p] z := θ_alg z

end
end PhiModuleTheory.T.ThetaCoordinateSurjective
end
section

open PadicHodge Ideal PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

namespace QuotientBanachNorm
def Lam (_hA : Coef p A) : Type := BdRPlusWithCoefficients p A ⧸ span {xiD p A}
instance (hA : Coef p A) : CommRing (Lam hA) := inferInstanceAs (CommRing (BdRPlusWithCoefficients p A ⧸ span {xiD p A}))

variable {hA : Coef p A}
def th (hA : Coef p A) : BdRPlusWithCoefficients p A →+* Lam hA := Ideal.Quotient.mk _
theorem th_surj : Function.Surjective (th hA) := Ideal.Quotient.mk_surjective
theorem th_eq_zero {y : BdRPlusWithCoefficients p A} : th hA y = 0 ↔ xiD p A ∣ y :=
  Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton
theorem th_eq {y y' : BdRPlusWithCoefficients p A} : th hA y = th hA y' ↔ xiD p A ∣ y - y' := by
  rw [← sub_eq_zero, ← map_sub, th_eq_zero]

theorem ker_le (hA : Coef p A) : RingHom.ker (thD p) ≤ RingHom.ker ((th hA).comp (jD p A)) := fun b hb => by
  obtain ⟨c, rfl⟩ := (G.thetaBdR_eq_zero_iff_xi_dvd b).1 hb
  rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, G.jD_xB_eq_xiD, th_eq_zero]
  exact dvd_mul_right _ _
def alg (hA : Coef p A) : ℂ_[p] →+* Lam hA :=
  (Ideal.Quotient.lift (RingHom.ker (thD p)) ((th hA).comp (jD p A)) (ker_le hA)).comp
    (RingHom.quotientKerEquivOfSurjective G.thetaBdR_surjective).symm.toRingHom
theorem algebraMap_theta_eq_theta_inclusion (b : BdRPlus p) : alg hA (thD p b) = th hA (jD p A b) := by
  have : (RingHom.quotientKerEquivOfSurjective (G.thetaBdR_surjective (p := p))).symm (thD p b) =
      Ideal.Quotient.mk _ b := by
    rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
  simp only [alg, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this]
  exact Ideal.Quotient.lift_mk _ _ _
end QuotientBanachNorm
open QuotientBanachNorm

instance (hA : Coef p A) : Algebra ℂ_[p] (Lam hA) := (QuotientBanachNorm.alg hA).toAlgebra

namespace QuotientBanachNorm
variable {hA : Coef p A}
theorem alg_def (z : ℂ_[p]) : algebraMap ℂ_[p] (Lam hA) z = alg hA z := rfl
theorem smul_def (z : ℂ_[p]) (x : Lam hA) : z • x = alg hA z * x := Algebra.smul_def z x

def lf (x : Lam hA) : BdRPlusWithCoefficients p A := (th_surj x).choose
theorem theta_lift_eq_self (x : Lam hA) : th hA (lf x) = x := (th_surj x).choose_spec

def crL (x : Lam hA) (i : CoordinateIndexSet hA) : ℂ_[p] := cr hA (lf x) i
theorem quotientCoord_theta (y : BdRPlusWithCoefficients p A) (i : CoordinateIndexSet hA) : crL (th hA y) i = cr hA y i := by
  have h := th_eq.1 (theta_lift_eq_self (th hA y))
  have := thetaCoord_add (hA := hA) y (lf (th hA y) - y) i
  rw [add_sub_cancel, cr_eq_zero_of_xiD_dvd h, add_zero] at this
  exact this
theorem quotientCoord_add (x y : Lam hA) (i : CoordinateIndexSet hA) : crL (x + y) i = crL x i + crL y i := by
  rw [← theta_lift_eq_self x, ← theta_lift_eq_self y, ← map_add, quotientCoord_theta, quotientCoord_theta, quotientCoord_theta, thetaCoord_add]
theorem quotientCoord_algebraMap_mul (z : ℂ_[p]) (x : Lam hA) (i : CoordinateIndexSet hA) : crL (alg hA z * x) i = z * crL x i := by
  obtain ⟨b, rfl⟩ := G.thetaBdR_surjective (p := p) z
  rw [algebraMap_theta_eq_theta_inclusion, ← theta_lift_eq_self x, ← map_mul, quotientCoord_theta, quotientCoord_theta, cr_jD_mul]
theorem quotientCoord_smul (z : ℂ_[p]) (x : Lam hA) (i : CoordinateIndexSet hA) : crL (z • x) i = z * crL x i := by
  rw [smul_def, quotientCoord_algebraMap_mul]
theorem ext_of_quotientCoord {x y : Lam hA} (h : ∀ i, crL x i = crL y i) : x = y := by
  rw [← theta_lift_eq_self x, ← theta_lift_eq_self y, th_eq]
  exact xiD_dvd_of_cr_eq_zero (hA := hA) fun i => by rw [thetaCoord_sub, ← quotientCoord_theta, ← quotientCoord_theta, theta_lift_eq_self, theta_lift_eq_self, h, sub_self]
theorem quotientCoord_zero (i : CoordinateIndexSet hA) : crL (0 : Lam hA) i = 0 := by
  rw [← map_zero (th hA), quotientCoord_theta, cr_eq_zero_of_xiD_dvd (dvd_zero _)]
theorem quotientCoord_neg (x : Lam hA) (i : CoordinateIndexSet hA) : crL (-x) i = - crL x i := by
  rw [← theta_lift_eq_self x, ← map_neg, quotientCoord_theta, quotientCoord_theta, cr_map_neg]
theorem quotientCoord_sub (x y : Lam hA) (i : CoordinateIndexSet hA) : crL (x - y) i = crL x i - crL y i := by
  rw [sub_eq_add_neg, quotientCoord_add, quotientCoord_neg, sub_eq_add_neg]
theorem exists_quotientCoord_eq_of_null (b : CoordinateIndexSet hA → ℂ_[p]) (hb : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖b i‖}.Finite) :
    ∃ x : Lam hA, ∀ i, crL x i = b i := by
  obtain ⟨y, hy⟩ := exists_cr_eq_of_finite_setOf_le_norm b hb
  exact ⟨th hA y, fun i => by rw [quotientCoord_theta, hy]⟩
theorem finite_setOf_le_norm_quotientCoord (x : Lam hA) (ε : ℝ) (hε : 0 < ε) : {i | ε ≤ ‖crL x i‖}.Finite := by
  rw [← theta_lift_eq_self x]; simp only [quotientCoord_theta]; exact finite_setOf_le_norm_cr _ ε hε
theorem bddAbove_range_norm_quotientCoord (x : Lam hA) : BddAbove (Set.range fun i => ‖crL x i‖) := by
  obtain ⟨B, hB⟩ := exists_norm_thetaCoord_le (hA := hA) (lf x)
  exact ⟨B, by rintro _ ⟨i, rfl⟩; exact hB i⟩

variable (hA) in
def cL : Lam hA →ₗ[ℂ_[p]] CoordinateIndexSet hA → ℂ_[p] where
  toFun x := crL x
  map_add' x y := funext fun i => quotientCoord_add x y i
  map_smul' z x := funext fun i => quotientCoord_smul z x i
theorem cL_apply (x : Lam hA) (i : CoordinateIndexSet hA) : cL hA x i = crL x i := rfl

def nm (x : Lam hA) : ℝ := ⨆ i, ‖crL x i‖
theorem norm_quotientCoord_le_supNorm (x : Lam hA) (i : CoordinateIndexSet hA) : ‖crL x i‖ ≤ nm x := le_ciSup (bddAbove_range_norm_quotientCoord x) i
theorem supNorm_le_of_norm_quotientCoord_le {x : Lam hA} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖crL x i‖ ≤ r) : nm x ≤ r :=
  Real.iSup_le h hr
theorem coordSupNorm_nonneg (x : Lam hA) : 0 ≤ nm x := Real.iSup_nonneg fun _ => norm_nonneg _
theorem nm_le_iff_forall_norm_crL_le {x : Lam hA} {r : ℝ} (hr : 0 ≤ r) : nm x ≤ r ↔ ∀ i, ‖crL x i‖ ≤ r :=
  ⟨fun h i => (norm_quotientCoord_le_supNorm x i).trans h, supNorm_le_of_norm_quotientCoord_le hr⟩
theorem nm_zero : nm (0 : Lam hA) = 0 :=
  le_antisymm (supNorm_le_of_norm_quotientCoord_le le_rfl fun i => by simp [quotientCoord_zero]) (coordSupNorm_nonneg _)
theorem nm_neg (x : Lam hA) : nm (-x) = nm x := by simp [nm, quotientCoord_neg]
theorem nm_add (x y : Lam hA) : nm (x + y) ≤ max (nm x) (nm y) :=
  supNorm_le_of_norm_quotientCoord_le ((coordSupNorm_nonneg x).trans (le_max_left _ _)) fun i => by
    rw [quotientCoord_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_quotientCoord_le_supNorm x i) (norm_quotientCoord_le_supNorm y i))
theorem eq_zero_of_nm_eq_zero {x : Lam hA} (h : nm x = 0) : x = 0 :=
  ext_of_quotientCoord fun i => by
    rw [quotientCoord_zero]; exact norm_le_zero_iff.1 (h ▸ norm_quotientCoord_le_supNorm x i)
theorem nm_smul (z : ℂ_[p]) (x : Lam hA) : nm (z • x) = ‖z‖ * nm x := by
  simp only [nm, quotientCoord_smul, norm_mul]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg z) _).symm

theorem exists_norm_eq_coordSupNorm (x : Lam hA) : ∃ z : ℂ_[p], ‖z‖ = nm x := by
  classical
  by_cases h : ∀ i, crL x i = 0
  · exact ⟨0, by rw [norm_zero]; exact le_antisymm (coordSupNorm_nonneg _) (supNorm_le_of_norm_quotientCoord_le le_rfl fun i => by simp [h i])⟩
  push Not at h
  obtain ⟨i1, hi1⟩ := h
  have hε : 0 < ‖crL x i1‖ := norm_pos_iff.2 hi1
  obtain ⟨i0, hi0, hmax⟩ := Set.Finite.exists_maximalFor (fun i => ‖crL x i‖) _ (finite_setOf_le_norm_quotientCoord x _ hε) ⟨i1, show ‖crL x i1‖ ≤ ‖crL x i1‖ from le_rfl⟩
  refine ⟨crL x i0, le_antisymm (norm_quotientCoord_le_supNorm x i0) (supNorm_le_of_norm_quotientCoord_le (norm_nonneg _) fun i => ?_)⟩
  by_cases hi : ‖crL x i1‖ ≤ ‖crL x i‖
  · by_contra hc
    exact hc (hmax hi (not_le.1 hc).le)
  · exact (not_le.1 hi).le.trans hi0
end QuotientBanachNorm

end
end PhiModuleTheory.T
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

namespace UnitBallCompleteness
variable {hA : Coef p A}

theorem nm_th_rD_le_one (r : AinfWithCoefficients p A) : nm (th hA (coeffAinfToBdRPlus p A r)) ≤ 1 :=
  supNorm_le_of_norm_quotientCoord_le zero_le_one fun i => by rw [quotientCoord_theta, cr_rD_eq_tc_cx]; exact norm_theta_ainf_le_one₂ _

theorem exists_eq_theta_integral_of_supNorm_le_one {x : Lam hA} (h : nm x ≤ 1) : ∃ r, x = th hA (coeffAinfToBdRPlus p A r) := by
  have hv : ∀ i, ‖crL x i‖ ≤ 1 := (nm_le_iff_forall_norm_crL_le zero_le_one).1 h
  choose a ha hJ using fun i => exists_ainf_lift_mem_ideal_pow (crL x i) (hv i)
  obtain ⟨r, hr⟩ := (hx hA).surj a fun k => by
    refine (finite_setOf_le_norm_quotientCoord x (‖(p : ℂ_[p])‖ ^ k) (pow_pos (norm_pos_iff.2 padicComplex_prime_ne_zero) k)).subset fun i hi => ?_
    by_contra hc
    exact hi (hJ i k (not_le.1 hc).le)
  exact ⟨r, ext_of_quotientCoord fun i => by rw [quotientCoord_theta, cr_rD_eq_tc_cx, hr, ha]⟩

theorem coordSupNorm_mul_le (x y : Lam hA) : nm (x * y) ≤ nm x * nm y := by
  by_cases hx : nm x = 0
  · rw [eq_zero_of_nm_eq_zero hx, zero_mul, nm_zero, zero_mul]
  by_cases hy : nm y = 0
  · rw [eq_zero_of_nm_eq_zero hy, mul_zero, nm_zero, mul_zero]
  obtain ⟨z, hz⟩ := exists_norm_eq_coordSupNorm x
  obtain ⟨w, hw⟩ := exists_norm_eq_coordSupNorm y
  have hz0 : z ≠ 0 := fun h => hx (by rw [← hz, h, norm_zero])
  have hw0 : w ≠ 0 := fun h => hy (by rw [← hw, h, norm_zero])
  obtain ⟨r, hr⟩ := exists_eq_theta_integral_of_supNorm_le_one (show nm (z⁻¹ • x) ≤ 1 by rw [nm_smul, norm_inv, hz, inv_mul_cancel₀ hx])
  obtain ⟨r', hr'⟩ := exists_eq_theta_integral_of_supNorm_le_one (show nm (w⁻¹ • y) ≤ 1 by rw [nm_smul, norm_inv, hw, inv_mul_cancel₀ hy])
  have ex : x = z • th hA (coeffAinfToBdRPlus p A r) := by rw [← hr, smul_inv_smul₀ hz0]
  have ey : y = w • th hA (coeffAinfToBdRPlus p A r') := by rw [← hr', smul_inv_smul₀ hw0]
  have e : x * y = (z * w) • th hA (coeffAinfToBdRPlus p A (r * r')) := by
    rw [ex, ey, smul_mul_smul_comm, ← map_mul, ← map_mul]
  rw [e, nm_smul, norm_mul, hz, hw]
  exact mul_le_of_le_one_right (mul_nonneg (coordSupNorm_nonneg x) (coordSupNorm_nonneg y)) (nm_th_rD_le_one (hA := hA) (r * r'))

variable (hA) in
def rn : RingNorm (Lam hA) where
  toFun := nm
  map_zero' := nm_zero
  add_le' x y := (nm_add x y).trans (max_le_add_of_nonneg (coordSupNorm_nonneg _) (coordSupNorm_nonneg _))
  neg' := nm_neg
  mul_le' := coordSupNorm_mul_le
  eq_zero_of_map_eq_zero' _ := eq_zero_of_nm_eq_zero
end UnitBallCompleteness

instance (hA : Coef p A) : NormedCommRing (Lam hA) :=
  { (UnitBallCompleteness.rn hA).toNormedRing with mul_comm := mul_comm }

instance (hA : Coef p A) : NormedAlgebra ℂ_[p] (Lam hA) :=
  { (inferInstance : Algebra ℂ_[p] (Lam hA)) with norm_smul_le := fun z x => (nm_smul z x).le }

namespace UnitBallCompleteness
variable {hA : Coef p A}
theorem norm_def (x : Lam hA) : ‖x‖ = nm x := rfl
theorem norm_quotientCoord_le_norm (x : Lam hA) (i : CoordinateIndexSet hA) : ‖crL x i‖ ≤ ‖x‖ := norm_quotientCoord_le_supNorm x i
theorem norm_le_iff {x : Lam hA} {r : ℝ} (hr : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ i, ‖crL x i‖ ≤ r := nm_le_iff_forall_norm_crL_le hr
theorem norm_theta_integral_le_one (r : AinfWithCoefficients p A) : ‖th hA (coeffAinfToBdRPlus p A r)‖ ≤ 1 := nm_th_rD_le_one r
theorem ball {x : Lam hA} (h : ‖x‖ ≤ 1) : ∃ r, x = th hA (coeffAinfToBdRPlus p A r) := exists_eq_theta_integral_of_supNorm_le_one h
end UnitBallCompleteness

instance (hA : Coef p A) : IsUltrametricDist (Lam hA) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm QuotientBanachNorm.nm_add

namespace UnitBallCompleteness
variable {hA : Coef p A}
theorem complete : CompleteSpace (Lam hA) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : ∀ i, CauchySeq fun n => crL (u n) i := fun i => by
    rw [Metric.cauchySeq_iff'] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← quotientCoord_sub]
    exact (norm_quotientCoord_le_norm _ i).trans_lt (by rw [← dist_eq_norm]; exact hN n hn)
  choose b hb using fun i => cauchySeq_tendsto_of_complete (hc i)
  have key : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ i, ‖crL (u n) i - b i‖ ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn i => le_of_tendsto ((tendsto_const_nhds.sub (hb i)).norm) ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [← quotientCoord_sub]
    exact (norm_quotientCoord_le_norm _ i).trans (by rw [← dist_eq_norm]; exact (hN n hn m hm).le)
  obtain ⟨x, hx⟩ := exists_quotientCoord_eq_of_null (hA := hA) b fun ε hε => by
    obtain ⟨N, hN⟩ := key (ε / 2) (by positivity)
    refine (finite_setOf_le_norm_quotientCoord (u N) (ε / 2) (by positivity)).subset fun i hi => ?_
    by_contra hc
    have h1 : ‖crL (u N) i‖ < ε / 2 := not_le.1 hc
    have h2 := hN N le_rfl i
    have h3 : ‖b i‖ ≤ max ‖crL (u N) i - b i‖ ‖crL (u N) i‖ := by
      have := IsUltrametricDist.norm_add_le_max (crL (u N) i - b i) (-crL (u N) i)
      rw [norm_neg] at this
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using this
    have hi' : ε ≤ ‖b i‖ := hi
    have : max ‖crL (u N) i - b i‖ ‖crL (u N) i‖ < ε := max_lt (by linarith) (by linarith)
    linarith
  refine ⟨x, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := key (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((norm_le_iff (by positivity)).2 fun i => ?_) (by linarith : ε / 2 < ε)
  rw [quotientCoord_sub, hx]; exact hN n hn i
end UnitBallCompleteness

instance (hA : Coef p A) : CompleteSpace (Lam hA) := UnitBallCompleteness.complete

end
end PhiModuleTheory.T
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness

namespace PhiModuleTheory.T.QuotientGaloisAction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {hA : Coef p A}

theorem ker_le (hA : Coef p A) (g : Γ p) : span {xiD p A} ≤ RingHom.ker ((th hA).comp (gD A g)) := by
  rw [span_le, Set.singleton_subset_iff]
  show th hA (gD A g (xiD p A)) = 0
  exact th_eq_zero.2 (xi_dvd_galoisAction_xi hA g)
def sgL (hA : Coef p A) (g : Γ p) : Lam hA →+* Lam hA :=
  Ideal.Quotient.lift (span {xiD p A}) ((th hA).comp (gD A g)) (ker_le hA g)
theorem quotientGaloisAction_theta (g : Γ p) (y : BdRPlusWithCoefficients p A) : sgL hA g (th hA y) = th hA (gD A g y) :=
  Ideal.Quotient.lift_mk _ _ _

theorem quotientCoord_quotientGaloisAction (g : Γ p) (x : Lam hA) (i : CoordinateIndexSet hA) : crL (sgL hA g x) i = σC g (crL x i) := by
  rw [← theta_lift_eq_self x, quotientGaloisAction_theta, quotientCoord_theta, quotientCoord_theta, cr_gD_equivariant]

theorem th_p (m : ℕ) (w : Lam hA) : (p : Lam hA) ^ m * w = ((p : ℂ_[p]) ^ m) • w := by
  rw [smul_def, map_pow, map_natCast]
theorem norm_theta_le_of_adicNhd {κ m : ℕ} (hκ : 1 ≤ κ) {z : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m z) :
    ‖th hA z‖ ≤ ‖(p : ℂ_[p])‖ ^ m := by
  obtain ⟨r, d, rfl⟩ := h
  have h0 : th hA (xiD p A ^ κ * d) = 0 :=
    th_eq_zero.2 (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  rw [map_add, h0, add_zero, map_mul, map_pow, map_natCast, th_p, norm_smul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_theta_integral_le_one r)

theorem quotientGaloisAction_mul (g h : Γ p) (x : Lam hA) : sgL hA (g * h) x = sgL hA g (sgL hA h x) := by
  rw [← theta_lift_eq_self x, quotientGaloisAction_theta, quotientGaloisAction_theta, quotientGaloisAction_theta, gD_mul_apply]
theorem quotientGaloisAction_one (x : Lam hA) : sgL hA 1 x = x := by rw [← theta_lift_eq_self x, quotientGaloisAction_theta, gD_one_apply]
theorem norm_quotientGaloisAction (g : Γ p) (x : Lam hA) : ‖sgL hA g x‖ = ‖x‖ := by
  simp only [norm_def, nm, quotientCoord_quotientGaloisAction, norm_σC]

theorem cont_gen {T : Type} [TopologicalSpace T] (f : Γ p → T) (g : Γ p)
    (h : ∀ U ∈ 𝓝 (f g), ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ ∀ k ∈ H, f (g * k) ∈ U) :
    ContinuousAt f g := fun U hU => by
  obtain ⟨H, hH, hk⟩ := h U hU
  have ho : IsOpen {k : Γ p | g⁻¹ * k ∈ H} := hH.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_map.2 (Filter.mem_of_superset (ho.mem_nhds (show g⁻¹ * g ∈ H by rw [inv_mul_cancel]; exact H.one_mem)) fun k hk' => ?_)
  have := hk _ hk'
  rwa [mul_inv_cancel_left] at this

theorem continuous_quotientGaloisAction (x : Lam hA) : Continuous fun g => sgL hA g x := by
  refine continuous_iff_continuousAt.2 fun g => cont_gen _ g fun U hU => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
  obtain ⟨y', ⟨H, hH, hfix⟩, hy'⟩ := G.cmp_dens A (lf x) 1 m
  refine ⟨H, hH, fun k hk => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, quotientGaloisAction_mul, ← map_sub, norm_quotientGaloisAction]
  have e : sgL hA k x - x = th hA (gD A k (lf x - y')) + th hA (y' - lf x) := by
    have hf : gD A k y' = y' := hfix k hk
    rw [← map_add, map_sub, hf, sub_add_sub_cancel, map_sub, ← quotientGaloisAction_theta, theta_lift_eq_self]
  rw [e]
  refine lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) hm
  · rw [← neg_sub]; exact norm_theta_le_of_adicNhd le_rfl (adicNhd_galoisAction hA k (adicNhd_neg hy'))
  · exact norm_theta_le_of_adicNhd le_rfl hy'

theorem quotientGaloisAction_algebraMap (g : Γ p) (c : ℂ_[p]) :
    sgL hA g (algebraMap ℂ_[p] (Lam hA) c) = algebraMap ℂ_[p] (Lam hA) (σC g c) := by
  obtain ⟨b, rfl⟩ := G.thetaBdR_surjective (p := p) c
  rw [alg_def, alg_def, algebraMap_theta_eq_theta_inclusion, quotientGaloisAction_theta, G.jσ, ← G.thetaBdR_galois, algebraMap_theta_eq_theta_inclusion]

theorem isIsometricSemilinearAction_coefficients : IsIsometricSemilinearAction (sgL hA) where
  mul := quotientGaloisAction_mul
  one := quotientGaloisAction_one
  nrm := by rw [← map_one (th hA), ← map_one (coeffAinfToBdRPlus p A)]; exact norm_theta_integral_le_one 1
  iso := norm_quotientGaloisAction
  cont := continuous_quotientGaloisAction
  alg := quotientGaloisAction_algebraMap

theorem isFixedOrthonormalBasis_coefficients : IsFixedOrthonormalBasis (sgL hA) (CoordinateIndexSet hA) (cL hA) where
  le x r hr := norm_le_iff hr
  null x ε hε := finite_setOf_le_norm_quotientCoord x ε hε
  surj b hb := by
    obtain ⟨x, hx⟩ := exists_quotientCoord_eq_of_null (hA := hA) b hb
    exact ⟨x, funext hx⟩
  eqv g x i := quotientCoord_quotientGaloisAction g x i

end
end PhiModuleTheory.T.QuotientGaloisAction
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction

namespace PhiModuleTheory.T.PeriodTAssociated
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {hA : Coef p A}

variable (p A) in
def tA : BdRPlusWithCoefficients p A := jD p A (W.tD p)
theorem tA_associated_xiD : Associated (tA p A) (xiD p A) := by
  have := W.tBdRPlus_associated_xi (p := p) |>.map (jD p A)
  rwa [G.jD_xB_eq_xiD] at this
theorem xi_cancel (hA : Coef p A) {a b : BdRPlusWithCoefficients p A} (h : xiD p A * a = xiD p A * b) : a = b := by
  have h1 := (mem_nonZeroDivisors_iff.1 (hD hA).nzd).1 (a - b) (by rw [mul_sub, h, sub_self])
  exact sub_eq_zero.1 h1
theorem int_pow (hA : Coef p A) (κ : ℕ) (r : AinfWithCoefficients p A) (h : xiD p A ^ κ ∣ coeffAinfToBdRPlus p A r) : ∃ s, r = iR p A (xi p) ^ κ * s := by
  induction κ generalizing r with
  | zero => exact ⟨r, by simp⟩
  | succ κ ih =>
    obtain ⟨r1, hr1⟩ := (hD hA).int r (dvd_trans (dvd_pow_self _ (by omega)) h)
    have e : coeffAinfToBdRPlus p A r = xiD p A * coeffAinfToBdRPlus p A r1 := by rw [hr1, map_mul]; rfl
    obtain ⟨c, hc⟩ := h
    have h2 : xiD p A ^ κ ∣ coeffAinfToBdRPlus p A r1 := ⟨c, xi_cancel hA (by rw [← e, hc]; ring)⟩
    obtain ⟨s, hs⟩ := ih r1 h2
    exact ⟨s, by rw [hr1, hs]; ring⟩

theorem th_t_eq_zero {y : BdRPlusWithCoefficients p A} : th hA y = 0 ↔ tA p A ∣ y := by
  rw [th_eq_zero, tA_associated_xiD.dvd_iff_dvd_left]

theorem span_t : span {tA p A} = span {xiD p A} := by
  obtain ⟨u, hu⟩ := tA_associated_xiD (p := p) (A := A)
  rw [← hu, Ideal.span_singleton_mul_right_unit u.isUnit]

theorem exists_norm_theta_le_of_adicNhd_t_pow_mul (κ : ℕ) : ∃ c : ℕ, ∀ (y : BdRPlusWithCoefficients p A) (m : ℕ), IsSmallInDeRham p A (κ + 1) (m + c) (tA p A ^ κ * y) →
    ‖th hA y‖ ≤ ‖(p : ℂ_[p])‖ ^ m := by
  obtain ⟨u, hu⟩ := tA_associated_xiD (p := p) (A := A)
  obtain ⟨c1, r', d', e'⟩ := (hD hA).bdd 1 (u : BdRPlusWithCoefficients p A)
  have hth : (p : Lam hA) ^ c1 * th hA u = th hA (coeffAinfToBdRPlus p A r') := by
    rw [← map_natCast (th hA), ← map_pow, ← map_mul, th_eq, e']; simp
  refine ⟨c1 * κ, fun y m hy => ?_⟩
  obtain ⟨r, d, e⟩ := hy
  have et : tA p A = xiD p A * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).2 hu
  have e1 : xiD p A ^ κ * ((↑u⁻¹ : BdRPlusWithCoefficients p A) ^ κ * y - xiD p A * d) =
      (p : BdRPlusWithCoefficients p A) ^ (m + c1 * κ) * coeffAinfToBdRPlus p A r := by
    rw [et, mul_pow] at e; linear_combination e
  obtain ⟨s, hs⟩ := int_pow hA κ r ⟨(↑(pu hA)⁻¹ : BdRPlusWithCoefficients p A) ^ (m + c1 * κ) *
      ((↑u⁻¹ : BdRPlusWithCoefficients p A) ^ κ * y - xiD p A * d), by
    rw [mul_left_comm, e1, ← coe_primeUnit hA, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]⟩
  have e2 : (↑u⁻¹ : BdRPlusWithCoefficients p A) ^ κ * y = (p : BdRPlusWithCoefficients p A) ^ (m + c1 * κ) * coeffAinfToBdRPlus p A s + xiD p A * d := by
    have : xiD p A ^ κ * ((↑u⁻¹ : BdRPlusWithCoefficients p A) ^ κ * y - xiD p A * d) =
        xiD p A ^ κ * ((p : BdRPlusWithCoefficients p A) ^ (m + c1 * κ) * coeffAinfToBdRPlus p A s) := by
      rw [e1, hs, map_mul, map_pow]; unfold xiD; ring
    have h3 : ∀ n : ℕ, ∀ a b : BdRPlusWithCoefficients p A, xiD p A ^ n * a = xiD p A ^ n * b → a = b := by
      intro n; induction n with
      | zero => simp
      | succ n ih => intro a b h; exact ih a b (xi_cancel hA (by rw [pow_succ] at h; linear_combination h))
    linear_combination h3 κ _ _ this
  have e3 : (p : Lam hA) ^ (c1 * κ) * th hA y = th hA (coeffAinfToBdRPlus p A r') ^ κ *
      ((p : Lam hA) ^ (m + c1 * κ) * th hA (coeffAinfToBdRPlus p A s)) := by
    have h4 : th hA ((↑u⁻¹ : BdRPlusWithCoefficients p A) ^ κ * y) = (p : Lam hA) ^ (m + c1 * κ) * th hA (coeffAinfToBdRPlus p A s) := by
      rw [e2, map_add, th_eq_zero.2 (dvd_mul_right _ _), add_zero, map_mul, map_pow, map_natCast]
    have h5 : th hA y = th hA (u : BdRPlusWithCoefficients p A) ^ κ * th hA ((↑u⁻¹ : BdRPlusWithCoefficients p A) ^ κ * y) := by
      rw [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    rw [h5, h4, ← hth, pow_mul]; ring
  have hp0 : 0 < ‖(p : ℂ_[p])‖ ^ (c1 * κ) := pow_pos (norm_pos_iff.2 padicComplex_prime_ne_zero) _
  have h6 : ‖(p : ℂ_[p])‖ ^ (c1 * κ) * ‖th hA y‖ ≤ ‖(p : ℂ_[p])‖ ^ (m + c1 * κ) := by
    have := congrArg norm e3
    rw [th_p, norm_smul, norm_pow, th_p] at this
    rw [this]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, norm_pow (p : ℂ_[p])]
    have h7 : ‖th hA (coeffAinfToBdRPlus p A r') ^ κ‖ ≤ 1 := by
      rw [← map_pow, ← map_pow]; exact norm_theta_integral_le_one _
    have h8 := norm_theta_integral_le_one (hA := hA) s
    calc ‖th hA (coeffAinfToBdRPlus p A r') ^ κ‖ * (‖(p : ℂ_[p])‖ ^ (m + c1 * κ) * ‖th hA (coeffAinfToBdRPlus p A s)‖)
        ≤ 1 * (‖(p : ℂ_[p])‖ ^ (m + c1 * κ) * 1) := by gcongr
      _ = ‖(p : ℂ_[p])‖ ^ (m + c1 * κ) := by ring
  rw [pow_add] at h6
  nlinarith

end
end PhiModuleTheory.T.PeriodTAssociated
end
section

open PadicHodge Ideal Filter Topology PhiModuleTheory.T.PeriodRingTopology PhiModuleTheory.T.ThetaCoordinates PhiModuleTheory.T.ThetaCoordinateSurjective PhiModuleTheory.T.QuotientBanachNorm PhiModuleTheory.T.UnitBallCompleteness
  PhiModuleTheory.T.QuotientGaloisAction PhiModuleTheory.T.PeriodTAssociated

namespace PhiModuleTheory.T.PeriodTCompleteness
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem gD_continuity (hA : Coef p A) (y : BdRPlusWithCoefficients p A) : letI := familyDeRhamRingTopology hA; Continuous fun g => gD A g y := by
  letI := familyDeRhamRingTopology hA
  refine continuous_iff_continuousAt.2 fun g => cont_gen _ g fun U hU => ?_
  obtain ⟨i, -, hi⟩ := (nhds_basis hA (gD A g y)).mem_iff.1 hU
  obtain ⟨y', ⟨H, hH, hfix⟩, hy'⟩ := G.cmp_dens A y i.1 i.2
  refine ⟨H, hH, fun k hk => hi ?_⟩
  show IsSmallInDeRham p A i.1 i.2 (gD A (g * k) y - gD A g y)
  have hf : gD A k y' = y' := hfix k hk
  have e : gD A (g * k) y - gD A g y = gD A g (gD A k (-(y' - y)) + (y' - y)) := by
    rw [gD_mul_apply, ← map_sub]; congr 1; rw [map_neg, map_sub, hf]; ring
  rw [e]
  exact adicNhd_galoisAction hA g (adicNhd_add (adicNhd_galoisAction hA k (adicNhd_neg hy')) hy')

theorem div (hA : Coef p A) (κ : ℕ) (f : Γ p → BdRPlusWithCoefficients p A) (S : Set (Γ p)) :
    letI := familyDeRhamRingTopology hA; ContinuousOn (fun g => tA p A ^ κ * f g) S →
      ContinuousOn (fun g => th hA (f g)) S := by
  letI := familyDeRhamRingTopology hA
  intro hc g hg
  obtain ⟨c, hcd⟩ := exists_norm_theta_le_of_adicNhd_t_pow_mul (hA := hA) κ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
  have := (nhds_basis hA (tA p A ^ κ * f g)).tendsto_right_iff.1 (hc g hg) (κ + 1, m + c) trivial
  filter_upwards [this] with k hk
  have hk' : IsSmallInDeRham p A (κ + 1) (m + c) (tA p A ^ κ * (f k - f g)) := by
    have : IsSmallInDeRham p A (κ + 1) (m + c) (tA p A ^ κ * f k - tA p A ^ κ * f g) := hk
    rwa [mul_sub]
  rw [dist_eq_norm, ← map_sub]
  exact (hcd _ m hk').trans_lt hm

theorem rDa_cont (hA : Coef p A) (f : Γ p → A) (S : Set (Γ p))
    (hf : ∀ g ∈ S, ∀ k : ℕ, ∀ᶠ h in 𝓝[S] g, (p : A) ^ k ∣ f h - f g) :
    letI := familyDeRhamRingTopology hA; ContinuousOn (fun g => coeffAinfToBdRPlus p A (aR p A (f g))) S := by
  letI := familyDeRhamRingTopology hA
  intro g hg
  refine (nhds_basis hA _).tendsto_right_iff.2 fun i _ => ?_
  filter_upwards [hf g hg i.2] with k hk
  obtain ⟨a, ha⟩ := hk
  show IsSmallInDeRham p A i.1 i.2 (coeffAinfToBdRPlus p A (aR p A (f k)) - coeffAinfToBdRPlus p A (aR p A (f g)))
  rw [← map_sub, ← map_sub, ha, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
  exact adicNhd_prime_pow_mul_integral _ _ _

theorem gD_fixes_rD_aR (g : Γ p) (a : A) : gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a) := by
  rw [gD_rD_eq_rD_galois, Mor.morphism_map_coeff]; rfl

theorem gD_jD_fD (g : Γ p) (a : Qp p) : gD A g (jD p A (G.fD p a)) = jD p A (G.fD p (g a)) := by
  rw [G.jσ, G.galois_algClosureToBdRPlus]

theorem th_j (hA : Coef p A) (a : Qp p) :
    th hA (jD p A (G.fD p a)) = algebraMap ℂ_[p] (Lam hA) (a : ℂ_[p]) := by
  rw [alg_def, ← G.thetaBdR_algClosureToBdRPlus a, algebraMap_theta_eq_theta_inclusion]

theorem gD_tA_eq_mul (g : Γ p) : gD A g (tA p A) = jD p A (G.fD p (epsL g)) * tA p A := by
  rw [tA, G.jσ, W.galois_tBdRPlus, map_mul]

theorem eq_zero_of_t_mul_eq_zero (hA : Coef p A) (y : BdRPlusWithCoefficients p A) (h : tA p A * y = 0) : y = 0 := by
  obtain ⟨u, hu⟩ := tA_associated_xiD (p := p) (A := A)
  refine (mem_nonZeroDivisors_iff.1 (hD hA).nzd).1 y ?_
  rw [← hu, mul_right_comm, h, zero_mul]

theorem isAdicComplete_span_period (hA : Coef p A) : IsAdicComplete (span {tA p A}) (BdRPlusWithCoefficients p A) := by
  rw [span_t]; exact (hD hA).complete

end
end PhiModuleTheory.T.PeriodTCompleteness
end
