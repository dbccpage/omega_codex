import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.SteinbergCondition
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
section

open scoped Matrix

namespace DeRhamReciprocity.F.UnipotentSeparation.RankTwoTraceIdentities
variable {F : Type*} [Field F]

theorem inv_form (M Q : Matrix (Fin 2) (Fin 2) F) (h : M * Q = 1) :
    Q = (M.det)⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  have hQ : Q = M⁻¹ := (Matrix.inv_eq_right_inv h).symm
  rw [hQ, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']

theorem det_ne (M Q : Matrix (Fin 2) (Fin 2) F) (h : M * Q = 1) : M.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem cubic (M Q X : Matrix (Fin 2) (Fin 2) F) (h : M * Q = 1) :
    M * (M * (M * X * Q) * Q) * Q - (M.trace * Q.trace - 1) • (M * (M * X * Q) * Q)
      + (M.trace * Q.trace - 1) • (M * X * Q) - X = 0 := by
  have hd := det_ne M Q h
  rw [inv_form M Q h]
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.eta_fin_two M, Matrix.eta_fin_two X]
  generalize M 0 0 = a at hd ⊢
  generalize M 0 1 = b at hd ⊢
  generalize M 1 0 = c at hd ⊢
  generalize M 1 1 = d at hd ⊢
  generalize X 0 0 = x at hd ⊢
  generalize X 0 1 = y at hd ⊢
  generalize X 1 0 = z at hd ⊢
  generalize X 1 1 = w at hd ⊢
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.zero_apply, Matrix.trace_fin_two, Fin.isValue,
      Fin.zero_eta, Fin.mk_one]  <;> generalize hδ : a * d - b * c = δ at hd ⊢ <;> field_simp <;> subst hδ <;> ring

theorem scal_four (B Bq : Matrix (Fin 2) (Fin 2) F) (h : B * Bq = 1) (h0 : B 1 0 = 0) (h1 : B 0 1 = 0)
    (h2 : B 0 0 = B 1 1) : B.trace * Bq.trace = 4 := by
  have hd := det_ne B Bq h
  rw [inv_form B Bq h]
  rw [Matrix.det_fin_two] at hd ⊢
  rw [h0, h1, h2] at hd ⊢
  simp [Matrix.trace_fin_two]
  have : B 1 1 ≠ 0 := by intro z; apply hd; rw [z]; ring
  field_simp
  rw [h2]; ring

theorem comm_of_fix (B Bq Y : Matrix (Fin 2) (Fin 2) F) (h : B * Bq = 1) (hY : B * Y * Bq = Y) : B * Y = Y * B := by
  have h' : Bq * B = 1 := mul_eq_one_comm.mp h
  calc B * Y = B * Y * (Bq * B) := by rw [h', Matrix.mul_one]
    _ = (B * Y * Bq) * B := by simp only [Matrix.mul_assoc]
    _ = Y * B := by rw [hY]

theorem ent_a (M X : Matrix (Fin 2) (Fin 2) F) (hc : M * X = X * M) (h00 : X 0 0 = 0) (h11 : X 1 1 = 0)
    (hX : X ≠ 0) : M 0 0 = M 1 1 := by
  have e1 := congrFun (congrFun hc 0) 1
  have e2 := congrFun (congrFun hc 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11] at e1 e2
  by_cases ha : X 0 1 = 0
  · have hb : X 1 0 ≠ 0 := by
      intro hb; apply hX; ext i j; fin_cases i <;> fin_cases j <;> simp [*]
    apply mul_left_cancel₀ hb
    first | linear_combination e2 | linear_combination -e2
  · apply mul_left_cancel₀ ha
    first | linear_combination e1 | linear_combination -e1

theorem ent_b (M X : Matrix (Fin 2) (Fin 2) F) (hc : M * X = X * M) (h10 : X 1 0 = 0) (h11 : X 1 1 = 0)
    (hX : X ≠ 0) : M 1 0 = 0 := by
  have e1 := congrFun (congrFun hc 1) 0
  have e2 := congrFun (congrFun hc 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11] at e1 e2
  by_cases ha : X 0 0 = 0
  · have hb : X 0 1 ≠ 0 := by
      intro hb; apply hX; ext i j; fin_cases i <;> fin_cases j <;> simp [*]
    rcases e2 with e2 | e2
    · exact e2
    · exact absurd e2 hb
  · rcases e1 with e1 | e1
    · exact e1
    · exact absurd e1 ha

theorem ent_c (M X : Matrix (Fin 2) (Fin 2) F) (hc : M * X = X * M) (h00 : X 0 0 = 0) (h01 : X 0 1 = 0)
    (hX : X ≠ 0) : M 0 1 = 0 := by
  have e1 := congrFun (congrFun hc 0) 0
  have e2 := congrFun (congrFun hc 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01] at e1 e2
  by_cases ha : X 1 0 = 0
  · have hb : X 1 1 ≠ 0 := by
      intro hb; apply hX; ext i j; fin_cases i <;> fin_cases j <;> simp [*]
    rcases e2 with e2 | e2
    · exact e2
    · exact absurd e2 hb
  · rcases e1 with e1 | e1
    · exact e1
    · exact absurd e1 ha

theorem meet (V : Submodule F (Matrix (Fin 2) (Fin 2) F)) (hV : 3 ≤ Module.finrank F V) (i j k l : Fin 2) :
    ∃ X ∈ V, X ≠ 0 ∧ X i j = 0 ∧ X k l = 0 := by
  let φ : V →ₗ[F] (Fin 2 → F) :=
    { toFun := fun X => ![X.1 i j, X.1 k l]
      map_add' := fun X Y => by ext m; fin_cases m <;> simp
      map_smul' := fun c X => by ext m; fin_cases m <;> simp }
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank F (LinearMap.range φ) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have h3 : LinearMap.ker φ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h1
    omega
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  refine ⟨X.1, X.2, fun h => hX0 (Subtype.ext h), ?_, ?_⟩
  · have := congrFun (LinearMap.mem_ker.mp hX) 0
    simpa [φ] using this
  · have := congrFun (LinearMap.mem_ker.mp hX) 1
    simpa [φ] using this

theorem scal_of_big (M : Matrix (Fin 2) (Fin 2) F) (V : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (hV : 3 ≤ Module.finrank F V) (hc : ∀ X ∈ V, M * X = X * M) : M 1 0 = 0 ∧ M 0 1 = 0 ∧ M 0 0 = M 1 1 := by
  obtain ⟨X, hX, h0, ha, hb⟩ := meet V hV 1 0 1 1
  obtain ⟨Y, hY, h0', ha', hb'⟩ := meet V hV 0 0 0 1
  obtain ⟨Z, hZ, h0'', ha'', hb''⟩ := meet V hV 0 0 1 1
  exact ⟨ent_b M X (hc X hX) ha hb h0, ent_c M Y (hc Y hY) ha' hb' h0', ent_a M Z (hc Z hZ) ha'' hb'' h0''⟩

theorem scal_of_comm (B : Matrix (Fin 2) (Fin 2) F) (h1 : B * !![0, 1; 0, 0] = !![0, 1; 0, 0] * B)
    (h2 : B * !![0, 0; 1, 0] = !![0, 0; 1, 0] * B) : B 1 0 = 0 ∧ B 0 1 = 0 ∧ B 0 0 = B 1 1 := by
  have a1 := congrFun (congrFun h1 1) 1
  have a2 := congrFun (congrFun h1 0) 1
  have a3 := congrFun (congrFun h2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
  refine ⟨a1, ?_, ?_⟩
  · first | linear_combination a3 | linear_combination -a3
  · first | linear_combination a2 | linear_combination -a2

theorem nil_tr (N : Matrix (Fin 2) (Fin 2) F) (h : N * N = 0) : N.trace = 0 := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e00 e01 e10 e11
  rw [Matrix.trace_fin_two]
  by_cases hb : N 0 1 = 0
  · by_cases hc : N 1 0 = 0
    · have a0 : N 0 0 * N 0 0 = 0 := by linear_combination e00 - N 1 0 * hb
      have a1 : N 1 1 * N 1 1 = 0 := by linear_combination e11 - N 0 1 * hc
      rw [mul_self_eq_zero.mp a0, mul_self_eq_zero.mp a1, add_zero]
    · have : N 1 0 * (N 0 0 + N 1 1) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_left hc
  · have : N 0 1 * (N 0 0 + N 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_left hb

theorem adj_tr (P Q N : Matrix (Fin 2) (Fin 2) F) (h : P * Q = 1) (htN : N.trace = 0) :
    (N * Q).trace * P.det = -(P * N).trace := by
  have hd := det_ne P Q h
  rw [inv_form P Q h]
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two] at htN
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Fin.isValue]
  generalize hδ : P 0 0 * P 1 1 - P 0 1 * P 1 0 = δ at hd ⊢
  field_simp
  first | linear_combination (P 0 0 + P 1 1) * htN | linear_combination -(P 0 0 + P 1 1) * htN

theorem key_trace_mul_eq_zero [CharZero F] (P Q N : Matrix (Fin 2) (Fin 2) F) (h : P * Q = 1) (hN : N * N = 0)
    (e1 : (P * (1 + N)).trace * ((1 - N) * Q).trace = P.trace * Q.trace)
    (e2 : (P * ((1 + N) * (1 + N))).trace * ((1 - N) * (1 - N) * Q).trace = P.trace * Q.trace) :
    (P * N).trace = 0 := by
  have htN := nil_tr N hN
  have hU : (1 + N) * (1 + N) = 1 + N + N := by
    simp only [add_mul, mul_add, one_mul, mul_one, hN, add_zero]
  have hUi : (1 - N) * (1 - N) = 1 - N - N := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hN, sub_zero]
  rw [hU, hUi] at e2
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_add, Matrix.trace_sub] at e1 e2
  have hab : (2 : F) * ((P * N).trace * (N * Q).trace) = 0 := by linear_combination 2 * e1 - e2
  have hab' : (P * N).trace * (N * Q).trace = 0 :=
    (mul_eq_zero.mp hab).resolve_left two_ne_zero
  have hbd := adj_tr P Q N h htN
  have : (P * N).trace * (P * N).trace = 0 := by linear_combination (-P.det) * hab' + (P * N).trace * hbd
  exact mul_self_eq_zero.mp this

theorem pair_ne [CharZero F] (N : Matrix (Fin 2) (Fin 2) F) (hN : N ≠ 0) (htN : N.trace = 0) :
    ∃ X : Matrix (Fin 2) (Fin 2) F, X.trace = 0 ∧ (N * X).trace ≠ 0 := by
  rw [Matrix.trace_fin_two] at htN
  by_cases h1 : N 0 1 = 0
  · by_cases h2 : N 1 0 = 0
    · refine ⟨!![1, 0; 0, -1], by simp [Matrix.trace_fin_two], ?_⟩
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      intro h3
      apply hN
      have h4' : 2 * N 1 1 = 0 := by linear_combination htN - h3
      have h4 : N 1 1 = 0 := (mul_eq_zero.mp h4').resolve_left two_ne_zero
      have h5 : N 0 0 = 0 := by linear_combination htN - h4
      ext i j; fin_cases i <;> fin_cases j <;> simp [*]
    · refine ⟨!![0, 1; 0, 0], by simp [Matrix.trace_fin_two], ?_⟩
      simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h2
  · refine ⟨!![0, 0; 1, 0], by simp [Matrix.trace_fin_two], ?_⟩
    simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h1

end DeRhamReciprocity.F.UnipotentSeparation.RankTwoTraceIdentities
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation.RankTwoSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem hom_one {M : Type} [Group M] {S : Subgroup G} {r : G → M} (h : IsHom S r) : r 1 = 1 := by
  have := h 1 S.one_mem 1 S.one_mem
  rw [one_mul] at this
  exact mul_eq_left.mp this.symm

theorem hom_inv {M : Type} [Group M] {S : Subgroup G} {r : G → M} (h : IsHom S r) {g : G} (hg : g ∈ S) :
    r g⁻¹ = (r g)⁻¹ := by
  have := h g⁻¹ (S.inv_mem hg) g hg
  rw [inv_mul_cancel, hom_one h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem gen_hom {p : ℕ} [Fact p.Prime] {S : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom S r) : IsHom S (gen r) := by
  intro a ha b hb
  simp only [gen, h a ha b hb, map_mul]

theorem gen_one {p : ℕ} [Fact p.Prime] {r : Rep 2 (Ol p)} {u : G} (h : r u = 1) : gen r u = 1 := by
  simp only [gen, h, map_one]

theorem inv_val {R : Type*} [CommRing R] (U : GL (Fin 2) R) (N : Matrix (Fin 2) (Fin 2) R)
    (hU : U.val = 1 + N) (hN : N * N = 0) : (U⁻¹).val = 1 - N := by
  have h1 : U.val * (1 - N) = 1 := by
    rw [hU, add_mul, mul_sub, mul_sub, hN]; simp
  calc (U⁻¹).val = (U⁻¹).val * (U.val * (1 - N)) := by rw [h1, mul_one]
    _ = ((U⁻¹ * U : GL (Fin 2) R)).val * (1 - N) := by rw [Units.val_mul, mul_assoc]
    _ = 1 - N := by rw [inv_mul_cancel, Units.val_one, one_mul]

theorem unipotentSeparates_main : UnipotentSeparates := by
  intro p _ S E A u hu hE hA hIrr hne hsq hAu
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  set N : Matrix (Fin 2) (Fin 2) (Ql p) := (gen E u).val - 1 with hNdef
  have hN0 : N ≠ 0 := sub_ne_zero.mpr hne
  have hNN : N * N = 0 := by rw [← pow_two]; exact hsq
  have htN := RankTwoTraceIdentities.nil_tr N hNN
  have hgE := gen_hom hE
  have hgA := gen_hom hA
  have hUv : (gen E u).val = 1 + N := by rw [hNdef]; abel
  have hUi : ((gen E u)⁻¹).val = 1 - N := inv_val _ N hUv hNN
  have hAu' : gen A u = 1 := gen_one hAu
  have tauE : ∀ g ∈ S, tau E g = (gen E g).val.trace * ((gen E g)⁻¹).val.trace := by
    intro g hg; simp only [tau, hom_inv hgE hg]
  have tauA1 : ∀ g ∈ S, tau A (g * u) = tau A g := by
    intro g hg
    have hgu : g * u ∈ S := S.mul_mem hg hu
    simp only [tau, hom_inv hgA hgu, hom_inv hgA hg, hgA g hg u hu, hAu', mul_one]
  have key : ∀ g ∈ S, ((gen E g).val * N).trace = 0 := by
    intro g hg
    have hgu : g * u ∈ S := S.mul_mem hg hu
    have hguu : g * (u * u) ∈ S := S.mul_mem hg (S.mul_mem hu hu)
    have tauA2 : tau A (g * (u * u)) = tau A g := by
      rw [← mul_assoc, tauA1 _ hgu, tauA1 _ hg]
    refine RankTwoTraceIdentities.key_trace_mul_eq_zero _ ((gen E g)⁻¹).val N (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hNN ?_ ?_
    · have e := (hall (g * u) hgu).trans ((tauA1 g hg).trans (hall g hg).symm)
      rw [tauE _ hgu, tauE _ hg, hgE g hg u hu, mul_inv_rev, Units.val_mul, Units.val_mul, hUv, hUi] at e
      exact e
    · have e := (hall _ hguu).trans (tauA2.trans (hall g hg).symm)
      rw [tauE _ hguu, tauE _ hg, hgE g hg _ (S.mul_mem hu hu), hgE u hu u hu, mul_inv_rev, mul_inv_rev,
        Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, hUv, hUi] at e
      exact e
  let W : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p)) :=
    { carrier := {X | X.trace = 0 ∧ ∀ g ∈ S, ((gen E g).val * X).trace = 0}
      add_mem' := fun {X Y} hX hY => ⟨by rw [Matrix.trace_add, hX.1, hY.1, add_zero],
        fun g hg => by rw [Matrix.mul_add, Matrix.trace_add, hX.2 g hg, hY.2 g hg, add_zero]⟩
      zero_mem' := ⟨Matrix.trace_zero _ _, fun g _ => by rw [Matrix.mul_zero, Matrix.trace_zero]⟩
      smul_mem' := fun c X hX => ⟨by rw [Matrix.trace_smul, hX.1, smul_zero],
        fun g hg => by rw [Matrix.mul_smul, Matrix.trace_smul, hX.2 g hg, smul_zero]⟩ }
  have hNW : N ∈ W := ⟨htN, key⟩
  have hstab : ∀ g ∈ S, ∀ X ∈ W, (gen E g).val * X * (gen E g)⁻¹.val ∈ W := by
    intro g hg X hX
    have hQP : (gen E g)⁻¹.val * (gen E g).val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    refine ⟨?_, fun h hh => ?_⟩
    · rw [Matrix.trace_mul_cycle, hQP, Matrix.one_mul]; exact hX.1
    · have hc : (gen E g)⁻¹.val * (gen E h).val * (gen E g).val = (gen E (g⁻¹ * h * g)).val := by
        rw [hgE _ (S.mul_mem (S.inv_mem hg) hh) g hg, hgE _ (S.inv_mem hg) h hh, hom_inv hgE hg]
        simp only [Units.val_mul]
      have := hX.2 _ (S.mul_mem (S.mul_mem (S.inv_mem hg) hh) hg)
      rw [← hc] at this
      rw [show (gen E h).val * ((gen E g).val * X * (gen E g)⁻¹.val)
          = ((gen E h).val * (gen E g).val * X) * (gen E g)⁻¹.val by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show (gen E g)⁻¹.val * ((gen E h).val * (gen E g).val * X)
          = ((gen E g)⁻¹.val * (gen E h).val * (gen E g).val) * X by simp only [Matrix.mul_assoc]]
      exact this
  rcases hIrr W (fun X hX => hX.1) hstab with hb | hall'
  · apply hN0
    have : N ∈ (⊥ : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p))) := hb ▸ hNW
    simpa using this
  · obtain ⟨X, hX0, hNX⟩ := RankTwoTraceIdentities.pair_ne N hN0 htN
    have := (hall' X hX0).2 u hu
    rw [hUv, Matrix.add_mul, Matrix.trace_add, Matrix.one_mul, hX0, zero_add] at this
    exact hNX this

end DeRhamReciprocity.F.UnipotentSeparation.RankTwoSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation.RankTwoAdjointQuotient
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F RankTwoSeparation

variable {F : Type*} [Field F]

theorem three_le (V : Submodule F (Matrix (Fin 2) (Fin 2) F)) (hV : ∀ X, X.trace = 0 ↔ X ∈ V) :
    3 ≤ Module.finrank F V := by
  have hk : V = LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F) := by
    ext X; rw [← hV X]; rfl
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) F F)
  have h2 : Module.finrank F (LinearMap.range (Matrix.traceLinearMap (Fin 2) F F)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (Matrix.traceLinearMap (Fin 2) F F))
    simpa using this
  rw [Module.finrank_matrix] at h1
  simp only [Fintype.card_fin, Module.finrank_self] at h1
  rw [hk]
  omega

theorem core (M Q B Bq : Matrix (Fin 2) (Fin 2) F) (hMQ : M * Q = 1) (hBB : B * Bq = 1)
    (W : Submodule F (Matrix (Fin 2) (Fin 2) F)) (f : W →ₗ[F] Matrix (Fin 2) (Fin 2) F)
    (hrange : ∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f)
    (heq : ∀ X : W, ∃ h : M * X.1 * Q ∈ W, f ⟨_, h⟩ = B * f X * Bq) :
    M.trace * Q.trace = B.trace * Bq.trace := by
  by_contra hne
  let T : W →ₗ[F] W :=
    { toFun := fun X => ⟨M * X.1 * Q, (heq X).1⟩
      map_add' := fun X Y => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  have hT : ∀ X, (T X).1 = M * X.1 * Q := fun X => rfl
  have hfT : ∀ X, f (T X) = B * f X * Bq := fun X => (heq X).2
  have step : ∀ Y, Y.trace = 0 → B * Y * Bq = Y := by
    intro Y hY
    obtain ⟨X, rfl⟩ := (hrange Y).mp hY
    have h0 : T (T (T X)) - (M.trace * Q.trace - 1) • T (T X) + (M.trace * Q.trace - 1) • T X - X = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, hT, Submodule.coe_zero]
      exact RankTwoTraceIdentities.cubic M Q X.1 hMQ
    have h1 := congrArg f h0
    simp only [map_sub, map_add, map_smul, hfT, map_zero] at h1
    have h2 := RankTwoTraceIdentities.cubic B Bq (f X) hBB
    have h3 : (B.trace * Bq.trace - M.trace * Q.trace) • (B * (B * f X * Bq) * Bq - B * f X * Bq) = 0 := by
      rw [smul_sub]
      have := congrArg₂ (· - ·) h1 h2
      simp only [sub_zero] at this
      rw [← this]
      simp only [sub_smul]
      abel
    have h4 : B * (B * f X * Bq) * Bq = B * f X * Bq :=
      sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
    have hBq : Bq * B = 1 := mul_eq_one_comm.mp hBB
    calc B * f X * Bq = Bq * (B * (B * f X * Bq) * Bq) * B := by
          simp only [← Matrix.mul_assoc, hBq, Matrix.one_mul]; simp only [Matrix.mul_assoc, hBq, Matrix.mul_one]
      _ = Bq * (B * f X * Bq) * B := by rw [h4]
      _ = f X := by
          simp only [← Matrix.mul_assoc, hBq, Matrix.one_mul]; simp only [Matrix.mul_assoc, hBq, Matrix.mul_one]
  have hB4 : B.trace * Bq.trace = 4 := by
    have e1 := RankTwoTraceIdentities.comm_of_fix B Bq _ hBB (step !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two]))
    have e2 := RankTwoTraceIdentities.comm_of_fix B Bq _ hBB (step !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two]))
    obtain ⟨a, b, c⟩ := RankTwoTraceIdentities.scal_of_comm B e1 e2
    exact RankTwoTraceIdentities.scal_four B Bq hBB a b c
  let D : W →ₗ[F] W := T - LinearMap.id
  have hD : LinearMap.range D ≤ LinearMap.ker f := by
    rintro _ ⟨X, rfl⟩
    rw [LinearMap.mem_ker]
    have hX : (f X).trace = 0 := (hrange _).mpr ⟨X, rfl⟩
    simp only [D, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hfT, step _ hX, sub_self]
  have k1 := LinearMap.finrank_range_add_finrank_ker D
  have k2 := LinearMap.finrank_range_add_finrank_ker f
  have k3 := Submodule.finrank_mono hD
  have k4 := three_le _ hrange
  let V := (LinearMap.ker D).map W.subtype
  have hV : 3 ≤ Module.finrank F V := by
    rw [Submodule.finrank_map_subtype_eq]; omega
  have hc : ∀ X ∈ V, M * X = X * M := by
    rintro _ ⟨X, hX, rfl⟩
    have : T X - X = 0 := hX
    have h' : M * X.1 * Q = X.1 := by
      rw [← hT]; exact congrArg Subtype.val (sub_eq_zero.mp this)
    exact RankTwoTraceIdentities.comm_of_fix M Q X.1 hMQ h'
  obtain ⟨a, b, c⟩ := RankTwoTraceIdentities.scal_of_big M V hV hc
  exact hne ((RankTwoTraceIdentities.scal_four M Q hMQ a b c).trans hB4.symm)

end DeRhamReciprocity.F.UnipotentSeparation.RankTwoAdjointQuotient
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem adjointQuotientTrace_holds : AdjointQuotientTrace := by
  intro p _ K S A ρ hA hρ hq g hg
  obtain ⟨W, f, -, hrange, heq⟩ := hq
  have hgA := RankTwoSeparation.gen_hom hA
  have hgρ := RankTwoSeparation.gen_hom hρ
  simp only [tau, RankTwoSeparation.hom_inv hgA hg, RankTwoSeparation.hom_inv hgρ hg]
  exact (RankTwoAdjointQuotient.core (gen ρ g).val ((gen ρ g)⁻¹).val (gen A g).val ((gen A g)⁻¹).val
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) W f hrange (heq g hg)).symm

theorem unipotentSeparates_holds : UnipotentSeparates := RankTwoSeparation.unipotentSeparates_main

end DeRhamReciprocity.F.UnipotentSeparation

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def EvF (K : Fld) (P : Ideal Zb) (Q : Fld → G → Prop) : Prop := ∃ N : Fld, K ≤ N ∧ FiniteDimensional ℚ N ∧
  ∀ N' : Fld, N ≤ N' → FiniteDimensional ℚ N' → ∀ φ, IsFrob N' P φ → Q N' φ

def RankTwoPurityPremises {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (r : Rep 2 (Ol p))
    (π : Cusp K (Fin 2)) (P : Ideal Zb) : Prop :=
  Fd K ∧ Aut K ι 1 μ r π ∧ Irr (Gal K) (gen r) ∧ IsSymmetricallyPolarised K 1 r ∧ P.IsMaximal ∧ (p : Zb) ∉ P

def DeterminantPureWeightTwo : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (r : Rep 2 (Ol p))
  (π : Cusp K (Fin 2)) (P : Ideal Zb), RankTwoPurityPremises ι K μ r π P →
    EvF K P fun N φ => ‖ι (gen r φ).val.det‖ = ((GaloisComparison.qq N P : ℕ) : ℝ)⁻¹

def SphericalFrobeniusEigenvaluesNormEq : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (r : Rep 2 (Ol p))
  (π : Cusp K (Fin 2)) (P : Ideal Zb), RankTwoPurityPremises ι K μ r π P → Sph π P →
    EvF K P fun _ φ => ∀ α β, (gen r φ).val.charpoly.IsRoot α → (gen r φ).val.charpoly.IsRoot β → ‖ι α‖ = ‖ι β‖

def InfiniteInertiaFrobeniusEigenvalues : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (r : Rep 2 (Ol p))
  (π : Cusp K (Fin 2)) (P : Ideal Zb), RankTwoPurityPremises ι K μ r π P → InertiaImageInfinite K P r →
    EvF K P fun N φ => ∃ γ : Ql p, (gen r φ).val.charpoly = (X - C γ) * (X - C ((GaloisComparison.qq N P : Ql p) * γ))

end DeRhamReciprocity.F.DeterminantWeightTameSpherical
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.RankTwoSphericalPurity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.DeterminantWeightTameSpherical

lemma root_two {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) (α : F) (h : M.charpoly.IsRoot α) :
    M.charpoly.IsRoot (M.trace - α) ∧ α * (M.trace - α) = M.det := by
  rw [Matrix.charpoly_fin_two] at h ⊢
  simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h ⊢
  exact ⟨by linear_combination h, by linear_combination -h⟩

lemma det_two {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) (γ b : F)
    (h : M.charpoly = (X - C γ) * (X - C b)) : M.det = γ * b := by
  have e := congrArg (fun f : F[X] => f.coeff 0) h
  rw [Matrix.charpoly_fin_two] at e
  simp [coeff_X, coeff_C, mul_coeff_zero] at e
  linear_combination e

lemma root_of {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) (γ b α : F)
    (h : M.charpoly = (X - C γ) * (X - C b)) (hα : M.charpoly.IsRoot α) : α = γ ∨ α = b := by
  rw [h] at hα
  simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hα
  exact hα

lemma norm_nat {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : ℕ) : ‖ι (q : Ql p)‖ = (q : ℝ) := by
  simp

lemma exists_field_frobenius_and_of_evF {K : Fld} {P : Ideal Zb} {Q R : Fld → G → Prop} (h₁ : EvF K P Q) (h₂ : EvF K P R) :
    ∃ N : Fld, K ≤ N ∧ FiniteDimensional ℚ N ∧ ∀ φ, IsFrob N P φ → Q N φ ∧ R N φ := by
  obtain ⟨N₁, k₁, f₁, g₁⟩ := h₁
  obtain ⟨N₂, k₂, f₂, g₂⟩ := h₂
  exact ⟨N₁ ⊔ N₂, k₁.trans le_sup_left, inferInstance, fun φ hφ =>
    ⟨g₁ _ le_sup_left inferInstance φ hφ, g₂ _ le_sup_right inferInstance φ hφ⟩⟩

lemma purity_sph (D : DeterminantPureWeightTwo) (S : SphericalFrobeniusEigenvaluesNormEq) {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] {μ : HodgeTateWeightFamily p}
    {r : Rep 2 (Ol p)} {π : Cusp K (Fin 2)} {P : Ideal Zb} (hP : RankTwoPurityPremises ι K μ r π P) (hs : Sph π P) :
    IsPureOfWeightAt ι K P r 1 := by
  obtain ⟨N, kN, fN, h⟩ := exists_field_frobenius_and_of_evF (D p ι K μ r π P hP) (S p ι K μ r π P hP hs)
  refine ⟨N, kN, fN, fun φ hφ α hα => ⟨0, by simp, ?_, fun _ => rfl⟩⟩
  obtain ⟨hd, he⟩ := h φ hφ
  obtain ⟨hβ, hm⟩ := root_two _ α hα
  have e1 := he α _ hα hβ
  have e2 : ‖ι α‖ * ‖ι ((gen r φ).val.trace - α)‖ = ((GaloisComparison.qq N P : ℕ) : ℝ)⁻¹ := by
    rw [← norm_mul, ← map_mul, hm, hd]
  rw [← e1] at e2
  have e3 : ((((0 : ℤ) - 1 : ℤ)) : ℝ) = -1 := by norm_num
  rw [e3, Real.rpow_neg_one, sq, e2]

lemma purity_nz (D : DeterminantPureWeightTwo) (T : InfiniteInertiaFrobeniusEigenvalues) {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] {μ : HodgeTateWeightFamily p}
    {r : Rep 2 (Ol p)} {π : Cusp K (Fin 2)} {P : Ideal Zb} (hP : RankTwoPurityPremises ι K μ r π P) (hn : InertiaImageInfinite K P r) :
    IsPureOfWeightAt ι K P r 1 := by
  obtain ⟨N, kN, fN, h⟩ := exists_field_frobenius_and_of_evF (D p ι K μ r π P hP) (T p ι K μ r π P hP hn)
  refine ⟨N, kN, fN, fun φ hφ α hα => ?_⟩
  obtain ⟨hd, γ, hc⟩ := h φ hφ
  have hdet := det_two _ _ _ hc
  have hne : (gen r φ).val.det ≠ 0 := (Matrix.isUnits_det_units (gen r φ)).ne_zero
  have hq0 : ((GaloisComparison.qq N P : ℕ) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, inv_zero, norm_eq_zero, map_eq_zero] at hd
    exact hne hd
  have hg : ‖ι γ‖ ^ 2 * (GaloisComparison.qq N P : ℝ) = ((GaloisComparison.qq N P : ℕ) : ℝ)⁻¹ := by
    rw [← hd, hdet, map_mul, map_mul, norm_mul, norm_mul, norm_nat]; ring
  field_simp at hg
  rcases root_of _ _ _ _ hc hα with rfl | rfl
  · refine ⟨-1, by norm_num, ?_, fun h' => absurd hn h'⟩
    have e3 : ((((-1 : ℤ) - 1 : ℤ)) : ℝ) = -2 := by norm_num
    rw [e3, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
    field_simp
    linear_combination hg
  · refine ⟨1, by norm_num, ?_, fun h' => absurd hn h'⟩
    have e3 : ((((1 : ℤ) - 1 : ℤ)) : ℝ) = 0 := by norm_num
    rw [e3, Real.rpow_zero, map_mul, norm_mul, norm_nat, mul_pow]
    linear_combination hg

end DeRhamReciprocity.F.RankTwoSphericalPurity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.ResidualRamificationStatements.SphericalPurity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.DeterminantWeightTameSpherical DeRhamReciprocity.F.RankTwoSphericalPurity

lemma purity_sph (S : SphericalFrobeniusEigenvaluesNormEq) {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] {μ : HodgeTateWeightFamily p}
    {r : Rep 2 (Ol p)} {π : Cusp K (Fin 2)} {P : Ideal Zb} (hP : RankTwoPurityPremises ι K μ r π P)
    (hd : EvF K P fun N φ => ‖ι (gen r φ).val.det‖ = ((GaloisComparison.qq N P : ℕ) : ℝ)⁻¹) (hs : Sph π P) :
    IsPureOfWeightAt ι K P r 1 := by
  obtain ⟨N, kN, fN, h⟩ := exists_field_frobenius_and_of_evF hd (S p ι K μ r π P hP hs)
  refine ⟨N, kN, fN, fun φ hφ α hα => ⟨0, by simp, ?_, fun _ => rfl⟩⟩
  obtain ⟨hd, he⟩ := h φ hφ
  obtain ⟨hβ, hm⟩ := root_two _ α hα
  have e1 := he α _ hα hβ
  have e2 : ‖ι α‖ * ‖ι ((gen r φ).val.trace - α)‖ = ((GaloisComparison.qq N P : ℕ) : ℝ)⁻¹ := by
    rw [← norm_mul, ← map_mul, hm, hd]
  rw [← e1] at e2
  have e3 : ((((0 : ℤ) - 1 : ℤ)) : ℝ) = -1 := by norm_num
  rw [e3, Real.rpow_neg_one, sq, e2]

lemma purity_nz (T : InfiniteInertiaFrobeniusEigenvalues) {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] {μ : HodgeTateWeightFamily p}
    {r : Rep 2 (Ol p)} {π : Cusp K (Fin 2)} {P : Ideal Zb} (hP : RankTwoPurityPremises ι K μ r π P)
    (hd : EvF K P fun N φ => ‖ι (gen r φ).val.det‖ = ((GaloisComparison.qq N P : ℕ) : ℝ)⁻¹) (hn : InertiaImageInfinite K P r) :
    IsPureOfWeightAt ι K P r 1 := by
  obtain ⟨N, kN, fN, h⟩ := exists_field_frobenius_and_of_evF hd (T p ι K μ r π P hP hn)
  refine ⟨N, kN, fN, fun φ hφ α hα => ?_⟩
  obtain ⟨hd, γ, hc⟩ := h φ hφ
  have hdet := det_two _ _ _ hc
  have hne : (gen r φ).val.det ≠ 0 := (Matrix.isUnits_det_units (gen r φ)).ne_zero
  have hq0 : ((GaloisComparison.qq N P : ℕ) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, inv_zero, norm_eq_zero, map_eq_zero] at hd
    exact hne hd
  have hg : ‖ι γ‖ ^ 2 * (GaloisComparison.qq N P : ℝ) = ((GaloisComparison.qq N P : ℕ) : ℝ)⁻¹ := by
    rw [← hd, hdet, map_mul, map_mul, norm_mul, norm_mul, norm_nat]; ring
  field_simp at hg
  rcases root_of _ _ _ _ hc hα with rfl | rfl
  · refine ⟨-1, by norm_num, ?_, fun h' => absurd hn h'⟩
    have e3 : ((((-1 : ℤ) - 1 : ℤ)) : ℝ) = -2 := by norm_num
    rw [e3, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
    field_simp
    linear_combination hg
  · refine ⟨1, by norm_num, ?_, fun h' => absurd hn h'⟩
    have e3 : ((((1 : ℤ) - 1 : ℤ)) : ℝ) = 0 := by norm_num
    rw [e3, Real.rpow_zero, map_mul, norm_mul, norm_nat, mul_pow]
    linear_combination hg

end DeRhamReciprocity.F.ResidualRamificationStatements.SphericalPurity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.TameQuadraticCoefficients
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.DeterminantWeightTameSpherical

lemma quad_eq {F : Type*} [Field F] (a b : F) : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  simp only [C_add, C_mul]; ring

lemma coeffs {F : Type*} [Field F] {s t s' t' : F} (h : X ^ 2 - C s * X + C t = X ^ 2 - C s' * X + C t') :
    s = s' ∧ t = t' := by
  have h0 := congrArg (fun f : F[X] => f.coeff 0) h
  have h1 := congrArg (fun f : F[X] => f.coeff 1) h
  simp [coeff_X, coeff_C] at h0 h1
  exact ⟨h1, h0⟩

lemma charpoly_inv_fin_two {F : Type*} [Field F] (Φ : GL (Fin 2) F) (a b : F)
    (h : (Φ⁻¹ : GL (Fin 2) F).val.charpoly = (X - C a) * (X - C b)) :
    Φ.val.charpoly = (X - C a⁻¹) * (X - C b⁻¹) := by
  have hd : Φ.val.det ≠ 0 := (Matrix.isUnits_det_units Φ).ne_zero
  rw [Matrix.charpoly_fin_two, quad_eq] at h
  obtain ⟨h1, h0⟩ := coeffs h
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two] at h1 h0
  rw [Matrix.trace_fin_two] at h1
  rw [Matrix.det_fin_two] at h0 hd
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.det_fin_two, smul_eq_mul,
    Ring.inverse_eq_inv'] at h1 h0
  field_simp at h0 h1
  have ha : a ≠ 0 := by rintro rfl; simp at h0
  have hb : b ≠ 0 := by rintro rfl; simp at h0
  have e0 : Φ.val 0 0 * Φ.val 1 1 - Φ.val 0 1 * Φ.val 1 0 = a⁻¹ * b⁻¹ := by
    rw [← mul_inv]; exact eq_inv_of_mul_eq_one_left (by linear_combination -h0)
  have e1 : Φ.val 0 0 + Φ.val 1 1 = a⁻¹ + b⁻¹ := by
    calc Φ.val 0 0 + Φ.val 1 1 = (Φ.val 0 0 * Φ.val 1 1 - Φ.val 0 1 * Φ.val 1 0) * (a + b) := by
          linear_combination h1
      _ = a⁻¹ + b⁻¹ := by rw [e0]; field_simp; ring
  rw [Matrix.charpoly_fin_two, quad_eq, Matrix.trace_fin_two, Matrix.det_fin_two, e1, e0]

lemma rep_mono {p : ℕ} [Fact p.Prime] {H H' : Subgroup G} (h : H' ≤ H) {r : Rep 2 (Ol p)} (hr : IsRep H r) :
    IsRep H' r :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono fun _ hx => h hx⟩

lemma gen_ne {p : ℕ} [Fact p.Prime] {r : Rep 2 (Ol p)} {g : G} (h : r g ≠ 1) : (gen r g).val - 1 ≠ 0 := by
  intro e
  apply h
  ext i j
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Ql p) => M i j) (sub_eq_zero.1 e)
  simp only [gen, Matrix.GeneralLinearGroup.map_apply] at this
  by_cases hij : i = j
  · subst hij; simpa using this
  · simpa [hij, Matrix.one_apply] using this

theorem infiniteInertiaFrobeniusEigenvalues_of (J : JTa) : InfiniteInertiaFrobeniusEigenvalues := by
  intro p _ ι K _ μ r π P hP hn
  obtain ⟨hK, hA, -, -, hM, hp⟩ := hP
  have fK : FiniteDimensional ℚ K := inferInstance
  have hR : IsRep (Gal K) r := hA.att.1
  obtain ⟨β, hJ⟩ := (J p).1 2 K P r fK hM hp (rep_mono inf_le_right hR)
  obtain ⟨N₀, f₀, hU⟩ := hJ.1 hn
  obtain ⟨N₁, f₁, hN₁⟩ := GaloisComparison.loc_ker hR
  refine ⟨K ⊔ N₀ ⊔ N₁, le_sup_left.trans le_sup_left, inferInstance, fun N' hN' fN' φ hφ => ?_⟩
  have hKN : K ≤ N' := (le_sup_left.trans le_sup_left).trans hN'
  have h0 : N₀ ≤ N' := (le_sup_right.trans le_sup_left).trans hN'
  have h1 : N₁ ≤ N' := le_sup_right.trans hN'
  obtain ⟨τ, ⟨⟨hτI, hτK⟩, hτN⟩, hτ1⟩ := hn N' fN'
  have hnil : IsNilpotent ((gen r τ).val - 1) := by
    rcases hU τ ⟨⟨hτI, hτK⟩, Gal_anti h0 hτN⟩ with h | h
    · exact absurd h hτ1
    · exact h.1
  have hRl : IsRep (loc N' P) r := rep_mono (inf_le_right.trans (Gal_anti hKN)) hR
  have hred : ∀ g ∈ loc N' P, red r g = 1 := fun g hg => hN₁ g (Gal_anti hKN hg.2) (Gal_anti h1 hg.2)
  have tr := LocalLiftingRing.B.tameRel fN' hM hp hφ hRl hred ⟨hτI, hτN⟩
  have h3 : (gen r φ).val * (gen r τ).val = (gen r τ).val ^ GaloisComparison.qq N' P * (gen r φ).val := by
    simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val tr
  have hq := GaloisComparison.two_le_residueCard₄ fN' hM
  obtain ⟨a, ha⟩ := LocalLiftingRing.st_charpoly hq (gen r φ) hnil (by simpa using gen_ne hτ1) h3
  rw [Fin.prod_univ_two] at ha
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at ha
  have hc := charpoly_inv_fin_two _ _ _ ha
  have q0 : ((GaloisComparison.qq N' P : ℕ) : Ql p) ≠ 0 := by exact_mod_cast (by omega : GaloisComparison.qq N' P ≠ 0)
  refine ⟨(a * GaloisComparison.qq N' P)⁻¹, ?_⟩
  rw [hc, mul_comm (X - C a⁻¹)]
  congr 3
  field_simp

end DeRhamReciprocity.F.TameQuadraticCoefficients
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical
namespace FrobeniusPowerRoots

lemma pow_roots {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (A : Matrix (Fin 2) (Fin 2) (Ql p))
    (h : ∀ α β, A.charpoly.IsRoot α → A.charpoly.IsRoot β → ‖ι α‖ = ‖ι β‖) {f : ℕ} (hf : 0 < f) :
    ∀ α β, (A ^ f).charpoly.IsRoot α → (A ^ f).charpoly.IsRoot β → ‖ι α‖ = ‖ι β‖ := by
  intro α β ha hb
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.map_pow_of_pos A hf] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hx hy
  simp only [map_pow, norm_pow, h x y hx hy]

lemma frob_dn {N N' : Fld} [FiniteDimensional ℚ N] [FiniteDimensional ℚ N'] (h : N ≤ N') {P : Ideal Zb}
    [P.IsMaximal] {φ : G} (hφ : IsFrob N' P φ) :
    ∃ f : ℕ, 0 < f ∧ ∃ φ₀, IsFrob N P φ₀ ∧ (φ₀ ^ f)⁻¹ * φ ∈ Ine P ⊓ Gal N := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
  obtain ⟨φ₀, h₀⟩ := WeilDeligneTheory.ex_frob N P
  have w : φ ∈ WeilDeligneTheory.WW N P := WeilDeligneTheory.weilGroup_le_of_le h (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
  have d : WeilDeligneTheory.deg N P φ = f := by rw [WeilDeligneTheory.deg_sub h hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, mul_one]
  refine ⟨f, f0, φ₀, h₀, ?_⟩
  have := WeilDeligneTheory.frob_dec h₀ w
  rw [d, zpow_natCast] at this
  exact this

lemma gen_mul {p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep 2 (Ol p)} (hr : IsHom H r) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : gen r (a * b) = gen r a * gen r b := by
  simp [gen, hr a ha b hb]

lemma gen_pow {p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep 2 (Ol p)} (hr : IsHom H r) {a : G}
    (ha : a ∈ H) (f : ℕ) : gen r (a ^ f) = gen r a ^ f := by
  have one : r 1 = 1 := by
    have := hr 1 (one_mem _) 1 (one_mem _)
    simpa using this
  induction f with
  | zero => simp [gen, one]
  | succ f ih => rw [pow_succ, gen_mul hr (pow_mem ha f) ha, ih, pow_succ]

end FrobeniusPowerRoots
end DeRhamReciprocity.F.DeterminantWeightTameSpherical
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.F.DeterminantWeightTameSpherical

theorem sphericalFrobeniusEigenvaluesNormEq_of (hL : SphericalLocalCompatibility₂) : SphericalFrobeniusEigenvaluesNormEq := by
  intro p _ ι K _ μ r π P hP hs
  obtain ⟨fd, au, ir, -, hm, hpP⟩ := hP
  have := hm
  obtain ⟨N, kN, fN, un, pu⟩ := ((hL p 2 ι K 1 μ r π (by norm_num) fd au ir P hm hpP).1 rfl hs).2
  refine ⟨N, kN, fN, fun N' hN fN' φ hφ => ?_⟩
  have := fN
  have := fN'
  obtain ⟨f, f0, φ₀, h₀, hσ⟩ := FrobeniusPowerRoots.frob_dn hN hφ
  have hom : IsHom (Gal N) r := fun a ha b hb => au.att.1.1 a (Gal_anti kN ha) b (Gal_anti kN hb)
  have g1 : gen r ((φ₀ ^ f)⁻¹ * φ) = 1 := by simp [gen, un _ hσ]
  have g : (gen r φ).val = (gen r φ₀).val ^ f := by
    calc (gen r φ).val = (gen r (φ₀ ^ f * ((φ₀ ^ f)⁻¹ * φ))).val := by rw [mul_inv_cancel_left]
      _ = (gen r φ₀).val ^ f := by
        rw [FrobeniusPowerRoots.gen_mul hom (pow_mem h₀.1 f) hσ.2, g1, mul_one, FrobeniusPowerRoots.gen_pow hom h₀.1,
          Units.val_pow_eq_pow_val]
  show ∀ α β, (gen r φ).val.charpoly.IsRoot α → (gen r φ).val.charpoly.IsRoot β → ‖ι α‖ = ‖ι β‖
  rw [g]
  exact FrobeniusPowerRoots.pow_roots ι _ (pu φ₀ h₀) f0

end DeRhamReciprocity.F.DeterminantWeightTameSpherical

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.InducedBlockMatrix

section alg
variable {A : Type} [CommRing A] {d : ℕ}

theorem hom_one (H : Subgroup G) (Z : Rep d A) (hZ : IsHom H Z) : Z 1 = 1 := by
  have h := hZ 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  have h2 : (Z 1)⁻¹ * Z 1 = (Z 1)⁻¹ * (Z 1 * Z 1) := by rw [← h]
  simpa using h2.symm

def bm (M : Fld) {I : Type} (σ : I → G) {N : ℕ} (e : Fin N ≃ I × Fin d) (Z : Rep d A) (g : G) :
    Matrix (Fin N) (Fin N) A := fun s t =>
  if (σ (e s).1)⁻¹ * g * σ (e t).1 ∈ Gal M then (Z ((σ (e s).1)⁻¹ * g * σ (e t).1)).val (e s).2 (e t).2 else 0

variable {I : Type} [Fintype I] {L M : Fld} {σ : I → G} {N : ℕ} (e : Fin N ≃ I × Fin d) {Z : Rep d A}

theorem key (hσ : IsCosetRepresentativeSystem L M σ) {g : G} (hg : g ∈ Gal L) (i : I) :
    ∃ i0, ∀ i', (σ i)⁻¹ * g * σ i' ∈ Gal M ↔ i' = i0 := by
  obtain ⟨i0, hi0, hu⟩ := hσ.2 (g⁻¹ * σ i) (mul_mem (inv_mem hg) (hσ.1 i))
  refine ⟨i0, fun i' => ⟨fun h' => hu i' ?_, ?_⟩⟩
  · have := inv_mem h'
    simpa [mul_assoc] using this
  · rintro rfl
    have := inv_mem hi0
    simpa [mul_assoc] using this

theorem inducedBlockMatrix_mul₂ (hσ : IsCosetRepresentativeSystem L M σ) (hZ : IsHom (Gal M) Z) {g h : G} (hg : g ∈ Gal L) :
    bm M σ e Z (g * h) = bm M σ e Z g * bm M σ e Z h := by
  ext s t
  rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, bm]
  obtain ⟨i0, hk⟩ := key hσ hg (e s).1
  rw [Finset.sum_eq_single i0]
  · have hx : (σ (e s).1)⁻¹ * g * σ i0 ∈ Gal M := (hk i0).2 rfl
    have e2 : (σ (e s).1)⁻¹ * (g * h) * σ (e t).1 =
        ((σ (e s).1)⁻¹ * g * σ i0) * ((σ i0)⁻¹ * h * σ (e t).1) := by group
    simp only [if_pos hx]
    by_cases hxy : (σ (e s).1)⁻¹ * (g * h) * σ (e t).1 ∈ Gal M
    · have hy : (σ i0)⁻¹ * h * σ (e t).1 ∈ Gal M := by
        have := mul_mem (inv_mem hx) hxy
        rw [e2, inv_mul_cancel_left] at this
        exact this
      have hzz : Z ((σ (e s).1)⁻¹ * (g * h) * σ (e t).1) =
          Z ((σ (e s).1)⁻¹ * g * σ i0) * Z ((σ i0)⁻¹ * h * σ (e t).1) := by rw [e2]; exact hZ _ hx _ hy
      rw [if_pos hxy]
      simp only [if_pos hy]
      rw [hzz, Units.val_mul, Matrix.mul_apply]
    · have hy : (σ i0)⁻¹ * h * σ (e t).1 ∉ Gal M := fun hy => hxy (by rw [e2]; exact mul_mem hx hy)
      rw [if_neg hxy]
      simp [if_neg hy]
  · intro i' _ hne
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg (fun h' => hne ((hk i').1 h')), zero_mul]
  · simp

omit [Fintype I] in
theorem inducedBlockMatrix_one₂ (hσ : IsCosetRepresentativeSystem L M σ) (h1 : Z 1 = 1) : bm M σ e Z 1 = 1 := by
  have hc : ∀ i j, (σ i)⁻¹ * 1 * σ j ∈ Gal M ↔ i = j := by
    intro i j
    obtain ⟨j0, _, hu⟩ := hσ.2 (σ j) (hσ.1 j)
    have hj : j = j0 := hu j (by simp [one_mem])
    constructor
    · intro h'
      rw [hu i (by simpa using h'), ← hj]
    · rintro rfl
      simp [one_mem]
  ext s t
  simp only [bm, Matrix.one_apply]
  by_cases h : (e s).1 = (e t).1
  · rw [if_pos ((hc _ _).2 h)]
    have hz : (σ (e s).1)⁻¹ * 1 * σ (e t).1 = 1 := by rw [h]; group
    rw [hz, h1, Units.val_one, Matrix.one_apply]
    by_cases h' : s = t
    · subst h'; simp
    · have : (e s).2 ≠ (e t).2 := fun h2 => h' (e.injective (Prod.ext h h2))
      rw [if_neg this, if_neg h']
  · rw [if_neg (fun h' => h ((hc _ _).1 h'))]
    have : s ≠ t := fun h' => h (by rw [h'])
    rw [if_neg this]

end alg
end DeRhamReciprocity.F.InducedBlockMatrix
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.InducedUnitContinuity
open DeRhamReciprocity.F.InducedBlockMatrix

section unit
variable {N : ℕ} {A : Type} [CommRing A]

def mkU (f : G → Matrix (Fin N) (Fin N) A) (g : G) : GL (Fin N) A :=
  if h : f g * f g⁻¹ = 1 ∧ f g⁻¹ * f g = 1 then ⟨f g, f g⁻¹, h.1, h.2⟩ else 1

variable (H : Subgroup G) {f : G → Matrix (Fin N) (Fin N) A}

theorem mkUnit_val (hm : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : f 1 = 1) {g : G} (hg : g ∈ H) :
    (mkU f g).val = f g := by
  rw [mkU, dif_pos ⟨by rw [← hm _ hg _ (inv_mem hg), mul_inv_cancel, h1],
    by rw [← hm _ (inv_mem hg) _ hg, inv_mul_cancel, h1]⟩]

theorem isHom_mkUnit (hm : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : f 1 = 1) : IsHom H (mkU f) :=
  fun a ha b hb => Units.ext (by
    rw [Units.val_mul, mkUnit_val H hm h1 (mul_mem ha hb), mkUnit_val H hm h1 ha, mkUnit_val H hm h1 hb, hm _ ha _ hb])

end unit

theorem gal_open (M : Fld) [FiniteDimensional ℚ M] : IsOpen (Gal M : Set G) :=
  IntermediateField.fixingSubgroup_isOpen M

theorem gal_closed (M : Fld) [FiniteDimensional ℚ M] : IsClosed (Gal M : Set G) :=
  Subgroup.isClosed_of_isOpen _ (gal_open M)

theorem cont_ite {X : Type} [TopologicalSpace X] [Zero X] (S U : Set G) (hU : IsOpen U) (hU' : IsClosed U)
    (F : G → X) (hF : ContinuousOn F (S ∩ U)) : ContinuousOn (fun g => if g ∈ U then F g else 0) S := by
  apply ContinuousOn.if
  · intro a ha
    rw [show {a | a ∈ U} = U from rfl, (IsClopen.frontier_eq ⟨hU', hU⟩)] at ha
    exact absurd ha.2 (Set.notMem_empty a)
  · rw [show {a | a ∈ U} = U from rfl, hU'.closure_eq]
    exact hF
  · exact continuousOn_const

theorem gen_apply {p m : ℕ} [Fact p.Prime] (r : Rep m (Ol p)) (g : G) (a b : Fin m) :
    (gen r g).val a b = algebraMap (Ol p) (Ql p) ((r g).val a b) := rfl

end DeRhamReciprocity.F.InducedUnitContinuity
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.InducedRepresentation
open DeRhamReciprocity.F.InducedBlockMatrix DeRhamReciprocity.F.InducedUnitContinuity

theorem ind_rep {p d N : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (L M : Fld) [FiniteDimensional ℚ M] (σ : I → G)
    (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (hσ : IsCosetRepresentativeSystem L M σ) (hZ : IsRep (Gal M) Z) :
    ∃ B : Rep N (Ol p), DeRhamReciprocity.F.IsInducedInBasis L M σ e Z B ∧ IsRep (Gal L) B := by
  have hm : ∀ g ∈ Gal L, ∀ h ∈ Gal L, bm M σ e Z (g * h) = bm M σ e Z g * bm M σ e Z h :=
    fun g hg h _ => inducedBlockMatrix_mul₂ e hσ hZ.1 hg
  have h1 : bm M σ e Z 1 = 1 := inducedBlockMatrix_one₂ e hσ (hom_one _ _ hZ.1)
  have hv : ∀ g ∈ Gal L, (mkU (bm M σ e Z) g).val = bm M σ e Z g := fun g hg => mkUnit_val (Gal L) hm h1 hg
  refine ⟨mkU (bm M σ e Z), fun g hg s t => by rw [hv g hg]; rfl, isHom_mkUnit (Gal L) hm h1, ?_⟩
  refine continuousOn_pi.2 fun s => continuousOn_pi.2 fun t => ?_
  have hx : Continuous fun g : G => (σ (e s).1)⁻¹ * g * σ (e t).1 :=
    (continuous_const.mul continuous_id).mul continuous_const
  let U : Set G := (fun g : G => (σ (e s).1)⁻¹ * g * σ (e t).1) ⁻¹' (Gal M : Set G)
  have hc : ContinuousOn (fun g => if g ∈ U then (gen Z ((σ (e s).1)⁻¹ * g * σ (e t).1)).val (e s).2 (e t).2 else 0)
      (Gal L) := by
    apply cont_ite _ U ((gal_open M).preimage hx) ((gal_closed M).preimage hx)
    have hZe : ContinuousOn (fun g => (gen Z g).val (e s).2 (e t).2) (Gal M) :=
      continuousOn_pi.1 (continuousOn_pi.1 hZ.2 (e s).2) (e t).2
    exact hZe.comp hx.continuousOn (fun g hg => hg.2)
  refine hc.congr fun g hg => ?_
  simp only [gen_apply, hv g hg, bm]
  by_cases h : g ∈ U
  · rw [if_pos (show (σ (e s).1)⁻¹ * g * σ (e t).1 ∈ Gal M from h), if_pos h]
  · rw [if_neg (show (σ (e s).1)⁻¹ * g * σ (e t).1 ∉ Gal M from h), if_neg h, map_zero]

end DeRhamReciprocity.F.InducedRepresentation
end
end
