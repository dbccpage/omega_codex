import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.DefinitionFieldSteps
import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.ConjugatesOnTorsion

set_option autoImplicit false

noncomputable section

open Matrix Map UpperHalfPlane ModularForm Modular WeierstrassCurve Real
open scoped Classical MatrixGroups

namespace MainClauses.ArithmeticGeometry.Law

open FontaineMazurTheory.Elliptic MainClauses.ArithmeticGeometry.Elliptic

namespace Level

def IsPeriodEigenvector (τ : ℍ) (A : MatInt) (v : ℂ) : Prop := A 0 0 * (τ : ℂ) + A 0 1 = τ * v ∧ A 1 0 * (τ : ℂ) + A 1 1 = v

theorem eig {τ : ℍ} {A : MatInt} (hA : IsIsogeny A τ τ) : IsPeriodEigenvector τ A (A 1 0 * (τ : ℂ) + A 1 1) := by
  have h1 := coe_moebiusAct hA.1 τ
  rw [hA.2, eq_div_iff (denom_ne_zero_of_det_pos hA.1 τ)] at h1
  exact ⟨h1.symm, rfl⟩

theorem row {τ : ℍ} {a b c d : ℤ} (h : a * (τ : ℂ) + b = c * (τ : ℂ) + d) : a = c ∧ b = d := by
  have h1 : a = c := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
  subst h1
  exact ⟨rfl, by exact_mod_cast add_left_cancel h⟩

theorem IsPeriodEigenvector.unique {τ : ℍ} {A B : MatInt} {v : ℂ} (hA : IsPeriodEigenvector τ A v) (hB : IsPeriodEigenvector τ B v) : A = B := by
  obtain ⟨h1, h2⟩ := row (hA.1.trans hB.1.symm)
  obtain ⟨h3, h4⟩ := row (hA.2.trans hB.2.symm)
  rw [eta_fin_two A, eta_fin_two B, h1, h2, h3, h4]

theorem IsPeriodEigenvector.affine {τ : ℍ} {A : MatInt} {v : ℂ} (hA : IsPeriodEigenvector τ A v) (k n : ℤ) : IsPeriodEigenvector τ (k • A + n • 1) (k * v + n) := by
  constructor
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, one_apply_ne (zero_ne_one' (Fin 2)), one_apply_ne (one_ne_zero' (Fin 2))]
    push_cast
    linear_combination (k : ℂ) * hA.1
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, one_apply_ne (zero_ne_one' (Fin 2)), one_apply_ne (one_ne_zero' (Fin 2))]
    push_cast
    linear_combination (k : ℂ) * hA.2

theorem IsPeriodEigenvector.quad {τ : ℍ} {A : MatInt} {v : ℂ} (hA : IsPeriodEigenvector τ A v) : v ^ 2 - (A.trace : ℤ) * v + (A.det : ℤ) = 0 := by
  rw [trace_fin_two, det_fin_two]
  push_cast
  linear_combination (A 0 0 - v) * hA.2 - (A 1 0 : ℂ) * hA.1

theorem hecke_single {L m : ℕ} [NeZero L] (P : MatMod L → Prop) [DecidablePred P] (M : MatMod L) {τ : ℍ} {X : MatInt} (hX : IsIsogeny X τ τ) (hm : X.det = m)
    (hP : ∀ Z, P (Modular.reduce L Z * M) ↔ Modular.reduce m Z * Modular.reduce m X.adjugate = 0) :
    heckeOperator 1 ((fun Y => algebraMap ℂ _ (if P Y then 1 else 0)) * fun _ => levelOneMonomial L 2 1 (-1)) m M τ =
      (m / (X 1 0 * (τ : ℂ) + X 1 1)) ^ 2 * levelOneMonomial L 2 1 (-1) τ := by
  have hm0 : 0 < m := by have := hX.1; omega
  obtain ⟨Z, hZ, g, hg⟩ := exists_eq_mul_heckeReps hm0 hm
  have hu : IsUnit (Modular.reduce m (g : MatInt).adjugate) := isUnit_reduce m g⁻¹
  have h1 : ∀ Y ∈ heckeReps m, P (Modular.reduce L Y * M) ↔ Y = Z := fun Y hY => by
    rw [hP, hg, adjugate_mul_distrib, reduce_mul, ← mul_assoc, hu.mul_left_eq_zero, ← Finset.mem_singleton (b := Y), ← filter_heckeReps_eq hZ,
      Finset.mem_filter, and_iff_right hY]
  have h2 : slash 2 g (levelOneMonomial L 2 1 (-1)) = levelOneMonomial L 2 1 (-1) := by
    funext z
    have h3 := apply_smul_of_mem_forms (levelOneMonomial_mem_arithmeticForms (N := L) 2 1 (-1)).mem_forms g 1 z
    have h4 := denom_pow_mul_slash (w := 2) g (levelOneMonomial L 2 1 (-1)) z
    rw [h3, show (2 * (2 : ℕ) + 3 * (1 : ℕ) + 6 * (-1) : ℤ) = 1 by norm_num, zpow_one] at h4
    exact mul_left_cancel₀ (pow_ne_zero _ (denom_ne_zero _ _)) h4
  rw [heckeOperator, Finset.sum_eq_single_of_mem Z hZ]
  · rw [Pi.mul_apply, if_pos ((h1 Z hZ).2 rfl), _root_.map_one, one_mul, mul_one]
    have h5 := slash_mul (w := 2) (g : MatInt) (det_pos_of_mem_heckeReps hZ) (levelOneMonomial L 2 1 (-1))
    rw [h2, ← hg] at h5
    rw [← h5, slash, hX.2, hm, Int.cast_natCast]
  · intro Y hY hne
    rw [Pi.mul_apply, if_neg (mt (h1 Y hY).1 hne), _root_.map_zero, zero_mul, _root_.map_zero, slash, Pi.zero_apply, mul_zero]

theorem adj_two {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate = A.trace • 1 - A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two]

theorem conj_trace {R : Type} [CommRing R] {M A B : Matrix (Fin 2) (Fin 2) R} (hM : IsUnit M) (h : M * A = B * M) : A.trace = B.trace := by
  obtain ⟨u, rfl⟩ := hM
  rw [← Units.inv_mul_cancel_left u A, h, trace_mul_comm, Units.mul_inv_cancel_right]

theorem sq_conj {L m : ℕ} [NeZero L] (dvd : m ∣ L) {σ : ℂ ≃+* ℂ} {τ : ℍ} {M : MatMod L} (hM : IsGaloisMatrix σ τ τ M) (hτ : E₄ τ * E₆ τ ≠ 0)
    {X X' : MatInt} (hX : IsIsogeny X τ τ) (hX' : IsIsogeny X' τ τ) (hm : X.det = m) (hm' : X'.det = m)
    (h : M * Modular.reduce L X = Modular.reduce L X' * M) : σ (X 1 0 * (τ : ℂ) + X 1 1) ^ 2 = (X' 1 0 * (τ : ℂ) + X' 1 1) ^ 2 := by
  have hm0 : 0 < m := by have := hX.1; omega
  let p : MatMod L →+* MatMod m := (ZMod.castHom dvd (ZMod m)).mapMatrix
  have hp : ∀ A, p (Modular.reduce L A) = Modular.reduce m A := mapMatrix_reduce dvd
  have hu : IsUnit M := (isUnit_iff_isUnit_det _).2 hM.isUnit_det
  let P : MatMod L → Prop := fun Y => p Y * Modular.reduce m X.adjugate = 0
  have hg : (fun _ => levelOneMonomial L 2 1 (-1)) ∈ arithmeticForms L ((1 : ℕ) : ℤ) := levelOneMonomial_mem_arithmeticForms 2 1 (-1)
  have hk : (fun _ => levelOneMonomial L 1 1 0) ∈ arithmeticForms L 5 := levelOneMonomial_mem_arithmeticForms 1 1 0
  have hi := indicator_mem_arithmeticForms P fun g Y hg => by
    simp only [P]
    rw [_root_.map_mul, mul_assoc, (hg.map p).mul_right_eq_zero]
  have hf := SetLike.mul_mem_graded hi hg
  rw [zero_add] at hf
  obtain ⟨T, hT, hTe, -⟩ := exists_heckeOperator hf hm0
  have h1 := hM.map_apply (arithmeticModularFunctions.div_discriminant_mem (SetLike.mul_mem_graded hT hk)) 1
  have h2 := hM.map_apply (arithmeticModularFunctions.div_discriminant_mem (SetLike.mul_mem_graded hg hk)) 1
  have ha : M * Modular.reduce L X.adjugate = Modular.reduce L X'.adjugate * M := by
    rw [← adjugate_reduce, ← adjugate_reduce, adj_two, adj_two, conj_trace hu h, mul_sub, sub_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have e1 := hecke_single P 1 hX hm fun Z => by simp only [P]; rw [mul_one, hp]
  have e2 := hecke_single P M hX' hm' fun Z => by
    simp only [P]
    rw [← hp X.adjugate, ← _root_.map_mul, mul_assoc, ha, ← mul_assoc, _root_.map_mul, (hu.map p).mul_left_eq_zero, _root_.map_mul, hp, hp]
  simp only [Pi.mul_apply, mul_one, _root_.map_mul QSeriesFunction.toFun] at h1 h2
  rw [hTe, hTe, e1, e2, mul_assoc, mul_assoc, mul_div_assoc, mul_div_assoc (_ ^ 2), _root_.map_mul, h2] at h1
  have h0 : levelOneMonomial L 2 1 (-1) τ * levelOneMonomial L 1 1 0 τ / discriminant τ ≠ 0 := by
    simp [(mul_ne_zero_iff.1 hτ).1, (mul_ne_zero_iff.1 hτ).2, discriminant_ne_zero τ]
  have h3 := mul_right_cancel₀ h0 h1
  have h4 : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hm0.ne')
  rw [_root_.map_pow, map_div₀, map_natCast, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv] at h3
  exact inv_injective (mul_left_cancel₀ h4 h3)

theorem core {σ : ℂ ≃+* ℂ} {τ : ℍ} (hj : σ (jInvariant τ) = jInvariant τ) (hτ : E₄ τ * E₆ τ ≠ 0) {X : MatInt} (hX : IsIsogeny X τ τ)
    (ht : X.trace ≠ 0) (N : ℕ) [NeZero N] : ∃ (M : MatMod N) (X' : MatInt), IsUnit M ∧ (∀ a, σ (fricke N a τ) = fricke N (M *ᵥ a) τ) ∧
      M * Modular.reduce N X = Modular.reduce N X' * M ∧ IsPeriodEigenvector τ X' (σ (X 1 0 * (τ : ℂ) + X 1 1)) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hX.1.le
  have hm0 : 0 < m := by have := hX.1; omega
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = N * m * ((2 * X.trace).natAbs + 1) := ⟨_, rfl⟩
  have : NeZero L := ⟨hL ▸ mul_ne_zero (mul_ne_zero (NeZero.ne N) hm0.ne') (Nat.succ_ne_zero _)⟩
  have dN : N ∣ L := hL ▸ (dvd_mul_right N m).mul_right _
  have dm : m ∣ L := hL ▸ (dvd_mul_left m N).mul_right _
  obtain ⟨M, hM⟩ := exists_isGaloisMatrix hj L
  have hu : IsUnit M := (isUnit_iff_isUnit_det _).2 hM.isUnit_det
  obtain ⟨X', hX', hd, h⟩ : ∃ X', IsIsogeny X' τ τ ∧ X'.det = X.det ∧ M * Modular.reduce L X = Modular.reduce L X' * M := by
    obtain ⟨X', hX', hd, hf⟩ := hM.exists_isIsogeny_map_apply_reduce_eq hX hj
    rcases level_sep_all hτ fun F hF => (hM.map_apply hF (Modular.reduce L X)).symm.trans (hf F hF) with h | h
    · exact ⟨X', hX', hd, h⟩
    · refine ⟨(-1 : ℤ) • X', (isIsogeny_smul_iff (by norm_num)).2 hX', by rw [det_smul, hd]; simp, ?_⟩
      rw [h, reduce_smul]
      simp
  have h1 := sq_conj dm hM hτ hX hX' hm (hd.trans hm) h
  have h2 : σ (X 1 0 * (τ : ℂ) + X 1 1) = X' 1 0 * (τ : ℂ) + X' 1 1 := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_right fun h2 => ?_
    have q := congrArg σ (eig hX).quad
    have q' := (eig hX').quad
    rw [_root_.map_add, _root_.map_sub, _root_.map_pow, _root_.map_mul, h2, map_intCast, map_intCast, _root_.map_zero, ← hd] at q
    have h3 : ((X.trace + X'.trace : ℤ) : ℂ) * (X' 1 0 * (τ : ℂ) + X' 1 1) = 0 := by
      rw [Int.cast_add]
      linear_combination q - q'
    have h4 : X.trace + X'.trace = 0 := by exact_mod_cast (mul_eq_zero.1 h3).resolve_right (denom_ne_zero_of_det_pos hX'.1 τ)
    have h5 := conj_trace hu h
    have h6 : ((2 * X.trace : ℤ) : ZMod L) = 0 := by
      have h7 := congrArg (Int.cast : ℤ → ZMod L) h4
      simp only [trace_fin_two, map_apply] at h5 h7 ⊢
      push_cast at h7 ⊢
      linear_combination h5 + h7
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h6
    have h8 := Nat.le_of_dvd (Int.natAbs_pos.2 (mul_ne_zero two_ne_zero ht)) ((hL ▸ dvd_mul_left _ _ : (2 * X.trace).natAbs + 1 ∣ L).trans h6)
    omega
  let p : MatMod L →+* MatMod N := (ZMod.castHom dN (ZMod N)).mapMatrix
  have hp : ∀ A, p (Modular.reduce L A) = Modular.reduce N A := mapMatrix_reduce dN
  refine ⟨p M, X', hu.map p, fun a => ?_, by rw [← hp, ← hp, ← _root_.map_mul, h, _root_.map_mul], h2 ▸ eig hX'⟩
  obtain ⟨c, hc⟩ := exists_torsionValue_eq dN a
  have h3 := hc 1
  rw [_root_.map_one, one_mulVec, one_mulVec] at h3
  have h4 := hM.fricke_eq c
  simp only [fricke] at h4 ⊢
  rwa [h3, hc M] at h4

theorem signs {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (W : WeierstrassCurve K) [W.IsElliptic] {τ : ℍ}
    (hj : jInvariant τ = algebraMap K ℂ W.j) {d : ℂ} (hd : d ≠ 0) (h₄ : d ^ 4 * (W.baseChange ℂ).c₄ = E₄ τ)
    (h₆ : d ^ 6 * (W.baseChange ℂ).c₆ = E₆ τ) (hτ : E₄ τ * E₆ τ ≠ 0) {X : MatInt} (hX : IsIsogeny X τ τ) (ht : X.trace ≠ 0)
    (f : AlgebraicClosure K →ₐ[K] ℂ) (n : ℤ) {s : AlgebraicClosure K} (hs : f s = (2 : ℤ) * (X 1 0 * (τ : ℂ) + X 1 1) + n) (N : ℕ) [NeZero N] :
    Signs W ((2 : ℤ) • X + n • 1) s N := by
  have : (W.baseChange ℂ).IsElliptic := inferInstanceAs (W.map (algebraMap K ℂ)).IsElliptic
  have : Countable K := Algebra.EssFiniteType.countable ℚ K
  have : Countable (AlgebraicClosure K) := Set.countable_univ_iff.1
    ((Algebraic.countable K (AlgebraicClosure K)).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨e₀, he₀, hx₀⟩ := exists_isTorsionBasis (W.baseChange ℂ) τ hd h₄ h₆ N
  obtain ⟨e, he, hee⟩ := IsTorsionBasis.exists_map_eq (W := W) f he₀
  have hx : ∀ a ≠ 0, ∃ x y h, e a = .some x y h ∧ f x = torsionValue N a τ / d ^ 2 - (W.baseChange ℂ).b₂ / 12 := by
    intro a ha
    obtain ⟨y, hy, h⟩ := hx₀ a ha
    have h' := (hee a).trans h
    rcases hP : e a with _ | ⟨x', y', h''⟩
    · rw [hP] at h'
      cases h'
    · rw [hP, Affine.Point.map_some] at h'
      exact ⟨x', y', h'', rfl, (Affine.Point.some.inj h').1⟩
  refine ⟨e, he, fun g M hM => ?_⟩
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_eq (f : AlgebraicClosure K →+* ℂ)
    ((f : AlgebraicClosure K →+* ℂ).comp (g : AlgebraicClosure K →+* AlgebraicClosure K))
  have hσ' : ∀ x, σ (f x) = f (g x) := hσ
  have hK : ∀ k : K, σ (algebraMap K ℂ k) = algebraMap K ℂ k := fun k => by
    have := hσ' (algebraMap K _ k)
    rwa [AlgEquiv.commutes, AlgHom.commutes] at this
  have hjj : σ (jInvariant τ) = jInvariant τ := by rw [hj, hK]
  obtain ⟨M₀, X', hu₀, hM₀, h2, hX'⟩ := core hjj hτ hX ht N
  have inj : ∀ (A : MatMod N), IsUnit A → ∀ a, A *ᵥ a = 0 ↔ a = 0 := fun A hA a => by
    simpa using mul_mulVec_eq_zero_iff a A 1 hA
  have hc : σ ((W.baseChange ℂ).c₄ * (W.baseChange ℂ).c₆ / (W.baseChange ℂ).Δ) =
      (W.baseChange ℂ).c₄ * (W.baseChange ℂ).c₆ / (W.baseChange ℂ).Δ := by
    simp only [baseChange, map_c₄, map_c₆, map_Δ, map_div₀, _root_.map_mul, hK]
  have hb : σ ((W.baseChange ℂ).b₂ / 12) = (W.baseChange ℂ).b₂ / 12 := by
    simp only [baseChange, map_b₂, map_div₀, map_ofNat, hK]
  have h1 : M.val = M₀ ∨ M.val = -M₀ := by
    refine level_sep hτ (fun a => (inj _ M.isUnit a).trans (inj _ hu₀ a).symm) fun a => ?_
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨x, y, h, hP, hfx⟩ := hx a ha
    obtain ⟨x', y', h', hP', hfx'⟩ := hx (M.val *ᵥ a) (mt (inj _ M.isUnit a).1 ha)
    have h2 := hM a
    rw [hP, hP'] at h2
    have h3 : g x = x' := (Affine.Point.some.inj h2).1
    rw [← hM₀, level_fricke _ hd h₄ h₆, level_fricke _ hd h₄ h₆ a, ← hfx, ← hfx', _root_.map_mul, _root_.map_add, hc, hb, hσ', h3]
  have h3 : M.val * Modular.reduce N X = Modular.reduce N X' * M.val := by
    rcases h1 with h1 | h1
    · rw [h1, h2]
    · rw [h1, neg_mul, h2, mul_neg]
  have hr : ∀ (k l : ℤ) (A : MatInt), Modular.reduce N (k • A + l • 1) = k • Modular.reduce N A + l • 1 := fun k l A => by
    change (Int.castRingHom (ZMod N)).mapMatrix _ = k • (Int.castRingHom (ZMod N)).mapMatrix A + _
    rw [_root_.map_add, map_zsmul, map_zsmul, _root_.map_one]
  have h4 : M.val * Modular.reduce N ((2 : ℤ) • X + n • 1) = Modular.reduce N ((2 : ℤ) • X' + n • 1) * M.val := by
    rw [hr, hr, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h3, mul_one, one_mul]
  have h5 := (eig hX).affine 2 n
  have h6 := hX'.affine 2 n
  rw [← hs] at h5
  rw [show ((2 : ℤ) : ℂ) * σ (X 1 0 * (τ : ℂ) + X 1 1) + n = f (g s) by
    rw [← hσ', hs, _root_.map_add σ _ (n : ℂ), _root_.map_mul, map_intCast, map_intCast]] at h6
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at h6
    rw [h4, h6.unique h5]
  · rw [h, show f (-s) = ((-1 : ℤ) : ℂ) * f s + (0 : ℤ) by simp] at h6
    rw [h4, h6.unique (h5.affine (-1) 0), hr (-1) 0, zero_smul, add_zero, neg_one_zsmul, neg_mul]

end Level

open Level in
theorem st_level : St_level := by
  intro K _ _ W _ e α ⟨hα, L, hg₂, hg₃, hL⟩ hc₄ hc₆
  let _ : Algebra K ℂ := e.toAlgebra
  obtain ⟨τ, hj⟩ := jInvariant_surjective (W.map e).j
  obtain ⟨d, hd, h₄, h₆⟩ := exists_E₄_E₆_eq hj
  obtain ⟨L', hL', hmem⟩ := exists_isPeriodPair (W.map e) τ hd h₄ h₆
  have hLL : L.lattice = L'.lattice := IsPeriodPair.lattice_eq (W := W.map e) ⟨hg₂, hg₃⟩ hL'
  have hz : ∀ z ∈ (periodPair τ).lattice, α * z ∈ (periodPair τ).lattice := fun z hz => by
    have := hL _ (hLL ▸ (hmem z).2 hz)
    rw [hLL, mul_left_comm] at this
    exact (hmem _).1 this
  obtain ⟨X, k, hX, hXα, ht⟩ : ∃ (X : MatInt) (k : ℤ), IsIsogeny X τ τ ∧ X 1 0 * (τ : ℂ) + X 1 1 = α + k ∧ X.trace ≠ 0 := by
    obtain ⟨X, hX, hXα⟩ := exists_isIsogeny_of_mul_mem (τ := τ) (τ' := τ) (u := α) (by simpa using hα 0) hz
    by_cases ht : X.trace = 0
    · obtain ⟨Y, hY, hYα⟩ := exists_isIsogeny_of_mul_mem (τ := τ) (τ' := τ) (u := α + 1)
        (fun h => hα (-1) (by push_cast; linear_combination h)) fun z h => by
          rw [add_mul, one_mul]
          exact add_mem (hz z h) h
      refine ⟨Y, 1, hY, by simpa using hYα, ?_⟩
      have h1 := (eig hX).affine 1 1
      rw [hXα, Int.cast_one, one_mul, ← hYα] at h1
      rw [(eig hY).unique h1]
      simp [ht]
    · exact ⟨X, 0, hX, by simpa using hXα, ht⟩
  have hτ : E₄ τ * E₆ τ ≠ 0 := by
    rw [← h₄, ← h₆, map_c₄, map_c₆]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) ((_root_.map_ne_zero e).2 hc₄))
      (mul_ne_zero (pow_ne_zero _ hd) ((_root_.map_ne_zero e).2 hc₆))
  have hD := level_disc hX fun n h => hα (n - k) (by push_cast; linear_combination h - hXα)
  let f : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  obtain ⟨Y, hY⟩ : ∃ Y : MatInt, Y = (2 : ℤ) • X + (-X.trace) • 1 := ⟨_, rfl⟩
  have t0 : Y.trace = 0 := by
    rw [hY, trace_add, trace_smul, trace_smul, trace_one]
    simp [mul_comm]
  have d0 : Y.det = 4 * X.det - X.trace ^ 2 := by
    rw [hY, det_fin_two, det_fin_two, trace_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, one_apply_ne (zero_ne_one' (Fin 2)), one_apply_ne (one_ne_zero' (Fin 2))]
    ring
  have q := ((eig hX).affine 2 (-X.trace)).quad
  rw [← hY, t0, Int.cast_zero, zero_mul, sub_zero] at q
  obtain ⟨s, hs2, hs⟩ : ∃ s : AlgebraicClosure K, s ^ 2 = -Y.det ∧ f s = (2 : ℤ) * (X 1 0 * (τ : ℂ) + X 1 1) + (-X.trace : ℤ) := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(Y.det : AlgebraicClosure K)) two_pos
    have h1 := congrArg f hs
    rw [_root_.map_pow, _root_.map_neg, map_intCast] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (eq_neg_of_add_eq_zero_left q).symm) with h | h
    · exact ⟨s, hs, h⟩
    · exact ⟨-s, by rw [neg_sq, hs], by rw [_root_.map_neg, h, neg_neg]⟩
  have hf : ∀ x : K, f (algebraMap K _ x) = e x := f.commutes
  refine ⟨Y, s, t0, fun h => hD (by linear_combination d0 - h), hs2, ⟨?_, ?_⟩,
    fun N _ => hY ▸ signs W (hj.trans (map_j W e)) hd h₄ h₆ hτ hX ht f _ hs N⟩
  · rintro ⟨x, rfl⟩
    refine ⟨2 * (x + k) - (X.trace : ℤ), f.injective ?_⟩
    change f _ = f _
    rw [hf, hs, hXα]
    simp only [_root_.map_sub, _root_.map_mul, _root_.map_add, map_intCast, map_ofNat]
    push_cast
    ring
  · rintro ⟨x, rfl⟩
    refine ⟨(x + (X.trace : ℤ)) / 2 - k, ?_⟩
    rw [hf, hXα] at hs
    simp only [_root_.map_sub, map_div₀, _root_.map_add, map_intCast, map_ofNat, hs]
    push_cast
    ring

end MainClauses.ArithmeticGeometry.Law
