import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TraceForm

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open Matrix Polynomial
open ShtukaTheory.Abelian (intMat Qbar GalQ IsPrimeOver IsFrob)

variable {n : Type} [Fintype n] [DecidableEq n]

def gram (m : ℕ) (F : Matrix n n ℤ) : Matrix (Fin m) (Fin m) ℤ := of fun i j => (F ^ (i + j : ℕ)).trace

theorem intMat_pow (R : Type) [CommRing R] (F : Matrix n n ℤ) (i : ℕ) : intMat R F ^ i = intMat R (F ^ i) :=
  (map_pow (Int.castRingHom R).mapMatrix F i).symm

omit [DecidableEq n] in
theorem trace_intMat (R : Type) [CommRing R] (F : Matrix n n ℤ) : (intMat R F).trace = F.trace := by
  simp [Matrix.trace]

theorem aeval_eq_sum_fin {R : Type} [CommRing R] {m : ℕ} (A : Matrix n n R) {h : R[X]} (hd : h.degree < m) :
    aeval A h = ∑ j : Fin m, h.coeff j • A ^ (j : ℕ) := by
  by_cases z : h = 0
  · simp [z]
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt z).2 hd), Finset.sum_range]

theorem gram_mulVec (R : Type) [CommRing R] {m : ℕ} (F : Matrix n n ℤ) (c : Fin m → R) (i : Fin m) :
    (intMat R (gram m F) *ᵥ c) i = (intMat R F ^ (i : ℕ) * ∑ j : Fin m, c j • intMat R F ^ (j : ℕ)).trace := by
  rw [Finset.mul_sum, trace_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, trace_smul, ← pow_add, intMat_pow, trace_intMat, smul_eq_mul, mul_comm]
  rfl

theorem det_mul_eq (R : Type) [CommRing R] {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → R) (i : Fin m) :
    (G.det : R) * c i = ∑ j, (G.adjugate i j : R) * (intMat R G *ᵥ c) j := by
  have e : intMat R G.adjugate * intMat R G = (G.det : R) • (1 : Matrix (Fin m) (Fin m) R) := by
    have := congrArg (Int.castRingHom R).mapMatrix (adjugate_mul G)
    rw [map_mul, map_zsmul, map_one] at this
    rw [Int.cast_smul_eq_zsmul]
    exact this
  have := congrFun (congrArg (· *ᵥ c) e) i
  simp only [← mulVec_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at this
  exact this.symm

theorem exists_sum {k : Type} [Field k] (A : Matrix n n k) {Q : k[X]} (hQ : Q.Monic) (h : aeval A Q = 0) {t}
    (ht : t ∈ Algebra.adjoin k {A}) : ∃ c : Fin Q.natDegree → k, t = ∑ j, c j • A ^ (j : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ht
  obtain ⟨p, hp⟩ := ht
  replace hp : aeval A p = t := hp
  refine ⟨fun j => (p %ₘ Q).coeff j, ?_⟩
  rw [← hp, ← aeval_modByMonic_eq_self_of_root h]
  exact aeval_eq_sum_fin A ((degree_modByMonic_lt p hQ).trans_eq (degree_eq_natDegree hQ.ne_zero))

theorem trace_eq_zero {k : Type} [Field k] (A b : Matrix n n k) {Q : k[X]} (mon : Q.Monic) (h : aeval A Q = 0)
    (z : ∀ l : Fin Q.natDegree, (A ^ (l : ℕ) * b).trace = 0) (i : ℕ) : (A ^ i * b).trace = 0 := by
  obtain ⟨d, hd⟩ := exists_sum A mon h (t := A ^ i) (pow_mem (Algebra.self_mem_adjoin_singleton k A) i)
  rw [hd, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun l _ => by rw [smul_mul_assoc, trace_smul, z, smul_zero]

theorem det_gram_ne_zero {k : Type} [Field k] [CharZero k] (F : Matrix n n ℤ) {Q : k[X]} (mon : Q.Monic) (s : Squarefree Q)
    (h : aeval (intMat k F) Q = 0) (li : LinearIndependent k fun i : Fin Q.natDegree => intMat k F ^ (i : ℕ)) :
    (gram Q.natDegree F).det ≠ 0 := by
  intro z
  have z' : (intMat k (gram Q.natDegree F)).det = 0 := by
    have := (Int.castRingHom k).map_det (gram Q.natDegree F)
    rw [z, map_zero] at this
    exact this.symm
  obtain ⟨c, ne, hc⟩ := exists_mulVec_eq_zero_iff.2 z'
  have m₂ : ∑ j, c j • intMat k F ^ (j : ℕ) ∈ Algebra.adjoin k {intMat k F} :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton k _) _) _
  have e := ComplexMultiplication.eq_zero_of_trace_pow_mul _ _ Q s h m₂
    (trace_eq_zero _ _ mon h fun l => (gram_mulVec k F c l).symm.trans (congrFun hc l))
  exact ne (funext fun i => Fintype.linearIndependent_iff.1 li c e i)

theorem det_gram_smul (F : Matrix n n ℤ) {Q : ℚ[X]} (hQ : Q.Monic) (h : aeval (intMat ℚ F) Q = 0) {t}
    (ht : t ∈ Algebra.adjoin ℚ {intMat ℚ F}) (tr : ∀ i : ℕ, ∃ z : ℤ, (intMat ℚ F ^ i * t).trace = z) :
    ∃ u : Matrix n n ℤ, (gram Q.natDegree F).det • t = intMat ℚ u := by
  obtain ⟨c, rfl⟩ := exists_sum _ hQ h ht
  choose z hz using tr
  refine ⟨∑ i : Fin Q.natDegree, (∑ j, (gram Q.natDegree F).adjugate i j * z j) • F ^ (i : ℕ), ?_⟩
  change _ = (Int.castRingHom ℚ).mapMatrix _
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_pow, ← smul_assoc, zsmul_eq_mul, det_mul_eq, ← Int.cast_smul_eq_zsmul ℚ]
  simp only [gram_mulVec, hz, Int.cast_sum, Int.cast_mul]
  rfl

theorem abs_trace_pow_le (F : Matrix n n ℤ) {P : ℤ[X]} (h : aeval F P = 0) {c : ℝ} (hc : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ≤ c) (k : ℕ) :
    |((F ^ k).trace : ℝ)| ≤ Fintype.card n * c ^ k := by
  rcases isEmpty_or_nonempty n with e | e
  · simp [Matrix.trace]
  have e₁ : |((F ^ k).trace : ℝ)| = ‖(intMat ℂ F ^ k).trace‖ := by rw [intMat_pow, trace_intMat, Complex.norm_intCast]
  rw [e₁, trace_eq_sum_roots_charpoly]
  have b : ∀ z ∈ (intMat ℂ F ^ k).charpoly.roots, ‖z‖ ≤ c ^ k := fun z hz => by
    have m := mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz)
    rw [spectrum.map_pow_of_nonempty (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at m
    obtain ⟨y, hy, rfl⟩ := m
    have := spectrum.subset_polynomial_aeval (intMat ℂ F) (P.map (Int.castRingHom ℂ)) ⟨y, hy, rfl⟩
    rw [ComplexMultiplication.aeval_intMat, h, intMat, Matrix.map_zero _ Int.cast_zero, spectrum.zero_eq] at this
    have le := hc y (by rw [aeval_def, ← eval_map]; exact this)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) le k
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (c ^ k) fun x hx => ?_).trans_eq ?_)
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact b z hz
  · rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, nsmul_eq_mul]

theorem abs_det_gram_le (F : Matrix n n ℤ) {P : ℤ[X]} (h : aeval F P = 0) {p : ℕ} (hp : 1 ≤ p) (hc : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ≤ p)
    (m : ℕ) : (gram m F).det.natAbs ≤ m.factorial * (Fintype.card n * p ^ (2 * m)) ^ m := by
  have := det_le (A := gram m F) (abv := AbsoluteValue.abs) (x := (Fintype.card n * p ^ (2 * m) : ℕ)) fun i j => by
    have a := abs_trace_pow_le F h hc (i + j)
    have b : (p : ℝ) ^ (i + j : ℕ) ≤ p ^ (2 * m) := pow_le_pow_right₀ (by exact_mod_cast hp) (by omega)
    have c := a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
    change |(F ^ (i + j : ℕ)).trace| ≤ _
    exact_mod_cast c
  rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem exists_trace_eq {k : Type} [Field k] {H : Matrix n n k} {c : k} (hc : c ≠ 0) (h : H * H = c • H) :
    ∃ r : ℕ, H.trace = r * c := by
  have e : IsIdempotentElem (toLin' (c⁻¹ • H) : Module.End k (n → k)) := by
    change toLin' _ ∘ₗ toLin' _ = toLin' _
    rw [← toLin'_mul, Matrix.smul_mul, Matrix.mul_smul, h, inv_smul_smul₀ hc]
  have := (LinearMap.IsIdempotentElem.isProj_range _ e).trace
  rw [trace_toLin'_eq, trace_smul, smul_eq_mul] at this
  exact ⟨_, by rw [← this]; field_simp⟩

theorem aeval_mul_of_eigen {R : Type} [CommRing R] {A H : Matrix n n R} {b : R} (h : A * H = b • H) (q : R[X]) :
    aeval A q * H = q.eval b • H := by
  have pw (i : ℕ) : A ^ i * H = b ^ i • H := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, ih, Matrix.mul_smul, h, smul_smul, pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, hp, hq, eval_add, add_smul]
  | monomial i a => rw [aeval_monomial, mul_assoc, ← Algebra.smul_def, pw, smul_smul, eval_monomial]

theorem sub_dvd_det_gram {R k : Type} [CommRing R] [IsDomain R] [Field k] (φ : R →+* k) (inj : Function.Injective φ)
    (F : Matrix n n ℤ) {Q : ℤ[X]} (hQ : Q.Monic) (sq : Squarefree (Q.map (Int.castRingHom k))) (h : aeval F Q = 0) {a b : R}
    (ha : (Q.map (Int.castRingHom R)).IsRoot a) (hb : (Q.map (Int.castRingHom R)).IsRoot b) (ne : a ≠ b) :
    b - a ∣ ((gram Q.natDegree F).det : R) := by
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.2 hb
  have mon : s.Monic := (monic_X_sub_C b).of_mul_monic_left (hs ▸ hQ.map _)
  have deg : s.natDegree + 1 = Q.natDegree := by
    rw [← hQ.natDegree_map (Int.castRingHom R), hs, (monic_X_sub_C b).natDegree_mul mon, natDegree_X_sub_C, add_comm]
  have sa : s.eval a = 0 := by
    have : (a - b) * s.eval a = 0 := by simpa [hs] using ha.eq_zero
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)
  have sb : s.eval b ≠ 0 := fun z => by
    obtain ⟨t, ht⟩ := dvd_iff_isRoot.2 (show s.IsRoot b from z)
    have e : Q.map (Int.castRingHom k) = (Q.map (Int.castRingHom R)).map φ := by
      rw [Polynomial.map_map, RingHom.ext_int (φ.comp _) (Int.castRingHom k)]
    refine not_isUnit_X_sub_C (φ b) (sq _ ⟨t.map φ, ?_⟩)
    rw [e, hs, ht]
    simp [mul_assoc]
  have dvd : b - a ∣ s.eval b := by simpa [sa] using sub_dvd_eval_sub b a s
  have eig : intMat R F * aeval (intMat R F) s = b • aeval (intMat R F) s := by
    have := ComplexMultiplication.aeval_intMat R F Q
    rw [h, hs, map_mul, map_sub, aeval_X, aeval_C, sub_mul, ← Algebra.smul_def, intMat, intMat,
      Matrix.map_zero _ Int.cast_zero, sub_eq_zero] at this
    exact this
  have sqr := aeval_mul_of_eigen eig s
  obtain ⟨r, hr⟩ := exists_trace_eq (H := φ.mapMatrix (aeval (intMat R F) s)) (c := φ (s.eval b))
    ((map_ne_zero_iff φ inj).2 sb) (by rw [← map_mul, sqr]; ext; simp)
  have tr : (aeval (intMat R F) s).trace = r * s.eval b := inj (by
    rw [map_mul, map_natCast, ← hr]; simp [Matrix.trace])
  have key := det_mul_eq R (gram Q.natDegree F) (fun j => s.coeff j) ⟨s.natDegree, by omega⟩
  have one : s.coeff s.natDegree = 1 := mon
  simp only [one, mul_one] at key
  rw [key]
  refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
  have := aeval_mul_of_eigen eig (X ^ (j : ℕ))
  rw [aeval_X_pow] at this
  rw [gram_mulVec, ← aeval_eq_sum_fin _ (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega))), this, trace_smul, tr, smul_eq_mul]
  exact (dvd.mul_left _).mul_left _

theorem abs_intCast_eq_one {r : ℕ} {w : AbsoluteValue Qbar ℝ} (h : IsPrimeOver r w) {z : ℤ} (nd : ¬ (r : ℤ) ∣ z) : w z = 1 := by
  have le (y : ℤ) : w y ≤ 1 := h.abs_le_one (isIntegral_algebraMap (R := ℤ) (x := y))
  refine (le z).antisymm (not_lt.1 fun lt => ?_)
  obtain ⟨u, v, e⟩ := ((Nat.prime_iff_prime_int.1 h.prime).irreducible.coprime_iff_not_dvd).2 nd
  have e' : (u : Qbar) * r + v * z = 1 := by exact_mod_cast e
  have lr : w r < 1 := by rw [h.apply_eq]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.prime.one_lt)
  have := h.ultra ((u : Qbar) * r) (v * z)
  rw [e', map_one, map_mul, map_mul] at this
  exact this.not_gt (max_lt ((mul_le_of_le_one_left (w.nonneg _) (le u)).trans_lt lr)
    ((mul_le_of_le_one_left (w.nonneg _) (le v)).trans_lt lt))

theorem inertia_fixes (F : Matrix n n ℤ) {Q : ℤ[X]} (hQ : Q.Monic) (sep : ComplexMultiplication.Sep Q) (h : aeval F Q = 0) {r : ℕ} {w} {σ : GalQ}
    (hw : IsPrimeOver r w) (nd : ¬ (r : ℤ) ∣ (gram Q.natDegree F).det) (fr : IsFrob w 1 σ) {a : Qbar} (ha : aeval a Q = 0) : σ a = a := by
  by_contra ne
  have hb : aeval (σ a) Q = 0 := by
    rw [show σ a = (σ : Qbar →+* Qbar).toIntAlgHom a from rfl, aeval_algHom_apply, ha, map_zero]
  have int {x : Qbar} (hx : aeval x Q = 0) : IsIntegral ℤ x := ⟨Q, hQ, hx⟩
  let O : Subring Qbar :=
    { carrier := {x | w x ≤ 1}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' a b := (hw.ultra _ _).trans (max_le a b)
      mul_mem' {x y} a b := (w.map_mul x y).trans_le ((mul_le_of_le_one_left (w.nonneg _) a).trans b)
      neg_mem' := by simp }
  have root {x : Qbar} (hx : aeval x Q = 0) : (Q.map (Int.castRingHom O)).IsRoot ⟨x, hw.abs_le_one (int hx)⟩ := by
    refine O.subtype_injective ?_
    rw [eval_map, hom_eval₂, map_zero, ← hx, aeval_def]
    exact congrArg (eval₂ · x Q) (RingHom.ext_int _ _)
  obtain ⟨c, hc⟩ := sub_dvd_det_gram O.subtype O.subtype_injective F hQ
    (sep.squarefree_map Qbar) h (root ha) (root hb) fun e => ne (congrArg Subtype.val e).symm
  have e : ((gram Q.natDegree F).det : Qbar) = (σ a - a) * c.1 := by simpa using congrArg Subtype.val hc
  have lt := fr a (hw.abs_le_one (int ha))
  have one := abs_intCast_eq_one hw nd
  rw [pow_one] at lt
  rw [e, map_mul] at one
  exact ((mul_le_of_le_one_right (w.nonneg _) c.2).trans_lt lt).ne one

theorem exists_minpoly (F : Matrix n n ℤ) : ∃ Q : ℤ[X], Q.Monic ∧ Q.map (Int.castRingHom ℚ) = minpoly ℚ (intMat ℚ F) ∧
    aeval F Q = 0 ∧ Q.natDegree ≤ Fintype.card n := by
  have mon : (minpoly ℚ (intMat ℚ F)).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have dvd : minpoly ℚ (intMat ℚ F) ∣ F.charpoly.map (algebraMap ℤ ℚ) := by
    rw [← charpoly_map]; exact minpoly_dvd_charpoly _
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ F.charpoly_monic dvd
  rw [mon.leadingCoeff, C_1, mul_one] at hQ
  replace hQ : Q.map (Int.castRingHom ℚ) = minpoly ℚ (intMat ℚ F) := hQ
  have m : Q.Monic := monic_of_injective (Int.castRingHom ℚ).injective_int (hQ ▸ mon)
  refine ⟨Q, m, hQ, Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_, ?_⟩
  · have := ComplexMultiplication.aeval_intMat ℚ F Q
    rw [hQ, minpoly.aeval] at this
    exact this.symm.trans (Matrix.map_zero _ Int.cast_zero).symm
  · have := natDegree_le_of_dvd dvd (F.charpoly_monic.map _).ne_zero
    rwa [← hQ, m.natDegree_map, F.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim] at this

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
