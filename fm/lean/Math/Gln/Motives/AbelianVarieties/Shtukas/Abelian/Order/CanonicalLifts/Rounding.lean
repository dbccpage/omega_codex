import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.ShortHomomorphisms
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Basic

noncomputable section
namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Polynomial Filter WeilPolynomialFrames

variable {h g g' : ℕ} {c₀ : ℝ}

section One
variable {w : Weil h c₀} {A : DeligneModule g w.p w.P w.j} {D : DeligneModule g' w.p w.P w.j}

theorem adj_F (A : DeligneModule g w.p w.P w.j) : (pol A).polarisationAdjoint (pol A) (intMat ℝ A.F) * intMat ℝ A.F = (w.p : ℝ) • 1 := by
  rw [← Pol.int_adj, ← int_mul, adj, mul_assoc _ A.Fᵀ, mul_assoc, pol_ψ, A.similitude, mul_smul_comm,
    nonsing_inv_mul _ (A.principal ▸ isUnit_one), int_nsmul, int_one, Nat.cast_smul_eq_nsmul]

theorem adj_linear {f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ} (e : D.F * f = f * A.F) : A.F * adj A.ψ D.ψ f = adj A.ψ D.ψ f * D.F := by
  have p0 : (w.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 w.prime.ne_zero
  have c : intMat ℝ A.F * ((w.p : ℝ)⁻¹ • (pol A).polarisationAdjoint (pol A) (intMat ℝ A.F)) = 1 :=
    mul_eq_one_comm.1 (by rw [smul_mul_assoc, adj_F, inv_smul_smul₀ p0])
  have := congrArg (fun x => (pol A).polarisationAdjoint (pol D) (intMat ℝ x) * intMat ℝ D.F) e
  simp only [int_mul] at this
  rw [(pol A).realAdjoint_mul (pol D), (pol A).realAdjoint_mul (pol A), Matrix.mul_assoc, adj_F, Matrix.mul_assoc] at this
  refine int_inj (R := ℝ) ?_
  rw [int_mul, int_mul, ← pol_ψ A, ← pol_ψ D, Pol.int_adj, ← Matrix.one_mul (_ * intMat ℝ D.F), ← c, Matrix.mul_assoc,
    Matrix.smul_mul, ← this, Matrix.mul_smul _ (w.p : ℝ), inv_smul_smul₀ p0, Matrix.mul_one]

open scoped MatrixOrder in
theorem exists_isometry {κ : Type} [Fintype κ] {f : κ → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ} {s : κ → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ}
    (hf : ∀ k, D.F * f k = f k * A.F) (onto : ∑ k, f k * s k = 1) :
    ∃ φ : κ → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℝ, (∀ k, intMat ℝ D.F * φ k = φ k * intMat ℝ A.F) ∧
      ∑ k, φ k * (pol A).polarisationAdjoint (pol D) (φ k) = 1 := by
  have euc_sum (x : κ → _) : (pol D).euc (pol D) (∑ k, x k) = ∑ k, (pol D).euc (pol D) (x k) := by
    simp only [Pol.euc, Finset.mul_sum, Finset.sum_mul]
  let b (k) := (pol A).euc (pol D) (intMat ℝ (f k))
  have pos : (∑ k, b k * (b k)ᵀ).PosDef := by
    have one : ∑ k, b k * (pol D).euc (pol A) (intMat ℝ (s k)) = 1 := by
      simp only [b, ← Pol.euclidean_mul, ← euc_sum, ← int_mul, ← int_sum, onto, int_one, Pol.euclidean_one]
    refine .of_dotProduct_mulVec_pos (by simp [IsHermitian, transpose_sum]) fun x hx => ?_
    simp only [star_trivial, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec x, mulVec_transpose]
    obtain ⟨k, hk⟩ : ∃ k, x ᵥ* b k ≠ 0 := by
      by_contra! z
      exact hx (by simpa [vecMul_sum, ← vecMul_vecMul, z] using congrArg (x ᵥ* ·) one.symm)
    exact Finset.sum_pos' (fun k _ => dotProduct_star_self_nonneg _) ⟨k, by simp, dotProduct_star_self_pos_iff.2 hk⟩
  have comm : Commute (∑ k, b k * (b k)ᵀ) ((pol D).euc (pol D) (intMat ℝ D.F)) := .sum_left _ _ _ fun k _ => by
    simp only [commute_iff_eq, b, ← (hom (hf k)).euc_realAdjoint_eq_transpose, ← Pol.euclidean_mul, ← Pol.int_adj, ← int_mul, pol_ψ]
    rw [Matrix.mul_assoc, ← adj_linear (hf k), ← Matrix.mul_assoc, ← hf, Matrix.mul_assoc]
  obtain ⟨T, sym, cT, one⟩ : ∃ T, Tᵀ = T ∧ Commute T ((pol D).euc (pol D) (intMat ℝ D.F)) ∧
      T * (∑ k, b k * (b k)ᵀ) * T = 1 := by
    generalize ∑ k, b k * (b k)ᵀ = S at pos comm
    have c (u : ℝ → ℝ) : ContinuousOn u (spectrum ℝ S) := S.finite_real_spectrum.continuousOn u
    have sa : IsSelfAdjoint S := pos.1
    refine ⟨cfc (fun x => (√x)⁻¹) S, (cfc_predicate _ S : IsSelfAdjoint _), comm.cfc_real _, ?_⟩
    nth_rw 2 [← cfc_id' ℝ S]
    rw [← cfc_mul _ _ S (c _) (c _), ← cfc_mul _ _ S (c _) (c _), ← cfc_const_one ℝ S]
    refine cfc_congr fun x hx => ?_
    have := pos.isStrictlyPositive.spectrum_pos hx
    field_simp
    exact (Real.sq_sqrt this.le).symm
  obtain ⟨T, rfl⟩ : ∃ T₀, (pol D).euc (pol D) T₀ = T := ⟨(pol D).Q⁻¹ * T * (pol D).Q, by
    simp only [Pol.euc, mul_assoc, mul_nonsing_inv _ (pol D).Q_unit, mul_one, mul_nonsing_inv_cancel_left _ _ (pol D).Q_unit]⟩
  have cT : T * intMat ℝ D.F = intMat ℝ D.F * T := (pol D).euclidean_injective (pol D) (by simpa only [← Pol.euclidean_mul] using cT.eq)
  have lin (k) : intMat ℝ D.F * (T * intMat ℝ (f k)) = T * intMat ℝ (f k) * intMat ℝ A.F := by
    rw [← Matrix.mul_assoc, ← cT, Matrix.mul_assoc, ← int_mul, hf, int_mul, Matrix.mul_assoc]
  refine ⟨_, lin, (pol D).euclidean_injective (pol D) ?_⟩
  rw [Pol.euclidean_one, ← one, euc_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(pol D).euclidean_mul (pol A), (hom_of_commute_frobenius (lin k)).euc_realAdjoint_eq_transpose, (pol A).euclidean_mul (pol D), transpose_mul, sym]
  simp only [b, Matrix.mul_assoc]

theorem Pol.norm_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Pol ι) : ‖A.vec A 1‖ ≤ Fintype.card ι :=
  le_of_sq_le_sq (by rw [norm_one_sq]; exact_mod_cast Nat.le_self_pow two_ne_zero _) (by positivity)

theorem Pol.near_scalar {ι : Type} [Fintype ι] [DecidableEq ι] (A : Pol ι) {S : Matrix ι ι ℤ} {t : ℝ} (t0 : 0 < t)
    (le : ‖A.vec A (intMat ℝ S - t • 1)‖ ≤ t / 2) : S.det ≠ 0 ∧
    |(S.det : ℝ)| ≤ detBound (Fintype.card ι) (t * (Fintype.card ι + 1)) ∧
    t * ‖A.intMatrixToEuclidean A S.adjugate‖ ≤ 2 * Fintype.card ι * |(S.det : ℝ)| := by
  have low (x) : t * ‖A.intMatrixToEuclidean A x‖ ≤ 2 * ‖A.intMatrixToEuclidean A (S * x)‖ := by
    have a := (A.norm_mul_le A A _ (intMat ℝ x)).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
    rw [sub_mul, smul_one_mul, map_sub, map_smul, ← int_mul, ← intVec_eq_vec_intMat, ← intVec_eq_vec_intMat] at a
    have b := norm_le_insert (A.intMatrixToEuclidean A (S * x)) (t • A.intMatrixToEuclidean A x)
    rw [norm_smul, Real.norm_of_nonneg t0.le] at b
    linarith
  refine ⟨fun z => ?_, ?_, ?_⟩
  · obtain ⟨v, ne, e⟩ := exists_mulVec_eq_zero_iff.2 z
    have := low (replicateCol ι v)
    rw [← replicateCol_mulVec, e, replicateCol_zero, map_zero, norm_zero, mul_zero] at this
    have := (map_eq_zero_iff _ (A.intVec_injective A)).1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this t0))
    exact ne (funext fun i => congrFun₂ this i i)
  · have n : ‖A.vec A (intMat ℝ S)‖ ≤ t * (Fintype.card ι + 1) := by
      have := norm_le_insert' (A.vec A (intMat ℝ S)) (A.vec A (t • 1))
      rw [← map_sub, map_smul, norm_smul, Real.norm_of_nonneg t0.le] at this
      nlinarith [A.norm_one_le]
    rw [Int.cast_det, ← det_conj ((isUnit_iff_isUnit_det _).2 A.Q_unit), detBound, ← nsmul_eq_mul]
    exact det_le (abv := AbsoluteValue.abs) fun i j => (PiLp.norm_apply_le (A.vec A (intMat ℝ S)) (i, j)).trans n
  · refine (low _).trans ?_
    rw [mul_adjugate, map_smul, norm_zsmul ℝ, intVec_eq_vec_intMat, int_one, Real.norm_eq_abs]
    nlinarith [A.norm_one_le, abs_nonneg (S.det : ℝ)]

variable (A D) in
def Splits (κ : Type) [Fintype κ] (C K : ℝ) : Prop :=
  ∃ (m : ℕ) (f : κ → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (f' : κ → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ), 0 < m ∧ m ≤ K ∧ ∑ k, f k * f' k = m ∧
    ∀ k, (D.F * f k = f k * A.F ∧ ‖(pol A).intMatrixToEuclidean (pol D) (f k)‖ ≤ C * √m) ∧
      A.F * f' k = f' k * D.F ∧ ‖(pol D).intMatrixToEuclidean (pol A) (f' k)‖ ≤ C * √m

theorem splits_of_round {κ : Type} [Fintype κ] {f : κ → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ} {s : κ → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ}
    (hf : ∀ k, D.F * f k = f k * A.F) (onto : ∑ k, f k * s k = 1) {ρ : ℝ} {M N : ℕ} (hN : Fintype.card (HomologyBasisIndex g') = N)
    (round : ∀ φ, intMat ℝ D.F * φ = φ * intMat ℝ A.F →
      ∃ u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ, D.F * u = u * A.F ∧ ‖(pol A).vec (pol D) (intMat ℝ u - φ)‖ ≤ ρ)
    (M0 : 0 < M) (h1 : ρ ≤ M) (h2 : 2 * Fintype.card κ * (2 * N + 1) * ρ ≤ M) :
    Splits A D κ ((2 * N + 1) * (N + 1)) ((detBound N (M ^ 2 * (N + 1)) * M) ^ 2) := by
  obtain ⟨φ, lin, one⟩ := exists_isometry hf onto
  have φle (k) : ‖(pol A).vec (pol D) ((M : ℝ) • φ k)‖ ≤ M * N := by
    have : ∑ k, ‖(pol A).vec (pol D) (φ k)‖ ^ 2 = N := by
      rw [← hN, ← trace_one, ← one, trace_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← real_inner_self_eq_norm_sq, (hom_of_commute_frobenius (lin k)).inner, trace_mul_comm]
    rw [map_smul, norm_smul, Real.norm_natCast]
    gcongr
    refine le_of_sq_le_sq (((Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans this.le).trans ?_) (by positivity)
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  choose u hu near using fun k => round ((M : ℝ) • φ k) (by rw [Matrix.mul_smul, lin, Matrix.smul_mul])
  have ule (k) : ‖(pol A).intMatrixToEuclidean (pol D) (u k)‖ ≤ M * (N + 1) := by
    have := norm_le_insert' ((pol A).vec (pol D) (intMat ℝ (u k))) ((pol A).vec (pol D) ((M : ℝ) • φ k))
    rw [← map_sub, ← Pol.intVec_eq_vec_intMat] at this
    linarith [near k, φle k]
  obtain ⟨ne, dle, ale⟩ := (pol D).near_scalar (S := ∑ k, u k * adj A.ψ D.ψ (u k)) (t := M ^ 2) (by positivity) (by
    rw [← one, int_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, map_sum]
    refine (norm_sum_le_of_le (n := fun _ => M * (2 * N + 1) * ρ) _ fun k _ => ?_).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left h2 M.cast_nonneg])
    have hd : (pol A).Hom (pol D) (intMat ℝ (u k) - (M : ℝ) • φ k) := hom_of_commute_frobenius (by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, lin, Matrix.smul_mul, ← int_mul, hu, int_mul])
    have e : intMat ℝ (u k * adj A.ψ D.ψ (u k)) - (M : ℝ) ^ 2 • (φ k * (pol A).polarisationAdjoint (pol D) (φ k)) =
        (intMat ℝ (u k) - (M : ℝ) • φ k) * (pol A).polarisationAdjoint (pol D) (intMat ℝ (u k)) +
          (M : ℝ) • φ k * (pol A).polarisationAdjoint (pol D) (intMat ℝ (u k) - (M : ℝ) • φ k) := by
      rw [int_mul, ← pol_ψ A, ← pol_ψ D, Pol.int_adj]
      simp only [Pol.polarisationAdjoint, transpose_sub, transpose_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      module
    have := (norm_nonneg _).trans (near k)
    grw [e, map_add, norm_add_le, (pol D).norm_mul_le (pol A), (pol D).norm_mul_le (pol A), hd.norm_vec_realAdjoint,
      (hom (hu k)).norm_vec_realAdjoint, near, φle, ← Pol.intVec_eq_vec_intMat, ule]
    exact le_of_eq (by ring))
  have comm : Commute D.F (∑ k, u k * adj A.ψ D.ψ (u k)) := .sum_right _ _ _ fun k _ => by
    rw [commute_iff_eq, Matrix.mul_assoc, ← adj_linear (hu k), ← Matrix.mul_assoc, hu, Matrix.mul_assoc]
  generalize hS : ∑ k, u k * adj A.ψ D.ψ (u k) = S at ne dle ale comm
  have comm : D.F * S.adjugate = S.adjugate * D.F := by
    have := congrArg (S.adjugate * · * S.adjugate) comm.eq
    simp only [mul_assoc, mul_adjugate] at this
    simp only [← mul_assoc, adjugate_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at this
    exact Matrix.ext fun i j => mul_left_cancel₀ ne (congrFun₂ this.symm i j)
  have cast : (((S.det.natAbs * M) ^ 2 : ℕ) : ℝ) = (|(S.det : ℝ)| * M) ^ 2 := by simp
  rw [hN] at dle ale
  refine ⟨(S.det.natAbs * M) ^ 2, fun k => S.det • u k, fun k => (M ^ 2 : ℤ) • (adj A.ψ D.ψ (u k) * S.adjugate), by positivity,
    by rw [cast]; gcongr, ?_, fun k => ⟨⟨by rw [Matrix.mul_smul, hu, Matrix.smul_mul], ?_⟩, ?_, ?_⟩⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, ← Matrix.mul_assoc, ← Finset.sum_mul, hS, mul_adjugate, smul_smul]
    rw [← Int.cast_natCast (R := Matrix _ _ ℤ), ← zsmul_one]
    congr 1
    push_cast
    rw [mul_pow, sq_abs]; ring
  · rw [cast, Real.sqrt_sq (by positivity), map_smul, norm_zsmul ℝ, Real.norm_eq_abs]
    grw [ule]
    nlinarith [show 0 ≤ N * (N + 1) * (|(S.det : ℝ)| * M) by positivity]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, adj_linear (hu k), Matrix.mul_assoc, comm, Matrix.mul_assoc]
  · rw [cast, Real.sqrt_sq (by positivity), map_smul, norm_zsmul ℝ, Real.norm_of_nonneg (by positivity), ← pol_ψ A, ← pol_ψ D]
    grw [(pol D).inorm_mul_le (pol D), (hom (hu k)).norm_adj, ule]
    rw [Int.cast_pow, Int.cast_natCast]
    nlinarith [mul_le_mul_of_nonneg_left ale (show 0 ≤ M * (N + 1 : ℝ) by positivity),
      show 0 ≤ (N + 1) * (|(S.det : ℝ)| * M) by positivity]

def diff {S ι κ : Type} [CommRing S] [Fintype ι] [DecidableEq ι] [Fintype κ] (F' : Matrix κ κ S) (F : Matrix ι ι S) :
    ℕ → Module.End S (Matrix κ ι S)
  | 0 => 0
  | k + 1 => mulLeftLinearMap ι S F' ∘ₗ diff F' F k + mulRightLinearMap κ S (F ^ k)

theorem diff_succ {S ι κ : Type} [CommRing S] [Fintype ι] [DecidableEq ι] [Fintype κ] (F' : Matrix κ κ S) (F : Matrix ι ι S) (k u) :
    diff F' F (k + 1) u = F' * diff F' F k u + u * F ^ k := rfl

end One

variable {I : Index} {w : I → Weil h c₀} {A : ∀ i, DeligneModule g (w i).p (w i).P (w i).j}
  {D : ∀ i, DeligneModule g' (w i).p (w i).P (w i).j}

structure Seq (A : ∀ i, DeligneModule g (w i).p (w i).P (w i).j) : Prop where
  p : I.Moderate fun i => (w i).p
  F : HasModerateEntries fun i => (A i).F
  ψ : HasModerateEntries fun i => (A i).ψ

theorem moderate_detBound {B : I → ℝ} (n) (m : I.Moderate B) : I.Moderate fun i => detBound n (B i) :=
  .mul (.const _) (m.pow n)

theorem moderate_factorBound {p : I → ℝ} (n) (m : I.Moderate p) : I.Moderate fun i => factorBound n (p i) :=
  have b : I.Moderate fun i => idealBound n (p i) :=
    .add (.mul (.const _) (moderate_detBound _ (.pow (.pow (.mul (.const _) m) _) _))) (.const _)
  .mul (.add (.const _) (.mul (.const _) (moderate_detBound _ (.pow (.add (b.pow _) (.mul (.const _) (b.pow _))) _)))) b

namespace Seq
variable (a : Seq A) (d : Seq D)
include a

theorem inv : HasModerateEntries fun i => (A i).ψ⁻¹ := by simpa [inv_def, DeligneModule.principal] using modM_adjugate a.ψ

theorem coeff (k) : I.Moderate fun i => (w i).P.coeff k := by
  refine ((a.p.pow (2 * h - k)).mul (.const ((2 * h).choose k))).of_le (.of_forall fun i => ?_)
  simpa [(w i).degree] using coeff_le_of_roots_le (f := Int.castRingHom ℂ) (B := (w i).p) k (w i).ordinary.monic
    (IsAlgClosed.splits _) fun z hz => le_of_sq_le_sq (by
      rw [(w i).ordinary.weil z (mem_aroots.1 hz).2]; exact_mod_cast Nat.le_self_pow two_ne_zero _) (by positivity)

include d

theorem norm {f : I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ} (m : HasModerateEntries f) (lin : ∀ᶠ i in I.𝒰, (D i).F * f i = f i * (A i).F) :
    I.Moderate fun i => ‖(pol (A i)).intMatrixToEuclidean (pol (D i)) (f i)‖ := by
  have : I.Moderate fun i => nsq (A i).ψ (D i).ψ (f i) :=
    mod_sum fun k => modM_mul (modM_mul (modM_mul a.inv (modM_transpose m)) d.ψ) m k k
  refine (this.add (.const 1)).of_le (lin.mono fun i e => ?_)
  rw [← pol_ψ, ← pol_ψ, (hom e).nsq, abs_norm]
  nlinarith [norm_nonneg ((pol (A i)).intMatrixToEuclidean (pol (D i)) (f i))]

theorem exists_span : ∃ E : HomologyBasisIndex g' × HomologyBasisIndex g → I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ, (∀ k, HasModerateEntries (E k)) ∧
    (∀ k i, (D i).F * E k i = E k i * (A i).F) ∧
    ∀ i φ, intMat ℝ (D i).F * φ = φ * intMat ℝ (A i).F → ∃ c : _ → ℝ, ∑ k, c k • intMat ℝ (E k i) = φ := by
  refine ⟨fun k i => ∑ n ∈ .range (2 * h + 1), (w i).P.coeff n • diff (D i).F (A i).F n (single k.1 k.2 1),
    fun k => modM_sum fun n => modM_smul (a.coeff n) ?_, fun k i => ?_, fun i φ lin => ?_⟩
  · induction n with
    | zero => exact modM_const 0
    | succ n ih => simpa only [diff_succ] using modM_add (modM_mul d.F ih) (modM_mul (modM_const (single k.1 k.2 1)) (modM_pow a.F n))
  · dsimp only
    generalize single k.1 k.2 (1 : ℤ) = u
    have key (n : ℕ) : (D i).F * diff (D i).F (A i).F n u = diff (D i).F (A i).F n u * (A i).F + ((D i).F ^ n * u - u * (A i).F ^ n) := by
      induction n with
      | zero => simp [diff]
      | succ n ih =>
        rw [diff_succ, pow_succ', pow_succ]
        nth_rw 1 [ih]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
    have r1 := congrArg (· * u) (D i).root
    have r2 := congrArg (u * ·) (A i).root
    simp only [aeval_eq_sum_range, (w i).degree, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul] at r1 r2
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, key, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [add_eq_left, sub_eq_zero]
    exact (r1.trans (Matrix.zero_mul _)).trans (r2.trans (Matrix.mul_zero _)).symm
  · obtain ⟨x, y, e⟩ : ((w i).P.map (algebraMap ℤ ℝ)).Separable := by
      simpa only [Polynomial.map_map, RingHom.ext_int (RingHom.comp ..) (algebraMap ℤ ℝ)] using
        (w i).ordinary.separable.map (f := algebraMap ℚ ℝ)
    have e : aeval (intMat ℝ (A i).F) y * aeval (intMat ℝ (A i).F) (derivative (w i).P) = 1 := by
      simpa only [map_add, map_mul, derivative_map, aeval_map_algebraMap, ← int_aeval _ (w i).P, (A i).root, int_zero, mul_zero,
        zero_add, map_one] using congrArg (aeval (intMat ℝ (A i).F)) e
    obtain ⟨u, lin', rfl⟩ : ∃ u, intMat ℝ (D i).F * u = u * intMat ℝ (A i).F ∧ u * aeval (intMat ℝ (A i).F) (derivative (w i).P) = φ :=
      ⟨φ * aeval (intMat ℝ (A i).F) y, by rw [← Matrix.mul_assoc, lin, Matrix.mul_assoc, Matrix.mul_assoc, aeval_semiconj rfl],
        by rw [Matrix.mul_assoc, e, Matrix.mul_one]⟩
    have h1 (n x) : intMat ℝ (diff (D i).F (A i).F n x) = diff (intMat ℝ (D i).F) (intMat ℝ (A i).F) n (intMat ℝ x) := by
      induction n with
      | zero => exact int_zero
      | succ n ih => rw [diff_succ, diff_succ, int_add, int_mul, int_mul, ih, int_pow]
    have h2 (n) : diff (intMat ℝ (D i).F) (intMat ℝ (A i).F) n u = u * aeval (intMat ℝ (A i).F) (derivative (X ^ n : ℤ[X])) := by
      induction n with
      | zero => simp [diff]
      | succ n ih =>
        rw [diff_succ, ih, ← Matrix.mul_assoc, lin', pow_succ', derivative_mul, derivative_X, one_mul, map_add, map_mul, aeval_X_pow,
          aeval_X, Matrix.mul_add, Matrix.mul_assoc, add_comm]
    have h3 : ∑ k : HomologyBasisIndex g' × HomologyBasisIndex g, u k.1 k.2 • intMat ℝ (single k.1 k.2 1) = u := by
      ext; simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]
    refine ⟨fun k => u k.1 k.2, ?_⟩
    conv_rhs => enter [2, 2]; rw [(w i).P.as_sum_range, (w i).degree]
    simp only [int_sum, Finset.smul_sum, map_sum, Matrix.mul_sum, ← smul_X_eq_monomial, map_smul, Matrix.mul_smul, ← h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    conv_rhs => rw [← h3]
    simp only [map_sum, Finset.smul_sum, map_smul, int_smul, h1, smul_comm ((w i).P.coeff n)]

theorem modM {f : I → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ} {r : I → ℝ} (m : I.Moderate r)
    (H : ∀ᶠ i in I.𝒰, (D i).F * f i = f i * (A i).F ∧ ‖(pol (A i)).intMatrixToEuclidean (pol (D i)) (f i)‖ ≤ r i) : HasModerateEntries f := by
  obtain ⟨E, mE, lin, sp⟩ := a.exists_span d
  have mB := (m.abs.add (.const 1)).add (.sum (s := .univ) fun k _ => a.norm d (mE k) (.of_forall (lin k)))
  refine fun x y => (Index.Moderate.sum (s := .univ) fun k _ =>
    (moderate_detBound (Fintype.card (HomologyBasisIndex g' × HomologyBasisIndex g)) (mB.pow 2)).mul (mE k x y).abs).of_le (H.mono fun i ⟨e, le⟩ => ?_)
  have s0 : 0 ≤ ∑ k, ‖(pol (A i)).intMatrixToEuclidean (pol (D i)) (E k i)‖ := by positivity
  obtain ⟨n, n0, -, hn⟩ := exists_denominator (v := fun k => (pol (A i)).intMatrixToEuclidean (pol (D i)) (E k i))
    (B := |r i| + 1 + ∑ k, ‖(pol (A i)).intMatrixToEuclidean (pol (D i)) (E k i)‖) (by linarith [abs_nonneg (r i)])
    (fun k l => ⟨_, (hom (lin k i)).inner_eq_trace_adj_mul _⟩) fun k => le_add_of_nonneg_of_le (by positivity)
      (Finset.single_le_sum (f := fun k => ‖(pol (A i)).intMatrixToEuclidean (pol (D i)) (E k i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k))
  obtain ⟨c, hc⟩ := sp i (intMat ℝ (f i)) (by rw [← int_mul, e, int_mul])
  obtain ⟨c, eq, small⟩ := hn ((pol (A i)).intMatrixToEuclidean (pol (D i)) (f i))
    ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, by simp only [Pol.intVec_eq_vec_intMat, ← hc, map_sum, map_smul]⟩)
    fun k => ⟨_, (hom (lin k i)).inner_eq_trace_adj_mul _⟩
  have small := small (by linarith [le_abs_self (r i)])
  have eq : n • f i = ∑ k, c k • E k i := (pol (A i)).intVec_injective (pol (D i)) (by simpa only [map_sum, map_smul] using eq)
  have eq : (n : ℝ) * f i x y = ∑ k, (c k : ℝ) * E k i x y := by
    norm_cast; simpa only [Matrix.sum_apply] using! congrFun₂ eq x y
  refine (le_mul_of_one_le_left (a := |(n : ℝ)|) (abs_nonneg _) (by exact_mod_cast Int.one_le_abs n0.ne')).trans ?_
  rw [← abs_mul, eq]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => by grw [abs_mul, small])

theorem exists_round : ∃ ρ, I.Moderate ρ ∧ (∀ i, 0 ≤ ρ i) ∧ ∀ i φ, intMat ℝ (D i).F * φ = φ * intMat ℝ (A i).F →
    ∃ u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ, ((D i).F * u = u * (A i).F ∧ ‖(pol (A i)).vec (pol (D i)) (intMat ℝ u - φ)‖ ≤ ρ i) ∧
      ∀ x y, |(intMat ℝ u - φ) x y| ≤ ρ i := by
  obtain ⟨E, mE, lin, sp⟩ := a.exists_span d
  refine ⟨_, .sum (s := .univ) fun k _ => (a.norm d (mE k) (.of_forall (lin k))).add
    (.sum (s := .univ) fun (x : HomologyBasisIndex g' × HomologyBasisIndex g) _ => (mE k x.1 x.2).abs), fun i => by positivity, fun i φ e => ?_⟩
  obtain ⟨c, rfl⟩ := sp i φ e
  have le (k) : |(round (c k) : ℝ) - c k| ≤ 1 := by rw [abs_sub_comm]; linarith [abs_sub_round (c k)]
  refine ⟨∑ k, round (c k) • E k i, ?_⟩
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, lin, true_and, int_sum, int_smul',
    ← Finset.sum_sub_distrib, ← sub_smul, map_sum, map_smul, Matrix.sum_apply]
  refine ⟨norm_sum_le_of_le _ fun k _ => le_add_of_le_of_nonneg ?_ (by positivity), fun x y =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => le_add_of_nonneg_of_le (by positivity) ?_)⟩
  · grw [norm_smul, Real.norm_eq_abs, le, one_mul, Pol.intVec_eq_vec_intMat]
  · grw [Matrix.smul_apply, smul_eq_mul, abs_mul, le, one_mul]
    exact Finset.single_le_sum (f := fun x : HomologyBasisIndex g' × HomologyBasisIndex g => |(E k i x.1 x.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (x, y))

theorem splits (κ : Type) [Fintype κ] : ∃ C K, 0 ≤ C ∧ I.Moderate K ∧ ∀ i (f : κ → Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ)
    (s : κ → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ), (∀ k, (D i).F * f k = f k * (A i).F) → ∑ k, f k * s k = 1 → Splits (A i) (D i) κ C (K i) := by
  obtain ⟨ρ, m, ρ0, H⟩ := a.exists_round d
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 2 * Fintype.card κ * (2 * Fintype.card (HomologyBasisIndex g') + 1) = t := ⟨_, rfl⟩
  have t0 (i) : 0 ≤ t * ρ i := mul_nonneg (ht ▸ by positivity) (ρ0 i)
  have mM : I.Moderate fun i => ⌈t * ρ i + ρ i + 1⌉₊ := (((((Index.Moderate.const t).mul m).add m).add (.const 1)).add (.const 1)).of_le
    (.of_forall fun i => by rw [Nat.abs_cast]; exact (Nat.ceil_lt_add_one (by linarith [t0 i, ρ0 i])).le)
  refine ⟨_, _, ?_, ?_, fun i f s lin onto => splits_of_round (M := ⌈t * ρ i + ρ i + 1⌉₊) lin onto rfl
    (fun φ e => (H i φ e).imp fun _ => And.left) (Nat.ceil_pos.2 ?_) (le_trans ?_ (Nat.le_ceil _)) (ht ▸ le_trans ?_ (Nat.le_ceil _))⟩
  · positivity
  · exact ((moderate_detBound _ ((mM.pow 2).mul (.const _))).mul mM).pow 2
  all_goals linarith [t0 i, ρ0 i]

omit d

omit a in
theorem _root_.ShtukaTheory.Abelian.Order.Lifts.J_sq {w : Weil h c₀} (A : DeligneModule g w.p w.P w.j) : (pol A).J * (pol A).J = -1 := by
  obtain ⟨q, e⟩ := w.sq
  have := congrArg (aeval (intMat ℝ A.F)) e
  rwa [map_mul, real_root, zero_mul, map_add, map_one, map_pow, sq, add_eq_zero_iff_eq_neg] at this

theorem J (x y) : I.Moderate fun i => (pol (A i)).J x y := by
  obtain ⟨ρ, m, -, H⟩ := a.exists_round a
  choose u hu near using fun i => H i (pol (A i)).J (aeval_semiconj rfl _).symm
  have := a.modM a (f := u) (m.add (.const (Fintype.card (HomologyBasisIndex g)))) (.of_forall fun i => ⟨(hu i).1, by
    have h1 := norm_le_insert' ((pol (A i)).vec (pol (A i)) (intMat ℝ (u i))) ((pol (A i)).vec (pol (A i)) (pol (A i)).J)
    have h2 : ‖(pol (A i)).vec (pol (A i)) (pol (A i)).J‖ ≤ ‖(pol (A i)).vec (pol (A i)) 1‖ := le_of_sq_le_sq (by
      rw [Pol.norm_one_sq, ← real_inner_self_eq_norm_sq, Pol.Hom.inner rfl, Pol.realAdjoint_J, neg_mul, J_sq]; simp) (norm_nonneg _)
    rw [← map_sub, ← Pol.intVec_eq_vec_intMat] at h1
    linarith [(hu i).2, (pol (A i)).norm_one_le]⟩)
  refine ((this x y).abs.add m).of_le (.of_forall fun i => ?_)
  have : |u i x y - (pol (A i)).J x y| ≤ ρ i := near i x y
  linarith [abs_sub_abs_le_abs_sub ((pol (A i)).J x y) (u i x y), abs_sub_comm ((pol (A i)).J x y) (u i x y)]

theorem lengths : ∃ c, I.Moderate c ∧ ∀ i t, 0 ≤ c i ∧ ‖t‖ ^ 2 ≤ c i ^ 2 * (pol (A i)).len t ∧ (pol (A i)).len t ≤ c i ^ 2 * ‖t‖ ^ 2 := by
  have cs (M : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ) (t) : (M *ᵥ t) ⬝ᵥ M *ᵥ t ≤ |(M * Mᵀ).trace| * t ⬝ᵥ t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (dotProduct_star_self_nonneg t))
    simp only [trace, diag, mul_apply, transpose_apply, dotProduct, ← sq]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => Finset.sum_mul_sq_le_sq_mul_sq .univ (M k) t
  have tr {M : I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} (m : HasModerateEntries M) : I.Moderate fun i => |((pol (A i)).Jᵀ * intMat ℝ (M i)).trace| :=
    .abs (.sum fun k _ => .sum (s := .univ) fun l _ => (a.J l k).mul (m l k))
  refine ⟨_, (((tr a.ψ).mul (.const (Fintype.card (HomologyBasisIndex g)))).add (tr a.inv)).add (.const 1), fun i t => ⟨by positivity, ?_⟩⟩
  have sq' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≤ (x + y + 1) ^ 2 ∧ y ≤ (x + y + 1) ^ 2 := by constructor <;> nlinarith
  rw [Pol.len_eq]
  constructor
  · have := cs (pol (A i)).Q⁻¹ ((pol (A i)).Q *ᵥ t)
    rw [mulVec_mulVec, nonsing_inv_mul _ (pol (A i)).Q_unit, one_mulVec, transpose_nonsing_inv, ← Matrix.mul_inv_rev, Pol.gram,
      inv_eq_right_inv (B := -(intMat ℝ (pol (A i)).ψ⁻¹ * (pol (A i)).Jᵀ)) (by
        rw [mul_neg, mul_assoc, ← mul_assoc (intMat ℝ _), Pol.mul_inv, one_mul, ← transpose_mul, J_sq]; simp),
      trace_neg, abs_neg, trace_mul_comm] at this
    refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_right (sq' (by positivity) (by positivity)).2 (dotProduct_star_self_nonneg _)))
    refine (Real.le_sqrt (norm_nonneg _) (dotProduct_star_self_nonneg t)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      Real.abs_le_sqrt ?_)
    rw [sq]
    exact Finset.single_le_sum (f := fun k => t k * t k) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)
  · have := cs (pol (A i)).Q t
    rw [trace_mul_comm, Pol.gram] at this
    refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (sq' (by positivity) (by positivity)).1 (sq_nonneg _)))
    rw [mul_assoc, ← nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_) (abs_nonneg _)
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm t k) 2

end Seq
end ShtukaTheory.Abelian.Order.Lifts
