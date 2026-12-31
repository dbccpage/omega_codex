import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
section

open Polynomial

namespace FramedDeformation.LinearFactorReversal

variable {K : Type*} [Field K]

noncomputable def lin (S : Multiset K) : K[X] := (S.map fun a => X - C a).prod

lemma lin_natDegree (S : Multiset K) : (lin S).natDegree = Multiset.card S :=
  natDegree_multiset_prod_X_sub_C_eq_card S

lemma lin_monic (S : Multiset K) : (lin S).Monic :=
  monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a

lemma lin_cons (a : K) (S : Multiset K) : lin (a ::ₘ S) = (X - C a) * lin S := by
  simp [lin]

lemma res_lin (S : Multiset K) (g : K[X]) (n : ℕ) (hg : g.natDegree ≤ n) :
    resultant (lin S) g (Multiset.card S) n = (S.map fun a => g.eval a).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    have h := resultant_C_zero_left g (1 : K) n
    simp [lin] at h ⊢
  | cons a S ih =>
    have h2 : Multiset.card (a ::ₘ S) = (X - C a).natDegree + (lin S).natDegree := by
      rw [lin_natDegree, natDegree_X_sub_C, Multiset.card_cons, add_comm]
    rw [lin_cons, h2, resultant_mul_left _ _ _ n hg, lin_natDegree, ih, natDegree_X_sub_C]
    have h3 : resultant (X - C a) g 1 n = g.eval a := by
      have h4 := resultant_X_sub_C_pow_left a g 1 n hg
      rwa [pow_one, pow_one] at h4
    rw [h3, Multiset.map_cons, Multiset.prod_cons]

noncomputable def dp [DecidableEq K] (S : Multiset K) : K :=
  (S.map fun a => ((S.erase a).map fun b => a - b).prod).prod

lemma phi_lin [DecidableEq K] (S : Multiset K) :
    resultant (lin S) (derivative (lin S)) (Multiset.card S) (Multiset.card S - 1) = dp S := by
  rw [res_lin S _ _ (by rw [← lin_natDegree S]; exact natDegree_derivative_le _)]
  unfold dp
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  exact eval_multiset_prod_X_sub_C_derivative ha

lemma dp_eq_zero [DecidableEq K] (S : Multiset K) (h : ¬ S.Nodup) : dp S = 0 := by
  rw [Multiset.nodup_iff_count_le_one] at h
  simp only [not_forall, not_le] at h
  obtain ⟨x, hx⟩ := h
  have hxS : x ∈ S := Multiset.count_pos.mp (by omega)
  have hx2 : x ∈ S.erase x := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
  unfold dp
  apply Multiset.prod_eq_zero
  rw [Multiset.mem_map]
  refine ⟨x, hxS, ?_⟩
  apply Multiset.prod_eq_zero
  rw [Multiset.mem_map]
  exact ⟨x, hx2, sub_self x⟩

lemma reverse_X_sub_C₂ (a : K) (ha : a ≠ 0) : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C]
  rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha]
  have h1 : (1 : K[X]).reverse = 1 := by simpa using reverse_C (1 : K)
  have hx : (X : K[X]).reverse = 1 := by
    have h5 := reverse_mul_X (1 : K[X])
    rw [one_mul, h1] at h5
    exact h5
  rw [hx]
  simp only [natDegree_X, pow_one, C_neg, C_1]
  ring

lemma reverse_lin (S : Multiset K) (h0 : (0 : K) ∉ S) :
    (lin S).reverse = C ((S.map fun a => -a).prod) * lin (S.map fun a => a⁻¹) := by
  induction S using Multiset.induction_on with
  | empty => simpa [lin] using reverse_C (1 : K)
  | cons a S ih =>
    have ha : a ≠ 0 := fun h => h0 (h ▸ Multiset.mem_cons_self _ _)
    have hS : (0 : K) ∉ S := fun h => h0 (Multiset.mem_cons_of_mem h)
    rw [lin_cons, reverse_mul_of_domain, ih hS, reverse_X_sub_C₂ a ha]
    simp only [Multiset.map_cons, Multiset.prod_cons, lin_cons, C_mul]
    ring

end FramedDeformation.LinearFactorReversal
end
section

open Polynomial

namespace FramedDeformation.CharpolyInverseLinearFactors

open FramedDeformation.LinearFactorReversal

variable {K : Type*} [Field K]

noncomputable def pol {m : ℕ} (e : Fin m → K) : K[X] :=
  X ^ m + ∑ k : Fin m, C ((-1) ^ (k.val + 1) * e k) * X ^ (m - 1 - k.val)

noncomputable def universalMonicPolynomial (K : Type*) [Field K] (m : ℕ) : (MvPolynomial (Fin m) K)[X] :=
  X ^ m + ∑ k : Fin m, C ((-1) ^ (k.val + 1) * MvPolynomial.X k) * X ^ (m - 1 - k.val)

lemma pol_eq_map {m : ℕ} (e : Fin m → K) : pol e = (universalMonicPolynomial K m).map (MvPolynomial.eval e) := by
  simp [pol, universalMonicPolynomial, Polynomial.map_sum]

noncomputable def phi {R : Type*} [CommRing R] (m : ℕ) (f : R[X]) : R := resultant f (derivative f) m (m - 1)

lemma phi_pol_cont [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) :
    Continuous fun e : Fin m → K => phi m (pol e) := by
  have h : (fun e : Fin m → K => phi m (pol e)) =
      fun e => MvPolynomial.eval e (phi m (universalMonicPolynomial K m)) := by
    funext e
    rw [phi, phi, pol_eq_map, derivative_map, resultant_map_map]
  rw [h]
  exact MvPolynomial.continuous_eval _

lemma sgn_sq (k : ℕ) (x : K) : (-1) ^ (k + 1) * ((-1) ^ (k + 1) * x) = x := by
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

lemma eq_pol {m : ℕ} (f : K[X]) (hf : f.Monic) (hd : f.natDegree = m) :
    f = pol (fun k : Fin m => (-1) ^ (k.val + 1) * f.coeff (m - 1 - k.val)) := by
  conv_lhs => rw [hf.as_sum, hd]
  unfold pol
  congr 1
  simp only [sgn_sq]
  rw [Fin.sum_univ_eq_sum_range (fun j => C (f.coeff (m - 1 - j)) * X ^ (m - 1 - j)) m]
  exact (Finset.sum_range_reflect (fun j => C (f.coeff j) * X ^ j) m).symm

lemma lin_eq_pol {m : ℕ} (S : Multiset K) (hS : Multiset.card S = m) :
    lin S = pol (fun k : Fin m => S.esymm (k.val + 1)) := by
  rw [eq_pol (lin S) (lin_monic S) ((lin_natDegree S).trans hS)]
  congr 1
  funext k
  have hk := k.isLt
  unfold lin
  rw [Multiset.prod_X_sub_C_coeff S (by omega), hS]
  have e : m - (m - 1 - k.val) = k.val + 1 := by omega
  rw [e, sgn_sq]

variable {m : ℕ}

lemma charpoly_lin [IsAlgClosed K] (M : Matrix (Fin m) (Fin m) K) :
    M.charpoly = lin M.charpoly.roots :=
  (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic M)

lemma card_roots [IsAlgClosed K] (M : Matrix (Fin m) (Fin m) K) :
    Multiset.card M.charpoly.roots = m := by
  rw [← lin_natDegree, ← charpoly_lin, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

lemma zero_not_mem [IsAlgClosed K] (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M) :
    (0 : K) ∉ M.charpoly.roots := by
  intro h
  have h1 : M.det = 0 := by rw [Matrix.det_eq_prod_roots_charpoly]; exact Multiset.prod_eq_zero h
  exact ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero h1

lemma charpoly_inv_lin [IsAlgClosed K] (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M) :
    M⁻¹.charpoly = lin (M.charpoly.roots.map fun a => a⁻¹) := by
  have h0 := zero_not_mem M hM
  set S := M.charpoly.roots with hSdef
  have hA : M.charpoly = lin S := charpoly_lin M
  have key : M⁻¹.charpoly = C ((-1) ^ m * Ring.inverse M.det * (S.map fun a => -a).prod) *
      lin (S.map fun a => a⁻¹) := by
    rw [Matrix.charpoly_inv M hM, ← Matrix.reverse_charpoly, hA, reverse_lin S h0, Fintype.card_fin]
    simp only [C_mul, C_pow, C_neg, C_1]
    ring
  have hc : (-1) ^ m * Ring.inverse M.det * (S.map fun a => -a).prod = 1 := by
    have h2 := congrArg leadingCoeff key
    rw [(Matrix.charpoly_monic _).leadingCoeff, leadingCoeff_mul, leadingCoeff_C,
      (lin_monic _).leadingCoeff, mul_one] at h2
    exact h2.symm
  rw [key, hc, C_1, one_mul]

end FramedDeformation.CharpolyInverseLinearFactors
end
section

namespace FramedDeformation.InverseDifferenceProductNorm

open FramedDeformation.LinearFactorReversal

variable {K : Type*} [NormedField K]

lemma norm_mprod {ι : Type*} (S : Multiset ι) (f : ι → K) :
    ‖(S.map f).prod‖ = (S.map fun a => ‖f a‖).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [norm_mul, ih]

lemma norm_inv_sub (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a⁻¹ - b⁻¹‖ = ‖a - b‖ / (‖a‖ * ‖b‖) := by
  rw [inv_sub_inv ha hb, norm_div, norm_mul, norm_sub_rev]

lemma dp_inv [DecidableEq K] (S : Multiset K) :
    dp (S.map fun a => a⁻¹) = (S.map fun a => ((S.erase a).map fun b => a⁻¹ - b⁻¹).prod).prod := by
  unfold dp
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  show (((S.map fun a => a⁻¹).erase a⁻¹).map fun b => a⁻¹ - b).prod = _
  rw [← Multiset.map_erase _ inv_injective, Multiset.map_map]
  rfl

lemma norm_dp_inv [DecidableEq K] (S : Multiset K) (h0 : (0 : K) ∉ S) :
    ‖dp S‖ = ‖dp (S.map fun a => a⁻¹)‖ * ‖S.prod‖ ^ (2 * (Multiset.card S - 1)) := by
  rcases Multiset.empty_or_exists_mem S with rfl | ⟨x0, hx0⟩
  · simp [dp]
  set P := ‖S.prod‖ with hP
  have hPS : P = (S.map fun a => ‖a‖).prod := by
    simpa using norm_mprod S id
  have hP0 : P ≠ 0 := by rw [hP, norm_ne_zero_iff]; exact Multiset.prod_ne_zero h0
  have hne : ∀ a ∈ S, a ≠ 0 := fun a ha h => h0 (h ▸ ha)
  have hk : 1 ≤ Multiset.card S := Multiset.card_pos_iff_exists_mem.mpr ⟨x0, hx0⟩
  rw [dp_inv]
  unfold dp
  rw [norm_mprod, norm_mprod]
  simp only [norm_mprod]
  have e2 : ∀ a ∈ S, ((S.erase a).map fun b => ‖a - b‖).prod =
      ((S.erase a).map fun b => ‖a⁻¹ - b⁻¹‖).prod * (‖a‖ ^ (Multiset.card S - 1) * (P / ‖a‖)) := by
    intro a ha
    have ha0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (hne a ha)
    have h3 : ((S.erase a).map fun b => ‖a - b‖) =
        ((S.erase a).map fun b => ‖a⁻¹ - b⁻¹‖ * (‖a‖ * ‖b‖)) := by
      apply Multiset.map_congr rfl
      intro b hb
      have hb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr (hne b (Multiset.mem_of_mem_erase hb))
      rw [norm_inv_sub a b (hne a ha) (hne b (Multiset.mem_of_mem_erase hb))]
      field_simp
    rw [h3, Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, Multiset.card_erase_of_mem ha]
    have h4 := Multiset.prod_map_erase (f := fun b => ‖b‖) ha
    rw [← hPS] at h4
    rw [← h4, mul_div_cancel_left₀ _ ha0]
    simp only [Nat.pred_eq_sub_one]
  rw [Multiset.map_congr rfl e2, Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.prod_map_pow,
    Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate, ← hPS]
  congr 1
  obtain ⟨j, hj⟩ : ∃ j, Multiset.card S = j + 1 := ⟨Multiset.card S - 1, by omega⟩
  rw [hj, Nat.add_sub_cancel]
  field_simp
  ring

end FramedDeformation.InverseDifferenceProductNorm
end
section

open Polynomial

namespace FramedDeformation.CharpolyInverseBound

open FramedDeformation.LinearFactorReversal FramedDeformation.CharpolyInverseLinearFactors FramedDeformation.InverseDifferenceProductNorm

variable {K : Type*} [NormedField K] [IsAlgClosed K] {m : ℕ}

lemma phi_charpoly_eq (M : Matrix (Fin m) (Fin m) K) [DecidableEq K] :
    phi m M.charpoly = dp M.charpoly.roots := by
  have h := phi_lin M.charpoly.roots
  rw [CharpolyInverseLinearFactors.card_roots, ← charpoly_lin] at h
  exact h

lemma phi_charpoly_inv_eq (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M) [DecidableEq K] :
    phi m M⁻¹.charpoly = dp (M.charpoly.roots.map fun a => a⁻¹) := by
  have h := phi_lin (M.charpoly.roots.map fun a => a⁻¹)
  rw [Multiset.card_map, CharpolyInverseLinearFactors.card_roots, ← charpoly_inv_lin M hM] at h
  exact h

omit [IsAlgClosed K] in
lemma norm_phi_charpoly (M : Matrix (Fin m) (Fin m) K) (hm : 1 ≤ m) :
    ‖phi m M.charpoly‖ = ‖M.charpoly.discr‖ := by
  have hd : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hpos : 0 < M.charpoly.degree := by
    rw [← natDegree_pos_iff_degree_pos, hd]; omega
  have h := resultant_deriv hpos
  rw [hd, (Matrix.charpoly_monic M).leadingCoeff, mul_one] at h
  rw [phi, h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

omit [IsAlgClosed K] in
lemma norm_det_le (M : Matrix (Fin m) (Fin m) K) (hint : ∀ j k, ‖M j k‖ ≤ 1) :
    ‖M.det‖ ≤ (m.factorial : ℝ) := by
  have h := Matrix.det_le (abv := NormedField.toAbsoluteValue K) (x := (1 : ℝ)) (A := M)
    (fun j k => hint j k)
  simp only [Fintype.card_fin, one_pow, nsmul_eq_mul, mul_one] at h
  exact h

lemma phi_inv_bound (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M) (hint : ∀ j k, ‖M j k‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ ‖M.charpoly.discr‖) (hm : 1 ≤ m) :
    δ / (m.factorial : ℝ) ^ (2 * (m - 1)) ≤ ‖phi m M⁻¹.charpoly‖ := by
  classical
  have h0 := zero_not_mem M hM
  have e := norm_dp_inv M.charpoly.roots h0
  rw [← phi_charpoly_eq, norm_phi_charpoly M hm, ← phi_charpoly_inv_eq M hM, CharpolyInverseLinearFactors.card_roots,
    ← Matrix.det_eq_prod_roots_charpoly] at e
  have hP : 0 < ‖M.det‖ := norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hPe : 0 < ‖M.det‖ ^ (2 * (m - 1)) := pow_pos hP _
  have hle : ‖M.det‖ ^ (2 * (m - 1)) ≤ (m.factorial : ℝ) ^ (2 * (m - 1)) :=
    pow_le_pow_left₀ hP.le (norm_det_le M hint) _
  calc δ / (m.factorial : ℝ) ^ (2 * (m - 1)) ≤ δ / ‖M.det‖ ^ (2 * (m - 1)) :=
        div_le_div_of_nonneg_left hδ.le hPe hle
    _ ≤ ‖M.charpoly.discr‖ / ‖M.det‖ ^ (2 * (m - 1)) := div_le_div_of_nonneg_right hd hPe.le
    _ = ‖phi m M⁻¹.charpoly‖ := by rw [e, mul_div_cancel_right₀ _ hPe.ne']

end FramedDeformation.CharpolyInverseBound
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.TraceGramDeterminant

theorem trace_mul_eq_zero {K : Type} [Field K] {m : ℕ} (Y : Matrix (Fin m) (Fin m) K)
    (h : ∀ X : Matrix (Fin m) (Fin m) K, (X * Y).trace = 0) : Y = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  rw [Matrix.trace_single_mul] at this
  simpa using this

theorem gram_det_ne {K : Type} [Field K] {m : ℕ}
    (b : Module.Basis (Fin m × Fin m) K (Matrix (Fin m) (Fin m) K)) :
    (Matrix.of fun i j => (b i * b j).trace).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  set Y : Matrix (Fin m) (Fin m) K := ∑ j, v j • b j with hY
  have hb : ∀ i, (b i * Y).trace = 0 := by
    intro i
    have := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [hY, Finset.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hall : ∀ X : Matrix (Fin m) (Fin m) K, (X * Y).trace = 0 := by
    intro X
    rw [← b.sum_repr X, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, hb k, smul_zero]
  have hY0 : Y = 0 := trace_mul_eq_zero Y hall
  apply hv
  exact funext ((Fintype.linearIndependent_iff.1 b.linearIndependent) v (hY ▸ hY0))

theorem basis_in_span {K : Type} [Field K] {m : ℕ} (s : Set (Matrix (Fin m) (Fin m) K))
    (hs : Submodule.span K s = ⊤) :
    ∃ b : Module.Basis (Fin m × Fin m) K (Matrix (Fin m) (Fin m) K), ∀ i, b i ∈ s := by
  let b0 := Module.Basis.ofSpan (K := K) (s := s) hs.ge
  let e := b0.indexEquiv (Matrix.stdBasis K (Fin m) (Fin m))
  refine ⟨b0.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset hs.ge ⟨_, rfl⟩

end FramedDeformation.TraceGramDeterminant
end
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions

noncomputable section
namespace FramedDeformation.PrimitiveRootResidueDvd

lemma exists_prim (N : ℕ) (hN : 0 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  have : NeZero (N : Qb) := ⟨by exact_mod_cast hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N Qb)
    (Polynomial.degree_cyclotomic_pos N Qb hN).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).1 hζ⟩

lemma smul_coe (g : G) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl

lemma card_ne_zero {F : Fld} {P : Ideal Zb} {φ : G} (h : IsFrob F P φ) (hP : P ≠ ⊤) :
    Nat.card (𝓞 F ⧸ P.under (𝓞 F)) ≠ 0 := by
  intro h0
  apply hP
  have h1 := h.2 0
  rw [h0, pow_zero, smul_zero, zero_sub] at h1
  exact (Ideal.eq_top_iff_one _).2 (by simpa using P.neg_mem h1)

lemma dec_of_frob {F : Fld} {P : Ideal Zb} [hP : P.IsPrime] {φ : G} (h : IsFrob F P φ) :
    φ ∈ Dec P := by
  have hq : 0 < Nat.card (𝓞 F ⧸ P.under (𝓞 F)) := Nat.pos_of_ne_zero (card_ne_zero h hP.ne_top)
  refine mem_Dec_of fun x => ?_
  have h2 := h.2 x
  constructor
  · intro hx
    have h3 := P.sub_mem hx h2
    rw [sub_sub_cancel] at h3
    exact hP.mem_of_pow_mem _ h3
  · intro hx
    have h3 := P.add_mem h2 (P.pow_mem_of_mem hx _ hq)
    rwa [sub_add_cancel] at h3

lemma img_ne_one {p : ℕ} [hp : Fact p.Prime] {P : Ideal Zb} {η : Zb} (hη : IsPrimitiveRoot η p)
    (hpP : (p : Zb) ∉ P) : Ideal.Quotient.mk P η ≠ 1 := by
  intro h1
  apply hpP
  have hs := congrArg (Ideal.Quotient.mk P) (hη.geom_sum_eq_zero hp.out.one_lt)
  simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, map_zero,
    nsmul_eq_mul, mul_one] at hs
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact hs

theorem pow_dvd_card_residueField_sub_one {p n : ℕ} [hp : Fact p.Prime] {F : Fld} {P : Ideal Zb} [hM : P.IsMaximal] {φ : G}
    (hf : IsFrob F P φ) (hs : AutomorphyLiftingStatement.loc F P ≤ Gal (AutomorphyLiftingStatement.cyc (p ^ (n + 2)))) (hpP : (p : Zb) ∉ P) :
    ((p : ℤ) ^ (n + 2)) ∣ (Nat.card (𝓞 F ⧸ P.under (𝓞 F)) : ℤ) - 1 := by
  have hN : 0 < p ^ (n + 2) := pow_pos hp.out.pos _
  obtain ⟨ζ, hζ⟩ := exists_prim _ hN
  let z : Zb := ⟨ζ, hζ.isIntegral hN⟩
  have hz : IsPrimitiveRoot z (p ^ (n + 2)) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap Zb Qb) hζ
      NumberField.RingOfIntegers.coe_injective
  have hφ : φ ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ (n + 2))) := hs ⟨dec_of_frob hf, hf.1⟩
  have hfix : φ ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hφ ζ
    (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)
  have hfz : φ • z = z := NumberField.RingOfIntegers.coe_injective hfix
  set q := Nat.card (𝓞 F ⧸ P.under (𝓞 F)) with hqdef
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (card_ne_zero hf hM.ne_top)
  set w := Ideal.Quotient.mk P z with hwdef
  have hw : w ^ q = w := by
    have h2 := hf.2 z
    rw [hfz] at h2
    rw [hwdef, ← map_pow]
    exact (Ideal.Quotient.eq.2 h2).symm
  have hwN : w ^ p ^ (n + 1 + 1) = 1 := by
    rw [hwdef, ← map_pow, hz.pow_eq_one, map_one]
  have hnot : ¬ w ^ p ^ (n + 1) = 1 := by
    have hη : IsPrimitiveRoot (z ^ p ^ (n + 1)) p := hz.pow hN (pow_succ p (n + 1))
    have := img_ne_one hη hpP
    rwa [map_pow] at this
  have hord : orderOf w = p ^ (n + 1 + 1) := orderOf_eq_prime_pow hnot hwN
  have hu : IsUnit w := IsUnit.of_pow_eq_one hwN hN.ne'
  have hw1 : w ^ (q - 1) = 1 := by
    have h3 : w ^ (q - 1) * w = 1 * w := by rw [← pow_succ, Nat.sub_add_cancel hq, one_mul, hw]
    exact hu.mul_right_cancel h3
  have hdvd : p ^ (n + 2) ∣ q - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hw1
  have h4 := Int.natCast_dvd_natCast.2 hdvd
  rw [Nat.cast_sub hq] at h4
  push_cast at h4
  exact h4

end FramedDeformation.PrimitiveRootResidueDvd
end
end
