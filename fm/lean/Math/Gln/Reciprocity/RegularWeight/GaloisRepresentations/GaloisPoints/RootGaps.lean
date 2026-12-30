import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Mathlib
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open Polynomial
open scoped Classical

namespace NormFunctor.PwA

theorem eval_deriv_dvd {R : Type*} [CommRing R] {N : ℕ} (t : Fin N → R) (i j : Fin N) (hij : i ≠ j) :
    (t i - t j) ∣ (derivative (∏ k, (X - C (t k)))).eval (t i) := by
  have hf : ∏ k, (X - C (t k)) = (X - C (t i)) * ∏ k ∈ Finset.univ.erase i, (X - C (t k)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [hf, derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  exact Finset.dvd_prod_of_mem (fun k => t i - t k) (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)

theorem discr_dvd {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} (t : Fin N → R) (i j : Fin N)
    (hij : i ≠ j) : (t i - t j) ∣ (∏ k, (X - C (t k))).discr := by
  set f := ∏ k, (X - C (t k)) with hfdef
  have hm : f.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (t k)
  have hN : f.natDegree = N := by
    rw [hfdef, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]; simp
  have hpos : 0 < f.degree := by
    rw [← natDegree_pos_iff_degree_pos, hN]
    exact Nat.pos_of_ne_zero fun h => by subst h; exact i.elim0
  have hsp : f.Splits := Splits.prod fun k _ => Splits.X_sub_C (t k)
  have h2 := resultant_eq_prod_eval f (derivative f) (f.natDegree - 1) (natDegree_derivative_le f) hsp
  rw [resultant_deriv hpos, hm.leadingCoeff, one_pow, one_mul, mul_one] at h2
  have hroot : t i ∈ f.roots := by
    rw [mem_roots hm.ne_zero, IsRoot, hfdef, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hd : (t i - t j) ∣ (f.roots.map fun x => (derivative f).eval x).prod :=
    (eval_deriv_dvd t i j hij).trans (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hroot))
  rw [← h2] at hd
  exact (IsUnit.dvd_mul_left ((isUnit_neg_one (α := R)).pow _)).1 hd

theorem discr_map {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] (φ : R →+* S) {f : R[X]} (hm : f.Monic)
    (hpos : 0 < f.degree) : (f.map φ).discr = φ f.discr := by
  have hm' : (f.map φ).Monic := hm.map φ
  have hn : (f.map φ).natDegree = f.natDegree := hm.natDegree_map φ
  have hpos' : 0 < (f.map φ).degree := by
    rw [← natDegree_pos_iff_degree_pos, hn, natDegree_pos_iff_degree_pos]; exact hpos
  have h1 := resultant_deriv hpos'
  have h0 := congrArg φ (resultant_deriv hpos)
  rw [hn, derivative_map, resultant_map_map, h0, hm'.leadingCoeff, hm.leadingCoeff] at h1
  simp only [map_mul, map_pow, map_neg, map_one, mul_one] at h1
  exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h1.symm : _)

end NormFunctor.PwA

namespace NormFunctor.PwA
open AutomorphyLiftingStatement LocalLiftingRing

theorem gap_of_discr {l : ℕ} [Fact l.Prime] {E : Cf l} {N : ℕ} (t : Fin N → OE E) {δ : ℝ}
    (h : δ ≤ ‖((∏ k, (X - C (t k))).map (OE E).subtype).discr‖) (i j : Fin N) (hij : i ≠ j) :
    δ ≤ ‖((t i - t j : OE E) : Ql l)‖ := by
  have hpos : 0 < (∏ k, (X - C (t k))).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact Nat.pos_of_ne_zero fun h => by subst h; exact i.elim0
  rw [discr_map _ (monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (t k)) hpos] at h
  obtain ⟨c, hc⟩ := discr_dvd t i j hij
  rw [hc, map_mul, norm_mul] at h
  have h1 : ‖((c : OE E) : Ql l)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 c.2).2
  have h0 : 0 ≤ ‖((t i - t j : OE E) : Ql l)‖ := norm_nonneg _
  calc δ ≤ _ := h
    _ ≤ ‖((t i - t j : OE E) : Ql l)‖ * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

theorem mem_Ol_of_isRoot_monic {l : ℕ} [Fact l.Prime] {p : Polynomial (Ol l)} (hp : p.Monic) {x : Ql l}
    (hx : (p.map (algebraMap (Ol l) (Ql l))).IsRoot x) : x ∈ Ol l := by
  have hi : IsIntegral (Ol l) x := ⟨p, hp, by rwa [IsRoot, eval_map] at hx⟩
  exact (Valuation.valuationSubring.integers _).isIntegral_iff_v_le_one.1 hi

end NormFunctor.PwA

namespace NormFunctor.PwA
open AutomorphyLiftingStatement LocalLiftingRing

theorem fin_ext {l : ℕ} [Fact l.Prime] (s : Finset (Ql l)) :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ x ∈ s, x ∈ E :=
  ⟨IntermediateField.adjoin ℚ_[l] (s : Set (Ql l)),
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral,
    fun x hx => IntermediateField.subset_adjoin _ _ hx⟩

theorem split_charpoly {l : ℕ} [Fact l.Prime] {E : Cf l} {N : ℕ} (M : Matrix (Fin N) (Fin N) (OE E))
    (hE : ∀ x : Ql l, (M.map ((↑) : OE E → Ql l)).charpoly.IsRoot x → x ∈ E) :
    ∃ t : Fin N → OE E, M.charpoly = ∏ i, (X - C (t i)) := by
  set f := (M.map ((↑) : OE E → Ql l)).charpoly with hf
  have hfm : f = M.charpoly.map (OE E).subtype := by
    rw [hf]; exact Matrix.charpoly_map M (OE E).subtype
  have hmon : f.Monic := Matrix.charpoly_monic _
  have hspl : f.Splits := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = N := by
    rw [← hspl.natDegree_eq_card_roots, hf, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hint : ∀ x ∈ f.roots, x ∈ OE E := fun x hx => by
    have hr : f.IsRoot x := (mem_roots hmon.ne_zero).1 hx
    refine Subring.mem_inf.2 ⟨hE x hr, ?_⟩
    let φ : OE E →+* Ol l := Subring.inclusion (inf_le_right : OE E ≤ (Ol l).toSubring)
    have hp : (M.charpoly.map φ).Monic := (Matrix.charpoly_monic M).map φ
    refine mem_Ol_of_isRoot_monic hp ?_
    rw [Polynomial.map_map]
    have : (algebraMap (Ol l) (Ql l)).comp φ = (OE E).subtype := by ext; rfl
    rwa [this, ← hfm]
  obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
  have hLr : (L : Multiset (Ql l)) = f.roots := hL
  have hlen : L.length = N := by rw [← hcard, ← hLr, Multiset.coe_card]
  refine ⟨fun i => ⟨L.get (finCongr hlen.symm i), hint _ (hLr ▸ Multiset.mem_coe.2 (List.get_mem _ _))⟩, ?_⟩
  apply Polynomial.map_injective _ (OE E).subtype_injective
  rw [← hfm, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, Subring.coe_subtype]
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hcard, hf, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]), ← hLr]
  rw [Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_get (L.map fun a => X - C a), List.prod_ofFn]
  exact Fintype.prod_equiv (finCongr (by simp [hlen])) _ _ (fun i => by simp)

end NormFunctor.PwA

namespace NormFunctor.PwA
open AutomorphyLiftingStatement LocalLiftingRing

theorem reg_of {l : ℕ} [Fact l.Prime] {E : Cf l} {N : ℕ} (M : Matrix (Fin N) (Fin N) (OE E)) {δ δ₁ : ℝ}
    (hδ1 : δ₁ ≤ δ) (hd : δ ≤ ‖(M.map ((↑) : OE E → Ql l)).charpoly.discr‖)
    (hE : ∀ x : Ql l, (M.map ((↑) : OE E → Ql l)).charpoly.IsRoot x → x ∈ E) :
    ∃ t : Fin N → OE E, M.charpoly = ∏ i, (X - C (t i)) ∧ ∀ i j, i ≠ j → δ₁ ≤ ‖((t i - t j : OE E) : Ql l)‖ := by
  obtain ⟨t, ht⟩ := split_charpoly M hE
  refine ⟨t, ht, fun i j hij => hδ1.trans (gap_of_discr t ?_ i j hij)⟩
  rwa [← ht, ← Matrix.charpoly_map]

theorem roots_fin {l : ℕ} [Fact l.Prime] {N : ℕ} (X' : Matrix (Fin N) (Fin N) (Ql l)) :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ x : Ql l, X'.charpoly.IsRoot x → x ∈ E := by
  obtain ⟨E, hE, h⟩ := fin_ext X'.charpoly.roots.toFinset
  exact ⟨E, hE, fun x hx => h x (Multiset.mem_toFinset.2 ((mem_roots (Matrix.charpoly_monic X').ne_zero).2 hx))⟩

end NormFunctor.PwA

namespace NormFunctor.PwA
open AutomorphyLiftingStatement LocalLiftingRing
open scoped Matrix

theorem norm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 ∧ 0 < ‖(l : Ql l)‖ := by
  have : ‖(l : Ql l)‖ = ‖(l : ℚ_[l])‖ := by rw [← PadicAlgCl.norm_extends, map_natCast]
  rw [this]
  exact ⟨Padic.norm_p_lt_one, norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)⟩



theorem gram_coe {l : ℕ} [Fact l.Prime] {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (A : ι → Matrix (Fin N) (Fin N) (OE E)) :
    (((Matrix.of fun i j => (A i * A j).trace).det : OE E) : Ql l) =
      (Matrix.of fun i j => ((A i).map ((↑) : OE E → Ql l) * (A j).map ((↑) : OE E → Ql l)).trace).det := by
  rw [show ((((Matrix.of fun i j => (A i * A j).trace).det : OE E)) : Ql l) =
    (OE E).subtype (Matrix.of fun i j => (A i * A j).trace).det from rfl, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [show (A i).map ((↑) : OE E → Ql l) = (A i).map (OE E).subtype from rfl,
    show (A j).map ((↑) : OE E → Ql l) = (A j).map (OE E).subtype from rfl, ← Matrix.map_mul,
    Matrix.trace, Matrix.trace, map_sum]
  rfl

end NormFunctor.PwA
end
section

noncomputable section
namespace NormFunctor
namespace RootContinuity
open Polynomial

section
variable {K : Type} [Field K]

def monicOfLowerCoeffs (m : ℕ) (a : Fin m → K) : K[X] := X ^ m + ∑ i : Fin m, C (a i) * X ^ (i : ℕ)

theorem monicOfLowerCoeffs_monic (m : ℕ) (a : Fin m → K) : (monicOfLowerCoeffs m a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

theorem monicOfLowerCoeffs_natDegree (m : ℕ) (a : Fin m → K) : (monicOfLowerCoeffs m a).natDegree = m := by
  unfold monicOfLowerCoeffs
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt a

theorem monicOfLowerCoeffs_coeff (m : ℕ) (a : Fin m → K) (e : Fin m) : (monicOfLowerCoeffs m a).coeff e = a e := by
  unfold monicOfLowerCoeffs
  rw [coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt e.2), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

theorem prod_monic (m : ℕ) (α : Fin m → K) : (∏ s, (X - C (α s))).Monic :=
  monic_prod_of_monic _ _ fun s _ => monic_X_sub_C (α s)

theorem prod_natDegree (m : ℕ) (α : Fin m → K) : (∏ s, (X - C (α s))).natDegree = m := by
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]

theorem prod_coeff_top (m : ℕ) (α : Fin m → K) : (∏ s, (X - C (α s))).coeff m = 1 := by
  have h := (prod_monic m α).coeff_natDegree
  rwa [prod_natDegree] at h

theorem split_fin [IsAlgClosed K] (m : ℕ) (a : Fin m → K) :
    ∃ α : Fin m → K, ∏ s, (X - C (α s)) = monicOfLowerCoeffs m a := by
  set p := monicOfLowerCoeffs m a with hp
  set L := p.roots.toList with hL
  have hlen : L.length = m := by
    rw [hL, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hp, monicOfLowerCoeffs_natDegree]
  refine ⟨fun s => L[(s : ℕ)]'(by omega), ?_⟩
  rw [← List.prod_ofFn]
  have hmap : List.ofFn (fun s : Fin m => X - C (L[(s : ℕ)]'(by omega))) = L.map (fun r => X - C r) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro n h1 h2
      simp
  rw [hmap]
  have h2 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monicOfLowerCoeffs_monic m a)
    (by rw [IsAlgClosed.card_roots_eq_natDegree])
  rw [← hp] at h2
  conv_rhs => rw [← h2, ← Multiset.coe_toList p.roots]
  rw [Multiset.map_coe, Multiset.prod_coe]

end

section
variable {K : Type} [NormedField K]

theorem root_bound (Q : K[X]) (m : ℕ) (hQ : Q.Monic) (hd : Q.natDegree = m) (b : K) (hb : Q.eval b = 0) :
    ‖b‖ ≤ max 1 (∑ e ∈ Finset.range m, ‖Q.coeff e‖) := by
  by_contra h
  rw [not_le, max_lt_iff] at h
  obtain ⟨h1, hB⟩ := h
  rcases m with _ | n
  · rw [hQ.natDegree_eq_zero] at hd
    rw [hd, eval_one] at hb
    exact one_ne_zero hb
  · rw [eval_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hQ.coeff_natDegree, one_mul, hd] at hb
    have hbm : b ^ (n + 1) = -∑ e ∈ Finset.range (n + 1), Q.coeff e * b ^ e := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hb
    have hpos : 0 < ‖b‖ ^ n := pow_pos (by linarith) n
    have hle : ‖b‖ ^ (n + 1) ≤ (∑ e ∈ Finset.range (n + 1), ‖Q.coeff e‖) * ‖b‖ ^ n := by
      rw [← norm_pow, hbm, norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
      rw [norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))
    have : (∑ e ∈ Finset.range (n + 1), ‖Q.coeff e‖) * ‖b‖ ^ n < ‖b‖ ^ (n + 1) := by
      rw [pow_succ, mul_comm (‖b‖ ^ n)]
      exact mul_lt_mul_of_pos_right hB hpos
    linarith

theorem root_near (m : ℕ) (α β : Fin m → K) (δ : ℝ)
    (hδ : ∀ e : Fin m, ‖(∏ s, (X - C (α s))).coeff e - (∏ s, (X - C (β s))).coeff e‖ ≤ δ) (s : Fin m) :
    ∃ t, ‖β s - α t‖ ^ m ≤ δ * ∑ e ∈ Finset.range m, ‖β s‖ ^ e := by
  set b := β s
  have hQ : (∏ t, (X - C (β t))).eval b = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [b])
  have hdiff : (∏ t, (X - C (α t))).eval b =
      ∑ e ∈ Finset.range m, ((∏ t, (X - C (α t))).coeff e - (∏ t, (X - C (β t))).coeff e) * b ^ e := by
    have hP := eval_eq_sum_range' (p := ∏ t, (X - C (α t))) (n := m + 1) (by rw [prod_natDegree]; omega) b
    have hQ' := eval_eq_sum_range' (p := ∏ t, (X - C (β t))) (n := m + 1) (by rw [prod_natDegree]; omega) b
    rw [Finset.sum_range_succ, prod_coeff_top] at hP hQ'
    have h0 : (∏ t, (X - C (α t))).eval b = (∏ t, (X - C (α t))).eval b - (∏ t, (X - C (β t))).eval b := by
      rw [hQ, sub_zero]
    rw [h0, hP, hQ']
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hup : ‖(∏ t, (X - C (α t))).eval b‖ ≤ δ * ∑ e ∈ Finset.range m, ‖b‖ ^ e := by
    rw [hdiff, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hδ ⟨e, Finset.mem_range.mp he⟩) (by positivity)
  have hev : ‖(∏ t, (X - C (α t))).eval b‖ = ∏ t, ‖b - α t‖ := by
    rw [eval_prod, norm_prod]
    simp
  have : Nonempty (Fin m) := ⟨s⟩
  obtain ⟨t, ht⟩ := Finite.exists_min (fun t => ‖b - α t‖)
  refine ⟨t, le_trans ?_ (hev ▸ hup)⟩
  calc ‖b - α t‖ ^ m = ∏ _t' : Fin m, ‖b - α t‖ := by simp
    _ ≤ ∏ t', ‖b - α t'‖ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t' _ => ht t'

theorem roots_cont (m : ℕ) (α : Fin m → K) : ∃ R : ℝ, 1 ≤ R ∧ (∀ t, ‖α t‖ ≤ R) ∧ ∀ θ > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ β : Fin m → K, (∀ e : Fin m, ‖(∏ s, (X - C (α s))).coeff e - (∏ s, (X - C (β s))).coeff e‖ ≤ ε) →
      ∀ s, ‖β s‖ ≤ R ∧ ∃ t, ‖β s - α t‖ < θ := by
  set P := ∏ s, (X - C (α s)) with hP
  set R : ℝ := max 1 (∑ e ∈ Finset.range m, ‖P.coeff e‖ + m) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRle : max 1 (∑ e ∈ Finset.range m, ‖P.coeff e‖) ≤ R :=
    max_le_max le_rfl (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine ⟨R, hR1, fun t => ?_, fun θ hθ => ?_⟩
  · refine (root_bound P m (prod_monic m α) (prod_natDegree m α) (α t) ?_).trans hRle
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp)
  set X0 : ℝ := m * R ^ m with hX0
  have hX0n : 0 ≤ X0 := by positivity
  refine ⟨min 1 (θ ^ m / (X0 + 1)), by positivity, fun β hβ s => ?_⟩
  have hbR : ‖β s‖ ≤ R := by
    set Q := ∏ s, (X - C (β s)) with hQ
    have hsum : ∑ e ∈ Finset.range m, ‖Q.coeff e‖ ≤ ∑ e ∈ Finset.range m, ‖P.coeff e‖ + m := by
      have : ∑ e ∈ Finset.range m, ‖Q.coeff e‖ ≤ ∑ e ∈ Finset.range m, (‖P.coeff e‖ + 1) := by
        refine Finset.sum_le_sum fun e he => ?_
        have h1 := (hβ ⟨e, Finset.mem_range.mp he⟩).trans (min_le_left _ _)
        have h2 := norm_sub_le (P.coeff e) (P.coeff e - Q.coeff e)
        rw [sub_sub_cancel] at h2
        simp only at h1
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
      exact this
    refine (root_bound Q m (prod_monic m β) (prod_natDegree m β) (β s) ?_).trans
      (max_le_max le_rfl hsum)
    rw [hQ, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp)
  refine ⟨hbR, ?_⟩
  obtain ⟨t, ht⟩ := root_near m α β _ hβ s
  refine ⟨t, ?_⟩
  have hsum : ∑ e ∈ Finset.range m, ‖β s‖ ^ e ≤ X0 := by
    calc ∑ e ∈ Finset.range m, ‖β s‖ ^ e ≤ ∑ _e ∈ Finset.range m, R ^ m := by
          refine Finset.sum_le_sum fun e he => ?_
          exact (pow_le_pow_left₀ (norm_nonneg _) hbR e).trans
            (pow_le_pow_right₀ hR1 (Finset.mem_range.mp he).le)
      _ = X0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hθm : 0 < θ ^ m := pow_pos hθ m
  have hlt : min 1 (θ ^ m / (X0 + 1)) * X0 < θ ^ m := by
    calc min 1 (θ ^ m / (X0 + 1)) * X0 ≤ θ ^ m / (X0 + 1) * X0 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX0n
      _ < θ ^ m := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
  have hle : ‖β s - α t‖ ^ m < θ ^ m :=
    ht.trans_lt ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_lt hlt)
  by_contra hc
  exact absurd hle (not_lt.mpr (pow_le_pow_left₀ hθ.le (not_lt.mp hc) m))

end

end RootContinuity
end NormFunctor
end
end
section

open ChangeOfWeight

noncomputable section
namespace NormFunctor
namespace LengthAnnihilatorSupport

variable {T : Type} [CommRing T]

theorem lgP_eq_zero_of_smul_eq_zero₃ (P : Ideal T) [P.IsPrime] (M : Type) [AddCommGroup M] [Module T M] (f : T) (hf : f ∉ P)
    (hk : ∀ v : M, f • v = 0) : lgP P M = 0 := by
  unfold lgP
  have : Subsingleton (LocalizedModule P.primeCompl M) := by
    constructor
    intro a b
    induction a using LocalizedModule.induction_on with
    | h m s =>
      induction b using LocalizedModule.induction_on with
      | h m' s' =>
        rw [LocalizedModule.mk_eq]
        refine ⟨⟨f, hf⟩, ?_⟩
        simp only [Submonoid.smul_def]
        rw [smul_comm f (s' : T) m, hk, smul_zero, smul_comm f (s : T) m', hk, smul_zero]
  exact Module.length_eq_zero_iff.mpr inferInstance

theorem mem_of_sup {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (a : Ob) (h : 𝒦.Sup P a) (f : T)
    (hf : ∀ j (v : 𝒦.K j a), f • v = 0) : f ∈ P := by
  by_contra hP
  obtain ⟨j, hj⟩ := h
  exact hj (lgP_eq_zero_of_smul_eq_zero₃ P _ f hP (hf j))

theorem finite_of_finA {A : Type} [CommRing A] (α : A →+* T) (p : ℕ) (hp : IsUnit ((p : ℕ) : T)) (K : Type)
    [AddCommGroup K] [Module T K] (h : IsFiniteAfterInvertingP α p K) : Module.Finite T K := by
  obtain ⟨s, hs⟩ := h
  refine ⟨⟨s, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨N, c, hx⟩ := hs x
  have hu : IsUnit (((p : ℕ) : T) ^ N) := hp.pow N
  have hmem : ((p : ℕ) : T) ^ N • x ∈ Submodule.span T (s : Set K) := by
    rw [hx]
    exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span hy)
  have hx' : x = ((hu.unit⁻¹ : Tˣ) : T) • (((p : ℕ) : T) ^ N • x) := by
    conv_lhs => rw [← inv_smul_smul hu.unit x]
    rw [Units.smul_def, Units.smul_def, hu.unit_spec]
  rw [hx']
  exact Submodule.smul_mem _ _ hmem

theorem exists_notMem_smul_eq_zero_of_lgP_eq_zero (P : Ideal T) [P.IsPrime] (M : Type) [AddCommGroup M] [Module T M] [Module.Finite T M]
    (h : lgP P M = 0) : ∃ f ∉ P, ∀ v : M, f • v = 0 := by
  unfold lgP at h
  have : Subsingleton (LocalizedModule P.primeCompl M) := Module.length_eq_zero_iff.mp h
  have hns : (⟨P, inferInstance⟩ : PrimeSpectrum T) ∉ Module.support T M := Module.notMem_support_iff.mpr this
  rw [Module.mem_support_iff_of_finite] at hns
  obtain ⟨f, hf, hfP⟩ := Set.not_subset.mp hns
  exact ⟨f, hfP, fun v => Module.mem_annihilator.mp hf v⟩

theorem sup_plain {Ob : Type 1} (𝒦 𝒦₀ : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (M V : Ob)
    (hc : ∀ f : T, (∀ j (v : 𝒦₀.K j V), f • v = 0) → ∀ j (v : 𝒦.K j V), f ^ 2 • v = 0)
    (hfin : ∀ j, Module.Finite T (𝒦₀.K j V)) (he : ∀ j, Nonempty (𝒦.K j M ≃ₗ[T] 𝒦.K j V))
    (hS : 𝒦.Sup P M) : 𝒦₀.Sup P V := by
  by_contra hn
  have h0 : ∀ j, ∃ f ∉ P, ∀ v : 𝒦₀.K j V, f • v = 0 := fun j =>
    exists_notMem_smul_eq_zero_of_lgP_eq_zero P _ (by by_contra h; exact hn ⟨j, h⟩)
  choose f hfP hfk using h0
  set F : T := ∏ j ∈ Finset.range (𝒦₀.D + 1), f j with hF
  have hFP : F ∉ P := by
    intro hm
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    exact hfP j hj
  have hFk : ∀ j (v : 𝒦₀.K j V), F • v = 0 := by
    intro j v
    by_cases hj : j ≤ 𝒦₀.D
    · rw [hF, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj)), mul_comm, mul_smul,
        hfk, smul_zero]
    · have := 𝒦₀.top j V (not_le.mp hj)
      exact Subsingleton.elim _ _
  have h2 := hc F hFk
  have hM : F ^ 2 ∈ P := mem_of_sup 𝒦 P M hS (F ^ 2) fun j v => by
    obtain ⟨e⟩ := he j
    have : e (F ^ 2 • v) = 0 := by rw [map_smul]; exact h2 j (e v)
    exact (LinearEquiv.map_eq_zero_iff e).mp this
  exact hFP ((inferInstance : P.IsPrime).mem_of_pow_mem 2 hM)

end LengthAnnihilatorSupport
end NormFunctor
end
end
section

noncomputable section
namespace NormFunctor
namespace UltrametricNormEstimates
open ChangeOfWeight

theorem mem_of_lgP_ne_zero_of_smul_eq_zero {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (M N : Type) [AddCommGroup M]
    [Module T M] [AddCommGroup N] [Module T N] (e : M ≃ₗ[T] N) (h : lgP P M ≠ 0) (f : T)
    (hf : ∀ v : N, f • v = 0) : f ∈ P := by
  by_contra hfP
  apply h
  unfold lgP
  rw [Module.length_eq_zero_iff]
  have hk : ∀ v : M, f • v = 0 := fun v => by
    apply e.injective
    rw [map_smul, hf, map_zero]
  constructor
  intro a b
  have h0 : ∀ x : LocalizedModule P.primeCompl M, x = 0 := by
    intro x
    induction x using LocalizedModule.induction_on with
    | h v s =>
      rw [← LocalizedModule.zero_mk (1 : P.primeCompl), LocalizedModule.mk_eq]
      exact ⟨⟨f, hfP⟩, by simp [Submonoid.smul_def, hk]⟩
  rw [h0 a, h0 b]

theorem unit_p {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) : IsUnit ((p : ℕ) : 𝔇.Tr p) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := 𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n)
  simpa using this

theorem one_deg {T : Type} [CommRing T] {Ob : Type 1} {K : Type} [Field K] (𝒦 𝒦₀ : DeltaFunctor T Ob) (V : Ob)
    (z : T →+* K) (hc : ∀ f : T, (∀ j (v : 𝒦₀.K j V), f • v = 0) → ∀ j (v : 𝒦.K j V), f ^ 2 • v = 0)
    (hs : ∃ j, ∀ f : T, (∀ v : 𝒦.K j V, f • v = 0) → z f = 0) :
    ∃ j, ∀ f : T, (∀ v : 𝒦₀.K j V, f • v = 0) → z f = 0 := by
  by_contra hn
  push Not at hn
  choose f hf hz using hn
  obtain ⟨j₀, hj₀⟩ := hs
  set F := ∏ j ∈ Finset.range (𝒦₀.D + 1), f j with hF
  have hkill : ∀ j (v : 𝒦₀.K j V), F • v = 0 := by
    intro j v
    by_cases hj : j ≤ 𝒦₀.D
    · have hmem : j ∈ Finset.range (𝒦₀.D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      rw [hF, ← Finset.mul_prod_erase _ _ hmem, mul_comm, mul_smul, hf, smul_zero]
    · have := 𝒦₀.top j V (by omega)
      exact Subsingleton.elim _ _
  have hzF : z F ≠ 0 := by
    rw [hF, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hz j
  have := hj₀ (F ^ 2) (hc F hkill j₀)
  rw [map_pow] at this
  exact hzF (pow_eq_zero_iff (by norm_num) |>.mp this)

theorem norm_le_of_ultrametric_sub_le {K : Type} [NormedField K] [IsUltrametricDist K] (x y : K) (r : ℝ) (h₁ : ‖x - y‖ ≤ r)
    (h₂ : ‖y‖ ≤ r) : ‖x‖ ≤ r := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h
  exact h.trans (max_le h₁ h₂)

theorem norm_sub_le_ultrametric_trans {K : Type} [NormedField K] [IsUltrametricDist K] (x y w : K) (r : ℝ) (h₁ : ‖x - y‖ ≤ r)
    (h₂ : ‖y - w‖ ≤ r) : ‖x - w‖ ≤ r := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - w)
  rw [sub_add_sub_cancel] at h
  exact h.trans (max_le h₁ h₂)

end UltrametricNormEstimates
end NormFunctor
end
end
section

noncomputable section
namespace NormFunctor
namespace NearbyRootSeparation
open Polynomial

theorem sep_near {K : Type} [NormedField K] [IsAlgClosed K] (m : ℕ) (b : Fin m → K) (χ : K)
    (hsep : ∀ α : Fin m → K, (∀ e : Fin m, (∏ s, (X - C (α s))).coeff e = b e) → ∀ j j', α j ≠ χ * α j') :
    ∃ ε > (0 : ℝ), ∀ a : Fin m → K, (∀ e : Fin m, ‖(∏ s, (X - C (a s))).coeff e - b e‖ ≤ ε) →
      ∀ j j', a j ≠ χ * a j' := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · exact ⟨1, one_pos, fun a _ j => (IsEmpty.false j).elim⟩
  obtain ⟨α, hα⟩ := RootContinuity.split_fin m b
  have hαc : ∀ e : Fin m, (∏ s, (X - C (α s))).coeff e = b e := fun e => by rw [hα, RootContinuity.monicOfLowerCoeffs_coeff]
  have hs := hsep α hαc
  have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := Finset.univ_nonempty
  set κ := Finset.univ.inf' hne (fun p : Fin m × Fin m => ‖α p.1 - χ * α p.2‖) with hκ
  have hκpos : 0 < κ := by
    rw [hκ, Finset.lt_inf'_iff]
    intro p _
    exact norm_pos_iff.2 (sub_ne_zero.2 (hs p.1 p.2))
  have hκle : ∀ t t', κ ≤ ‖α t - χ * α t'‖ := fun t t' =>
    Finset.inf'_le (fun p : Fin m × Fin m => ‖α p.1 - χ * α p.2‖) (Finset.mem_univ (t, t'))
  set θ := κ / (2 * (1 + ‖χ‖)) with hθ
  have hθpos : 0 < θ := div_pos hκpos (by positivity)
  obtain ⟨R, -, -, hR⟩ := RootContinuity.roots_cont m α
  obtain ⟨ε, hε, hεc⟩ := hR θ hθpos
  refine ⟨ε, hε, fun a ha j j' hj => ?_⟩
  have hc : ∀ e : Fin m, ‖(∏ s, (X - C (α s))).coeff e - (∏ s, (X - C (a s))).coeff e‖ ≤ ε := fun e => by
    rw [hαc, norm_sub_rev]; exact ha e
  obtain ⟨-, t, ht⟩ := hεc a hc j
  obtain ⟨-, t', ht'⟩ := hεc a hc j'
  have key : α t - χ * α t' = (α t - a j) + χ * (a j' - α t') := by rw [hj]; ring
  have hle : ‖α t - χ * α t'‖ ≤ θ * (1 + ‖χ‖) := by
    rw [key]
    calc ‖(α t - a j) + χ * (a j' - α t')‖ ≤ ‖α t - a j‖ + ‖χ‖ * ‖a j' - α t'‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ θ + ‖χ‖ * θ := by
          exact add_le_add (by rw [norm_sub_rev]; exact ht.le) (mul_le_mul_of_nonneg_left ht'.le (norm_nonneg _))
      _ = θ * (1 + ‖χ‖) := by ring
  have h2 : θ * (1 + ‖χ‖) = κ / 2 := by
    rw [hθ]; field_simp
  have := (hκle t t').trans hle
  rw [h2] at this
  linarith

theorem charpoly_conj {R : Type} [CommRing R] {n : ℕ} (P M P' : Matrix (Fin n) (Fin n) R) (h : P' * P = 1) :
    (P * M * P').charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, h, one_mul]

end NearbyRootSeparation
end NormFunctor
end
end
section

noncomputable section
namespace NormFunctor
namespace SupportAnnihilatorApproximation
open ChangeOfWeight

theorem ann_of_sup {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) {K : Type} [Field K] (z : T →+* K)
    (a : Ob) [(RingHom.ker z).IsPrime] (h : 𝒦.Sup (RingHom.ker z) a) :
    ∃ j, ∀ f : T, (∀ v : 𝒦.K j a, f • v = 0) → z f = 0 := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, fun x hk => ?_⟩
  by_contra hx
  have hx' : x ∉ RingHom.ker z := hx
  apply hj
  unfold lgP
  have : Subsingleton (LocalizedModule (RingHom.ker z).primeCompl (𝒦.K j a)) := by
    constructor
    intro u v
    induction u using LocalizedModule.induction_on with
    | h m s =>
    induction v using LocalizedModule.induction_on with
    | h m' s' =>
    have e1 : LocalizedModule.mk m s = (0 : LocalizedModule (RingHom.ker z).primeCompl (𝒦.K j a)) := by
      rw [← LocalizedModule.zero_mk (s := s), LocalizedModule.mk_eq]
      exact ⟨⟨x, hx'⟩, by simp only [Submonoid.smul_def, smul_zero]; rw [smul_comm, hk m, smul_zero]⟩
    have e2 : LocalizedModule.mk m' s' = (0 : LocalizedModule (RingHom.ker z).primeCompl (𝒦.K j a)) := by
      rw [← LocalizedModule.zero_mk (s := s'), LocalizedModule.mk_eq]
      exact ⟨⟨x, hx'⟩, by simp only [Submonoid.smul_def, smul_zero]; rw [smul_comm, hk m', smul_zero]⟩
    rw [e1, e2]
  exact Module.length_eq_zero

theorem fin_pos {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ κ > (0 : ℝ), ∀ i, κ ≤ f i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  | inr h =>
    obtain ⟨j, hj⟩ := Finite.exists_min f
    exact ⟨f j, hf j, hj⟩

theorem finset_pos {ι : Type*} (I : Finset ι) (r : ι → ℝ) (hr : ∀ a ∈ I, 0 < r a) :
    ∃ δ > (0 : ℝ), ∀ a ∈ I, δ ≤ r a := by
  obtain ⟨δ, hδ, hle⟩ := fin_pos (fun a : I => r a) (fun a => hr a a.2)
  exact ⟨δ, hδ, fun a ha => hle ⟨a, ha⟩⟩

theorem poly_near {R K σ : Type} [CommRing R] [NormedField K] [Algebra R K] (P : MvPolynomial σ R) (x₀ : σ → K)
    (h : MvPolynomial.eval₂ (algebraMap R K) x₀ P ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ x : σ → K, (∀ s, ‖x s - x₀ s‖ ≤ δ) → MvPolynomial.eval₂ (algebraMap R K) x P ≠ 0 := by
  set P' := MvPolynomial.map (algebraMap R K) P
  have hev : ∀ x, MvPolynomial.eval₂ (algebraMap R K) x P = MvPolynomial.eval x P' := fun x =>
    (MvPolynomial.eval_map _ _ _).symm
  have hopen : IsOpen {x : σ → K | MvPolynomial.eval x P' ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval P') continuous_const
  have hx₀ : x₀ ∈ {x : σ → K | MvPolynomial.eval x P' ≠ 0} := by
    simp only [Set.mem_ofPred_eq, ← hev]; exact h
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hopen x₀ hx₀
  have hball : ∀ a ∈ I, ∃ r > (0 : ℝ), Metric.ball (x₀ a) r ⊆ u a := fun a ha =>
    Metric.isOpen_iff.mp (hu a ha).1 _ (hu a ha).2
  choose! r hr hrb using hball
  obtain ⟨δ, hδ, hδr⟩ := finset_pos I r hr
  refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
  rw [hev]
  apply hsub
  intro a ha
  apply hrb a ha
  rw [Metric.mem_ball, dist_eq_norm]
  linarith [hx a, hδr a ha]

end SupportAnnihilatorApproximation
end NormFunctor
end
end
