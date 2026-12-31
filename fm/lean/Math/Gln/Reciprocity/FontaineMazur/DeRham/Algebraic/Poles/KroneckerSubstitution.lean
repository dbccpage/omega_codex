import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Poles.GelfondLemmaFactor
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Register.PolynomialBoxes

noncomputable section

open Finset MvPolynomial FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size FontaineMazurTheory.DeRham.Algebraic.Register
open scoped Polynomial

namespace FontaineMazurTheory.DeRham.Algebraic.Poles

variable {d W D H K : ℕ}

def position (W : ℕ) (n : Fin d →₀ ℕ) : ℕ := ∑ i, n i * (W + 1) ^ (i : ℕ)

def specialise (d W : ℕ) : MvPolynomial (Fin d) ℤ →+* ℤ := eval fun i => (2 ^ (W + 1) + 1) ^ (W + 1) ^ (i : ℕ)

def kronecker (d W : ℕ) : Poly d →+* ℤ[X] := (Polynomial.mapRingHom (specialise d W)).comp (finSuccEquiv ℤ d)

theorem kronecker_apply (f : Poly d) : kronecker d W f = (finSuccEquiv ℤ d f).map (specialise d W) := rfl

section

variable {f : MvPolynomial (Fin d) ℤ}

theorem specialise_eq : specialise d W f = ∑ n ∈ f.support, f.coeff n * (2 ^ (W + 1) + 1) ^ position W n := by
  simp only [specialise, eval_eq', ← pow_mul', prod_pow_eq_pow_sum, position]

theorem position_injOn (deg : ∀ i, f.degreeOf i ≤ W) :
    Set.InjOn (position (d := d) W) f.support ∧ ∀ n ∈ f.support, position W n < (W + 1) ^ d := by
  let digits n (hn : n ∈ f.support) (i : Fin d) : Fin (W + 1) := ⟨n i, Nat.lt_succ_of_le (degreeOf_le_iff.1 (deg i) n hn)⟩
  refine ⟨fun n hn k hk e => Finsupp.ext fun i => ?_, fun n hn => (finFunctionFinEquiv (digits n hn)).2⟩
  have : digits n hn = digits k hk := finFunctionFinEquiv.injective (Fin.ext e)
  exact congr(($this i).1)

theorem eq_zero_of_specialise (deg : ∀ i, f.degreeOf i ≤ W) (le : ∀ n, |f.coeff n| ≤ 2 ^ (W + 1))
    (h : specialise d W f = 0) : f = 0 := by
  by_contra ne
  obtain ⟨n, hn, least⟩ := f.support.exists_min_image (position W) (support_nonempty.2 ne)
  rw [specialise_eq, ← add_sum_erase _ _ hn, add_eq_zero_iff_eq_neg] at h
  refine mem_support_iff.1 hn (Int.eq_zero_of_abs_lt_dvd ?_ (Int.lt_add_one_of_le (le n)))
  rw [← mul_dvd_mul_iff_right (c := ((2 : ℤ) ^ (W + 1) + 1) ^ position W n) (by positivity), h, dvd_neg, ← pow_succ']
  refine dvd_sum fun k hk => (pow_dvd_pow _ ?_).mul_left _
  obtain ⟨ne, hk⟩ := mem_erase.1 hk
  exact (least k hk).lt_of_ne fun e => ne ((position_injOn deg).1 hk hn e.symm)

theorem abs_specialise_le (deg : ∀ i, f.degreeOf i ≤ W) (le : ∀ n, |f.coeff n| ≤ 2 ^ W) :
    |specialise d W f| ≤ ∑ k ∈ range ((W + 1) ^ d), 2 ^ W * (2 ^ (W + 1) + 1) ^ k := by
  grw [specialise_eq, abs_sum_le_sum_abs]
  refine sum_le_sum_of_injOn _ (position_injOn deg).1 (by simpa [image_subset_iff] using (position_injOn deg).2)
    (fun n _ => ?_) fun _ _ _ => by positivity
  grw [abs_mul, le, abs_of_nonneg (by positivity)]

theorem abs_specialise_le_of_bounded (two : 2 ≤ W) (h : Bounded f H H) : |specialise d W f| ≤ 2 ^ (3 * H * (W + 1) ^ d) := by
  have each n (hn : n ∈ f.support) : ((2 : ℤ) ^ (W + 1) + 1) ^ position W n ≤ 2 ^ (2 * H * (W + 1) ^ d) := by
    grw [show (2 : ℤ) ^ (W + 1) + 1 ≤ 2 ^ (2 * W) from Int.add_one_le_of_lt (pow_lt_pow_right₀ one_lt_two (by omega)), ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ?_
    have : position W n ≤ H * ∑ i ∈ range d, (W + 1) ^ i := by
      rw [sum_range, mul_sum, position]; gcongr with i; exact degreeOf_le_iff.1 (h.1 i) n hn
    grw [this, ← geom_sum_mul_add W d]; nlinarith
  calc _ ≤ ∑ n ∈ f.support, |f.coeff n| * 2 ^ (2 * H * (W + 1) ^ d) := by
        grw [specialise_eq, abs_sum_le_sum_abs]
        exact sum_le_sum fun n hn => by grw [abs_mul, abs_of_nonneg (a := _ ^ _) (by positivity), each n hn]
    _ ≤ _ := by
        grw [← sum_mul, sum_abs_le h, ← pow_add]
        exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.one_le_pow' d W])

end

variable {f y u : Poly d}

theorem natDegree_kronecker_le : (kronecker d W f).natDegree ≤ f.degreeOf 0 :=
  Polynomial.natDegree_map_le.trans (natDegree_finSuccEquiv f).le

theorem kronecker_injOn : Set.InjOn (kronecker d W) (box d D W) := fun f hf g hg e => by
  rw [← sub_eq_zero, ← map_eq_zero_iff _ (finSuccEquiv ℤ d).injective]
  refine Polynomial.ext fun j => eq_zero_of_specialise (W := W) (fun i => ?_) (fun n => ?_) ?_
  · grw [degreeOf_coeff_finSuccEquiv, degreeOf_sub_le, hf.2.1 i, hg.2.1 i, max_self]
  · rw [CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff]; exact (sub_mem_box hf hg).2.2 _
  · rw [← Polynomial.coeff_map, ← kronecker_apply, map_sub, e]; simp

theorem kronecker_ne_zero (h : Bounded f W W) (ne : f ≠ 0) : kronecker d W f ≠ 0 := fun e =>
  ne (kronecker_injOn ⟨h.1 0, fun _ => h.1 _, h.abs_coeff_le⟩ zero_mem_box (by simpa))

theorem exists_kronecker_eq {β : ℕ} (lt : β < (W + 1) ^ (d + 1)) {g : ℤ[X]} (hg : g ∈ polyBox D β) :
    ∃ f ∈ box d D W, kronecker d W f = g := by
  set T : ℤ := ∑ k ∈ range ((W + 1) ^ d), 2 ^ W * (2 ^ (W + 1) + 1) ^ k with hT
  have total : 2 * T + 1 = (2 ^ (W + 1) + 1) ^ (W + 1) ^ d := by rw [← geom_sum_mul_add, hT, ← mul_sum]; ring
  have le : 2 ^ β ≤ T := by
    have : 2 ^ (β + 1) ≤ 2 * T + 1 := by
      grw [total, pow_le_pow_right₀ (a := (2 : ℤ)) one_le_two (Nat.add_one_le_of_lt lt), pow_succ' (W + 1), pow_mul]
      gcongr; omega
    omega
  have ext {p q : ℤ[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
      (e : (fun j : Fin (D + 1) => p.coeff j) = fun j : Fin (D + 1) => q.coeff j) : p = q :=
    (Polynomial.ext_iff_natDegree_le hp hq).2 fun j hj => congrFun e ⟨j, by omega⟩
  have deg {f} (hf : f ∈ box d D W) : (kronecker d W f).natDegree ≤ D := natDegree_kronecker_le.trans hf.1
  obtain ⟨f, hf, e⟩ := Set.surj_on_of_inj_on_of_ncard_le (s := box d D W) (t := Set.univ.pi fun _ => Set.Icc (-T) T)
    (fun f _ (j : Fin (D + 1)) => (kronecker d W f).coeff j)
    (fun f hf j _ => abs_le.1 <| by
      simp only [kronecker_apply, Polynomial.coeff_map]
      exact abs_specialise_le (fun i => (degreeOf_coeff_finSuccEquiv ..).trans (hf.2.1 i))
        fun n => by rw [CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff]; exact hf.2.2 _)
    (fun f g hf hg e => kronecker_injOn hf hg (ext (deg hf) (deg hg) e))
    (by
      rw [ncard_univ_pi, ncard_box, Fin.prod_const, pow_mul', ← coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
      gcongr; rw [Int.toNat_le]; push_cast; omega)
    (.pi fun _ => Set.finite_Icc ..) (fun j => g.coeff j) fun j _ => abs_le.1 ((hg.2 j).trans le)
  exact ⟨f, hf, ext (deg hf) hg.1.le e.symm⟩

theorem bounded_coeff (h : Bounded f H H) (j : ℕ) : Bounded ((finSuccEquiv ℤ d f).coeff j) H H := by
  refine ⟨fun i => (degreeOf_coeff_finSuccEquiv ..).trans (h.1 _), h.2.trans' ?_⟩
  exact sum_le_sum_of_injOn _ (Finsupp.cons_right_injective j).injOn (by simp [image_subset_iff, finSuccEquiv_coeff_coeff])
    (by simp [finSuccEquiv_coeff_coeff]) (by simp)

theorem kronecker_mem_polyBox {β : ℕ} (two : 2 ≤ W) (h : Bounded f H H) (lt : H < D) (le : 3 * H * (W + 1) ^ d ≤ β) :
    kronecker d W f ∈ polyBox D β := by
  refine ⟨(natDegree_kronecker_le.trans (h.1 0)).trans_lt lt, fun j => ?_⟩
  rw [kronecker_apply, Polynomial.coeff_map]
  exact (abs_specialise_le_of_bounded two (bounded_coeff h j)).trans (pow_le_pow_right₀ one_le_two le)

theorem exists_relation {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → (MvPolynomial (Fin d) ℤ)[X]} {c : ι → ℤ}
    (card : Fintype.card ι ≤ 3 * K) (deg : ∀ i, (v i).natDegree < K) (small : ∀ i j, Bounded ((v i).coeff j) K K)
    (large : 2 * (3 * K) ^ 2 ≤ W) (ne : c ≠ 0) (h : ∑ i, .C (c i) * (v i).map (specialise d W) = 0) :
    ∃ w : ι → MvPolynomial (Fin d) ℤ, w ≠ 0 ∧ ∑ i, .C (w i) * v i = 0 := by
  let N : Matrix (Fin K) ι _ := .of fun j i => (v i).coeff j
  have bound : Bounded (N.transpose * N).det W W := (bounded_det (M := N.transpose * N) (K := 3 * K) (fun i k =>
    (Bounded.sum (s := univ) (c := K) (fun (j : Fin K) _ => (small i j).mul (small k j)) (by simpa using Nat.lt_two_pow_self.le)).mono
      (by omega) (by omega)) card).mono large large
  obtain ⟨w, w0, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 <|
    eq_zero_of_specialise bound.1 (bound.mono le_rfl W.le_succ).abs_coeff_le <| by
      have : (N.map (specialise d W)).mulVec c = 0 := _root_.funext fun j => by
        simpa [N, Matrix.mulVec, dotProduct, mul_comm] using congr(($h).coeff j)
      rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨c, ne, by rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]⟩
  have squares : N.mulVec w ⬝ᵥ N.mulVec w = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, e, zero_dotProduct]
  have zero j : N.mulVec w j = 0 := MvPolynomial.funext fun x => by
    have := congrArg (eval x) squares
    rw [RingHom.map_dotProduct, map_zero, dotProduct_self_eq_zero] at this
    simpa using congrFun this j
  refine ⟨w, w0, Polynomial.ext fun j => ?_⟩
  obtain lt | le := lt_or_ge j K
  · simpa [N, Matrix.mulVec, dotProduct, mul_comm] using zero ⟨j, lt⟩
  · simp [fun i => Polynomial.coeff_eq_zero_of_natDegree_lt ((deg i).trans_le le)]

theorem exists_dvd_of_kronecker {g : ℤ[X]} {c : ℕ} (hy : Bounded y H H) (hu : Bounded u H H) (y0 : y ≠ 0) (g0 : g ≠ 0)
    (deg : g.natDegree ≤ c) (large : 2 * (3 * (c + 2 * H + 1)) ^ 2 ≤ W) (dvd : kronecker d W y ∣ g * kronecker d W u) :
    ∃ g : Poly d, g ≠ 0 ∧ g.degreeOf 0 ≤ c ∧ y ∣ g * u := by
  classical
  have HW : H ≤ W := by nlinarith
  obtain ⟨q, e⟩ := dvd
  have degq : q.natDegree ≤ c + H := by
    obtain rfl | q0 := eq_or_ne q 0
    · simp
    grw [Polynomial.natDegree_le_of_dvd (dvd_mul_left ..) (mul_ne_zero (kronecker_ne_zero (hy.mono HW HW) y0) q0), ← e,
      Polynomial.natDegree_mul_le, deg, natDegree_kronecker_le, hu.1]
  have expand {p : ℤ[X]} {n} (h : p.natDegree ≤ n) : ∑ i : Fin (n + 1), .C (p.coeff i) * .X ^ (i : ℕ) = p :=
    ((p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)).trans (sum_range _)).symm
  have low {f : Poly d} (h : Bounded f H H) {i} (le : i ≤ c + H) :
      (.X ^ i * finSuccEquiv ℤ d f).natDegree < c + 2 * H + 1 := by
    grw [Polynomial.natDegree_mul_le, natDegree_finSuccEquiv, h.1, Polynomial.natDegree_X_pow]; omega
  have small {f : Poly d} (h : Bounded f H H) (i j : ℕ) :
      Bounded ((.X ^ i * finSuccEquiv ℤ d f).coeff j) (c + 2 * H + 1) (c + 2 * H + 1) := by
    rw [Polynomial.coeff_X_pow_mul']; split_ifs
    exacts [(bounded_coeff h _).mono (by omega) (by omega), .zero]
  obtain ⟨w, w0, relation⟩ := exists_relation (ι := Fin (c + 1) ⊕ Fin (c + H + 1))
    (v := Sum.elim (fun i => .X ^ (i : ℕ) * finSuccEquiv ℤ d u) fun i => .X ^ (i : ℕ) * finSuccEquiv ℤ d y)
    (c := Sum.elim (fun i => g.coeff i) fun i => (-q).coeff i) (by simp; omega)
    (by rintro (i | i); exacts [low hu (by omega), low hy (by omega)]) (by rintro (i | i); exacts [small hu _, small hy _])
    large (fun h => g0 (Polynomial.leadingCoeff_eq_zero.1 (congrFun h (.inl ⟨g.natDegree, by omega⟩)))) (by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        ← kronecker_apply, ← mul_assoc, ← sum_mul]
      rw [expand deg, expand (p := -q) (by simpa), e]; ring)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, ← sum_mul, Polynomial.C_mul_X_pow_eq_monomial,
    ← Polynomial.ofFn_eq_sum_monomial] at relation
  refine ⟨(finSuccEquiv ℤ d).symm (Polynomial.ofFn _ fun i => w (.inl i)), fun h => w0 ?_, ?_, ?_⟩
  · rw [EmbeddingLike.map_eq_zero_iff] at h
    rw [h, zero_mul, zero_add, mul_eq_zero_iff_right (by simpa)] at relation
    rw [map_eq_zero_iff _ (Polynomial.injective_ofFn _)] at h relation
    exact _root_.funext (Sum.rec (congrFun h) (congrFun relation))
  · rw [← natDegree_finSuccEquiv, AlgEquiv.apply_symm_apply]
    exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _)
  · rw [← map_dvd_iff (finSuccEquiv ℤ d), map_mul, AlgEquiv.apply_symm_apply, eq_neg_of_add_eq_zero_left relation]
    simp

end FontaineMazurTheory.DeRham.Algebraic.Poles
