import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.PadicNumbers
import Gln.GaussianModel.RankTwo.Planes.BalancedDenominators
import Gln.GaussianModel.RankTwo.Lattices.SmallPrimeSplitting.Main
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Mertens
import Mathlib.RingTheory.Polynomial.GaussNorm

noncomputable section
namespace RankTwoForms.Points.Small
open GaussianFoundations Maass Lattices Planes Logs Finset NumberField IsDedekindDomain Polynomial Module Real
open GaussianFoundations.Motives (Qbar)
open NumberField.HeightOneSpectrum (adicAbv)
open GaussianFoundations.Motives.Fields.NumberFieldEmbedding (under)
open scoped Classical Nat
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (𝔭 : HeightOneSpectrum (𝓞 K)) {g : Fld →+* K} {f : FldInt[X]} {ρ : ι → K} {B : G}
  {s w : Leg} {l A : ℝ}

def zeros (x : K) : HeightOneSpectrum (𝓞 K) →₀ ℝ := -(logs x).some

theorem zeros_apply (x : K) : zeros x 𝔭 = -log (adicAbv K 𝔭 x) := rfl

theorem zeros_nonneg (m : ℕ) : 0 ≤ zeros (m : K) 𝔭 := by rw [zeros_apply, log_nat, neg_neg]; positivity

theorem degree_zeros {x : K} (n : x ≠ 0) : (zeros x).degree = ∑ v : InfinitePlace K, v.mult * log (v x) := by
  have h := FinitePlace.prod_eq_inv_abs_norm n
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] at h
  rw [Finsupp.degree_apply, ← finsum_eq_sum_of_support_subset _ (by simp)]
  simp only [zeros_apply, finsum_neg_distrib]
  rw [← log_finprod fun 𝔭 => (adicAbv K 𝔭).pos n, h, Rat.cast_inv, log_inv, neg_neg, ← InfinitePlace.prod_eq_abs_norm, log_prod] <;> simp [n]

variable (g) in
def Outside (y : K) : Prop := (∃ p : SplitPrime, under g 𝔭 = p.ideal) ∧ ∃ k, 1 < adicAbv K 𝔭 (Ring.choose y k)

theorem zeros_factorial {k N : ℕ} (l : k ≤ N) : zeros (k ! : K) 𝔭 ≤ k * if below 𝔭 ≤ N then 2 / below 𝔭 * zeros ((below 𝔭).1 : K) 𝔭 else 0 := by
  simp only [zeros_apply, log_nat, neg_neg, (below 𝔭).2.factorization_self, Nat.cast_one, one_mul]
  split_ifs with h
  · rw [← mul_assoc (k : ℝ)]; gcongr
    have := (below 𝔭).2.two_le
    rw [mul_div, le_div_iff₀ (by positivity)]; norm_cast
    grw [← Nat.div_mul_le_self k (below 𝔭 - 1) |> Nat.mul_le_mul_right 2, ← Nat.factorization_factorial_le_div_pred (below 𝔭).2, mul_assoc]
    gcongr; omega
  · simp [Nat.factorization_factorial_eq_zero_of_lt (l.trans_lt (not_le.1 h))]

theorem abs_choose (y : K) (k : ℕ) : adicAbv K 𝔭 (Ring.choose y k) ≤ exp (k * log⁺ (adicAbv K 𝔭 y) + zeros (k ! : K) 𝔭) := by
  have p := (adicAbv K 𝔭).pos (x := k !) (mod_cast k.factorial_ne_zero)
  rw [zeros_apply, ← sub_eq_add_neg, exp_sub, exp_log p, le_div_iff₀' p, ← map_mul, factorial_mul_choose, map_prod, exp_nat_mul,
    posLog_eq_log_max_one (apply_nonneg ..), exp_log (by positivity)]
  simpa using prod_le_prod₀ (s := range k) (fun _ _ => apply_nonneg ..) fun i _ =>
    Planes.abs_sub_le_of_le (le_max_right 1 (adicAbv K 𝔭 y)) (le_max_of_le_left (NumberField.HeightOneSpectrum.adicAbv_natCast_le_one K 𝔭 i))

namespace Roots
variable (h : Roots g f ρ)
include h

theorem finite : ∑ i, log⁺ (adicAbv K 𝔭 (ρ i)) ≤ zeros (g f.leadingCoeff) 𝔭 := by
  have := gaussNorm_isAbsoluteValue (v := adicAbv K 𝔭) (NumberField.HeightOneSpectrum.adicAbv_add_le_max K 𝔭) one_pos
  let N := IsAbsoluteValue.toAbsoluteValue (gaussNorm (adicAbv K 𝔭) 1)
  have a : N (f.map (g.comp (algebraMap ..))) ≤ 1 := (exists_eq_gaussNorm (adicAbv K 𝔭) 1 _).elim fun i e =>
    e.trans_le (by simpa using abs_int_le 𝔭 (RingOfIntegers.mapRingHom g (f.coeff i)))
  have b y : max 1 (adicAbv K 𝔭 y) ≤ N (X - C y) :=
    have k := le_gaussNorm (adicAbv K 𝔭) (X - C y) zero_le_one
    max_le (by simpa using! k 1) (by simpa using! k 0)
  grw [h.eq, map_mul, map_prod, show N (C _) = _ from gaussNorm_C .., ← prod_le_prod₀ (fun _ _ => by positivity) fun i _ => b (ρ i)] at a
  have := log_nonpos (by positivity) a
  rw [log_mul (by simp [h.1]) (by positivity), log_prod fun _ _ => by positivity] at this
  simp only [posLog_eq_log_max_one (apply_nonneg ..), zeros_apply]; linarith

theorem infinite (v : InfinitePlace K) :
    ∑ i, log⁺ (v (ρ i)) = (f.map ((v.embedding.comp g).comp (algebraMap ..))).logMahlerMeasure - log (v (g f.leadingCoeff)) := by
  rw [((roots_map v.embedding).2 h).eq, logMahlerMeasure_C_mul (by simp [h.1]) (monic_prod_X_sub_C ..).ne_zero, logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    monic_prod_X_sub_C, roots_prod _ _ (monic_prod_X_sub_C ..).ne_zero]
  simp [InfinitePlace.norm_embedding_eq]

theorem exists_size {e : K →+* Qbar} (comp : e.comp g = datum.emb) (B) {θ : ℕ → ℝ} {M} (o : ∀ p, 0 ≤ θ p)
    (few : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), #{i | Outside 𝔭 g (ρ i)} ≤ Fintype.card ι * θ (below 𝔭).1)
    (height : ∀ σ : Fld →+* ℂ, (f.map (σ.comp (algebraMap ..))).logMahlerMeasure ≤ M)
    (l : M + Fintype.card ι * (2 * ∑ p ∈ Ioc 0 ⌊(s : ℝ) / w⌋₊ with p.Prime, θ p * (log p / p)) < Fintype.card ι * A) :
    ∃ i, Problem.Bound ⟨B, s, w, e (ρ i)⟩ (s * log (2 + size B * exp A / fldRoot (s / w)) + w * log (2 + column B 0 * fldRoot (s / w))) := by
  set N := ⌊(s : ℝ) / w⌋₊
  let c (𝔭 : HeightOneSpectrum (𝓞 K)) := if below 𝔭 ≤ N then 2 / below 𝔭 * zeros ((below 𝔭).1 : K) 𝔭 else 0
  let b i 𝔭 := log⁺ (adicAbv K 𝔭 (ρ i)) + if Outside 𝔭 g (ρ i) then c 𝔭 else 0
  let T := zeros (g f.leadingCoeff) + ∑ p ∈ Ioc 0 N with p.Prime, (Fintype.card ι * θ p * (2 / p)) • zeros (p : K)
  have c0 𝔭 : 0 ≤ c 𝔭 := by have := zeros_nonneg 𝔭 (below 𝔭); positivity
  have b0 i 𝔭 : 0 ≤ b i 𝔭 := add_nonneg posLog_nonneg (ite_nonneg (c0 _) le_rfl)
  have le 𝔭 : ∑ i, b i 𝔭 ≤ T 𝔭 := by
    have z (p : ℕ) : 0 ≤ Fintype.card ι * θ p * (2 / p) * zeros (p : K) 𝔭 := by have := zeros_nonneg 𝔭 p; have := o p; positivity
    have := c0 𝔭
    simp only [b, T, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    grw [h.finite, few]; gcongr
    simp only [c]; split_ifs with k
    · rw [← mul_assoc]; exact single_le_sum (fun p _ => z p) (by simp [k, (below 𝔭).2, (below 𝔭).2.pos])
    · rw [mul_zero]; exact sum_nonneg fun p _ => z p
  have deg : ∑ 𝔭 ∈ T.support, T 𝔭 =
      ∑ v : InfinitePlace K, v.mult * log (v (g f.leadingCoeff)) + finrank ℚ K * (Fintype.card ι * (2 * ∑ p ∈ Ioc 0 N with p.Prime, θ p * (log p / p))) := by
    rw [← Finsupp.degree_apply, map_add, map_sum, degree_zeros (by simp [h.1])]
    simp only [Finset.mul_sum]
    congr! 2 with p m
    refine (Finsupp.sum_smul_index (h := fun _ c => c) fun _ => rfl).trans ?_
    rw [Finsupp.sum, ← Finset.mul_sum, ← Finsupp.degree_apply, degree_zeros (Nat.cast_ne_zero.2 (mem_filter.1 m).2.ne_zero)]
    simp only [InfinitePlace.map_natCast, ← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]; ring
  obtain ⟨i, -, k⟩ : ∃ i ∈ univ, ∑ 𝔭 ∈ T.support, b i 𝔭 + ∑ v : InfinitePlace K, v.mult * log⁺ (v (ρ i)) < finrank ℚ K * A := exists_lt_of_sum_lt <| by
    grw [sum_add_distrib, sum_comm, sum_le_sum fun 𝔭 _ => le 𝔭, deg, sum_comm]
    have := sum_le_sum (s := univ) fun (v : InfinitePlace K) _ => mul_le_mul_of_nonneg_left (height (v.embedding.comp g)) v.mult.cast_nonneg
    simp only [← Finset.mul_sum, h.infinite, mul_sub, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, sum_const, card_univ, nsmul_eq_mul] at this ⊢
    linarith [mul_lt_mul_of_pos_left l (show (0 : ℝ) < finrank ℚ K from mod_cast finrank_pos)]
  refine ⟨i, Problem.bound_of_height e g comp B (b := .onFinset T.support (b i) fun 𝔭 n => Finsupp.mem_support_iff.2
    (((b0 i 𝔭).lt_of_ne' n).trans_le ((single_le_sum (fun i _ => b0 i 𝔭) (mem_univ i)).trans (le 𝔭))).ne') (exp_pos A) (b0 i)
    (fun 𝔭 => le_exp_of_log_le (le_add_of_le_of_nonneg (le_max_right ..) (ite_nonneg (c0 _) le_rfl))) (fun 𝔭 p u k l => ?_)
    (by rwa [Finsupp.onFinset_sum _ fun _ => rfl, log_exp])⟩
  refine le_of_not_gt fun n => n.not_ge ((abs_choose ..).trans ?_)
  have : Outside 𝔭 g (ρ i) := ⟨⟨p, u⟩, k, (one_le_exp (mul_nonneg k.cast_nonneg (b0 i 𝔭))).trans_lt n⟩
  grw [zeros_factorial 𝔭 (N := N) (Nat.le_floor l)]; simp only [Finsupp.onFinset_apply, b, this, ite_true, mul_add, c, le_rfl]

end Roots

theorem size_map {σ : Qbar →+* Qbar} (c : σ.comp datum.emb = datum.emb) {z} : Problem.Bound ⟨B, s, w, z⟩ l → Problem.Bound ⟨B, s, w, σ z⟩ l
  | ⟨β, ℓ, d, h, k⟩ =>
    have i {x} (h : IsIntegral ℤ x) : IsIntegral ℤ (σ x) := .map_of_comp_eq (.id ℤ) σ (Subsingleton.elim ..) h
    have e (a : FldInt) : σ (intEmb a) = intEmb a := congr($c a)
    ⟨σ β, ℓ, ⟨by simp [d.1], i d.2, by simpa using i d.3, fun 𝔭 k a b l => (d.4 𝔭 k a b l).imp fun _ => .imp_right fun h => by
      simpa only [map_mul, map_pow, e, Ring.map_choose] using i h⟩, fun τ v e => h (τ.comp σ) v (by rwa [RingHom.comp_assoc, c]), k⟩

theorem mertens {D : ℝ} (d : 0 < D) :
    ∃ C ≥ 0, ∀ P ≥ (1 : ℕ), ∀ r ≥ (1 : ℝ), ∑ p ∈ Ioc 0 ⌊r⌋₊ with p.Prime, (if p ≤ P then D / p else 1 : ℝ) * (log p / p) ≤ C + |log (r / P)| := by
  obtain ⟨C, H⟩ := Zeros.mertens_primes
  have s : Summable fun p : ℕ => D / p * (log p / p) := by
    refine ((summable_nat_rpow.2 (show (2⁻¹ - 2 : ℝ) < -1 by norm_num)).mul_left (2 * D)).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    grw [log_le_rpow_div (ε := 2⁻¹) p.cast_nonneg (by simp), rpow_sub' p.cast_nonneg (by norm_num), rpow_two]; exact le_of_eq (by ring)
  refine ⟨(∑' p : ℕ, D / p * (log p / p)) + 2 * |C|, by positivity, fun P o r l => ?_⟩
  have o : (1 : ℝ) ≤ P := mod_cast o
  have k : log r - log (min r P) ≤ |log (r / P)| := by
    rw [log_div (by positivity) (by positivity)]; obtain e | e := min_choice r P <;> simp [e, le_abs_self, -tsub_le_iff_right]
  have e : {p ∈ {p ∈ Ioc 0 ⌊r⌋₊ | p.Prime} | p ≤ P} = {p ∈ Ioc 0 ⌊min r P⌋₊ | p.Prime} := by rw [Nat.floor_mono.map_min, Nat.floor_natCast]; grind
  have t := sum_filter_add_sum_filter_not {p ∈ Ioc 0 ⌊r⌋₊ | p.Prime} (· ≤ P) fun p => log p / p
  simp only [ite_mul, one_mul, sum_ite]
  grw [s.sum_le_tsum _ fun _ _ => by positivity]
  rw [e] at t
  linarith [(abs_le.1 (H r l)).2, (abs_le.1 (H _ (le_min l o))).1, le_abs_self C]

theorem Roots.card_le (h : Roots g f ρ) {p : SplitPrime} (u : under g 𝔭 = p.ideal) {r : ι → ℚ_[p.1]} (inj : r.Injective)
    (root : ∀ i, aeval (r i) (f.map p.toPadicInt) = 0) : #{i | Outside 𝔭 g (ρ i)} ≤ #{i | 1 < ‖r i‖} := by
  obtain ⟨ψ, n⟩ := exists_padic 𝔭 (below_of_under 𝔭 u p.absNorm_ideal p.2)
  obtain ⟨σ, eq⟩ := h.exists_perm 𝔭 u n inj root
  refine card_le_card_of_injOn σ (fun i m => mem_filter.2 ⟨mem_univ _, not_le.1 fun l => ?_⟩) σ.injective.injOn
  obtain ⟨-, k, m⟩ := (mem_filter.1 m).2
  obtain ⟨x, e⟩ : ∃ x, r (σ i) = PadicInt.Coe.ringHom x := ⟨⟨_, l⟩, rfl⟩
  rw [← FinitePlace.norm_embedding, Ring.map_choose, eq, e, ← Ring.map_choose, ← Ring.map_choose, n] at m
  exact m.not_ge (pow_le_one₀ (norm_nonneg _) (Ring.choose x k).2)

omit [NumberField K] in
theorem Roots.size (h : Roots g f ρ) (irr : Irreducible (f.map (algebraMap _ Fld))) {e : K →+* Qbar} (c : e.comp g = datum.emb) {j}
    (z : Problem.Bound ⟨B, s, w, e (ρ j)⟩ l) (i) : Problem.Bound ⟨B, s, w, e (ρ i)⟩ l := by
  let _ := datum.emb.toAlgebra
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure Fld Qbar := ⟨inferInstance, .tower_top (K := ℚ) _⟩
  have root i : aeval (e (ρ i)) (f.map (algebraMap _ Fld)) = 0 := by
    rw [← eval_map_algebraMap, Polynomial.map_map, show algebraMap Fld Qbar = _ from c.symm, ((roots_map e).2 h).eq, eval_mul, eval_prod, prod_eq_zero (mem_univ i)] <;> simp
  have conj : IsConjRoot Fld (e (ρ i)) (e (ρ j)) := (minpoly.eq_of_irreducible irr (root i)).symm.trans (minpoly.eq_of_irreducible irr (root j))
  obtain ⟨σ, eq⟩ := conj.exists_algEquiv
  rw [← eq]; exact size_map (σ := σ) (RingHom.ext σ.commutes) z

theorem log_size_le (B : G) {s w : ℝ} (q : 0 < w) (l : w ≤ s) {t} (o : 0 ≤ t) (h : A - log (s / w) / (2 * fldDeg) ≤ t) :
    s * log (2 + size B * exp A / fldRoot (s / w)) + w * log (2 + column B 0 * fldRoot (s / w)) ≤ s * (4 * log (size B) + t + 1) := by
  have p := q.trans_le l
  have b := size_pos B
  have key {x y} (p : 0 ≤ x) (q : 0 ≤ y) (l : x ≤ size B * exp y) : log (2 + x) ≤ 2 * log (size B) + y := by
    grw [← Problem.log_two_add_size, log_le_iff_le_exp (by positivity), exp_add, exp_log (by positivity)]; linarith [one_le_exp q]
  have x := key (x := size B * exp A / fldRoot (s / w)) (by positivity) o (by rw [mul_div_assoc, ← exp_sub]; gcongr)
  have y := key (x := column B 0 * fldRoot (s / w)) (y := s / w) (mul_nonneg (column_nonneg B 0) (exp_nonneg _)) (by positivity) (by
    grw [column_le, fldRoot_le_sqrt ((one_le_div q).2 l), ← add_one_le_exp, (sqrt_le_left (x := s / w) (y := s / w + 1) (by positivity)).2 (by nlinarith [div_pos p q])])
  grw [x, y, mul_add w, mul_div_cancel₀ _ q.ne']; nlinarith [Problem.half_le_log_size B]

theorem exists_size {D : ℝ} (d : 0 < D) : ∃ C > 0, ∀ {P n κ} [Fintype κ] {f : κ → FldInt[X]} {k} {K : Type} [Field K] [NumberField K] {e : K →+* Qbar} {g} {ρ : Fin n → K},
    e.comp g = datum.emb → 1 ≤ P → SmallNumber D P n f → Roots g (f k) ρ →
      ∀ (i B) (s w : Leg), (w : ℝ) ≤ s → Problem.Size ⟨B, s, w, e (ρ i)⟩ (C * s * (log (size B) + |log (s / w / P)|)) := by
  obtain ⟨C, c, H⟩ := mertens d
  refine ⟨4 * C + 2 * D + 8, by positivity, fun {P n κ _ f k K _ _ e g ρ} comp o S h i B s w l => ?_⟩
  have t := abs_nonneg (log (s / w / P))
  refine (h.exists_size (s := s) (w := w) comp B (θ := fun p => if p ≤ P then D / p else 1) (A := log P / (2 * fldDeg) + D + 1 + 2 * (C + |log (s / w / P)|))
    (fun _ => by positivity) (fun 𝔭 => ?_) (S.height k) ?_).elim fun j z => (h.size (S.irreducible k) comp z i).size.mono
      ((log_size_le B w.pos l (t := D + 1 + 2 * C + 3 * |log (s / w / P)|) (by positivity) ?_).trans ?_)
  · split_ifs with l; swap; · simpa using card_le_univ (α := Fin n) _
    by_cases u : ∃ p : SplitPrime, under g 𝔭 = p.ideal; swap; · simp [Outside, u]; positivity
    obtain ⟨p, u⟩ := u
    rw [below_of_under 𝔭 u p.absNorm_ideal p.2] at l ⊢
    obtain ⟨r, inj, root, few⟩ := S.small k p l
    grw [mul_div, le_div_iff₀ (Nat.cast_pos.2 p.2.pos), Fintype.card_fin, h.card_le 𝔭 u inj root, few, mul_comm]
  · grw [H P o _ ((one_le_div w.pos).2 l), Fintype.card_fin]; linarith [Nat.cast_pos (α := ℝ).2 S.pos]
  · have : (log P - log (s / w)) / (2 * fldDeg) ≤ |log (s / w / P)| := by
      grw [← neg_sub, ← log_div (by positivity) (by positivity), neg_le_abs]
      exact div_le_self t (by linarith [Nat.one_le_cast (α := ℝ).2 fldDeg_pos])
    rw [sub_div] at this; linarith
  · rw [mul_comm _ (s : ℝ), mul_assoc]; gcongr; nlinarith [Problem.half_le_log_size B]

end RankTwoForms.Points.Small
