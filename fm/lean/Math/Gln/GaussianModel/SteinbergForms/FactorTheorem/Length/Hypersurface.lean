import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.TriangularMatrices
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.FractionApproximation
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Boxes
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.ResiduePlane
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.GenericFreeness

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Finset
open SteinbergRankThree.Half.Vertex (ellAdicClosureIntegers residue res res_coe res_ne_zero)
open Fintype (card)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {P : Type} [Leaf P] {Y : Set P} {u : ℝ → P → ℝ} {𝕜 : Coef} {B n : ℕ}

def spot (e : Box P B × Box P n) : Var P →₀ ℕ := n • e.1.exp + e.2.exp

theorem exp_lt (e : Box P n) (v) : e.exp v < n := by simp

theorem spot_apply (e : Box P B × Box P n) (v) : spot e v = n * e.1.exp v + e.2.exp v := rfl

def confluent {R : Type} [CommRing R] (n : ℕ) (b : Box P B → Var P → R) : Matrix (Box P B × Box P n) (Box P B × Box P n) R :=
  .of fun x e => ∏ v, b x.1 v ^ (spot e v - x.2.exp v) * (spot e v).choose (x.2.exp v)

open Polynomial in
theorem det_confluent {R : Type} [Field R] [CharP R ℓ] {b : Box P B → Var P → R} (h : (Matrix.of fun i (k : Box P B) => ∏ v, b i v ^ k.exp v).det ≠ 0) (a : ℕ) :
    (confluent (ℓ ^ a) b).det ≠ 0 := by
  have one (x : R) (k l s : ℕ) (h : s < ℓ ^ a) : x ^ (ℓ ^ a * k + l - s) * (ℓ ^ a * k + l).choose s = x ^ (l - s) * l.choose s * (x ^ k) ^ ℓ ^ a := by
    rw [← coeff_X_add_C_pow, ← coeff_X_add_C_pow, ← coeff_mul_C, ← sub_eq_zero, ← coeff_sub]
    refine X_pow_dvd_iff.1 ?_ s h
    rw [pow_add, mul_comm, ← mul_sub, pow_mul, add_pow_char_pow, pow_right_comm x, C_pow, C_pow]
    exact Dvd.dvd.mul_left (.trans (by simp) (sub_dvd_pow_sub_pow ..)) _
  intro z
  obtain ⟨x, n, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 z
  have zero (i) (l : Box P (ℓ ^ a)) : ∑ k : Box P B, (∏ v, b i v ^ k.exp v) ^ ℓ ^ a * x (k, l) = 0 := by
    let := PartialOrder.lift _ (Box.exp_injective (P := P) (k := ℓ ^ a))
    induction l using WellFoundedGT.induction with | _ l ih => ?_
    have e := congrFun e (i, l)
    simp only [Matrix.mulVec, dotProduct, confluent, Matrix.of_apply, spot_apply, one _ _ _ _ (exp_lt ..), Fintype.sum_prod_type_right] at e
    simp only [prod_mul_distrib, prod_pow, mul_assoc, ← mul_sum] at e
    rw [Fintype.sum_eq_single l fun s n => ?_] at e
    · simpa using e
    by_cases o : l.exp ≤ s.exp
    · rw [ih s (lt_of_le_of_ne o n.symm)]; simp
    · obtain ⟨v, o⟩ := not_forall.1 o
      rw [prod_eq_zero (f := fun v => ((s.exp v).choose (l.exp v) : R)) (mem_univ v) (by rw [Nat.choose_eq_zero_of_lt (not_le.1 o), Nat.cast_zero])]; simp
  refine n (_root_.funext fun ⟨k, l⟩ => congrFun (Matrix.eq_zero_of_mulVec_eq_zero (v := (x ⟨·, l⟩))
    (((iterateFrobenius R ℓ a).map_det _).symm.trans_ne ((_root_.map_ne_zero _).2 h)) (_root_.funext (zero · l))) k)

theorem coeff_expandAt_monomial (x : Var P → Cl) (e s : Var P →₀ ℕ) :
    (expandAt x (.monomial e 1)).coeff s = ∏ v, x v ^ (e v - s v) * (e v).choose (s v) := by
  classical
  have t (j) : (.C (x j) + .X j : MvPowerSeries (Var P) Cl) ^ e j = ∑ m ∈ range (e j + 1), .monomial (.single j m) (x j ^ (e j - m) * (e j).choose m) := by
    rw [add_comm, add_pow]; refine sum_congr rfl fun m _ => ?_
    rw [← map_natCast MvPowerSeries.C, mul_assoc, ← map_pow, ← map_mul, MvPowerSeries.X_pow_eq, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, add_zero, one_mul]
  rw [expandAt, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_pow]
  simp only [t, prod_univ_sum, MvPowerSeries.prod_monomial, map_sum, MvPowerSeries.coeff_monomial]
  rw [sum_eq_single ⇑s]
  · simp
  · exact fun m _ n => ite_eq_right fun h => n (by ext j; simp [h, Finsupp.single_apply])
  · simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt, forall_exists_index, ite_eq_right_iff]
    exact fun v l _ => prod_eq_zero (mem_univ v) (by simp [Nat.choose_eq_zero_of_lt l])

theorem exists_weights {b : Box P B → Var P → Cl} (m : ∀ i v, b i v ∈ 𝕜.int) (h : ‖(confluent n b).det‖ = 1) {z : Var P → Cl} (mz : ∀ v, z v ∈ 𝕜.int) (d) :
    ∃ w : Box P B × Box P n → Cl, (∀ x, w x ∈ 𝕜.int) ∧ ∀ p : MvPolynomial (Var P) Cl, (∀ v, p.degreeOf v < n * B) →
      ∑ x, w x * (expandAt (b x.1) p).coeff x.2.exp = (expandAt z p).coeff d := by
  obtain ⟨M, eM⟩ : ∃ M, 𝕜.int.subtype.mapMatrix M = confluent n b := ⟨confluent n fun i v => ⟨_, m i v⟩, by ext; simp [confluent]⟩
  have u : IsUnit M := M.isUnit_iff_isUnit_det.2 (isUnit_iff_dvd_one.2 (Coef.dvd_iff.2 (by
    rw [← eM, ← RingHom.map_det] at h; exact (norm_one.trans h.symm).le)))
  obtain ⟨w, e⟩ := Matrix.vecMul_surjective_iff_isUnit.2 u fun e => ∏ v, (⟨_, mz v⟩ : 𝕜.int) ^ (spot e v - d v) * (spot e v).choose (d v)
  refine ⟨(w ·), fun x => (w x).2, fun p l => ?_⟩
  rw [p.as_sum]; simp only [map_sum, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun a m => ?_
  replace l (v) := (p.monomial_le_degreeOf v m).trans_lt (l v)
  rw [← mul_one (p.coeff a), ← smul_eq_mul (p.coeff a)]; simp only [map_smul, mul_smul_comm, ← smul_sum]; congr 1
  obtain ⟨a, rfl⟩ : ∃ e : Box P B × Box P n, spot e = a := ⟨(Box.equiv.symm fun v => ⟨a v / n, Nat.div_lt_of_lt_mul (l v)⟩,
    Box.equiv.symm fun v => ⟨a v % n, Nat.mod_lt _ (Nat.pos_of_lt_mul_right (l v))⟩), by ext; simp [spot, Nat.div_add_mod]⟩
  have k (x) : _ = (M x a).1 := (congrFun₂ eM x a).symm
  simp only [confluent, Matrix.of_apply] at k
  simp only [coeff_expandAt_monomial, k]; simpa [Matrix.vecMul, dotProduct] using congr(($e a).1)

variable (P) in
def boxAlg (n : ℕ) := mulAlg (Box.exp (P := P) (k := n)) Box.exp_injective Box.lower

theorem SeriesBound₂.boxAlg {r F} (h : SeriesBound₂ 𝕜 r F) (n) : MatrixBound 𝕜 r (boxAlg P n F) := fun _ _ => (h.mul (.monomial .one _) _).mono (mul_one r).le

def polyAt (C : ℕ) (x : Var P → Cl) : MvPolynomial (Var P) Cl →ₐ[Cl] MvPowerSeries (Var P) Cl :=
  (MvPowerSeries.rescaleAlgHom fun _ => (ℓ : Cl) ^ C).comp (expandAt x)

theorem coeff_polyAt (C) (x : Var P → Cl) (p d) : (polyAt C x p).coeff d = ((ℓ : Cl) ^ C) ^ d.degree * (expandAt x p).coeff d := by
  rw [polyAt, AlgHom.comp_apply, MvPowerSeries.rescaleAlgHom_apply, MvPowerSeries.coeff_rescale, Finsupp.prod, prod_pow_eq_pow_sum]; rfl

theorem exists_boxes {D} {b : Box P (B + D) → Var P → Cl} (m : ∀ i v, b i v ∈ 𝕜.int) (h : ‖(confluent n b).det‖ = 1) {z : Var P → Cl} (mz : ∀ v, z v ∈ 𝕜.int) (C : ℕ) :
    ∃ U W : Box P B → Box P (B + D) → Matrix (Box P n) (Box P n) Cl, (∀ k i, MatrixBound 𝕜 (((ℓ ^ C) ^ card (Var P)) ^ n) (U k i) ∧ MatrixBound 𝕜 (((ℓ ^ C) ^ card (Var P)) ^ n) (W k i)) ∧
      ∀ p : MvPolynomial (Var P) Cl, p.totalDegree ≤ D * n → ∀ k k' : Box P B, k.exp.degree ≤ k'.exp.degree →
        ∑ i, U k i * boxAlg P n (polyAt C (b i) p) * W k' i = if k = k' then boxAlg P n (polyAt C z p) else 0 := by
  classical
  choose w mw ew using exists_weights m h mz
  let mon (e : Var P →₀ ℕ) : MvPolynomial (Var P) Cl := ∏ v, (.X v - .C (z v)) ^ e v
  let L (s : Box P n) := ((ℓ : Cl) ^ C) ^ s.exp.degree
  have nL (s) : L s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ l_ne)
  have bL (s) : Below 𝕜 1 (L s) := pow_mem (pow_mem (natCast_mem 𝕜.int _) _) _
  have iL (s) : Below 𝕜 (((ℓ ^ C) ^ card (Var P)) ^ n) (L s)⁻¹ := ⟨inv_mem (bL s).1, by
    simpa [L, pow_mul] using pow_le_pow_right₀ (one_le_pow₀ (n := C) one_lt_l.le) s.degree_le⟩
  refine ⟨fun k i => .of fun l s => L l * w (spot (k, l)) (i, s) * (L s)⁻¹, fun k i => .of fun s l => (polyAt C (b i) (mon (spot (k, l)))).coeff s.exp * (L l)⁻¹,
    fun k i => ⟨fun l s => (((bL l).mul (s := 1) (mw _ _)).mul (iL s)).mono (by simp), fun s l => ?_⟩, fun p d k k' o => Matrix.ext fun l l' => ?_⟩
  · dsimp only; rw [Matrix.of_apply, coeff_polyAt, map_prod]
    refine (((bL s).mul (prod_induction _ (SeriesBound₂ 𝕜 1) (fun _ _ a b => (a.mul b).mono (by simp)) (.monomial .one 0) (fun v _ => ?_) _)).mul (iL l)).mono (by simp)
    rw [map_pow, map_sub, expandAt, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    exact ((((SeriesBound₂.monomial (r := 1) (m i v) 0).add (.monomial .one _)).sub (.monomial (mz v) 0)).pow _).mono (by simp)
  obtain ⟨o₀, e₀⟩ := Box.lower l 0 bot_le
  have col (F G : MvPowerSeries (Var P) Cl) (s) : ∑ t, boxAlg P n F s t * G.coeff t.exp = (F * G).coeff s.exp := by
    have c (G : MvPowerSeries (Var P) Cl) (t) : G.coeff (Box.exp t) = boxAlg P n G t o₀ := by simp [boxAlg, mulAlg_apply, e₀]
    simp only [c, map_mul, Matrix.mul_apply]
  trans L l * (expandAt z (p * mon (spot (k', l')))).coeff (spot (k, l)) * (L l')⁻¹
  · rw [← ew _ _ fun v => ?_, Fintype.sum_prod_type, Matrix.sum_apply]
    · simp only [mul_sum, sum_mul, Matrix.mul_assoc]; refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, ← mul_assoc, ← sum_mul, col, ← map_mul]; rw [coeff_polyAt]
      have := nL s; simp only [L] at *; field_simp
    have : (mon (spot (k', l'))).degreeOf v ≤ spot (k', l') v := (MvPolynomial.degreeOf_prod_le ..).trans <| le_of_le_of_eq
      (sum_le_sum fun j _ => by grw [MvPolynomial.degreeOf_pow_le, MvPolynomial.degreeOf_sub_le]; simp [MvPolynomial.degreeOf_X]) (Fintype.sum_ite_eq v _)
    grw [MvPolynomial.degreeOf_mul_le, this, p.degreeOf_le_totalDegree, d, spot_apply]; nlinarith [exp_lt k' v, exp_lt l' v]
  rw [map_mul, show expandAt z (mon (spot (k', l'))) = .monomial (spot (k', l')) 1 by
    simp [mon, expandAt, MvPowerSeries.monomial_one_eq, MvPowerSeries.c_eq_algebraMap], MvPowerSeries.coeff_mul_monomial]
  obtain rfl | ne := eq_or_ne k k'
  · simp only [spot, add_le_add_iff_left, add_tsub_add_eq_tsub_left, ite_true, boxAlg, mulAlg_apply, MvPowerSeries.coeff_mul_monomial, coeff_polyAt, L]
    split_ifs with o
    · obtain ⟨e, h⟩ := exists_add_of_le o
      have := l_ne; rw [h, add_tsub_cancel_left, map_add, pow_add]; field_simp
    · simp
  rw [ite_eq_right ne, ite_eq_right fun h => ne (Box.exp_injective ?_)]; simp
  obtain ⟨e, h⟩ := exists_add_of_le (show k'.exp ≤ k.exp from fun v => by have := h v; simp only [spot_apply] at this; nlinarith [exp_lt l v, (l'.exp v).zero_le])
  simp [h, Finsupp.degree_eq_zero_iff] at o ⊢; exact o

theorem norm_wallProd {z : P} (m : z ∈ region P 0) (s) : ‖wallProd s z‖ = 1 := by
  induction s using Multiset.induction with
  | empty => simp [wallProd]
  | cons a s i =>
    obtain ⟨b, n, e⟩ := Leaf.isWall a.1 a.2
    rw [wallProd, Multiset.map_cons, Multiset.prod_cons, norm_mul, ← wallProd, i, mul_one]
    refine le_antisymm ((congrArg _ (e _)).trans_le (ultrametric_norm_add_le₇ (by grw [norm_algebraMap', norm_fst_le, n]) (ultrametric_norm_sum_le₈ fun v _ => ?_)))
      ((inv_le_one₀ (norm_pos_iff.2 (wall_ne_zero a.2 z))).1 ((norm_inv _).ge.trans (m.2 a a.2)))
    grw [norm_smul, norm_le_pi_norm b.2, norm_snd_le, n, one_mul]; exact m.1 v

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem IsLength.exists_mean (h : IsLength K Y u) (inn : Inner (region P 0) Y) {θ ε : ℝ} (t : 0 ≤ θ) (p : 0 < ε) : ∃ (D : ℕ) (c : ℝ), ∀ B (y : Box P (B + D) → region P 0),
    (∀ a, ‖(confluent (ℓ ^ a) fun i => coord (y i).1).det‖ = 1) → ∀ z : region P 0, B ^ card (Var P) * (c - u θ z - ε) ≤ ∑ i, (c - u θ (y i) + ε) := by
  classical
  obtain ⟨𝕜, T, κ, κ', η, pη, τ, pτ, cmp⟩ := h.compares inn t p
  obtain ⟨C, deep, cmp, frac⟩ := (inn.deep.and (cmp.and (inn.exists_fraction σ 𝕜 ⌈T + τ⌉₊))).exists
  have ser (q) (z : P) : polyAt C (coord z) q = seriesAt C z fun z => q.eval (coord z) := by simp [polyAt, seriesAt, taylor_eval, MvPowerSeries.rescaleAlgHom_apply]
  obtain ⟨q, ⟨s, eq⟩, D, frac⟩ := frac (deg := MvPolynomial.totalDegree) (wallPolys P) (fun z : region P 0 => z) (fun _ => .id _ _) (fun z => polyAt C (coord z.1))
    ⟨MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_add, MvPolynomial.totalDegree_mul⟩ (·.2) fun _ f fn => (exists_quotient fn).imp fun _ => .imp fun _ =>
      .imp_right fun e z => by simp [polyAt, ← e, MvPowerSeries.rescaleAlgHom_apply]
  let L : ℝ := (ℓ ^ C) ^ card (Var P)
  have L₁ : 1 ≤ L := one_le_pow₀ (one_le_pow₀ one_lt_l.le)
  have lim (x : ℝ) := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
  obtain ⟨Q, Q₀, lη, lτ⟩ := ((eventually_gt_atTop 0).and (((lim (card (Var P))).eventually_lt_const (u := η) (by simpa)).and
    ((lim (Real.logb ℓ L)).eventually_le_const (u := τ / 2) (by simpa)))).exists
  let n (i) := ℓ ^ Nat.log ℓ (σ.N i / Q)
  have ln : ∀ᶠ i in σ.𝒰, n i ≤ (Q : ℝ)⁻¹ * σ.N i := (σ.tendsto_N.eventually_ge_atTop Q).mono fun i l => by
    grw [inv_mul_eq_div, ← Nat.cast_div_le, Nat.cast_le]; exact Nat.pow_log_le_self _ (Nat.div_pos l Q₀).ne'
  have gn (i) : σ.N i ≤ ℓ * Q * n i := ((Nat.div_lt_iff_lt_mul Q₀).1 (Nat.lt_pow_succ_log_self (Fact.out : ℓ.Prime).one_lt _)).le.trans_eq (by simp [n, pow_succ]; ring)
  have : IsOrder n := ⟨1, ln.mono fun i l => by rify; grw [l, Q.cast_inv_le_one]⟩
  have : Fact (∀ᶠ i in σ.𝒰, 0 < n i) := ⟨.of_forall fun _ => pow_pos (Fact.out : ℓ.Prime).pos _⟩
  let Λ : Thin (Var P) η fun i => Box P (n i) := ⟨fun i => boxAlg P (n i), ⟨⊥, fun _ _ => (SeriesBound₂.monomial .one _).boxAlg _⟩, ln.mono fun i l F z => Matrix.ext fun u v => by
    rw [boxAlg, mulAlg_apply, MvPowerSeries.coeff_mul_monomial, z]; simp
    grw [Finsupp.degree_mono tsub_le_self, u.degree_le, Nat.cast_mul, l, ← mul_assoc, mul_comm _ (Q : ℝ)⁻¹]; gcongr; exact mod_cast σ.N_pos i⟩
  refine ⟨D * (ℓ * Q), κ * θ + κ', fun B y det z => ?_⟩
  obtain ⟨𝕜', hz, hy⟩ := ((Coef.eventually_has z.1).and (eventually_all.2 fun j => Coef.eventually_has (y j).1)).exists
  choose U W bd key using fun i => exists_boxes (𝕜 := 𝕜') (n := n i) (fun j v => ⟨hy j v, (y j).2.1 v⟩) (det _) (fun v => ⟨hz v, z.2.1 v⟩) C
  have sz {x : ∀ i, Matrix (Box P (n i)) (Box P (n i)) Cl} (b : ∀ i, MatrixBound 𝕜' (L ^ n i) (x i)) : Sized (τ / 2) x := ⟨𝕜', 1, zero_le_one, ln.mono fun i l u v => (b i u v).mono <| by
    have := one_lt_l.le; have := Real.logb_nonneg one_lt_l L₁
    grw [← lτ, mul_right_comm, ← l, one_mul, mul_comm, Real.rpow_mul_natCast l_pos.le, Real.rpow_logb l_pos one_lt_l.ne' (by positivity)]⟩
  have sb {s} {x : σ → MvPowerSeries (Var P) Cl} (h : Sized s x) : Sized s fun i => boxAlg P (n i) (x i) := h.map fun _ _ _ _ b => SeriesBound₂.boxAlg b _
  have pw {z f} (m : z ∈ region P 0) (h : 𝕜'.Has z) (fn : IsFn 𝕜' f) (l : ∀ z ∈ region P 0, ‖f z‖ ≤ 1) (d : Deep C Y z) : Sized 0 fun i : σ => seriesAt C z f ^ σ.N i :=
    (Sized.of_pow (η := 1) (n := σ.N) one_pos (by simp) fun i => (Deep.bound ⟨d.1, disc_subset_region m d.1⟩ fn h l).pow _).mono (by simp)
  let U' (k j i) := boxAlg P (n i) (seriesAt C z.1 (fun z => (wallProd s z)⁻¹) ^ σ.N i) * U i k j * boxAlg P (n i) (seriesAt C (y j).1 (wallProd s) ^ σ.N i)
  have sU (k j) : Sized (τ / 2) (U' k j) := (((sb (pw z.2 hz (isFn_wallProd s).2 (fun _ m => by simp [norm_wallProd m]) (deep _ z.2))).mul (sz fun i => (bd i k j).1)).mul
    (sb (pw (y j).2 (hy j) (isFn_wallProd s).1 (fun _ m => (norm_wallProd m s).le) (deep _ (y j).2)))).mono (by simp)
  have sW (k j) := sz fun i => (bd i k j).2
  refine le_of_eq_of_le (by simp only [sum_const, card_univ, Box.card_eq, nsmul_eq_mul, Nat.cast_pow]) (cmp (A := Box P B) (·.exp.degree) (fun _ => z) (y ·) (fun _ => Λ) (fun _ => Λ) θ
    (fun _ => θ) (fun _ => τ / 2) U' (fun k j i => W i k j) (fun _ => z.2) ⟨t, le_rfl⟩ (fun j => ⟨(y j).2, t, le_rfl⟩) (fun k j => ⟨(sU k j).mono (by linarith), sW k j⟩) fun k k' o f mf => ?_)
  obtain ⟨g, deg, err⟩ := frac f mf
  choose e se ee using err
  simp only [AlgHom.id_apply, ser q, eq] at ee
  have lT := Nat.le_ceil (T + τ)
  refine ((Sized.sum univ fun j => (((sU k j).mul (sb (se (y j)))).mul (sW k' j)).mono (t := -T) (by linarith)).sub
    (y := fun i => if k = k' then boxAlg P (n i) (e z i) else 0) (by split; exacts [(sb (se z)).mono (by linarith), .zero])).congr fun i => ?_
  have : ∑ j, U' k j i * boxAlg P (n i) (seriesAt C (y j).1 (f i) - e (y j) i) * W i k' j = if k = k' then boxAlg P (n i) (seriesAt C z.1 (f i) - e z i) else 0 := by
    convert congr(boxAlg P (n i) (seriesAt C z.1 (fun z => (wallProd s z)⁻¹) ^ σ.N i) * $(key i (g i) (by grw [deg, gn, ← mul_assoc]) k k' o)) using 1
    · rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← ee, mul_comm (_ - _)]; simp only [U', map_mul, mul_assoc]
    split
    · rw [← ee, ← map_mul, mul_left_comm, ← mul_pow, ← map_mul, ← (isFn_wallProd (𝕜 := ⊥) s).2.taylor_fun_mul (isFn_wallProd s).1]; simp
    · simp
  simp only [map_sub, mul_sub, sub_mul, sum_sub_distrib] at this
  change _ = ∑ j, U' k j i * boxAlg P (n i) (seriesAt C (y j).1 (f i)) * W i k' j - if k = k' then boxAlg P (n i) (seriesAt C z.1 (f i)) else 0
  rw [eq_add_of_sub_eq this]; split <;> abel

theorem IsLength.exists_hypersurface (h : IsLength K Y u) (inn : Inner (region P 0) Y) {θ ε : ℝ} (t : 0 ≤ θ) (p : 0 < ε) {z} (m : z ∈ region P 0) :
    ∃ f ≠ (0 : MvPolynomial (Var P) Vertex.κ), ∀ y ∈ region P 0, f.eval (fun v => res (coord y v)) ≠ 0 → u θ y ≤ u θ z + ε := by
  classical
  have : CharP Vertex.κ ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 Vertex.ell_eq_zero
  obtain ⟨D, c, mean⟩ := h.exists_mean inn t (show 0 < ε / 3 by positivity)
  by_contra! bad
  have := le_of_tendsto (b := c - (u θ z + ε) + ε / 3) (((tendsto_natCast_div_add_atTop (D : ℝ)).pow (card (Var P))).mul_const (c - u θ z - ε / 3))
    ((eventually_gt_atTop 0).mono fun B pB => ?_)
  · rw [one_pow] at this; linarith
  obtain ⟨y, n⟩ := exists_det_ne (fun (y : {y : region P 0 // u θ z + ε < u θ y}) (k : Box P (B + D)) => ∏ v, res (coord y.1.1 v) ^ k.exp v) fun a e =>
    funext fun k => by_contra fun n => by
      obtain ⟨y, m, n, l⟩ := bad (∑ k, .monomial k.exp (a k)) (MvPolynomial.ne_zero_iff.2 ⟨k.exp, by simpa [MvPolynomial.coeff_sum, Box.exp_injective.eq_iff]⟩)
      exact n (by simpa [dotProduct, MvPolynomial.eval_monomial, mul_comm] using e ⟨⟨y, m⟩, l⟩)
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  refine (mean B (y ·) (fun a => ?_) ⟨z, m⟩).trans ((sum_le_card_nsmul _ _ (c - (u θ z + ε) + ε / 3) fun i _ => by linarith [(y i).2]).trans_eq (by rw [nsmul_eq_mul]; simp))
  let M := confluent (R := ellAdicClosureIntegers) (ℓ ^ a) fun i v => ⟨coord (y i).1.1 v, (y i).1.2.1 v⟩
  rw [show confluent _ _ = ellAdicClosureIntegers.subtype.mapMatrix M by ext; simp [M, confluent], ← RingHom.map_det]
  refine congrArg NNReal.toReal (res_ne_zero.1 ((res_coe _).trans_ne ?_))
  rw [RingHom.map_det]; convert det_confluent n a; ext; simp only [M, confluent, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_prod, map_mul, map_pow, map_natCast]
  simp only [← res_coe]

end SteinbergForms.Length
