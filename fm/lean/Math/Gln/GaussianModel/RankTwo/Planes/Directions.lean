import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.Planes.ExactCongruences
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Gln.GaussianModel.Foundations.Theta.Bubble.BlockMatrixSize

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Real Finset Filter NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Theta (ratPrimes)
open NumberField.HeightOneSpectrum (adicAbv adicAbv_add_le_max adicAbv_natCast_le_one adicAbv_intCast_le_one)
open scoped MatrixGroups Nat
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V V' : L.Div} {B : G} {s w : Leg} {a h : ℝ} {p : Nat.Primes}
  {K : Type} [Field K] [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {α α' : K}

theorem factorial_mul_choose {F : Type*} [Field F] [CharZero F] (x : F) (k : ℕ) : k ! * Ring.choose x k = ∏ i ∈ range k, (x - i) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose, ← Polynomial.aeval_eq_smeval, ← Polynomial.eval_map_algebraMap,
    descPochhammer_map, descPochhammer_eval_eq_prod_range]

theorem abs_sub_le_of_le (x : adicAbv K 𝔭 α ≤ a) (y : adicAbv K 𝔭 α' ≤ a) : adicAbv K 𝔭 (α - α') ≤ a := by
  rw [sub_eq_add_neg]; exact (adicAbv_add_le_max ..).trans (max_le x (by simpa))

theorem abs_prod_le (x : adicAbv K 𝔭 α ≤ 1) (k) : adicAbv K 𝔭 (∏ i ∈ range k, (α - i)) ≤ 1 := by
  rw [map_prod]; exact prod_le_one₀ (fun _ _ => apply_nonneg ..) fun i _ => abs_sub_le_of_le x (adicAbv_natCast_le_one ..)

theorem abs_choose_le (x : Spot.abs (some 𝔭) α ≤ 1) (k) : Spot.abs (some 𝔭) (k ! : K) * Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 := by
  simpa only [Spot.abs, ← map_mul, factorial_mul_choose] using abs_prod_le x k

theorem abs_choose_int (n : ℤ) (k) : Spot.abs (some 𝔭) (Ring.choose (n : K) k) ≤ 1 := by
  rw [← eq_intCast (Int.castRingHom K), ← Ring.map_choose]; exact adicAbv_intCast_le_one ..

theorem abs_choose_sub (x : Spot.abs (some 𝔭) α ≤ 1) (y : Spot.abs (some 𝔭) α' ≤ 1) (k) :
    Spot.abs (some 𝔭) (k ! : K) * Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Spot.abs (some 𝔭) (α - α') := by
  simp only [Spot.abs, ← map_mul, mul_sub, factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k i =>
    rw [prod_range_succ, prod_range_succ, show ∀ a b : K, a * (α - k) - b * (α' - k) = a * (α - α') - (a - b) * (k - α') by intros; ring]
    refine abs_sub_le_of_le ?_ ?_ <;> rw [map_mul]
    · exact mul_le_of_le_one_left (apply_nonneg ..) (abs_prod_le x k)
    · exact (mul_le_of_le_one_right (apply_nonneg ..) (abs_sub_le_of_le (adicAbv_natCast_le_one ..) y)).trans i

theorem Exact.of_close (e : K →+* Qbar) (S : Finset (HeightOneSpectrum (𝓞 K))) (D : HeightOneSpectrum (𝓞 K) → ℝ) (l : (w : ℝ) ≤ s) (k : 0 ≤ h)
    (H : ∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ (∀ k : ℕ, (k : ℝ) ≤ s / w → Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1) ∧
      Spot.abs (some 𝔭) (α - α') ≤ Spot.abs (some 𝔭) (⌊(s : ℝ) / w⌋₊ ! : K) * exp (-D 𝔭)) :
    Exact W (∑ 𝔭 ∈ S, (h * w * D 𝔭) • (W.wide e).div (some 𝔭)) h ⟨B, s, w, e α⟩ ⟨B, s, w, e α'⟩ := by
  refine .directions e α α' S D l k (fun 𝔭 m => ?_) le_rfl
  obtain ⟨d, i, c⟩ := H 𝔭 m
  have x : Spot.abs (some 𝔭) α ≤ 1 := by simpa using i 1 (by rwa [Nat.cast_one, one_le_div w.pos])
  have y : Spot.abs (some 𝔭) α' ≤ 1 := sub_sub_cancel α α' ▸
    abs_sub_le_of_le x (c.trans ((mul_le_of_le_one_left (exp_nonneg _) (adicAbv_natCast_le_one ..)).trans (by simpa)))
  refine ⟨d, fun k l => ⟨i k l, le_of_mul_le_mul_left ((abs_choose_sub x y k).trans (c.trans ?_)) ((adicAbv K 𝔭).pos (mod_cast k.factorial_ne_zero))⟩⟩
  obtain ⟨n, e⟩ := Nat.factorial_dvd_factorial (Nat.le_floor l)
  gcongr 1
  rw [e, Nat.cast_mul, Spot.abs, map_mul]; exact mul_le_of_le_one_right (apply_nonneg ..) (adicAbv_natCast_le_one ..)

theorem abs_prime (p : Nat.Primes) : adicAbv ℚ (ratPrimes p).1 p = (p : ℝ)⁻¹ := by
  have mem : (p.1 : 𝓞 ℚ) ∈ (ratPrimes p).1.asIdeal := GaussianFoundations.Theta.pnorm_ratPrimes p ▸ Ideal.absNorm_mem _
  have span : (ratPrimes p).1.asIdeal = .span {(p.1 : 𝓞 ℚ)} :=
    (((Ideal.isPrime_of_irreducible_absNorm (by rw [Ideal.absNorm_span_natCast]; simpa [RingOfIntegers.rank] using p.2.prime.irreducible)).isMaximal
      (by simp [p.2.ne_zero])).eq_of_le (ratPrimes p).1.2.ne_top ((Ideal.span_singleton_le_iff_mem _).2 mem)).symm
  rw [NumberField.HeightOneSpectrum.adicAbv_def, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton _ (by simp [p.2.ne_zero]) span, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp [show Ideal.absNorm _ = _ from GaussianFoundations.Theta.pnorm_ratPrimes p, WithZero.toAdd_unzero_eq_log]

theorem abs_coprime {y : ℤ} (h : IsCoprime (p : ℤ) y) : adicAbv ℚ (ratPrimes p).1 y = 1 := by
  obtain ⟨a, b, e⟩ := h
  have := adicAbv_add_le_max ℚ (ratPrimes p).1 (a * p) (b * y)
  rw [show (a * p + b * y : ℚ) = 1 from mod_cast e, map_one, map_mul, map_mul] at this
  grw [adicAbv_intCast_le_one ℚ _ a, adicAbv_intCast_le_one ℚ _ b, one_mul, one_mul, abs_prime] at this
  exact (adicAbv_intCast_le_one ..).antisymm ((le_max_iff.1 this).resolve_left (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 p.2.one_lt)).not_ge)

theorem Exact.zero (δ : IntMat) (l : (w : ℝ) ≤ s) (k : 0 ≤ h) : Exact W 0 h ⟨B, s, w, 0⟩ ⟨B * ofInt δ, s, w, 0⟩ := by
  have any {h} (k : 0 ≤ h) (B) (x y : Fld) : Exact W 0 h ⟨B, s, w, datum.emb x⟩ ⟨B, s, w, datum.emb y⟩ := .directions _ x y ∅ 0 l k (by simp) le_rfl
  obtain ⟨x, n⟩ : ∃ x : FldInt, δ 1 0 * x + δ 1 1 ≠ 0 := by
    by_contra! z; have := δ.det_eq; have := δ.det_ne_zero; have := z 0; have := z 1; grind
  have n : (δ 1 0 * x + δ 1 1 : Fld) ≠ 0 := by simpa using RingOfIntegers.coe_ne_zero_iff.2 n
  simpa using ((any k B 0 ((δ 0 0 * x + δ 0 1) / (δ 1 0 * x + δ 1 1))).trans
    (.near (.symm (.basis δ l (α := datum.emb x) (by simpa only [map_mul, map_add] using! congrArg datum.emb (mul_div_cancel₀ (δ 0 0 * x + δ 0 1 : Fld) n)))))).trans (any le_rfl _ x 0)

theorem isCoprime_direction (δ : IntMat) : IsCoprime (δ 0 1) (δ 1 1) := by
  obtain ⟨γ, m, rfl | rfl⟩ := δ.cases
  · simpa using γ.isCoprime_col 1
  · simpa [Matrix.mul_apply] using (γ.isCoprime_col 0).neg_neg

theorem Exact.of_det {γ γ' : IntMat} {e : K →+* Qbar} (f : Fld →+* K) (comp : e.comp f = datum.emb) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (D : HeightOneSpectrum (𝓞 K) → ℝ) (l : (w : ℝ) ≤ s) (k : 0 ≤ h) (H : ∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ (D 𝔭 ≠ 0 →
      adicAbv K 𝔭 (f (γ 1 1 * γ' 0 1 - γ 0 1 * γ' 1 1 : FldInt)) ≤ adicAbv K 𝔭 ⌊(s : ℝ) / w⌋₊ ! * exp (-D 𝔭)))
    (ev : γ ∈ IntMat.even ∨ γ' ∈ IntMat.even ∨ ∀ 𝔭 ∈ S, RingOfIntegers.mapRingHom f auxMu ∉ 𝔭.asIdeal := by simp [*]) :
    Exact W (∑ 𝔭 ∈ S, (h * w * D 𝔭) • (W.wide e).div (some 𝔭)) h ⟨B * ofInt γ, s, w, 0⟩ ⟨B * ofInt γ', s, w, 0⟩ := by
  classical
  have key 𝔭 (m : 𝔭 ∈ S) : adicAbv K 𝔭 (f (γ 1 1 * γ' 0 1 - γ 0 1 * γ' 1 1 : FldInt)) = adicAbv K 𝔭 (f ((γ⁻¹ * γ') 0 1)) := by
    have : adicAbv K 𝔭 (f (γ⁻¹.carry γ')) = 1 := by
      unfold IntMat.carry; split_ifs with c; · simp
      exact (FinitePlace.norm_embedding ..).symm.trans ((FinitePlace.norm_eq_one_iff_notMem K 𝔭 (RingOfIntegers.mapRingHom f auxMu)).2 ((or_assoc.2 ev).resolve_left (by simpa using c) 𝔭 m))
    rw [show γ 1 1 * γ' 0 1 - γ 0 1 * γ' 1 1 = γ⁻¹.carry γ' * (γ⁻¹ * γ') 0 1 by rw [IntMat.mul_entry]; simp [sub_eq_add_neg]]
    simp only [map_mul, this, one_mul]
  replace H 𝔭 m := key 𝔭 m ▸ H 𝔭 m
  clear key ev
  obtain ⟨δ, rfl⟩ : ∃ δ, γ' = γ * δ := ⟨γ⁻¹ * γ', by simp⟩
  rw [inv_mul_cancel_left] at H
  rw [map_mul, ← mul_assoc, ← sum_filter_of_ne (p := (D · ≠ 0)) fun p _ n z => n (by simp [z])]
  have int 𝔭 (x : FldInt) : adicAbv K 𝔭 (f x) ≤ 1 := abs_int_le 𝔭 (RingOfIntegers.mapRingHom f x)
  have co {𝔭} (m : 𝔭 ∈ S.filter (D · ≠ 0)) : adicAbv K 𝔭 (f (δ 1 1)) = 1 := by
    obtain ⟨a, b⟩ := H 𝔭 (mem_filter.1 m).1
    have n := (mem_filter.1 m).2
    obtain ⟨x, y, c⟩ := (isCoprime_direction δ).symm
    have := adicAbv_add_le_max K 𝔭 (f x * f (δ 1 1)) (f y * f (δ 0 1))
    rw [show f x * f (δ 1 1) + f y * f (δ 0 1) = 1 by simpa using congrArg (fun x : FldInt => f x) c, map_one, map_mul, map_mul] at this
    grw [int _ x, int _ y, one_mul, one_mul, b n, adicAbv_natCast_le_one, one_mul] at this
    exact (int ..).antisymm ((le_max_iff.1 this).resolve_right (by simpa using a.lt_of_ne' n))
  obtain e | ⟨p, m⟩ := (S.filter (D · ≠ 0)).eq_empty_or_nonempty
  · rw [e, sum_empty]; exact .zero δ l k
  have n : δ 1 1 ≠ 0 := fun z => by simpa [z] using co m
  have := Exact.of_close (W := W) (B := B * ofInt γ) (α := 0) (α' := f (δ 0 1) / f (δ 1 1)) e (S.filter (D · ≠ 0)) D l k fun 𝔭 m =>
    ⟨(H 𝔭 (mem_filter.1 m).1).1, fun k _ => by simpa using abs_choose_int (K := K) 0 k, by
      simpa only [Spot.abs, zero_sub, map_neg_eq_map, map_div₀, co m, div_one] using (H 𝔭 (mem_filter.1 m).1).2 (mem_filter.1 m).2⟩
  have near := (Near.rational (B := B * ofInt γ) l n).symm
  rw [map_zero, map_div₀] at this
  rw [intEmb, ← comp] at near
  simpa only [add_zero] using this.trans (.near near)

theorem abs_le_of_mem {x : 𝓞 K} {j : ℕ} (m : x ∈ 𝔭.asIdeal ^ j) : adicAbv K 𝔭 x ≤ exp (-(j * log 𝔭.asIdeal.absNorm)) := by
  simpa using! GaussianFoundations.Theta.Bubble.abs_le_of_valuation (k := -j) ((𝔭.valuation_of_algebraMap (K := K) x).trans_le ((𝔭.intValuation_le_pow_iff_mem x _).2 m))

theorem abs_natCast_ge {q n : ℕ} (P : q.Prime) (e : 𝔭.asIdeal.absNorm = q) (u : (q : 𝓞 K) ∉ 𝔭.asIdeal ^ 2) (z : n ≠ 0) :
    exp (-(n.factorization q * log q)) ≤ adicAbv K 𝔭 n := by
  have mem : (q : 𝓞 K) ∈ 𝔭.asIdeal := e ▸ Ideal.absNorm_mem _
  have a : adicAbv K 𝔭 q = (q : ℝ)⁻¹ := by
    have : 𝔭.intValuation q = WithZero.exp (-1 : ℤ) := by
      have x := (𝔭.intValuation_le_pow_iff_mem q 1).2 (by rwa [pow_one])
      have y := (𝔭.intValuation_le_pow_iff_mem q 2).not.2 u
      rw [← WithZero.exp_log (𝔭.intValuation_ne_zero q (mod_cast P.ne_zero)), WithZero.exp_le_exp] at x y
      rw [← WithZero.exp_log (𝔭.intValuation_ne_zero q (mod_cast P.ne_zero))]; congr 1; omega
    rw [NumberField.HeightOneSpectrum.adicAbv_def, ← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
      this, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp [e, WithZero.toAdd_unzero_eq_log]
  obtain ⟨x, y, c⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl P z)
  have := adicAbv_add_le_max K 𝔭 (x * q) (y * (n / q ^ n.factorization q : ℕ))
  rw [show (x * q + y * (n / q ^ n.factorization q : ℕ) : K) = 1 by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using congrArg (Int.cast (R := K)) c, map_one, map_mul, map_mul] at this
  grw [adicAbv_intCast_le_one K _ x, adicAbv_intCast_le_one K _ y, one_mul, one_mul, a] at this
  conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q, Nat.cast_mul, map_mul, Nat.cast_pow, map_pow, a]
  rw [exp_neg, exp_nat_mul, exp_log (mod_cast P.pos), ← inv_pow]
  exact le_mul_of_one_le_right (by positivity) ((le_max_iff.1 this).resolve_left (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 P.one_lt)).not_ge)

theorem Exact.of_mem {γ γ' : IntMat} {e : K →+* Qbar} (f : Fld →+* K) (comp : e.comp f = datum.emb) {J : Type*} (S : Finset J) {𝔭 : J → HeightOneSpectrum (𝓞 K)}
    (inj : 𝔭.Injective) {q : J → ℕ} (P : ∀ p, (q p).Prime ∧ (𝔭 p).asIdeal.absNorm = q p ∧ (q p : 𝓞 K) ∉ (𝔭 p).asIdeal ^ 2) (j : J → ℕ) (l : (w : ℝ) ≤ s) (k : 0 ≤ h)
    (H : ∀ p ∈ S, j p ≠ 0 → RingOfIntegers.mapRingHom f (γ 1 1 * γ' 0 1 - γ 0 1 * γ' 1 1) ∈ (𝔭 p).asIdeal ^ (j p + (⌊(s : ℝ) / w⌋₊ !).factorization (q p)))
    (ev : γ ∈ IntMat.even ∨ γ' ∈ IntMat.even ∨ ∀ p ∈ S, RingOfIntegers.mapRingHom f auxMu ∉ (𝔭 p).asIdeal := by simp [*]) :
    Exact W (∑ p ∈ S, powerAt W e (𝔭 p) (h * w * j p)) h ⟨B * ofInt γ, s, w, 0⟩ ⟨B * ofInt γ', s, w, 0⟩ := by
  have := Exact.of_det (W := W) (B := B) (γ := γ) (γ' := γ') f comp (S.map ⟨𝔭, inj⟩) (𝔭.extend (fun p => j p * log (q p)) 0) l k ?_ (by simpa using ev)
  · simpa only [sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, powerAt, (P _).2.1, mul_assoc] using this
  simp only [forall_mem_map, Function.Embedding.coeFn_mk, inj.extend_apply]
  refine fun p m => ⟨by positivity, fun n => (abs_le_of_mem (H p m (by simpa using left_ne_zero_of_mul n))).trans ?_⟩
  grw [← abs_natCast_ge (P p).1 (P p).2.1 (P p).2.2 (Nat.factorial_ne_zero _), ← exp_add, (P p).2.1]
  exact le_of_eq (congrArg exp (by push_cast; ring))

theorem Exact.rational {γ γ' : IntMat} (S : Finset RayPrime) (j : RayPrime → ℕ) (l : (w : ℝ) ≤ s) (k : 0 ≤ h)
    (H : ∀ p ∈ S, j p ≠ 0 → γ 1 1 * γ' 0 1 - γ 0 1 * γ' 1 1 ∈ p.asIdeal ^ (j p + (⌊(s : ℝ) / w⌋₊ !).factorization p)) :
    Exact W (∑ p ∈ S, power W p (h * w * j p)) h ⟨B * ofInt γ, s, w, 0⟩ ⟨B * ofInt γ', s, w, 0⟩ := by
  simp only [power_eq_powerAt]
  exact .of_mem (.id _) rfl S RayPrime.ideal_injective (fun p => ⟨p.2, p.absNorm_ideal, p.norm_eq ▸ datum.unramified p.out⟩) j l k H (.inr (.inr fun p _ => p.mu_notMem))

theorem Exact.split {γ γ' : IntMat} (S : Finset SplitPrime) (j : SplitPrime → ℕ) (l : (w : ℝ) ≤ s) (k : 0 ≤ h)
    (H : ∀ p ∈ S, j p ≠ 0 → γ 1 1 * γ' 0 1 - γ 0 1 * γ' 1 1 ∈ p.ideal.asIdeal ^ (j p + (⌊(s : ℝ) / w⌋₊ !).factorization p))
    (ev : γ ∈ IntMat.even ∨ γ' ∈ IntMat.even ∨ ∀ p ∈ S, auxMu ∉ p.ideal.asIdeal := by simp [*]) :
    Exact W (∑ p ∈ S, powerAt W datum.emb p.ideal (h * w * j p)) h ⟨B * ofInt γ, s, w, 0⟩ ⟨B * ofInt γ', s, w, 0⟩ :=
  .of_mem (.id _) rfl S SplitPrime.ideal_injective (fun p => ⟨p.2, p.absNorm_ideal, by
    rw [p.mem_ideal_pow, map_natCast, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt p.2.pos (lt_self_pow₀ p.2.one_lt one_lt_two)⟩) j l k H ev

theorem abs_eq_abv (p : SplitPrime) (x : Fld) : Spot.abs (some p.ideal) x = p.abv x := by
  suffices h : ∀ a : FldInt, adicAbv Fld p.ideal a = p.abv a by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := FldInt) x
    simp only [Spot.abs, map_div₀]; rw [h, h]
  intro a
  obtain rfl | z := eq_or_ne a 0; · simp
  obtain ⟨k, e⟩ : ∃ k : ℕ, p.ideal.intValuation a = WithZero.exp (-k : ℤ) := ⟨_, p.ideal.intValuation_if_neg z⟩
  have v := PadicInt.norm_eq_zpow_neg_valuation (x := p.toPadicInt a) fun e => z (by simpa using congrArg ((↑) : _ → ℚ_[p.1]) e)
  rw [PadicInt.norm_def, p.coe_toPadicInt, zpow_neg, zpow_natCast] at v
  have one : (1 : ℝ) < p.1 := mod_cast p.2.one_lt
  have : k = (p.toPadicInt a).valuation := eq_of_forall_le_iff fun j => by
    have := (p.ideal.intValuation_le_pow_iff_mem a j).trans (p.mem_ideal_pow.trans p.residuePow_eq_zero)
    rwa [e, v, WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le, inv_le_inv₀ (by positivity) (by positivity), pow_le_pow_iff_right₀ one] at this
  rw [NumberField.HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.valuation_of_algebraMap, e, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,
    p.abv_apply, v, this]
  simp [WithZero.toAdd_unzero_eq_log]

theorem abs_ray (p : RayPrime) (x : Fld) : Spot.abs (some p.ideal) x = ‖p.toPadic x‖ := p.ideal_split ▸ abs_eq_abv p.split x

theorem abs_factorial_le {r r' : ℕ} (l : r' ≤ r) : adicAbv K 𝔭 r ! ≤ adicAbv K 𝔭 r' ! := by
  obtain ⟨n, e⟩ := Nat.factorial_dvd_factorial l
  rw [e, Nat.cast_mul, map_mul]; exact mul_le_of_le_one_right (apply_nonneg ..) (adicAbv_natCast_le_one ..)

theorem eventually_padic (α : Fld) : ∀ᶠ p : RayPrime in cofinite, ‖p.toPadic α‖ ≤ 1 := by
  obtain rfl | n := eq_or_ne α 0; · simp
  refine (Set.Finite.preimage (FinitePlace.equivHeightOneSpectrum.symm.injective.comp RayPrime.ideal_injective).injOn (FinitePlace.hasFiniteMulSupport n)).subset fun p m z => m ?_
  exact ((abs_ray p α).symm.trans (((FinitePlace.equivHeightOneSpectrum_symm_apply ..).trans (FinitePlace.norm_embedding ..)).symm.trans z)).le

theorem eventually_ordinary (W : AllFields τ L) (e) : ∀ᶠ p : RayPrime in cofinite, ∀ r : ℕ, ∃ A : G, ∀ (B) (s w : Leg), ∀ h ≥ (0 : ℝ), (w : ℝ) ≤ s → ⌊(s : ℝ) / w⌋₊ ≤ r →
    Exact W (power W p (h * w)) h (.on e B s w 0) ⟨B * A, s, w, 0⟩ := by
  obtain ⟨A, α, near⟩ := Near.exists_direction e
  filter_upwards [eventually_padic α] with p int r
  obtain ⟨n, close⟩ := PadicInt.denseRange_natCast.exists_dist_lt (⟨_, int⟩ : ℤ_[p.1])
    (mul_pos ((adicAbv Fld p.ideal).pos (Nat.cast_ne_zero.2 r.factorial_ne_zero)) (exp_pos (-log p)))
  refine ⟨A * upper (n : Adele), fun B s w h k l le => ?_⟩
  have := Exact.of_close (W := W) (B := B * A) (α := (n : Fld)) (α' := α) datum.emb {p.ideal} (fun _ => log p) l k fun _ m => mem_singleton.1 m ▸
    ⟨(log_prime_pos p).le, fun k _ => by simpa using abs_choose_int (K := Fld) n k, by
      rw [abs_ray, map_sub, map_natCast, norm_sub_rev]; exact le_trans (by exact close.le) (mul_le_mul_of_nonneg_right (abs_factorial_le le) (exp_nonneg _))⟩
  rw [sum_singleton, map_natCast, ← zero_add (n : Qbar)] at this
  simpa only [zero_add, add_zero, mul_assoc B] using! ((Exact.near (near B s w l)).trans this.symm).trans (.near (Near.upper_nat l n).symm)

abbrev Depths : Type := HeightOneSpectrum FldInt →₀ ℝ

variable {D D' : Depths} {x : FldInt} {r r' : ℕ}

def depthDiv (W : AllFields τ L) : Depths →ₗ[ℝ] L.Div := Finsupp.linearCombination ℝ fun 𝔭 => (W.wide datum.emb).div (some 𝔭)

theorem depthDiv_eq : depthDiv W D = ∑ 𝔭 ∈ D.support, D 𝔭 • (W.wide datum.emb).div (some 𝔭) := rfl
theorem depthDiv_nonneg (p : 0 ≤ D) : 0 ≤ depthDiv W D := sum_nonneg fun 𝔭 _ => smul_nonneg (p 𝔭) ((W.wide _).div_nonneg _)

@[simp] theorem degree_depthDiv : ddeg (depthDiv W D) = D.degree / fldDeg := by
  simp [depthDiv_eq, Wide.divisorDegree_div, W.unit_wide, Finsupp.degree_apply, div_eq_mul_inv, sum_mul]

theorem modulus_depthDiv (p : 0 ≤ D) (k : 0 < ddeg (depthDiv W D)) : Modulus W (depthDiv W D) :=
  modulus_ideals _ (fun 𝔭 _ => p 𝔭) (by simpa [fldDeg_pos, Finsupp.degree_apply] using k)

theorem depthDiv_inf (p : 0 ≤ D) (q : 0 ≤ D') (d : ∀ 𝔭, D 𝔭 = 0 ∨ D' 𝔭 = 0) : depthDiv W D ⊓ depthDiv W D' = 0 := by
  refine Reduction.inf_sum_eq_zero (depthDiv_nonneg p) fun 𝔮 m => (inf_comm ..).trans
    (Reduction.inf_sum_eq_zero (smul_nonneg (q 𝔮) ((W.wide _).div_nonneg _)) fun 𝔭 n => ?_)
  have := powerAt_inf (W := W) (e := datum.emb) (𝔭 := 𝔮) (𝔮 := 𝔭) (div_nonneg (q 𝔮) (log_absNorm_pos 𝔮).le) (div_nonneg (p 𝔭) (log_absNorm_pos 𝔭).le) (by grind)
  simpa only [powerAt, div_mul_cancel₀ _ (log_absNorm_pos _).ne'] using! this

def Depths.Divides (D : Depths) (r : ℕ) (x : FldInt) : Prop := ∀ 𝔭, 0 ≤ D 𝔭 ∧ (D 𝔭 ≠ 0 → adicAbv Fld 𝔭 x ≤ adicAbv Fld 𝔭 r ! * exp (-D 𝔭))

theorem Depths.Divides.nonneg (d : D.Divides r x) : 0 ≤ D := fun 𝔭 => (d 𝔭).1

theorem Depths.Divides.mono (d : D.Divides r x) (l : r' ≤ r) : D.Divides r' x := fun 𝔭 => ⟨(d 𝔭).1, fun n => ((d 𝔭).2 n).trans (by
  obtain ⟨n, e⟩ := Nat.factorial_dvd_factorial l
  gcongr 1
  rw [e, Nat.cast_mul, map_mul]; exact mul_le_of_le_one_right (apply_nonneg ..) (adicAbv_natCast_le_one ..))⟩

theorem Depths.Divides.exact {γ γ' : IntMat} (d : D.Divides r (γ 1 1 * γ' 0 1 - γ 0 1 * γ' 1 1)) (l : (w : ℝ) ≤ s) (le : ⌊(s : ℝ) / w⌋₊ ≤ r) (k : 0 ≤ h)
    (ev : γ ∈ IntMat.even ∨ γ' ∈ IntMat.even := by simp [*]) :
    Exact W ((h * w) • depthDiv W D) h ⟨B * ofInt γ, s, w, 0⟩ ⟨B * ofInt γ', s, w, 0⟩ := by
  simpa only [depthDiv_eq, smul_sum, smul_smul] using Exact.of_det (.id _) (RingHom.comp_id _) D.support D l k (fun 𝔭 _ => d.mono le 𝔭) (ev.imp_right .inl)

theorem exists_depths (n : x ≠ 0) : ∃ D : Depths, 0 ≤ D ∧ D.degree = log (intNorm x) ∧ ∀ 𝔭, adicAbv Fld 𝔭 x = exp (-D 𝔭) := by
  have p (𝔭 : HeightOneSpectrum FldInt) : 0 < adicAbv Fld 𝔭 x := AbsoluteValue.pos _ (by simpa)
  have e 𝔭 : FinitePlace.equivHeightOneSpectrum.symm 𝔭 (x : Fld) = adicAbv Fld 𝔭 x := (FinitePlace.equivHeightOneSpectrum_symm_apply ..).trans (FinitePlace.norm_embedding ..)
  have f : (Function.support fun 𝔭 => -log (adicAbv Fld 𝔭 x)).Finite := (Set.Finite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
    (FinitePlace.hasFiniteMulSupport_int n)).subset fun 𝔭 m z => m (by simp [← e, z])
  refine ⟨.ofSupportFinite _ f, fun 𝔭 => neg_nonneg.2 (log_nonpos (p 𝔭).le (abs_int_le ..)), ?_,
    fun 𝔭 => by simp [Finsupp.ofSupportFinite_coe, exp_log (p 𝔭)]⟩
  have := congrArg log (FinitePlace.prod_eq_inv_abs_norm_int n)
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at this
  simp only [e, log_finprod p] at this
  refine (finsum_eq_sum _ f).symm.trans ?_
  simp [finsum_neg_distrib, this, intNorm, Nat.cast_natAbs]

theorem eventually_intNorm (x) {y : FldInt} (n : y ≠ 0) : ∀ᶠ ζ : ℕ in atTop, y * ζ - x ≠ 0 ∧ fldDeg * log ζ - log 2 ≤ log (intNorm (y * ζ - x)) := by
  have := (continuous_archNorm.tendsto _).comp (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (toArch x)).const_sub (toArch y))
  rw [zero_smul, sub_zero, archNorm_int] at this
  filter_upwards [this.eventually_const_le (two_inv_lt_one.trans_le (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (by simpa)))), eventually_gt_atTop 0] with ζ l p
  have le : ζ ^ fldDeg * 2⁻¹ ≤ (intNorm (y * ζ - x) : ℝ) := by
    grw [l, ← Nat.cast_pow, ← intNorm_natCast, ← archNorm_int, ← archNorm_int, Function.comp, ← map_mul]
    exact le_of_eq (congrArg _ (ArchOf.ext fun v => by have : (ζ : ℂ) ≠ 0 := mod_cast p.ne'; simp; field))
  refine ⟨fun z => le.not_gt (by simp [z, p]), le_trans ?_ (log_le_log (by positivity) le)⟩
  rw [log_mul (by positivity) (by simp)]; simp

theorem exists_generic' {J : Type*} [Finite J] (x y : J → FldInt) (n : ∀ j, y j ≠ 0) (d : Pairwise fun j k => y j * x k ≠ x j * y k) (r : ℕ) :
    ∃ C, ∀ᶠ ζ : ℕ in atTop, ∃ D : J → Depths, Pairwise (fun j k => ∀ 𝔭, D j 𝔭 = 0 ∨ D k 𝔭 = 0) ∧
      ∀ j, log ζ - C ≤ (D j).degree / fldDeg ∧ (D j).Divides r (y j * ζ - x j) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨M, M0, -, absM⟩ := exists_depths (x := ∏ z ∈ univ.offDiag, (y z.1 * x z.2 - x z.1 * y z.2))
    (prod_ne_zero_iff.2 fun z m => sub_ne_zero.2 (d (mem_offDiag.1 m).2.2))
  obtain ⟨R, R0, -, absR⟩ := exists_depths (x := r !) (mod_cast r.factorial_ne_zero)
  refine ⟨(log 2 + (M + R).degree) / fldDeg, ?_⟩
  filter_upwards [eventually_all.2 fun j => eventually_intNorm (x j) (n j)] with ζ big
  choose E _ deg absE using fun j => exists_depths (big j).1
  have eq j 𝔭 : ((E j - (M + R)) ⊔ 0) 𝔭 = 0 ↔ E j 𝔭 ≤ M 𝔭 + R 𝔭 := by simp
  refine ⟨fun j => (E j - (M + R)) ⊔ 0, fun j i ne 𝔭 => ?_, fun j => ⟨?_, fun 𝔭 => ⟨le_max_right .., fun z => ?_⟩⟩⟩
  · have int (a b : FldInt) : adicAbv Fld 𝔭 (a * b : FldInt) ≤ adicAbv Fld 𝔭 a := by
      simpa using mul_le_of_le_one_right (apply_nonneg ..) (abs_int_le 𝔭 b)
    have : exp (-M 𝔭) ≤ max (exp (-E j 𝔭)) (exp (-E i 𝔭)) := by
      grw [← absM, ← mul_prod_erase _ _ (a := (j, i)) (by simpa), int, ← absE, ← absE]
      convert abs_sub_le_of_le (le_max_of_le_left (int (y j * ζ - x j) (y i))) (le_max_of_le_right (int (y i * ζ - x i) (y j))) using 2
      push_cast; ring
    have : 0 ≤ R 𝔭 := R0 𝔭
    simp only [eq, le_max_iff, exp_le_exp] at *; grind
  · have : 0 ≤ ((E j - (M + R)) ⊔ 0 - (E j - (M + R))).degree := sum_nonneg fun _ _ => sub_nonneg.2 (le_max_left ..)
    rw [map_sub, map_sub, deg] at this
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (mod_cast fldDeg_pos)]; linarith [(big j).2]
  · rw [← map_natCast (algebraMap FldInt Fld), absE, absR, ← exp_add, exp_le_exp]
    have : 0 ≤ M 𝔭 := M0 𝔭
    simp at z ⊢; grind

theorem exists_generic_le (W : AllFields τ L) {J : Type*} [Finite J] (γ : J → IntMat) (n : ∀ j, γ j 1 1 ≠ 0)
    (d : Pairwise fun j k => γ j 1 1 * γ k 0 1 ≠ γ j 0 1 * γ k 1 1) (s : ℝ) {w : ℝ} (q : 0 < w) (k : 0 < h) :
    ∃ C, ∀ᶠ ζ : ℕ in atTop, ∃ V : J → L.Div, Pairwise (fun j k => V j ⊓ V k = 0) ∧ ∀ j, Modulus W (V j) ∧ h * w * (log ζ - C) ≤ ddeg (V j) ∧
      ∀ (B) (s' w' : Leg), w ≤ w' → (w' : ℝ) ≤ s' → s' ≤ s → Exact W (V j) h ⟨B * ofInt (γ j), s', w', 0⟩ ⟨B * upper (ζ : Adele), s', w', 0⟩ := by
  obtain ⟨C, H⟩ := exists_generic' (γ · 0 1) (γ · 1 1) n d ⌊s / w⌋₊
  refine ⟨C, ?_⟩
  filter_upwards [H, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C] with ζ ⟨D, dis, H⟩ big
  refine ⟨fun j => (h * w) • depthDiv W (D j), fun i j ne => smul_inf_smul (by positivity) (depthDiv_inf (H i).2.nonneg (H j).2.nonneg (dis ne)), fun j =>
    ⟨(modulus_depthDiv (H j).2.nonneg ((sub_pos.2 big).trans_le (by simpa using (H j).1))).smul (by positivity), by grw [(H j).1]; simp, fun B s' w' a b c => ?_⟩⟩
  rw [← map_natCast toAdele, ← ofInt_upper]
  exact (Depths.Divides.exact (by simpa using (H j).2) b (by gcongr; exact s'.pos.le.trans c) k.le).of_le
    (smul_le_smul_of_nonneg_right (by gcongr) (depthDiv_nonneg (H j).2.nonneg))

theorem exists_generic (W : AllFields τ L) {J : Type*} [Finite J] (γ : J → IntMat) (n : ∀ j, γ j 1 1 ≠ 0)
    (d : Pairwise fun j k => γ j 1 1 * γ k 0 1 ≠ γ j 0 1 * γ k 1 1) (l : (w : ℝ) ≤ s) (k : 0 < h) :
    ∃ C, ∀ᶠ ζ : ℕ in atTop, ∃ V : J → L.Div, Pairwise (fun j k => V j ⊓ V k = 0) ∧ ∀ j, Modulus W (V j) ∧
      h * w * (log ζ - C) ≤ ddeg (V j) ∧ ∀ B, Exact W (V j) h ⟨B * ofInt (γ j), s, w, 0⟩ ⟨B * upper (ζ : Adele), s, w, 0⟩ :=
  (exists_generic_le W γ n d s w.pos k).imp fun _ H => H.mono fun _ ⟨V, d, H⟩ => ⟨V, d, fun j => ⟨(H j).1, (H j).2.1, fun B => (H j).2.2 B s w le_rfl l le_rfl⟩⟩

end RankTwoForms.Planes
