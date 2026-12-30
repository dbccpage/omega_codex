import Gln.GaussianModel.Varieties.Pascal.Liouville
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Kronecker

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Motives.Fields Filter Topology Finset RankTwoForms.Planes NumberField Real
open Maass (Scale)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Ideles (pnorm DegOne)

variable {τ : Scale} {p l : ℕ} {h y t : ℝ} {s : Finset Qbar}

def localAt (p : ℕ) : Subring Qbar where
  carrier := {x | ∃ k : ℕ, k.Coprime p ∧ IsIntegral ℤ (k * x)}
  zero_mem' := ⟨1, by simp [isIntegral_zero]⟩
  one_mem' := ⟨1, by simp [isIntegral_one]⟩
  neg_mem' := fun ⟨k, c, h⟩ => ⟨k, c, by simpa using h.neg⟩
  mul_mem' := fun ⟨k, c, h⟩ ⟨k', c', h'⟩ => ⟨_, c.mul_left c', by convert h.mul h' using 1; push_cast; ring⟩
  add_mem' := fun ⟨k, c, h⟩ ⟨k', c', h'⟩ => ⟨_, c.mul_left c', by convert (h.nsmul k').add (h'.nsmul k) using 1; push_cast; ring⟩

def Splits (p : ℕ) (x : Qbar) : Prop := x ∈ localAt p ∧ (x ^ p - x) / p ∈ localAt p

theorem eventually_coprime {d : ℕ} (h : 0 < d) : ∀ᶠ p : ℕ in atTop, p.Prime → d.Coprime p :=
  (eventually_gt_atTop d).mono fun _ l prime => (Nat.coprime_of_lt_prime h.ne' l prime).symm

attribute [local instance] FractionRing.liftAlgebra in
theorem eventually_squarefree (K : Type) [Field K] [NumberField K] : ∀ᶠ p : ℕ in atTop, p.Prime → Squarefree (Ideal.span {(p : 𝓞 K)}) := by
  filter_upwards [eventually_coprime (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))))] with p co prime P h
  have := Fact.mk prime
  have d := pow_sub_one_dvd_differentIdeal ℤ (p := .span {(p : ℤ)}) P 2 (by simpa using prime.ne_zero) (by simpa [Ideal.map_span, sq] using h)
  obtain ⟨a, b, e⟩ := (co prime).cast (R := 𝓞 K)
  rw [Ideal.isUnit_iff, Ideal.eq_top_iff_one, ← e]
  exact add_mem (P.mul_mem_left _ (by simpa using Ideal.le_of_dvd d (Ideal.absNorm_mem _))) (P.mul_mem_left _ (Ideal.dvd_span_singleton.1 (dvd_of_mul_left_dvd h)))

open Pointwise in
theorem eventually_splits {n} (x : layer n) : ∀ᶠ p : ℕ in atTop, p.Prime → (ones (layer n) p).Nonempty → Splits p x := by
  obtain ⟨d, y, pos, e⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_nsmul_eq (𝓞 (layer n))
  let f := (algebraMap (layer n) Qbar).comp (algebraMap (𝓞 (layer n)) _)
  have int y : IsIntegral ℤ (f y) := map_isIntegral_int f (Algebra.IsIntegral.isIntegral y)
  replace e : d * (x : Qbar) = f y := by simp [f, ← e]
  filter_upwards [eventually_coprime pos.bot_lt, eventually_squarefree (layer n)] with p co free prime ⟨P, _, mem, fermat⟩
  obtain ⟨k, h⟩ : y ^ p - y ∈ (Ideal.span {(p : 𝓞 (layer n))}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨l, _⟩
    have := Fact.mk prime
    have under (Q : Ideal (𝓞 (layer n))) [Q.IsPrime] (m : (p : 𝓞 _) ∈ Q) : .span {(p : ℤ)} = Q.under ℤ :=
      Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' (by simpa)
    obtain ⟨σ, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ _ Gal(layer n/ℚ) P Q ((under P mem).symm.trans (under Q (by simpa using l)))
    simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, sub_mem_comm_iff (b := σ⁻¹ • y)] using fermat (σ⁻¹ • y)
  obtain ⟨c, h⟩ := Ideal.mem_span_singleton.1 (Ideal.dvd_span_singleton.1 ((free prime).isRadical k (.span {y ^ p - y}) (by simpa [Ideal.span_singleton_pow] using h)))
  obtain ⟨a, h'⟩ := (Int.ModEq.pow_prime_eq_self prime d).symm.dvd
  refine ⟨⟨d, co prime, e ▸ int y⟩, d ^ (p + 1), (co prime).pow_left _, ?_⟩
  convert int (d * c - a * y) using 1
  replace h := congrArg f h; replace h' := congrArg (Int.cast (R := Qbar)) h'
  simp only [map_sub, map_mul, map_pow, map_natCast, map_intCast, ← e] at h ⊢; push_cast at h' ⊢
  rw [← mul_div_assoc, div_eq_iff (mod_cast prime.ne_zero)]; linear_combination d * h - d * (x : Qbar) * h'

open Classical in
def splitPrimes (s : Finset Qbar) (h y : ℝ) : Finset ℕ := {p ∈ Ioc 0 ⌊exp h * y⌋₊ | p.Prime ∧ y < p ∧ ∀ x ∈ s, Splits p x}

theorem mem_splitPrimes : p ∈ splitPrimes s h y ↔ p ≤ exp h * y ∧ p.Prime ∧ y < p ∧ ∀ x ∈ s, Splits p x := by
  simp +contextual [splitPrimes, Nat.le_floor_iff', Nat.Prime.ne_zero, Nat.Prime.pos]

theorem exists_density (s) (pos : 0 < h) : ∃ c > 0, ∀ᶠ y in atTop, c * y ≤ ∑ p ∈ splitPrimes s h y, log p := by
  classical
  obtain ⟨n, mem⟩ := (s.eventually_all (l := atTop) (p := fun x n => x ∈ layer n)).2
    (fun x _ => let ⟨n, m⟩ := exists_mem_layer x; (eventually_ge_atTop n).mono fun _ l => layer_mono l m) |>.exists
  obtain ⟨N, split⟩ := eventually_atTop.1 (eventually_all.2 fun x : s => eventually_splits ⟨x.1, mem _ x.2⟩)
  have deg : 0 < Module.finrank ℚ (layer n) := Module.finrank_pos
  refine ⟨h / 2 / Module.finrank ℚ (layer n), by positivity, ?_⟩
  filter_upwards [((HeckeCharacters₂.tendsto_window (layer n) pos.le).comp tendsto_log_atTop).eventually_const_le (half_lt_self pos), eventually_gt_atTop (N : ℝ)] with y mass large
  have y0 : 0 < y := large.trans_le' (by simp)
  have fin := (finite_log_le (layer n) (log y + h)).subset (t := {v | log (pnorm v.1) ∈ Set.Ioc (log y) (log y + h)}) fun _ h => h.2
  rw [Function.comp, primeMass, finsum_mem_eq_finite_toFinset_sum _ fin,
    ← sum_fiberwise_of_maps_to' (t := splitPrimes s h y) (g := fun v : DegOne _ => pnorm v.1) (fun v m => ?_) fun p => log p / p] at mass
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; grw [mass]; simp only [sum_mul, sum_const, nsmul_eq_mul]
    refine sum_le_sum fun p m => ?_
    obtain ⟨-, prime, l, -⟩ := mem_splitPrimes.1 m
    have : #{v ∈ fin.toFinset | pnorm v.1 = p} ≤ _ := (ncard_ones_le (K := layer n) prime).trans' <| Set.ncard_coe_finset _ ▸
      Set.ncard_le_ncard_of_injOn (·.1.asIdeal) (fun v m => (ones_eq prime).ge ⟨v, (mem_filter.1 m).2, rfl⟩)
        (fun _ _ _ _ e => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext e)) (finite_ones prime)
    grw [this, l]; exact le_of_eq (by have := prime.pos; field_simp)
  have p0 : (0 : ℝ) < pnorm v.1 := mod_cast v.2.pos
  obtain ⟨a, b⟩ := fin.mem_toFinset.1 m
  rw [log_lt_log_iff y0 p0] at a; rw [log_le_iff_le_exp p0, add_comm, exp_add, exp_log y0] at b
  exact mem_splitPrimes.2 ⟨b, v.2, a, fun x m => split _ (mod_cast (large.trans a).le) ⟨x, m⟩ v.2 ⟨_, (ones_eq v.2).ge ⟨v, rfl, rfl⟩⟩⟩

theorem eventually_large (pos : 0 < t) {P : ℕ → Prop} (h : ∀ᶠ p in atTop, P p) : ∀ᶠ i in τ.𝒰, ∀ p : ℕ, t * τ.N i < p → P p :=
  let ⟨N, h⟩ := eventually_atTop.1 h
  (((Width.N τ).tendsto_cast.const_mul_atTop pos).eventually_ge_atTop (N : ℝ)).mono fun _ l p k => h p (mod_cast l.trans k.le)

theorem exists_giant {S : τ → Finset ℕ} (pos : 0 < t) (l : ℕ) (z : 0 ≤ y) (h : ∀ i, ∀ p ∈ S i, p ≤ y * τ.N i ∧ p.Prime ∧ t * τ.N i < p) :
    ∃ b, EventuallyCoprime (fun i => ∏ p ∈ S i, p ^ l) (l * b) ∧ Tendsto (fun i => (∑ p ∈ S i, log p) / τ.N i) τ.𝒰 (𝓝 b) := by
  obtain ⟨b, -, lim⟩ := (isCompact_Icc (a := 0) (b := log 4 * y)).ultrafilter_le_nhds' (τ.𝒰.map fun i => (∑ p ∈ S i, log p) / τ.N i) <| Ultrafilter.mem_map.2 <| univ_mem' fun i =>
    ⟨by positivity, (div_le_iff₀ (mod_cast τ.N_pos i)).2 <| mul_assoc (log 4) .. ▸ (Chebyshev.theta_le_log4_mul_x (by positivity)).trans' <|
      sum_le_sum_of_subset_of_nonneg (fun p m => have h := h i p m; by simp [h.2.1, h.2.1.pos, Nat.le_floor h.1]) fun _ _ _ => by positivity⟩
  refine ⟨b, ⟨⟨fun i => prod_pos fun p m => pow_pos (h i p m).2.1.pos _, (Tendsto.const_mul (l : ℝ) lim).congr fun i => ?_⟩, fun d => ?_⟩, lim⟩
  · rw [Nat.cast_prod, log_prod fun p m => by simp [(h i p m).2.1.ne_zero]]; simp [← mul_sum, mul_div_assoc]
  exact (eventually_large pos (eventually_coprime d)).mono fun i c => .prod_left fun p m => (c p (h i p m).2.2 (h i p m).2.1).symm.pow_left _

theorem adm_div {x : τ → Qbar} {m : τ → ℕ} (a : Adm x) (pos : ∀ i, 0 < m i) (h : ∀ᶠ i in τ.𝒰, ∀ p, p.Prime → p ∣ m i → x i / m i ∈ localAt p) : Adm fun i => x i / m i := by
  obtain ⟨K, _, _, e, D, a⟩ := a
  refine ⟨K, _, ‹_›, e, D ⊔ 0, ?_⟩
  filter_upwards [a, h] with i ⟨y, same, size⟩ h
  refine ⟨y / m i, by simp [same], fun v => ?_⟩
  suffices v.abs (y / m i) ≤ max (v.abs y) 1 from this.trans (max_le ((size v).trans (by gcongr; simp)) (one_le_exp (mul_nonneg (by simp) (by simp))))
  obtain _ | v := v
  · refine le_max_of_le_left (pow_le_pow_left₀ (house_nonneg _) ?_ _)
    nth_rw 2 [← mul_div_cancel₀ y (Nat.cast_ne_zero.2 (pos i).ne')]
    rw [house_nat_mul]; exact le_mul_of_one_le_left (house_nonneg _) (mod_cast pos i)
  let w := FinitePlace.mk v
  have int {y : K} (h : IsIntegral ℤ y) : w y ≤ 1 := FinitePlace.norm_le_one K v ⟨y, h⟩
  let I : Ideal ℤ := ⟨⟨⟨{k | w (k * (y / m i)) ≤ max (w y) 1}, fun a b => by
    simpa only [Set.mem_ofPred, Int.cast_add, add_mul] using (w.add_le _ _).trans (max_le a b)⟩, by simp⟩, fun c k (h : w _ ≤ _) => by
    refine h.trans' (c := w _) ?_; rw [smul_eq_mul, Int.cast_mul, mul_assoc, map_mul]; exact mul_le_of_le_one_left (by positivity) (int (isIntegral_intCast c))⟩
  suffices I = ⊤ by have : w ((1 : ℤ) * (y / m i)) ≤ _ := this.ge trivial; rwa [Int.cast_one, one_mul, FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding, FinitePlace.norm_embedding] at this
  have mem (k : ℕ) : (k : ℤ) ∈ I ↔ I.absNorm ∣ k := by simpa [Int.natCast_dvd_natCast, Ideal.under] using Int.cast_mem_ideal_iff (I := I) (d := k)
  refine Ideal.absNorm_eq_one_iff.1 (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p prime d => ?_)
  obtain ⟨k, co, h⟩ := h p prime (d.trans ((mem _).1 (show w _ ≤ max (w y) 1 from le_max_of_le_left (by rw [Int.cast_natCast, mul_div_cancel₀ _ (mod_cast (pos i).ne')]))))
  exact prime.coprime_iff_not_dvd.1 co.symm (d.trans ((mem _).1 (le_max_of_le_right (int ((isIntegral_algHom_iff e.toIntAlgHom e.injective).1 (by simpa [same]))))))

end GaussianVarieties.Pascal
