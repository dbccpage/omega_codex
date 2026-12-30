import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Defs
import Gln.GaussianModel.RankTwo.Planes.Directions
import Gln.GaussianModel.RankTwo.Planes.Matrices.AbsoluteValues
import Mathlib.NumberTheory.Padics.MahlerBasis

noncomputable section
namespace RankTwoForms.Points.Small
open GaussianFoundations Maass Lattices Planes Logs Finset Filter NumberField IsDedekindDomain Polynomial Function
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields.NumberFieldEmbedding (under weight weight_le)
open GaussianFoundations.Theta (ratPrimes)
open NumberField.HeightOneSpectrum (adicAbv)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {K ι : Type} [Field K] [NumberField K] [Fintype ι] (𝔭 : HeightOneSpectrum (𝓞 K))

scoped instance instFactPrimeValNat_gaussianModel_1 (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

def below : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv (under (Rat.castHom K) 𝔭)

theorem below_eq {p} : below 𝔭 = p ↔ under (Rat.castHom K) 𝔭 = (ratPrimes p).1 := (Equiv.eq_symm_apply _).symm

theorem below_of_under {F : Type} [Field F] [NumberField F] {g : F →+* K} {𝔮} {p : ℕ} (u : under g 𝔭 = 𝔮) (n : 𝔮.asIdeal.absNorm = p) (P : p.Prime) :
    (below 𝔭).1 = p := by
  have : RingOfIntegers.mapRingHom g p ∈ 𝔭.asIdeal := by subst u n; exact (under g 𝔭).asIdeal.absNorm_mem
  rw [(below_eq 𝔭 (p := ⟨p, P⟩)).2 (Motives.Fields.NumberFieldEmbedding.under_rat.2 (by simpa using this))]

theorem log_rat (c : ℚ) : Real.log (adicAbv K 𝔭 c) = weight (some 𝔭) * -(padicValRat (below 𝔭) c * Real.log (below 𝔭)) := by
  have one q : weight (K := ℚ) (some q) = 1 := le_antisymm (by simpa using weight_le q) (Motives.Fields.NumberFieldEmbedding.weight_pos _)
  have := congr($(logs_map (Rat.castHom K) c) (some 𝔭))
  rwa [Adic.liftSize_apply, Option.map_some, (below_eq 𝔭).1 rfl, logs_rat, one, Nat.cast_one, div_one] at this

theorem log_nat (m : ℕ) : Real.log (adicAbv K 𝔭 m) = -(m.factorization (below 𝔭) * (weight (some 𝔭) * Real.log (below 𝔭))) := by
  rw [← Rat.cast_natCast, log_rat, Nat.factorization_def _ (below 𝔭).2]; simp [mul_left_comm]

theorem exists_padic {p : ℕ} [Fact p.Prime] (e : (below 𝔭).1 = p) : ∃ φ : ℚ_[p] →+* 𝔭.adicCompletion K, ∀ x, ‖φ x‖ = ‖x‖ ^ weight (some 𝔭) := by
  subst e
  let f := (FinitePlace.embedding 𝔭).comp (Rat.castHom K)
  have k c : ‖f c‖ = ‖(c : ℚ_[below 𝔭])‖ ^ weight (some 𝔭) := by
    obtain rfl | n := eq_or_ne c 0; · simp [(Motives.Fields.NumberFieldEmbedding.weight_pos _).ne']
    refine (FinitePlace.norm_embedding ..).trans (Real.log_injOn_pos ?_ ?_ ((log_rat 𝔭 c).trans ?_)) <;> simp [n]
    have := (below 𝔭).2.pos; positivity
  let _ : UniformSpace ℚ := .comap (Rat.castHom ℚ_[below 𝔭]) inferInstance
  have i : IsUniformInducing (Rat.castHom ℚ_[below 𝔭]) := ⟨rfl⟩
  have d := Padic.denseRange_ratCast (below 𝔭)
  have u : UniformContinuous f := ((i.basis_uniformity Metric.uniformity_basis_dist).uniformContinuous_iff Metric.uniformity_basis_dist).2 fun ε e =>
    ⟨min 1 ε, by positivity, fun x y h => by
      simp only [Set.mem_ofPred, dist_eq_norm, ← map_sub, k, lt_min_iff] at h ⊢
      exact (pow_le_of_le_one (norm_nonneg _) h.1.le (Motives.Fields.NumberFieldEmbedding.weight_pos _).ne').trans_lt h.2⟩
  exact ⟨IsDenseInducing.extendRingHom i d u, fun x => d.induction_on x (isClosed_eq (uniformContinuous_uniformly_extend i d u).continuous.norm (by fun_prop))
    fun c => (congrArg norm (uniformly_extend_of_ind i d u c)).trans (k c)⟩

theorem padic_int {g : Fld →+* K} {p : SplitPrime} (u : under g 𝔭 = p.ideal) {φ : ℚ_[p.1] →+* 𝔭.adicCompletion K} (n : ∀ x, ‖φ x‖ = ‖x‖ ^ weight (some 𝔭))
    (a : FldInt) : φ (p.toPadic a) = FinitePlace.embedding 𝔭 (g a) := by
  let j k := (p.residuePow k a).val
  have z k : p.residuePow k (a - j k) = 0 := by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  refine tendsto_nhds_unique (l := atTop) (f := fun k => (j k : 𝔭.adicCompletion K)) ?_ ?_ <;> rw [tendsto_iff_norm_sub_tendsto_zero]
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 p.2.one_lt)).inv_tendsto_atTop
    rw [norm_sub_rev, show _ - _ = φ (p.toPadic (a - j k : FldInt)) by simp, n]
    exact (pow_le_of_le_one (norm_nonneg _) (p.norm_int_le _) (Motives.Fields.NumberFieldEmbedding.weight_pos _).ne').trans (p.residuePow_eq_zero.1 (z k))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (log_absNorm_pos 𝔭)))
  rw [norm_sub_rev, show _ - _ = FinitePlace.embedding 𝔭 (g (a - j k : FldInt)) by simp, FinitePlace.norm_embedding]
  have := p.mem_ideal_pow.2 (z k)
  rw [← u] at this
  exact abs_le_of_mem (x := RingOfIntegers.mapRingHom g (a - j k)) (Ideal.le_comap_pow _ k this)

structure Roots (g : Fld →+* K) (f : FldInt[X]) (ρ : ι → K) : Prop where
  ne_zero : f ≠ 0
  eq : f.map (g.comp (algebraMap ..)) = C (g f.leadingCoeff) * ∏ i, (X - C (ρ i))

variable {g : Fld →+* K} {f : FldInt[X]} {ρ : ι → K} {F : Type} [Field F]

omit [NumberField K] in
theorem roots_map (e : K →+* F) : Roots (e.comp g) f (e <| ρ ·) ↔ Roots g f ρ := by
  have := (map_injective e e.injective).eq_iff (a := f.map (g.comp (algebraMap ..))) (b := C (g f.leadingCoeff) * ∏ i, (X - C (ρ i)))
  simp only [Polynomial.map_map, Polynomial.map_mul, map_C, Polynomial.map_prod, Polynomial.map_sub, map_X] at this
  exact ⟨fun h => ⟨h.1, this.1 h.2⟩, fun h => ⟨h.1, this.2 h.2⟩⟩

theorem Roots.exists_perm (h : Roots g f ρ) {p : SplitPrime} (u : under g 𝔭 = p.ideal) {φ : ℚ_[p.1] →+* 𝔭.adicCompletion K} (n : ∀ x, ‖φ x‖ = ‖x‖ ^ weight (some 𝔭))
    {r : ι → ℚ_[p.1]} (inj : Injective r) (z : ∀ i, aeval (r i) (f.map p.toPadicInt) = 0) : ∃ π : Equiv.Perm ι, ∀ i, FinitePlace.embedding 𝔭 (ρ i) = φ (r (π i)) := by
  have (i : ι) : ∃ j, φ (r i) = FinitePlace.embedding 𝔭 (ρ j) := by
    have := congrArg φ (z i)
    rw [aeval_def, eval₂_map, hom_eval₂, show φ.comp _ = ((FinitePlace.embedding 𝔭).comp g).comp (algebraMap FldInt Fld) from RingHom.ext (padic_int 𝔭 u n),
      ← eval_map, ((roots_map _).2 h).eq, eval_mul, eval_C, map_zero, mul_eq_zero, map_eq_zero] at this
    simpa [h.1, eval_prod, prod_eq_zero_iff, sub_eq_zero] using this
  choose π k using this
  let π := Equiv.ofBijective π (Injective.bijective_of_finite fun i j e => inj (φ.injective (by rw [k, k, e])))
  exact ⟨π.symm, π.forall_congr_right.1 fun i => by rw [π.symm_apply_apply, k]; rfl⟩

theorem agree (e : K →+* Qbar) {p : ℕ} [Fact p.Prime] (u : (below 𝔭).1 = p) {φ : ℚ_[p] →+* 𝔭.adicCompletion K} (n : ∀ x, ‖φ x‖ = ‖x‖ ^ weight (some 𝔭)) {y}
    {x : ℤ_[p]} (k : FinitePlace.embedding 𝔭 y = φ x) (J) : Agree W (Real.log p • W.part e (some 𝔭)) p J (e y) (x.appr J) := fun B s w h j l o le => by
  subst u
  have := Real.log_pos (Nat.one_lt_cast.2 (below 𝔭).2.one_lt)
  convert (Exact.of_close (W := W) (B := B) (K := K) (α := x.appr J) (α' := y) e {𝔭} (fun _ => j * (weight (some 𝔭) * Real.log (below 𝔭))) l o ?_).congruent.symm using 1
  · simp only [sum_singleton, AllFields.part, smul_smul]; congr 1; ring
  · simp
  simp only [mem_singleton, forall_eq]
  refine ⟨by positivity, fun k _ => by simpa using abs_choose_int (𝔭 := 𝔭) (x.appr J) k, ?_⟩
  have a : ‖(x - x.appr J : ℚ_[below 𝔭])‖ ≤ _ := (PadicInt.norm_le_pow_iff_mem_span_pow _ J).2 (x.appr_spec J)
  rw [Spot.abs, ← FinitePlace.norm_embedding, map_sub, k, map_natCast, ← map_natCast φ, ← map_sub, n, norm_sub_rev, Spot.abs,
    ← Real.exp_log ((adicAbv K 𝔭).pos (mod_cast Nat.factorial_ne_zero _)), log_nat, ← Real.exp_add]
  grw [a]
  refine Real.le_exp_of_log_le ?_
  simp only [Real.log_pow, Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul]
  grw [← le]; push_cast; linarith

theorem weight_above (p : RayPrime) : weight (some p.above) = 1 := by
  have h := Real.log_le_log (Real.exp_pos _) (abs_natCast_ge p.2 p.absNorm_above (p.norm_eq ▸ datum.unramified p.out) p.2.ne_zero)
  rw [Real.log_exp, log_nat, below_of_under p.above (g := .id _) (𝔮 := p.above) rfl p.absNorm_above p.2] at h
  exact le_antisymm (by simpa [p.2.factorization_self, log_prime_pos p] using h) (Motives.Fields.NumberFieldEmbedding.weight_pos _)

theorem exists_parts {e : K →+* Qbar} {g : Fld →+* K} (c : e.comp g = datum.emb) (p : RayPrime) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ 𝔭 ∈ S, under g 𝔭 = p.above) ∧
    Moduli W univ (fun 𝔭 : S => Real.log p • W.part e (some 𝔭)) ∧ ∑ 𝔭 : S, Real.log p • W.part e (some 𝔭) = power W p 1 := by
  have o := log_prime_pos p
  refine ⟨(Adic.placesAbove₂ g (some p.above)).eraseNone, by simp,
    ⟨fun 𝔭 _ => .smul ?_ o, fun _ _ _ _ n => Planes.smul_inf_smul o.le (W.part_inf e (by simpa))⟩, ?_⟩
  · simpa using! (modulus_ideals (W := W) e (S := {𝔭.1}) (D := 1) (by simp) (by simp)).smul (Adic.weight_cast_pos (some 𝔭.1))
  have : W.part (e.comp g) (some p.above) = (W.wide datum.emb).div (some p.above) := by simp [c, AllFields.part, weight_above]
  rw [← smul_sum, power, one_mul, ← this, ← W.sum_part, sum_coe_sort _ fun 𝔭 => W.part e (some 𝔭), sum_eraseNone]
  congr 1; exact sum_congr rfl fun v m => by cases v <;> simp at m ⊢

end RankTwoForms.Points.Small
