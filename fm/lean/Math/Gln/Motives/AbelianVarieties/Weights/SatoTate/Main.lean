import Gln.Motives.AbelianVarieties.Weights.SatoTate.ZariskiClosureKernel
import Gln.Motives.AbelianVarieties.Weights.SatoTate.BaseChange
import Gln.Motives.AbelianVarieties.Weights.SatoTate.Means
import Gln.Motives.AbelianVarieties.Weights.Representation.Basic
import Gln.Motives.AbelianVarieties.Weights.NumberField.Main
import Gln.Motives.AbelianVarieties.Weights.Defs.PrimeSum

noncomputable section
namespace Weights.SatoTate
open Weights.Statement Weights.Field Weights.Rep Filter Topology Polynomial MeasureTheory
open AbelianMotives.Polar (ev ev_X point exists_polar)
variable {ℓ : ℕ} [Fact ℓ.Prime] {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {d w : ℕ}

omit [NumberField K] in
theorem galois_extPow {ρ : Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin d → PadicAlgCl ℓ)} (h : IsNumberFieldGaloisRepresentation ρ) (i : ℕ) :
    IsNumberFieldGaloisRepresentation (extPow ρ i) := by
  refine ⟨fun v l => ?_, h.unramified.mono fun v hv σ hσ => ?_⟩
  · have hv := (exteriorPower.ιMulti_span (PadicAlgCl ℓ) i _).ge (Submodule.mem_top (x := v))
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      let f := (l.compAlternatingMap (exteriorPower.ιMulti (PadicAlgCl ℓ) i)).toMultilinearMap
      have e (σ) : l (extPow ρ i σ (exteriorPower.ιMulti _ i x)) = f fun a => ∑ b, ρ σ (x a) b • Pi.single b 1 :=
        congrArg l ((exteriorPower.map_apply_ιMulti _ _).trans (congrArg _ (funext fun a => pi_eq_sum_univ' _)))
      simp only [e, f.map_sum, f.map_smul_univ]
      exact continuous_finsetSum _ fun r _ =>
        (continuous_finsetProd _ fun a _ => h.continuous (x a) (LinearMap.proj (r a))).smul continuous_const
    | zero => simpa using continuous_const
    | add x y _ _ a b => simp only [map_add]; exact a.add b
    | smul c x _ a => simp only [map_smul]; exact a.const_smul c
  · change exteriorPower.map i (ρ σ) = _
    rw [hv σ hσ]
    exact exteriorPower.map_id

theorem character_trivial {k G : Type} [Field k] [Group G] (g : G) : (Representation.trivial k G k).character g = 1 :=
  (LinearMap.trace_one k k).trans (by simp)

variable (K) in
def upTo (x : ℕ) : Finset (Place K) := (finite_placeNorm_le₂ K x).toFinset

theorem mem_upTo (x : ℕ) (v : Place K) : v ∈ upTo K x ↔ ResidueFieldSize v ≤ x := Set.Finite.mem_toFinset _

theorem finsum_upTo (b : Place K → ℂ) (x : ℕ) : ∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x), b v = ∑ v ∈ upTo K x, b v :=
  finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => (mem_upTo x v).symm

theorem tendsto_sum_div_of_isBigO {b b' : Place K → ℂ} {m : ℂ} {C : ℕ}
    (h : (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x), b v) - m * x) =O[atTop] fun x : ℝ => √x * Real.log x ^ C)
    (s : ℂ) (e : ∀ᶠ v in cofinite, b' v = s * b v) :
    Tendsto (fun x : ℕ => (∑ v ∈ upTo K x, b' v) / x) atTop (𝓝 (s * m)) := by
  have o : (fun x : ℝ => √x * Real.log x ^ C) =o[atTop] fun x : ℝ => x := by
    refine ((Asymptotics.isBigO_refl (√·) atTop).mul_isLittleO (isLittleO_log_rpow_rpow_atTop C one_half_pos)).congr'
      (by simp) ((eventually_ge_atTop 0).mono fun x hx => ?_)
    simp only [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx]
  have t1 := (Complex.isLittleO_ofReal_right.2 (h.trans_isLittleO o)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have su : Summable fun v => b' v - s * b v :=
    summable_zero.congr_cofinite (e.mono fun v hv => (sub_eq_zero.2 hv).symm)
  have t2 := (Tendsto.comp su.hasSum (tendsto_atTop_finset_of_monotone (f := upTo K)
    (fun x y h v hv => (mem_upTo _ _).2 (((mem_upTo _ _).1 hv).trans h))
    fun v => ⟨_, (mem_upTo _ _).2 le_rfl⟩)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
  have := ((t1.add_const m).const_mul s).add t2
  rw [mul_zero, add_zero, zero_add] at this
  refine this.congr' ((eventually_ne_atTop 0).mono fun x hx => ?_)
  have : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx
  simp only [Function.comp, Nat.cast_le, finsum_upTo, Complex.ofReal_natCast, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

theorem landau (T : TraceSumTheorem ℓ) : Tendsto (fun x : ℕ => (∑ v ∈ upTo K x, Real.log (ResidueFieldSize v)) / x) atTop (𝓝 1) := by
  have h := hasTraces_trivial (ℓ := ℓ) (K := K) (M := ℚ)
  obtain ⟨m, hm, h⟩ := T K ℚ 0 _ _ _ h.galois h.trace h.small
  obtain ⟨C, h⟩ := h (Rat.castHom _)
  have m1 : m = 1 := by
    obtain ⟨a, h1, h2⟩ := coeff_character (Representation.trivial (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (PadicAlgCl ℓ)) (χHom ℓ 0)
    have e : (Representation.trivial (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (PadicAlgCl ℓ)).character = ⇑(χHom ℓ 0 : NumberFieldGaloisGroup K →* _) := by
      ext σ; simp [character_trivial, χPow]
    have := h2 1
    rw [e, one_mul, h1, Motives.Galois.ev_one, mul_one] at this
    rw [hm (Rat.castHom _)]
    simpa using this.symm
  have := tendsto_sum_div_of_isBigO (b' := fun v => (Real.log (ResidueFieldSize v) : ℝ)) h 1 (.of_forall fun v => by simp)
  refine Filter.tendsto_ofReal_iff.1 ?_
  simpa [m1] using this

variable (ι : M →+* PadicAlgCl ℓ) (j : PadicAlgCl ℓ →+* ℂ) (π : NumberFieldGaloisGroup K →* Matrix (Fin d) (Fin d) ℂ)
  (H : Subgroup (GL (Fin d) ℂ))

variable (K) in
def cycIn (n : ℤ) : NumberFieldGaloisGroup K →* ℂ := j.toMonoidHom.comp (χHom ℓ n)

omit [NumberField K] in
theorem cycIn_pow (n : ℕ) (σ : NumberFieldGaloisGroup K) : cycIn K j n σ = cycIn K j 1 σ ^ n := by simp [cycIn, χPow]

variable (w) in
def Moment (b : Place K → ℂ) (φ : H → ℂ) : Prop :=
  ∃ (k : ℕ) (a : Place K → M) (V : (M →+* PadicAlgCl ℓ) → Type) (_ : ∀ ι, AddCommGroup (V ι))
    (_ : ∀ ι, Module (PadicAlgCl ℓ) (V ι)) (_ : ∀ ι, FiniteDimensional (PadicAlgCl ℓ) (V ι))
    (τ : ∀ ι, Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (V ι)), HasTraces k a τ ∧ ∃ (s : ℂ) (p : Reg (Fin d)),
    (∀ᶠ v in cofinite, b v = s * j (ι (a v)) / (√(ResidueFieldSize v) : ℝ) ^ k) ∧ (∀ h, φ h = s * ev h.val p) ∧
    ∀ σ t (g : GL (Fin d) ℂ), t ^ 2 = cycIn K j 1 σ → π σ = t ^ w • g.val → j ((τ ι).character σ) = t ^ k * ev g p

variable {ι j π H} {b b' : Place K → ℂ} {φ φ' : H → ℂ}

theorem moment_const (s : ℂ) (hb : ∀ᶠ v in cofinite, b v = s) (hφ : ∀ h, φ h = s) : Moment w ι j π H b φ :=
  ⟨0, _, _, _, _, inferInstance, _, hasTraces_trivial, s, 1, by simpa using hb, by simpa using hφ,
    by simp [character_trivial]⟩

theorem Moment.mul (h : Moment w ι j π H b φ) (h' : Moment w ι j π H b' φ') : Moment w ι j π H (b * b') (φ * φ') := by
  obtain ⟨k, a, V, _, _, _, τ, T, s, p, h1, h2, h3⟩ := h
  obtain ⟨k', a', V', _, _, _, τ', T', s', p', h1', h2', h3'⟩ := h'
  refine ⟨_, _, fun ι => TensorProduct (PadicAlgCl ℓ) (V ι) (V' ι), inferInstance, inferInstance, inferInstance, _,
    T.tprod T', s * s', p * p', (h1.and h1').mono fun v hv => ?_, fun h => ?_, fun σ t g ht hg => ?_⟩
  · simp only [Pi.mul_apply, hv, map_mul]; ring
  · simp only [Pi.mul_apply, h2, h2', map_mul]; ring
  · rw [Representation.char_tensor, Pi.mul_apply, map_mul, map_mul, h3 σ t g ht hg, h3' σ t g ht hg]; ring

theorem sqrt_pow_eq (x k : ℕ) : (x : ℝ) ^ (k / 2 : ℝ) = √x ^ k := by
  rw [Real.rpow_div_two_eq_sqrt _ x.cast_nonneg, Real.rpow_natCast]

variable (w) in
def normal (v : Place K) (q : ℂ[X]) : ℕ → ℂ := (q.scaleRoots ((ResidueFieldSize v : ℝ) ^ (-w / 2 : ℝ) : ℝ)).coeff

theorem moment_coeff {Q : Place K → M[X]} {ρ : Reps ℓ K M d} {S} (h : IsSystem Q ρ) (hw : HasWeight Q S w)
    (Θ : Matrix (Fin d) (Fin d) (Reg (Fin d)))
    (hΘ : ∀ σ t (g : GL (Fin d) ℂ), t ^ 2 = cycIn K j 1 σ → π σ = t ^ w • g.val → along j (ρ ι) σ = t ^ w • Θ.map (ev g))
    (n : ℕ) (hb : ∀ᶠ v in cofinite, b v = normal w v ((Q v).map (j.comp ι)) n)
    (hφ : ∀ h, φ h = (Θ.map (ev h.val)).charpoly.coeff n) : Moment w ι j π H b φ := by
  have deg := hb.and (eventually_monic h)
  rcases lt_or_ge d n with hn | hn
  · refine moment_const 0 (deg.mono fun v hv => ?_) fun h => (hφ h).trans (coeff_eq_zero_of_natDegree_lt (by simpa))
    exact hv.1.trans (coeff_eq_zero_of_natDegree_lt (by simpa [hv.2.2]))
  obtain ⟨i, hi, rfl⟩ : ∃ i ≤ d, n = d - i := ⟨d - n, by omega, by omega⟩
  have tr (ι σ) : (extPow (ρ ι) i).character σ = (-1) ^ i * (ρ ι σ).charpoly.coeff (d - i) := by
    have c : (eigs (ρ ι σ)).card = d := by simp [card_eigs]
    rw [character_extPow, charpoly_eq_prod, Multiset.prod_X_sub_C_coeff _ (by omega), c, Nat.sub_sub_self hi,
      ← mul_assoc, ← mul_pow]
    simp
  refine ⟨_, _, fun _ => ⋀[PadicAlgCl ℓ]^i (Fin d → PadicAlgCl ℓ), inferInstance, inferInstance, inferInstance,
    fun ι => extPow (ρ ι) i, hasTraces_coeff h hw hi (fun ι => galois_extPow (h.galois ι) i) tr, (-1) ^ i,
    (-1) ^ i * Θ.charpoly.coeff (d - i), deg.mono fun v hv => ?_, fun h => ?_, fun σ t g ht hg => ?_⟩
  · rw [hv.1, normal, coeff_scaleRoots, natDegree_map, hv.2.2, Nat.sub_sub_self hi, neg_div,
      Real.rpow_neg (by positivity), sqrt_pow_eq]
    simp [← mul_assoc, ← mul_pow, div_eq_mul_inv, pow_mul']
  · simp [hφ, Matrix.charpoly_map, ← mul_assoc, ← mul_pow]
  · have sm (z : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : (z • A).charpoly.coeff (d - i) = z ^ i * A.charpoly.coeff (d - i) := by
      have := fun A : Matrix (Fin d) (Fin d) ℂ => A.charpoly_coeff_eq_sum_minors i (by simpa)
      simp only [Fintype.card_fin] at this
      rw [this, this, mul_left_comm, Finset.mul_sum _ _ (z ^ i)]
      refine congrArg _ (Finset.sum_congr rfl fun s hs => (Matrix.det_smul (A.submatrix _ _) z).trans ?_)
      rw [Fintype.card_coe, (Finset.mem_powersetCard.1 hs).2]
    rw [tr, map_mul, ← Polynomial.coeff_map, ← charpoly_along, hΘ σ t g ht hg, sm, Matrix.charpoly_map]
    simp only [map_mul, map_pow, map_neg, map_one, Polynomial.coeff_map]
    ring

theorem Moment.mean (T : TraceSumTheorem ℓ) [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (le : H ≤ zariskiClosureSubgroup (rescaled π (cycIn K j 1) w))
    (dense : rescaled π (cycIn K j 1) w ≤ zariskiClosureSubgroup H) (h : Moment w ι j π H b φ) {B : ℝ} (hB : ∀ v, ‖b v‖ ≤ B) :
    Tendsto (fun x => (∑ v ∈ upTo K x, b v) / (upTo K x).card) atTop (𝓝 (∫ h, φ h ∂μ)) := by
  obtain ⟨k, a, V, _, _, _, τ, h, s, p, h1, h2, h3⟩ := h
  obtain ⟨m, hm, h⟩ := T K M k a V τ h.galois h.trace h.small
  obtain ⟨C, h⟩ := h (j.comp ι)
  have int : ∫ h, ev h.val p ∂μ = m := by
    rw [hm ι]
    split_ifs with hk
    · obtain ⟨k, rfl⟩ := hk.two_dvd
      have := Rep.coeff_map j (coeff_character (τ ι) (χHom ℓ k))
      rw [integral_even μ le dense (cycIn_pow j k) this (fun σ σ' => congrArg j (isClassFun_character _ σ σ')) h3]
      simp
    · rw [integral_odd μ le dense (Nat.not_even_iff_odd.1 hk) h3, Nat.cast_zero]
  simp only [h2, integral_const_mul, int]
  refine drop_log two_le_norm_place mem_upTo (landau T) hB (tendsto_sum_div_of_isBigO h s (h1.mono fun v hv => ?_))
  rw [hv, sqrt_pow_eq, Complex.ofReal_div, Complex.ofReal_pow, RingHom.comp_apply]
  ring

theorem charpoly_inv_compact (hH : IsCompact (H : Set (GL (Fin d) ℂ))) {h} (hh : h ∈ H) :
    (h⁻¹).val.charpoly = h.val.charpoly.map (starRingEnd ℂ) := by
  obtain ⟨x, -, hx⟩ := conj_polar (G := ⊤) (fun g _ => (exists_polar g).imp fun P h => ⟨h.1, fun _ => trivial, h.2⟩)
    isClosed_univ hH le_top
  have cj (g : GL (Fin d) ℂ) : (x * g * x⁻¹).val.charpoly = g.val.charpoly := by
    rw [Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]
  rw [← cj h, ← cj h⁻¹, ← conj_inv, Units.inv_eq_of_mul_eq_one_left (hx h hh).1, ← Matrix.charpoly_map,
    ← Matrix.charpoly_transpose]
  rfl

theorem satoTateTheorem (T : TraceSumTheorem ℓ) : SatoTateTheorem ℓ := by
  intro K M _ _ _ _ d w Q ρ S ι j sys hw ss
  let π := along j (ρ ι)
  obtain ⟨v, hv, hS, hℓ⟩ := ((sys.charpoly ι).and (S.eventually_cofinite_notMem.and
    (tendsto_below.eventually_ne_atTop ℓ))).exists
  obtain ⟨F, hF⟩ := exists_isFrobeniusAt v
  have mem := mem_zariskiClosure_rescaled π (cycIn K j 1) w (F := F) (r := √(ResidueFieldSize v))
    (Real.lt_sqrt_of_sq_lt (by exact_mod_cast two_le_norm_place v)) (by simp [cycIn, χPow, χ_frobeniusAt hℓ hF]) fun a ha => by
      have := (mem_roots (Matrix.charpoly_monic _).ne_zero).2 ha
      rw [charpoly_along, hv F hF, Polynomial.map_map] at this
      rw [hw v hS _ a this, sqrt_pow_eq]
  have st : IsSatoTateGroup j (ρ ι) = Maximal fun H : Subgroup (GL (Fin d) ℂ) =>
      IsCompact (H : Set (GL (Fin d) ℂ)) ∧ H ≤ zariskiClosureSubgroup (rescaled π (cycIn K j 1) w) := by
    have e (σ) : (fun x : Option (Fin d × Fin d) => j (x.elim (χPow ℓ 1 σ) fun i => (ρ ι σ).toMatrix' i.1 i.2)) =
        coords (π σ) (cycIn K j 1 σ) := by ext (_ | i) <;> rfl
    refine congrArg Maximal (funext fun H => propext (and_congr_right' ?_))
    simp only [e]
    exact ⟨fun h g hg => (mem g).2 fun P hP => h P hP g hg, fun h P hP g hg => (mem g).1 (h hg) P hP⟩
  obtain ⟨ex, dense⟩ := maximal_compact (reducible_rescaled π (cycIn K j 1) w (complement_along j ss)) isAlgebraic_zariskiClosure
  rw [ObeysSatoTate, st]
  refine ⟨ex, fun H hH _ _ μ _ _ f hf => ?_⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.1.1
  let u (v : Place K) := normal w v ((Q v).map (j.comp ι))
  let c (h : H) : ℕ → ℂ := h.val.val.charpoly.coeff
  let Θ : Matrix (Fin d) (Fin d) (Reg (Fin d)) := .of fun a b => .X (.inl (a, b))
  let Θ' : Matrix (Fin d) (Fin d) (Reg (Fin d)) := .of fun a b => .X (.inr (b, a))
  have hΘ (g) : Θ.map (ev g) = g.val := Matrix.ext fun a b => ev_X g _
  have hΘ' (g) : Θ'.map (ev g) = (g⁻¹).val.transpose := Matrix.ext fun a b => ev_X g _
  have cc : Continuous c := continuous_pi fun n =>
    ((AbelianMotives.Polar.continuous_ev (Θ.charpoly.coeff n)).comp continuous_subtype_val).congr fun h => by
      rw [Function.comp, ← Polynomial.coeff_map, ← Matrix.charpoly_map, hΘ]
  have m1 (n) : Moment w ι j π H (u · n) (c · n) :=
    moment_coeff sys hw Θ (fun σ t g _ hg => by rwa [hΘ]) n (.of_forall fun _ => rfl) fun h => by rw [hΘ]
  have m2 (n) : Moment w ι j π H (fun v => star (u v n)) fun h => star (c h n) := by
    obtain ⟨Q', ρ', S', sys', hw', hQ, hρ⟩ := exists_conj sys hw
    refine moment_coeff sys' hw' Θ' (fun σ t g ht hg => ?_) n
      (S'.eventually_cofinite_notMem.mono fun v hv => ?_) fun h => ?_
    · have t0 := root_ne_zero ht
      have i : π σ⁻¹ = t⁻¹ ^ w • (g⁻¹).val := left_inv_eq_right_inv (a := π σ) (by simp [← map_mul]) (by
        rw [hg, smul_mul_smul_comm, ← mul_pow, mul_inv_cancel₀ t0, Units.mul_inv, one_pow, one_smul])
      have e : along j (ρ' ι) σ = cycIn K j w σ • (π σ⁻¹).transpose := by
        rw [along_apply, hρ]; exact Matrix.ext fun a b => map_mul j _ _
      rw [e, i, hΘ', cycIn_pow, ← ht, Matrix.transpose_smul, smul_smul, ← mul_pow, sq, mul_inv_cancel_right₀ t0]
    · rw [hQ v hv]
      simp [u, normal]
    · rw [hΘ', Matrix.charpoly_transpose, charpoly_inv_compact hH.1.1 h.2, Polynomial.coeff_map]
      rfl
  obtain ⟨Y, hY, hu, hc⟩ : ∃ Y : Set (ℕ → ℂ), IsCompact Y ∧ (∀ v, u v ∈ Y) ∧ ∀ h, c h ∈ Y := by
    have bd (n) : BddAbove (Set.range fun v => ‖u v n‖) := by
      obtain ⟨k, a, V, _, _, _, τ, h, s, p, h1, -⟩ := m1 n
      obtain ⟨C, h⟩ := h.small
      refine (isBoundedUnder_of_eventually_le (a := ‖s‖ * C) ((h1.and h).mono fun v hv => ?_)).bddAbove_range_of_cofinite
      have pos : 0 < √(ResidueFieldSize v) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by linarith [two_le_norm_place v]))
      rw [show u v n = _ from hv.1, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg pos.le,
        div_le_iff₀ (by positivity), mul_assoc, ← sqrt_pow_eq]
      exact mul_le_mul_of_nonneg_left (hv.2.2 (j.comp ι)) (norm_nonneg _)
    choose B hB using bd
    exact ⟨_, (isCompact_pi_infinite fun n => isCompact_closedBall (0 : ℂ) (B n)).union (isCompact_range cc),
      fun v => .inl fun n => mem_closedBall_zero_iff.2 (hB n ⟨v, rfl⟩), fun h => .inr ⟨h, rfl⟩⟩
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
  let co (n : ℕ) : C(Y, ℂ) := ⟨fun y => y.1 n, (continuous_apply n).comp continuous_subtype_val⟩
  have := weyl μ ⟨fun h => (⟨c h, hc h⟩ : Y), cc.subtype_mk hc⟩ (upTo K) (fun v => ⟨u v, hu v⟩) (Set.range co)
    (fun x y ne => let ⟨n, h⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 ne); ⟨co n, ⟨n, rfl⟩, h⟩)
    (fun g hg => Moment.mean (ι := ι) T μ hH.1.2 (le_zariskiClosure.trans (dense H hH)) (by
      induction hg using Submonoid.closure_induction with
      | mem g hg =>
        obtain ⟨n, rfl⟩ | ⟨n, hn⟩ := hg
        · exact m1 n
        · rw [← star_star g, ← hn]; exact m2 n
      | one => exact moment_const 1 (.of_forall fun _ => rfl) fun _ => rfl
      | mul _ _ _ _ a b => exact a.mul b) fun v => g.norm_coe_le_norm _)
    ⟨fun y => f y.1, hf.comp continuous_subtype_val⟩
  refine this.congr fun x => ?_
  rw [finsum_upTo, Nat.subtype_card (upTo K x) (mem_upTo x)]
  rfl

end Weights.SatoTate
