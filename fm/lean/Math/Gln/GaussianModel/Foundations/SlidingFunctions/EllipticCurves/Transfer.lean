import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.SymmetricPowerSystems
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.EulerProducts

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology Polynomial Systems EllipticCurves

theorem mean_restrict {X : Type*} [Infinite X] {T : ℕ → Finset X} (lim : Tendsto T atTop atTop) {G : X → Prop} [DecidablePred G] {f g : X → ℝ} {m}
    (e : ∀ᶠ i in cofinite, G i ∧ f i = g i) : Tendsto (fun x => (∑ i ∈ T x, f i) / (T x).card) atTop (𝓝 m) ↔
    Tendsto (fun x => (∑ i ∈ T x with G i, g i) / ((T x).filter G).card) atTop (𝓝 m) := by
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_card_atTop_atTop.comp lim)
  have key {f g : X → ℝ} {m} (e : ∀ᶠ i in cofinite, G i ∧ f i = g i) : Tendsto (fun x => (∑ i ∈ T x, f i) / (T x).card) atTop (𝓝 m) ↔
      Tendsto (fun x => (∑ i ∈ T x with G i, g i) / (T x).card) atTop (𝓝 m) := by
    have s : Summable fun i => (if G i then g i else 0) - f i :=
      summable_of_hasFiniteSupport (Set.Finite.subset e fun i n (h : _ ∧ _) => n (by simp [h]))
    have z := (s.hasSum.comp lim).div_atTop big
    exact ⟨fun h => by simpa [sub_div, Finset.sum_filter] using z.add h, fun h => by simpa [sub_div, Finset.sum_filter] using h.sub z⟩
  have one := (key (f := 1) (g := 1) (e.mono fun _ h => ⟨h.1, rfl⟩)).1
    (tendsto_const_nhds (x := 1) |>.congr' ((big.eventually_ne_atTop 0).mono fun x n => by simpa using (div_self n).symm))
  rw [key e, ← tendsto_mul_iff_of_ne_zero (one.inv₀ one_ne_zero) (by simp), inv_one, mul_one]
  exact tendsto_congr' ((big.eventually_ne_atTop 0).mono fun x n => (div_div_div_cancel_right₀ n ..).trans (by simp))

theorem isSquare_of_padic [Calculus] {n : ℤ} (h : ∀ᶠ ℓ : ℕ in atTop, ∀ [Fact ℓ.Prime], IsSquare (n : ℚ_[ℓ])) : IsSquare n := by
  by_contra no
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (n : Qbar) two_pos
  obtain ⟨τ, hτ⟩ : ∃ τ : GalQ, τ x ≠ x := not_forall.1 fun f => by
    obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 f
    exact no (Rat.isSquare_intCast_iff.1 ⟨q, (algebraMap ℚ Qbar).injective (by rw [map_intCast, ← hx, map_mul, sq])⟩)
  replace hτ := (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hx, map_intCast])).resolve_left hτ
  have n0 : 4 * n ≠ 0 := mul_ne_zero four_ne_zero fun e => no (e ▸ .zero)
  obtain ⟨σ, ⟨p, hp, ⟨sq, big⟩, 𝔓, _, m, f⟩, e : σ x = -x⟩ :=
    (Densities.chebotarev (usual_le_atTop (h.and (eventually_gt_atTop (4 * n).natAbs)))).exists_mem_open (Motives.GalQ.isOpen_apply x (-x)) ⟨τ, hτ⟩
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := sq.exists_sq
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := ℤ_[p]) two_pos (hc ▸ isIntegral_intCast n)
  replace hc : (n : ℤ_[p]) = c ^ 2 := Subtype.ext hc
  have : CharP (𝓞 Qbar ⧸ 𝔓) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  let y : 𝓞 Qbar := ⟨x, .of_pow two_pos (hx ▸ isIntegral_intCast n)⟩
  have h₁ := congrArg (Ideal.Quotient.mk 𝔓) (show y ^ 2 = n from Subtype.ext hx)
  have h₂ := Ideal.Quotient.eq.2 ((show σ • y = -y from Subtype.ext e) ▸ f y)
  have h₃ := congrArg (fun c => ZMod.castHom dvd_rfl (𝓞 Qbar ⧸ 𝔓) (PadicInt.toZMod c)) hc
  have h₄ := congrArg (ZMod.castHom dvd_rfl (𝓞 Qbar ⧸ 𝔓)) (ZMod.pow_card (PadicInt.toZMod c))
  simp only [map_pow, map_intCast, map_neg] at h₁ h₂ h₃ h₄
  have h₅ : Ideal.Quotient.mk 𝔓 y ^ p = Ideal.Quotient.mk 𝔓 y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h₁.trans h₃) with e | e <;> rw [e]
    exacts [h₄, (map_neg (frobenius _ p) _).trans (congrArg _ h₄)]
  refine big.not_ge (Int.natAbs_le_of_dvd_ne_zero ((CharP.intCast_eq_zero_iff (𝓞 Qbar ⧸ 𝔓) p _).1 ?_) n0)
  push_cast
  linear_combination -4 * h₁ - 2 * Ideal.Quotient.mk 𝔓 y * (h₂ + h₅)

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem trace_eq_cos (g : EllipticCurves.IsGood E 𝔭) : trace E 𝔭 = 2 * √𝔭.asIdeal.absNorm * (angle E 𝔭).cos := by
  have pos : 0 < 2 * √𝔭.asIdeal.absNorm := by have := (one_lt_norm 𝔭).pos; positivity
  have := abs_le_of_sq_le_sq' (a := (trace E 𝔭 : ℝ)) (by rw [mul_pow, Real.sq_sqrt (by simp)]; exact mod_cast trace_sq_le g) pos.le
  rw [angle, Real.cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 this.2), mul_div_cancel₀ _ pos.ne']

variable (E 𝔭) in
theorem exists_roots : ∃ u v : ℂ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (EllipticCurves.IsGood E 𝔭 → {u, v} = symAngles 1 (angle E 𝔭)) ∧
    (EllipticCurves.factor E 𝔭).map (Int.castRingHom ℂ) = (1 - C (√𝔭.asIdeal.absNorm * u) * X) * (1 - C (√𝔭.asIdeal.absNorm * v) * X) := by
  by_cases g : EllipticCurves.IsGood E 𝔭
  · obtain ⟨s, p⟩ := sum_and_product (trace_eq_cos g)
    refine ⟨.exp (angle E 𝔭 * .I), .exp (-angle E 𝔭 * .I), by simp, by simp [Complex.norm_exp], fun _ => ?_, ?_⟩
    · rw [Multiset.pair_comm]; norm_num [symAngles, Multiset.range_succ]
    simp only [factor_good g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_C, map_X,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [s, p]; simp only [C_add, C_mul]; ring
  obtain ⟨a, l, e⟩ := factor_bad g
  have one : 1 ≤ √𝔭.asIdeal.absNorm := Real.one_le_sqrt.2 (mod_cast (one_lt_norm 𝔭).le)
  refine ⟨a / √𝔭.asIdeal.absNorm, 0, ?_, by simp, g.elim, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (by positivity), Complex.norm_intCast]
    exact div_le_one_of_le₀ (.trans (mod_cast l) one) (by positivity)
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]; simp [e]

variable {k : Type} [Field k] [NumberField k] (t : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 k)) (norm : ∀ 𝔭, normOf (t 𝔭) = 𝔭.asIdeal.absNorm)
include norm

theorem hasLaw [E.IsElliptic] [Infinite (HeightOneSpectrum (𝓞 k))] {μ d} (mo : HasMoments μ d)
    (h : ∀ n, ∃ f : _ → ℝ, (∀ᶠ 𝔭 in cofinite, f 𝔭 = character n (angle E (t.symm 𝔭))) ∧ Tendsto (fun x : ℕ =>
      (∑ᶠ 𝔭 ∈ {𝔭 | normOf 𝔭 ≤ x}, f 𝔭) / {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard) atTop (𝓝 (if d ∣ n then 1 else 0))) : HasLaw E μ := by
  classical
  have := mo.isProbability
  have := t.infinite_iff.2 ‹_›
  let T (x) := (finite_norm_le (K := K) x).toFinset
  have mono : Monotone T := fun x y l 𝔭 => by simpa [T] using (le_trans · l)
  have lim : Tendsto T atTop atTop := mono.tendsto_atTop_finset fun 𝔭 => ⟨𝔭.asIdeal.absNorm, by simp [T]⟩
  have image (x) : {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x} = (T x).map t.toEmbedding := by ext; simp [T, ← norm]
  have all (f) := weyl (f := f) (T := fun x => (T x).filter (EllipticCurves.IsGood E)) (θ := angle E) mo.ae
    (fun _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) fun n => by
      obtain ⟨f, e, h⟩ := h n
      simp only [image, finsum_mem_coe_finset, Set.ncard_coe_finset, Finset.sum_map, Finset.card_map, ← mo.integral] at h
      exact (mean_restrict lim ((eventually_good E).and ((t.injective.tendsto_cofinite.eventually e).mono (by simp)))).1 h
  have set (x) : {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ EllipticCurves.IsGood E 𝔭} = (T x).filter (EllipticCurves.IsGood E) := by simp [T]
  refine ⟨fun f c => ?_, fun s n => ?_⟩ <;> simp only [set, finsum_mem_coe_finset, Set.ncard_coe_finset]
  · exact all f c
  · simpa [T, and_assoc] using portmanteau (fun _ _ l => Finset.filter_subset_filter _ (mono l)) all n

theorem isLFunction (rank : Module.finrank ℚ k = Module.finrank ℚ K) (mem : ∀ 𝔭 (p : ℕ), (p : 𝓞 k) ∈ (t 𝔭).asIdeal ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {β d r z} (h : Consequences.Continues (Consequences.factorsOver .univ β) (Module.finrank ℚ k * d) r z) (α : _ → Multiset ℂ)
    (b : ∀ 𝔭, (α 𝔭).card ≤ d ∧ ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) (e : ∀ᶠ 𝔭 in cofinite, β (t 𝔭) = α 𝔭) {f : _ → ℂ → ℂ}
    (hf : ∀ 𝔭 s, f 𝔭 s = ((α 𝔭).map fun z => 1 - z * (𝔭.asIdeal.absNorm : ℂ) ^ (-s)).prod⁻¹) : ∃ F, IsLFunction f d r F := by
  obtain ⟨F, L, -⟩ := (h.change (good' := .univ) (α' := α ∘ t.symm)
    ((t.symm.injective.tendsto_cofinite.eventually e).mono (by simp))).exists_isLFunction fun _ _ => b _
  have one (𝔭 s) : Consequences.eulerFactor (α ∘ t.symm) (t 𝔭) s = f 𝔭 s := by simp [Consequences.eulerFactor, hf, norm]
  have all (p s) : Consequences.factorsOver .univ (α ∘ t.symm) p s = factorsOver f p s := by
    rw [Consequences.factorsOver, ← finprod_comp_equiv t]; simp [one, mem, factorsOver]
  refine ⟨F, fun s l => ((t.trans (Equiv.Set.univ _).symm).hasProd_iff.2 (L.hasProd s l)).congr_fun fun 𝔭 => (one 𝔭 s).symm,
    L.holomorphic, L.riemann, L.count, ?_⟩
  simp only [← all, ← rank]
  exact L.completed

end GaussianFoundations.SlidingFunctions.Elliptic
