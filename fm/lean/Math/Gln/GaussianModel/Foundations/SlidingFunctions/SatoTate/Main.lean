import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Equidistribution
import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Connected

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix NumberField Filter Topology MeasureTheory
open Systems hiding kernel classes
open Motives (IsFrobenius inertia eventually_primes_iff)
variable [Calculus] {k k' : IntermediateField ℚ Qbar} [NumberField k] [NumberField k'] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w : ℤ}

theorem card_ofNorm (p) : (ofNorm k p).card ≤ finrank ℚ k := (Finset.card_filter_le ..).trans <| by
  grw [← (Calculus.ideals k).sum_degOf_le p, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ _ => (Calculus.ideals k).degOf_pos _

theorem splits {p : Nat.Primes} {σ} (f : IsFrobenius p σ) (i : inertia p ≤ k.fixingSubgroup) (m : ∀ g, g⁻¹ * σ * g ∈ k.fixingSubgroup) : Splits k p := by
  obtain ⟨𝔭, a, b, c⟩ := (Calculus.ideals k).exists_selects p.2 f i
  have d (g) := Nat.dvd_one.1 ((b g).pow_mem.1 (by rw [pow_one]; exact m g))
  have : {𝔮 : PrimeIndex k | normOf 𝔮 = p} = range 𝔭 := by
    ext 𝔮; rw [mem_ofPred_eq, (Calculus.ideals k).normOf_eq, p.2.pow_eq_iff, a]
    exact and_iff_left_of_imp fun ⟨g, e⟩ => e ▸ d g
  rw [Splits, this, k.finrank_eq_fixingSubgroup_index]
  refine Nat.card_congr ((Setoid.quotientKerEquivRange 𝔭).symm.trans (Quotient.congrRight fun g g' => (c g g').trans ?_))
  rw [QuotientGroup.leftRel_apply]
  refine ⟨fun ⟨j, h⟩ => (mul_mem_cancel_left (pow_mem (m g) j)).1 ?_, fun h => ⟨0, by rwa [pow_zero, mul_one]⟩⟩
  rwa [← inv_inv g, inv_inv g⁻¹, conj_pow, ← mul_assoc, inv_mul_cancel_right]

variable [Weights]

namespace OneWeight
variable (W : OneWeight S ι w)
include W

theorem restrict (l : k'.fixingSubgroup ≤ k.fixingSubgroup) : ∃ (S' : System k' ℓ) (e : Fin S.r ≃ Fin S'.r),
    (∀ σ, S'.ρ σ = (S.ρ (Subgroup.inclusion l σ)).reindex e e) ∧ OneWeight S' ι w := by
  obtain ⟨S', e, h⟩ := (Calculus.links S).exists_restrict l
  obtain ⟨σ, ⟨p, -, g, f⟩, m⟩ := (Calculus.densities.chebotarev ((usual_of_eventually (Calculus.links S).eventually_good).and
    (usual_of_eventually (Calculus.links S').eventually_good))).exists_mem_open k'.fixingSubgroup_isOpen ⟨1, one_mem _⟩
  obtain ⟨𝔮, n', g', f'⟩ := exists_frobAt (σ := ⟨σ, m⟩) g.2 f
  obtain ⟨𝔭, n, g, f⟩ := exists_frobAt (σ := ⟨σ, l m⟩) g.1 f
  refine ⟨S', e, h, of_prime g' f' fun z i => (W.norm_eq g f (mem_roots_iff.1 ?_)).trans (by simp [size, n, n'])⟩
  rwa [h, charpoly_reindex, ← charpoly_map] at i

variable (I : IntegerTraces)
include I

theorem near {ε : ℝ} (pos : 0 < ε) : ∃ φ : PrimeIndex k → ℝ, ∃ m > 0, IdealMean φ m ∧
    ∀ 𝔭, φ 𝔭 ≤ 1 ∧ (S.GoodAt 𝔭 → 0 < φ 𝔭 → ∀ z ∈ angles S ι w 𝔭 (frobAt 𝔭), ‖z - 1‖ < ε) := by
  obtain ⟨H, f⟩ := exists_form semisimple_normal (W.algebraic I)
  obtain ⟨h, c⟩ := W.exists_classes f I
  have := f.compactSpace
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  let φ (x : H) := min 1 (max 0 (x.1.1.trace.re - S.r + ε ^ 2 / 2))
  have k : Continuous φ := by fun_prop
  refine ⟨(φ <| h ·), ∫ x, φ x ∂μ, k.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _) (fun _ => by simp [φ])
    (ne_of_gt (by simp [φ, pos])), ?_, fun 𝔭 => ⟨min_le_left .., fun g p z m => ?_⟩⟩
  · have : IdealMean (fun 𝔭 => (φ (h 𝔭) : ℂ)) (∫ x, (φ x : ℂ) ∂μ) := W.mean f μ (S.eventually_goodAt.mono c) ⟨(φ ·), by fun_prop⟩ fun g x =>
      congr(((min 1 (max 0 ($(trace_units_conj g.1 x.1.1).re - S.r + ε ^ 2 / 2)) : ℝ) : ℂ))
    simpa [integral_complex_ofReal] using this.map Complex.reCLM
  have one : ∀ z ∈ angles S ι w 𝔭 (frobAt 𝔭), ‖z - 1‖ ^ 2 = 2 - 2 * z.re := Multiset.forall_mem_map_iff.2 fun z m => by
    have : ‖z / size w 𝔭‖ = 1 := Complex.ofReal_injective (by simp [W.norm_eq g (frob 𝔭) (mem_roots_iff.1 m), norm_size, size_ne_zero])
    rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one this]; ring
  have := Multiset.single_le_sum (Multiset.forall_mem_map_iff.2 fun z _ => sq_nonneg ‖z - 1‖) _ (Multiset.mem_map_of_mem (‖· - 1‖ ^ 2) m)
  rw [Multiset.map_congr rfl one, (c 𝔭 g).angles_eq (frob 𝔭)] at this
  have t := map_multiset_sum Complex.reAddGroupHom (h 𝔭).1.1.charpoly.roots
  simp [φ, trace_eq_sum_roots_charpoly, Multiset.sum_map_mul_left, IsAlgClosed.card_roots_eq_natDegree] at p this t
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (by linarith)

theorem satoTate_first_consequence (E : IntermediateField ℚ Qbar) [NumberField E] (ε : ℝ) (pos : 0 < ε) : ∃ c > 0, ∀ L > 0, ∀ᶠ P in atTop, c * L ≤
    ∑ᶠ 𝔭 ∈ {𝔭 ∈ window k L P | Splits E (normOf 𝔭) ∧ ∀ σ, IsFrobAt 𝔭 σ → ∀ z ∈ angles S ι w 𝔭 σ, ‖z - 1‖ < ε}, weight 𝔭 := by
  obtain ⟨K, _, G, l⟩ := Motives.GalQ.exists_field ((k.fixingSubgroup_isOpen.inter E.fixingSubgroup_isOpen).mem_nhds ⟨one_mem _, one_mem _⟩)
  obtain ⟨S', e, r, W'⟩ := W.restrict (k' := K) fun _ m => (l m).1
  obtain ⟨φ, m, p, mean, h⟩ := W'.near I pos
  have a : (0 : ℝ) < finrank ℚ k := mod_cast finrank_pos
  have b : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
  let Q : Set (PrimeIndex k) := {𝔭 | Splits E (normOf 𝔭) ∧ ∀ σ, IsFrobAt 𝔭 σ → ∀ z ∈ angles S ι w 𝔭 σ, ‖z - 1‖ < ε}
  have nn (𝔭) : (0 : ℝ) ≤ Q.indicator 1 𝔭 := indicator_nonneg (by simp) _
  have key : ∀ᶠ p in cofinite, ∑ 𝔮 ∈ ofNorm K p, φ 𝔮 ≤ finrank ℚ K * ∑ 𝔭 ∈ ofNorm k p, Q.indicator 1 𝔭 := by
    filter_upwards [eventually_ofNorm S'.eventually_goodAt, eventually_primes_iff.2 (Calculus.links S).eventually_good,
      eventually_primes_iff.2 (inertia_le_of_isOpen E.fixingSubgroup_isOpen)] with p g' g i
    have z := Finset.sum_nonneg (s := ofNorm k p) fun 𝔭 _ => nn 𝔭
    grw [← card_ofNorm (k := K) p, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun 𝔮 m => (le_or_gt (φ 𝔮) 0).elim (·.trans z) fun q => (h 𝔮).1.trans ?_
    have f : IsFrobenius p (frobAt 𝔮) := mem_ofNorm.1 m ▸ (frob 𝔮).imp fun 𝔓 ⟨a, _, c⟩ =>
      ⟨a, by simpa using! (𝔓.mem_of_liesOver 𝔮.asIdeal _).1 𝔮.asIdeal.absNorm_mem, c⟩
    obtain ⟨𝔭, n, g, f'⟩ := exists_frobAt (σ := ⟨_, (l (frobAt 𝔮).2).1⟩) g f
    refine (indicator_of_mem (s := Q) ⟨n ▸ splits f i fun g => (l (((InfiniteGalois.normal_iff_isGalois K).2 G).conj_mem' _ (frobAt 𝔮).2 g)).2,
      fun σ s => ?_⟩ (1 : PrimeIndex k → ℝ)).ge.trans (Finset.single_le_sum (fun 𝔭 _ => nn 𝔭) (mem_ofNorm.2 n))
    obtain ⟨H, F⟩ := exists_form semisimple_normal (W.algebraic I)
    obtain ⟨_, c⟩ := W.exists_classes F I
    convert (h 𝔮).2 (g' 𝔮 m) q using 3
    rw [(c 𝔭 g).angles_eq s, ← (c 𝔭 g).angles_eq f']
    simp only [angles, size, n, mem_ofNorm.1 m, charpoly_map, r, charpoly_reindex]; rfl
  refine ⟨m / 2 / finrank ℚ K / finrank ℚ k, by positivity, fun L l => ?_⟩
  filter_upwards [(mean L l.le).eventually_const_le (half_lt_self (mul_pos l p)), Integers.eventually_primesIn key L] with P u v
  calc _ = (finrank ℚ k : ℝ)⁻¹ * (L * m / 2 / finrank ℚ K) := by ring
    _ ≤ ∑ᶠ 𝔭 ∈ window k L P, weight 𝔭 • Q.indicator (1 : PrimeIndex k → ℝ) 𝔭 := by
      grw [sum_window, smul_eq_mul, u, Finset.sum_div]
      gcongr with p m
      grw [v p m, smul_eq_mul, mul_div_assoc, mul_div_cancel_left₀ _ b.ne']; rfl
    _ = _ := by
      rw [finsum_mem_def]
      refine .trans ?_ (finsum_mem_def (window k L P ∩ Q) weight).symm
      exact finsum_congr fun 𝔭 => .trans (by by_cases m : 𝔭 ∈ Q <;> simp [indicator, m]) congr($(indicator_indicator (window k L P) Q weight) 𝔭)

theorem holds : Holds S ι w := by
  have a := W.algebraic I
  obtain ⟨H, f⟩ := exists_form semisimple_normal a
  refine ⟨S.eventually_goodAt.mono fun 𝔭 g => ⟨g, _, frob 𝔭⟩, ⟨_, group_eq⟩, fun d => ⟨exists_power S d, fun _ => W.power⟩, fun _ => W.scalars,
    ⟨H, W.isGroup_iff.2 (f.maximal a)⟩, fun g g' => ?_, fun g => W.dictionary (W.isForm I g), fun g => W.distribution (W.isForm I g) I, W.satoTate_first_consequence I, ?_⟩
  · obtain ⟨g, m, rfl⟩ := (W.isForm I g).exists_eq a (W.isGroup_iff.1 g')
    exact ⟨g, W.mem_kernel.2 m, by simp⟩
  obtain ⟨N, min⟩ := exists_minimal fun N : OpenSubgroup GalQ => point S ι '' {σ | σ.1 ∈ N}
  obtain ⟨E, _, -, s⟩ := Motives.GalQ.exists_field N.mem_nhds_one
  refine ⟨k ⊔ E, le_sup_left, { to_finiteDimensional := k.finiteDimensional_sup E }, fun k' l _ => ?_⟩
  have u := IntermediateField.fixingSubgroup_antitone (le_sup_left.trans l)
  have v : k'.fixingSubgroup ≤ N := fun _ m => s (IntermediateField.fixingSubgroup_antitone (le_sup_right.trans l) m)
  obtain ⟨S', e, r, W'⟩ := W.restrict u
  refine ⟨S', e.symm, fun σ' σ q => by rw [r, show Subgroup.inclusion u σ' = σ from Subtype.ext q]; rfl, W', W'.connected (fun M σ => ?_) I⟩
  let L := (reindexLinearEquiv ℂ ℂ e e).toLinearMap.prodMap (.id (M := ℂ))
  have this (σ) : point S' ι σ = L (point S ι (Subgroup.inclusion u σ)) := by rw [point, r]; rfl
  exact this σ ▸ zariski.map (min (M ⊓ ⟨_, k'.fixingSubgroup_isOpen⟩) (image_mono fun _ m => v m.2) ⟨Subgroup.inclusion u σ, v σ.2, rfl⟩) L
    (forall_mem_image.2 fun τ m => subset_zariski ⟨⟨τ, m.2⟩, m.1, this _⟩) (.linear L)

end OneWeight

theorem law (I : IntegerTraces) : SatoTateLawOneWeight := fun _ _ _ _ _ _ _ W => W.holds I

end GaussianFoundations.SlidingFunctions.SatoTate
