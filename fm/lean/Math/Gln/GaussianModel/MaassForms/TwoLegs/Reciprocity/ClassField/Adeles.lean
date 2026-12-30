import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.KummerField
import Gln.GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations NumberField NumberField.mixedEmbedding Filter Topology Module
open GaussianFoundations.Ideles hiding Class
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

variable (K) in
def both : K × K →+* Adele K where
  toFun a := withArch (mixedEmbedding K a.1) (algebraMap K _ a.2)
  map_one' := by apply Adele.ext <;> simp
  map_zero' := by apply Adele.ext <;> simp
  map_mul' _ _ := by apply Adele.ext <;> simp
  map_add' _ _ := by apply Adele.ext <;> simp

@[simp] theorem arch_both (a) : arch (both K a) = mixedEmbedding K a.1 := arch_withArch ..
@[simp] theorem ev_both (v a) : ev v (both K a) = algebraMap K _ a.2 := rfl
theorem both_self (a : K) : both K (a, a) = algebraMap K _ a := Adele.ext (by simp) fun _ => rfl

theorem dense_both : DenseRange (both K) := fun z => mem_closure_iff_nhds.2 fun V o => by
  obtain ⟨N, n, sub⟩ := exists_small_subset ((continuous_sub_left z).tendsto' 0 z (sub_zero z) o)
  obtain ⟨a, d⟩ := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).surjective.denseRange.comp (InfiniteAdeleRing.denseRange_algebraMap K)
    (continuous_arch.comp (Continuous.prodMk_left 0))).exists_dist_lt (arch z) (ε := (N : ℝ)⁻¹) (by positivity)
  obtain ⟨b, m⟩ := exists_add_integral (algebraMap K _ (N : K)⁻¹ * z)
  refine ⟨both K (a, -(N * b)), sub_sub_cancel z (both K _) ▸ sub ⟨?_, fun v => ?_⟩, _, rfl⟩
  · rw [map_sub, arch_both, ← dist_eq_norm, ← arch_algebraMap]; exact d.le
  · refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (norm_nonneg _) (m v))
    simp only [← norm_mul, map_sub, map_add, map_mul, map_neg, ev_both, ev_algebraMap]
    rw [map_inv₀, map_natCast, mul_add, mul_inv_cancel_left₀ (mod_cast n), sub_neg_eq_add]

theorem ext_both {T : Type} [TopologicalSpace T] [T2Space T] {f g : Adele K → T} (h : ∀ a b, f (both K (a, b)) = g (both K (a, b)))
    (c : Continuous f := by fun_prop) (d : Continuous g := by fun_prop) : ∀ x, f x = g x := congrFun (dense_both.equalizer c d (funext fun _ => h ..))

theorem both_multiples {a} {N : ℕ} (n : N ≠ 0) : both K a ∈ multiples K N ↔ IsIntegral ℤ ((N : ℚ)⁻¹ • a.2) := by
  rw [isIntegral_iff, inv_natCast_smul_eq ℚ K, smul_eq_mul]
  exact forall_congr' fun v => by rw [ev_both, map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (mod_cast n))]

theorem exists_linear (f : K →ₗ[ℚ] E) : ∃ g : mixedSpace K →L[ℝ] mixedSpace E, ∀ a, g (mixedEmbedding K a) = mixedEmbedding E (f a) := by
  let g := (latticeBasis K).constr ℝ fun k => mixedEmbedding E (f (integralBasis K k))
  exact ⟨g.toContinuousLinearMap, LinearMap.congr_fun <| (integralBasis K).ext (f₁ := (g.toAddMonoidHom.comp (mixedEmbedding K).toAddMonoidHom).toRatLinearMap)
    (f₂ := (mixedEmbedding E).toAddMonoidHom.toRatLinearMap.comp f) fun k => (congrArg g (latticeBasis_apply K k).symm).trans (Basis.constr_basis ..)⟩

theorem exists_additive (f : K →ₗ[ℚ] E) (int : ∀ a, IsIntegral ℤ a → IsIntegral ℤ (f a)) :
    ∃ Φ : Adele K →+ Adele E, Continuous Φ ∧ ∀ a, Φ (both K a) = both E (f a.1, f a.2) := by
  let := IsTopologicalAddGroup.rightUniformSpace (Adele K)
  let := IsTopologicalAddGroup.rightUniformSpace (Adele E)
  have := isUniformAddGroup_of_addCommGroup (G := Adele K)
  have := isUniformAddGroup_of_addCommGroup (G := Adele E)
  have : CompleteSpace (Adele E) := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace _
  let : UniformSpace (K × K) := .comap (both K) inferInstance
  have : IsUniformAddGroup (K × K) := .comap (both K)
  have ind : IsUniformInducing (both K) := ⟨rfl⟩
  obtain ⟨g, e⟩ := exists_linear f
  have u := uniformContinuous_of_tendsto_zero (f := (both E).toAddMonoidHom.comp (f.prodMap f).toAddMonoidHom) <| hasBasis_small.tendsto_right_iff.2 fun N n => by
    filter_upwards [ind.uniformContinuous.continuous.tendsto' 0 0 (map_zero _) (inter_mem ((isOpen_multiples n).mem_nhds (zero_mem _))
      ((g.continuous.comp continuous_arch).tendsto' 0 0 (by simp) (Metric.closedBall_mem_nhds _ (ε := (N : ℝ)⁻¹) (by positivity))))] with a ⟨m, l⟩
    exact ⟨by simpa [e] using l, (both_multiples n).2 (map_smul f .. ▸ int _ ((both_multiples n).1 m))⟩
  have c := (uniformContinuous_uniformly_extend ind dense_both u).continuous
  have eq := uniformly_extend_of_ind ind dense_both u
  generalize (ind.isDenseInducing dense_both).extend ((both E).toAddMonoidHom.comp (f.prodMap f).toAddMonoidHom) = Φ at c eq
  exact ⟨.mk' Φ (dense_both.induction_on₂ (isClosed_eq (c.comp continuous_add) (c.fst'.add c.snd')) fun a b => by rw [← map_add, eq, eq, eq, map_add]), c, eq⟩

variable (f : K →+* E)

theorem exists_continuous_adele_ringHom : ∃ Φ : Adele K →+* Adele E, Continuous Φ ∧ ∀ a, Φ (both K a) = both E (f a.1, f a.2) := by
  obtain ⟨Φ, c, (e : ∀ a, _ = (both E).comp (f.prodMap f) a)⟩ := exists_additive f.toRatAlgHom.toLinearMap fun _ => map_isIntegral_int f
  exact ⟨.mk' ⟨⟨Φ, by simpa only [map_one] using e 1⟩, dense_both.induction_on₂ (isClosed_eq (c.comp continuous_mul) (c.fst'.mul c.snd'))
    fun a b => show Φ _ = Φ _ * Φ _ by rw [← map_mul, e, e, e, map_mul]⟩ Φ.map_add, c, e⟩

def adeleMap₃ : Adele K →+* Adele E := (exists_continuous_adele_ringHom f).choose

@[fun_prop] theorem continuous_adeleMap₄ : Continuous (adeleMap₃ f) := (exists_continuous_adele_ringHom f).choose_spec.1
@[simp] theorem adeleMap_both₂ (a) : adeleMap₃ f (both K a) = both E (f a.1, f a.2) := (exists_continuous_adele_ringHom f).choose_spec.2 a
theorem adeleMap_algebraMap₆ (a) : adeleMap₃ f (algebraMap K _ a) = algebraMap E _ (f a) := by simp [← both_self]

theorem arch_adeleMap₃ {x : Adele K} {r : ℝ} (h : arch x = algebraMap ℝ _ r) : arch (adeleMap₃ f x) = algebraMap ℝ _ r := by
  obtain ⟨g, e⟩ := exists_linear f.toRatAlgHom.toLinearMap
  have : ∀ x, arch (adeleMap₃ f x) = g (arch x) := ext_both (by simp [e])
  simp only [this, h, Algebra.algebraMap_eq_smul_one, map_smul, show g 1 = 1 by simpa using e 1]

theorem exists_norm_ev_adeleMap_eq_pow (v : Place E) : ∃ e ≠ 0, ∀ x, ‖ev v (adeleMap₃ f x)‖ = ‖ev (below f v) x‖ ^ e := by
  let := f.toAlgebra
  have : v.1.LiesOver (below f v).1 := ⟨rfl⟩
  obtain ⟨e, h⟩ : ∃ e : ℕ, ∀ x, ‖ev v (adeleMap₃ f x)‖ = ‖ev (below f v) x‖ ^ e := by
    have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (below f v) v
    generalize (_ * _ : ℕ) = e at h
    exact ⟨e, ext_both fun _ b => by rw [adeleMap_both₂]; exact h b⟩
  exact ⟨e, by rintro rfl; simpa using h 0, h⟩

theorem ev_adeleMap_eq_one_iff {v : Place E} {x} : ev v (adeleMap₃ f x) = 1 ↔ ev (below f v) x = 1 := (exists_norm_ev_adeleMap_eq_pow f v).elim fun e ⟨n, h⟩ => by
  simpa [n, sub_eq_zero] using congrArg (· = 0) (h (x - 1))

theorem norm_ev_adeleMap_eq_one_iff {v : Place E} {x} : ‖ev v (adeleMap₃ f x)‖ = 1 ↔ ‖ev (below f v) x‖ = 1 :=
  (exists_norm_ev_adeleMap_eq_pow f v).elim fun _ ⟨n, h⟩ => h x ▸ pow_eq_one_iff_of_nonneg (norm_nonneg _) n

theorem below_surjective : (below f).Surjective := fun v => by
  let := f.toAlgebra
  obtain ⟨P, prime, l⟩ := Ideal.nonempty_primesOver (S := 𝓞 E) v.asIdeal
  exact ⟨⟨P, prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, IsDedekindDomain.HeightOneSpectrum.ext l.1.symm⟩

theorem exists_conjugation (two : finrank ℚ E = 2) : ∃ c : Gal(E/ℚ), (∀ g, g = 1 ∨ g = c) ∧ (∀ a, c (c a) = a) ∧
    ∀ a, algebraMap ℚ E (Algebra.trace ℚ E a) = a + c a := by
  have := isGalois_of_two two
  have card := (IsGalois.card_aut_eq_finrank ℚ E).trans two
  obtain ⟨c, ne, only⟩ := (Nat.card_eq_two_iff' 1).1 card
  replace only g := or_iff_not_imp_left.2 (only g)
  have sq : c * c = 1 := by rw [← sq, ← card, pow_card_eq_one']
  exact ⟨c, only, AlgEquiv.congr_fun sq, fun a => (trace_eq_sum_automorphisms a).trans (Fintype.sum_eq_add 1 c (Ne.symm ne) fun g h => (not_or.2 h (only g)).elim)⟩

theorem exists_half (two : finrank ℚ E = 2) {c : E →+* E} (trace : ∀ a, algebraMap ℚ E (Algebra.trace ℚ E a) = a + c a) : ∃ h : Adele E → Adele ℚ, Continuous h ∧
    (∀ y, h (adeleMap₃ (algebraMap ℚ E) y) = y) ∧ (∀ x, adeleMap₃ c x = x → adeleMap₃ (algebraMap ℚ E) (h x) = x) ∧ (∀ a, ∃ b, h (algebraMap E _ a) = algebraMap ℚ _ b) ∧
    ∀ x y, arch x = arch y → arch (h x) = arch (h y) := by
  obtain ⟨t, cont, e⟩ := exists_additive (Algebra.trace ℚ E) fun _ => Algebra.isIntegral_trace
  refine ⟨fun x => both ℚ (2⁻¹, 2⁻¹) * t x, by fun_prop, ext_both fun a b => ?_, fun x h => ?_, fun a => ⟨2⁻¹ * Algebra.trace ℚ E a, ?_⟩, fun x y h => ?_⟩
  · simp only [adeleMap_both₂, e, ← map_mul, Algebra.trace_algebraMap, two]; simp
  · have right : ∀ x, adeleMap₃ (algebraMap ℚ E) (t x) = x + adeleMap₃ c x := ext_both fun a b => by simp only [e, adeleMap_both₂, trace, ← map_add, Prod.mk_add_mk]
    rw [map_mul, right, h, ← two_mul, ← mul_assoc, adeleMap_both₂, ← map_ofNat (both E), ← map_mul]
    convert one_mul x
    convert map_one (both E)
    ext <;> simp
  · rw [← both_self, ← both_self]; simp only [e, ← map_mul, Prod.mk_mul_mk]
  · obtain ⟨g, k⟩ := exists_linear (Algebra.trace ℚ E)
    have : ∀ x, arch (t x) = g (arch x) := ext_both (by simp only [e, k, arch_both, implies_true])
    simp only [map_mul, this, h]

theorem exists_norm (two : finrank ℚ E = 2) : ∃ (c : Gal(E/ℚ)) (n : Adele E →* Adele ℚ), (∀ g, g = 1 ∨ g = c) ∧ (∀ a, c (c a) = a) ∧ Continuous n ∧
    (∀ x, adeleMap₃ (algebraMap ℚ E) (n x) = x * adeleMap₃ (c : E →+* E) x) ∧ (∀ a, ∃ b, n (algebraMap E _ a) = algebraMap ℚ _ b) ∧ ∀ x, arch x = 1 → arch (n x) = 1 := by
  obtain ⟨c, only, cc, trace⟩ := exists_conjugation two
  obtain ⟨half, cont, left, right, rat, ar⟩ := exists_half (c := (c : E →+* E)) two trace
  have twice : ∀ x, adeleMap₃ (c : E →+* E) (adeleMap₃ (c : E →+* E) x) = x := ext_both (by simp [cc])
  have up x := right (x * adeleMap₃ (c : E →+* E) x) (by rw [map_mul, twice, mul_comm])
  have one : half 1 = 1 := by simpa only [map_one] using left 1
  refine ⟨c, ⟨⟨fun x => half (x * adeleMap₃ (c : E →+* E) x), by simpa⟩, fun x y => Function.LeftInverse.injective left ?_⟩, only, cc,
    cont.comp (continuous_id.mul (continuous_adeleMap₄ _)), up, fun a => ?_, fun x h => (ar _ 1 ?_).trans (by simp [one])⟩
  · dsimp only; rw [map_mul _ (half _), up, up, up, map_mul]; ring
  · simpa only [MonoidHom.coe_mk, OneHom.coe_mk, adeleMap_algebraMap₆, ← map_mul] using rat _
  · simp [h, arch_adeleMap₃ (r := 1) _ (h.trans (map_one _).symm)]

variable {x y : Idele K} {p : ℕ}

theorem exists_classMap (Φ : Adele K →* Adele E) (c : Continuous Φ) (h : ∀ a, ∃ b, Φ (algebraMap K _ a) = algebraMap E _ b) :
    ∃ g : Cl K →ₜ* Cl E, ∀ x : Idele K, g x = (Units.map Φ x : Idele E) := by
  refine ⟨⟨QuotientGroup.map _ _ (Units.map Φ) ?_, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp (Units.continuous_map c))⟩,
    fun _ => rfl⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, e⟩ := h a
  refine ⟨.mk0 b ?_, Units.ext e.symm⟩
  rintro rfl; simpa [e] using ((a.isUnit.map (algebraMap K _)).map Φ).map arch

theorem pos_map (g : Cl K →ₜ* Cl E) (c) : pos (g c) = pos (g (real K (pos c))) := by
  obtain ⟨C, le⟩ := (Facts.isCompact_preimage_pos (K := K) (isCompact_singleton (x := 0))).exists_bound_of_continuousOn (f := (pos <| g ·)) (by fun_prop)
  by_contra n
  obtain ⟨k, l⟩ := exists_lt_nsmul (abs_sub_pos.2 n) C
  exact l.not_ge (by simpa [-Ideles.pos_div, pos_div c, pos_div (g c)] using le ((c / real K (pos c)) ^ k))

variable (p x) in
structure UnitAt : Prop where
  arch : arch x.1 = 1
  norm (v) : ‖ev v x.1‖ = 1
  off (v : Place K) : ↑p ∉ v.asIdeal → ev v x.1 = 1

theorem mem_unitsAt {c} : c ∈ unitsAt K p ↔ ∃ x : Idele K, UnitAt x p ∧ (x : Cl K) = c := exists_congr fun x => and_congr_left' ⟨fun ⟨a, b⟩ =>
  ⟨(mem_level.1 a).1, fun v => (a.2 v).1, fun v n => congrArg Units.val (b v n)⟩, fun h =>
  ⟨mem_level.2 ⟨h.1, fun v => ⟨h.2 v, (norm_sub_le_max ..).trans (by simp [h.2])⟩⟩, fun v n => Units.ext (h.3 v n)⟩⟩

theorem arch_adeleMap_eq_one {x} (h : arch x = 1) : arch (adeleMap₃ f x) = 1 := (arch_adeleMap₃ f (h.trans (map_one _).symm)).trans (map_one _)

theorem UnitAt.map (h : UnitAt x p) : UnitAt (Units.map (adeleMap₃ f).toMonoidHom x) p :=
  ⟨arch_adeleMap_eq_one f h.1, fun _ => (norm_ev_adeleMap_eq_one_iff f).2 (h.2 _), fun _ n => (ev_adeleMap_eq_one_iff f).2 (h.3 _ (by simpa))⟩

theorem adeleMap_mem_level {M} (h : x ∈ level K M) : Units.map (adeleMap₃ f).toMonoidHom x ∈ level E M := by
  obtain ⟨a, b⟩ := mem_level.1 h
  refine mem_level.2 ⟨arch_adeleMap_eq_one f a, fun v => ⟨(norm_ev_adeleMap_eq_one_iff f).2 (b _).1, ?_⟩⟩
  obtain ⟨e, -, k⟩ := exists_norm_ev_adeleMap_eq_pow f v
  simpa using (k (x.1 - 1)).trans_le ((pow_le_pow_left₀ (norm_nonneg _) (by simpa using (b _).2) e).trans (k M).ge)

theorem exists_unit {v : Place K} (m : ↑p ∈ v.asIdeal) (a : arch x.1 = 1) (off : ∀ w ≠ v, ev w x.1 = 1) (e : pos (x : Cl K) = Real.log (pnorm v)) :
    ∃ u ∈ unitsAt K p, (x : Cl K) = primeClass v * u := by
  obtain ⟨u, rfl⟩ := mul_left_surjective (primeIdele v) x
  replace a : arch u.1 = 1 := by simpa using a
  replace off w (n : w ≠ v) : ev w u.1 = 1 := by simpa [ev_primeIdele_ne n] using off w n
  replace e : pos (u : Cl K) = 0 := by simpa using show pos (primeClass v * (u : Cl K)) = _ from e
  refine ⟨u, mem_unitsAt.2 ⟨u, ⟨a, fun w => ?_, fun w n => off w (by rintro rfl; exact n m)⟩, rfl⟩, rfl⟩
  obtain rfl | n := eq_or_ne w v
  · have := inorm_eq_exp u
    rw [inorm_eq, finprod_eq_single _ w fun v n => by simp [off v n]] at this
    simpa [a, e] using this
  · simp [off w n]

theorem exists_class : ∃ g : Cl K →ₜ* Cl E, (∀ x : Idele K, g x = (Units.map (adeleMap₃ f).toMonoidHom x : Idele E)) ∧ (∀ t, g (real K t) = real E (finrank ℚ E / finrank ℚ K * t)) ∧
    ∀ p, ∀ u ∈ unitsAt K p, g u ∈ unitsAt E p := by
  obtain ⟨g, e⟩ := exists_classMap (adeleMap₃ f).toMonoidHom (continuous_adeleMap₄ f) fun a => ⟨_, adeleMap_algebraMap₆ f a⟩
  refine ⟨g, e, fun t => (e _).trans (congrArg _ (Units.ext (Adele.ext ((arch_adeleMap₃ f (arch_realIdele t)).trans ?_) fun v => (ev_adeleMap_eq_one_iff f).2 rfl))), fun p u m => ?_⟩
  · have := finrank_pos (R := ℚ) (M := E)
    rw [arch_realIdele]; congr 2; field_simp
  · obtain ⟨x, h, rfl⟩ := mem_unitsAt.1 m
    exact mem_unitsAt.2 ⟨_, h.map f, (e x).symm⟩

variable (E) in
structure Maps where
  two : finrank ℚ E = 2
  bar : Cl E →ₜ* Cl E
  norm : Cl E →ₜ* Cl ℚ
  incl : Cl ℚ →ₜ* Cl E
  bar_bar (c) : bar (bar c) = c
  pos_bar (c) : pos (bar c) = pos c
  pos_norm (c) : pos (norm c) = pos c
  incl_norm (c) : incl (norm c) = c * bar c
  incl_real (t) : incl (real ℚ t) = real E (2 * t)
  bar_units (p : ℕ) : ∀ u ∈ unitsAt E p, bar u ∈ unitsAt E p
  bar_level (M : ℕ) : ∀ u ∈ U E M, bar u ∈ U E M
  incl_units (p : ℕ) : ∀ u ∈ unitsAt ℚ p, incl u ∈ unitsAt E p
  norm_units (p : ℕ) : ∀ u ∈ unitsAt E p, norm u ∈ unitsAt ℚ p
  bar_split {p : Nat.Primes} {𝔭 𝔮 : Place E} : 𝔭 ≠ 𝔮 → pnorm 𝔭 = p → pnorm 𝔮 = p → ∃ u ∈ unitsAt E p, bar (primeClass 𝔭) = primeClass 𝔮 * u
  norm_split {p : Nat.Primes} {𝔭 : Place E} {v : Place ℚ} : pnorm 𝔭 = p → pnorm v = p → ∃ u ∈ unitsAt ℚ p, norm (primeClass 𝔭) = primeClass v * u
  incl_inert {p : Nat.Primes} {𝔮 : Place E} {v : Place ℚ} : pnorm v = p → pnorm 𝔮 = p.1 ^ 2 → primesAbove E p ⊆ {𝔮} →
    ∃ u ∈ unitsAt E p, incl (primeClass v) = primeClass 𝔮 * u

theorem rat_unique {p} {v w : Place ℚ} (a : v ∈ primesAbove ℚ p) (b : w ∈ primesAbove ℚ p) : v = w :=
  IsDedekindDomain.HeightOneSpectrum.ext <| Ideal.comap_injective_of_surjective _ (Rat.int_algebraMap_surjective _) <|
    (Motives.Arithmetic.liesOver p.2 (mem_primesAbove.1 a)).1.symm.trans (Motives.Arithmetic.liesOver p.2 (mem_primesAbove.1 b)).1

theorem nonempty_maps (two : finrank ℚ E = 2) : Nonempty (Maps E) := by
  obtain ⟨c, n, only, cc, cont, up, rat, ar⟩ := exists_norm two
  obtain ⟨bar, eb, rb, ub⟩ := exists_class (c : E →+* E)
  obtain ⟨incl, ei, ri, ui⟩ := exists_class (algebraMap ℚ E)
  obtain ⟨norm, en⟩ := exists_classMap n cont rat
  simp only [two, finrank_self, Nat.cast_one, div_one, Nat.cast_ofNat, div_self (two_ne_zero' ℝ), one_mul] at rb ri
  have pb d : pos (bar d) = pos d := by rw [pos_map, rb, pos_real]
  have pi d : pos (incl d) = 2 * pos d := by rw [pos_map, ri, pos_real]
  have comp : ∀ d, incl (norm d) = d * bar d := QuotientGroup.mk_surjective.forall.2 fun x => by
    rw [en, ei, eb, ← QuotientGroup.mk_mul]; exact congrArg _ (Units.ext (up x))
  have pn d : pos (norm d) = pos d := by have := pi (norm d); rw [comp, pos_mul, pb] at this; linarith
  refine ⟨two, bar, norm, incl, QuotientGroup.mk_surjective.forall.2 fun x => ?_, pb, pn, comp, ri, ub,
    fun _ _ ⟨x, m, e⟩ => ⟨_, adeleMap_mem_level _ m, (eb x).symm.trans (congrArg bar e)⟩, ui, fun p u m => ?_, fun {p 𝔭 𝔮} ne a b => ?_,
    fun {p 𝔭 v} a b => ?_, fun {p 𝔮 v} a b sub => ?_⟩
  · have twice : ∀ x, adeleMap₃ (c : E →+* E) (adeleMap₃ (c : E →+* E) x) = x := ext_both (by simp [cc])
    rw [eb, eb]; exact congrArg _ (Units.ext (twice x))
  · obtain ⟨x, h, rfl⟩ := mem_unitsAt.1 m
    refine mem_unitsAt.2 ⟨Units.map n x, ⟨ar _ h.1, (below_surjective (algebraMap ℚ E)).forall.2 fun v => (norm_ev_adeleMap_eq_one_iff _).1 ?_,
      (below_surjective (algebraMap ℚ E)).forall.2 fun v k => (ev_adeleMap_eq_one_iff _).1 ?_⟩, (en x).symm⟩
    · simp [up, h.2, norm_ev_adeleMap_eq_one_iff]
    · rw [Units.coe_map, up, map_mul, h.3 v (by simpa using k), one_mul, ev_adeleMap_eq_one_iff]; exact h.3 _ (by simpa using k)
  · obtain ⟨g, e⟩ := exists_below two (mem_primesAbove_of_eq b) (mem_primesAbove_of_eq a)
    obtain rfl | rfl := only g
    · exact (ne e).elim
    rw [primeClass, eb]
    refine exists_unit (mem_primesAbove.1 (mem_primesAbove_of_eq b)) (arch_adeleMap_eq_one _ (arch_primeIdele _)) (fun w k => (ev_adeleMap_eq_one_iff _).2 (ev_primeIdele_ne ?_)) ?_
    · rintro rfl
      exact k (e ▸ IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => iff_of_eq (congrArg (· ∈ w.asIdeal) (Subtype.ext (cc x).symm))))
    · rw [← eb, pb, b, ← a]; exact pos_primeClass _
  · rw [primeClass, en]
    refine exists_unit (mem_primesAbove.1 (mem_primesAbove_of_eq b)) (ar _ (arch_primeIdele _)) ((below_surjective (algebraMap ℚ E)).forall.2 fun w k => (ev_adeleMap_eq_one_iff _).1 ?_) ?_
    · replace k : w ∉ primesAbove E p := fun m => k (rat_unique (below_mem.2 m) (mem_primesAbove_of_eq b))
      rw [Units.coe_map, up, map_mul, ev_primeIdele_ne (ne_of_mem_of_not_mem (mem_primesAbove_of_eq a) k).symm, one_mul, ev_adeleMap_eq_one_iff]
      exact ev_primeIdele_ne (ne_of_mem_of_not_mem (mem_primesAbove_of_eq a) (mt below_mem.1 k)).symm
    · rw [← en, pn, b, ← a]; exact pos_primeClass _
  · rw [primeClass, ei]
    refine exists_unit (mem_primesAbove.1 (mem_primesAbove_of_pow b)) (arch_adeleMap_eq_one _ (arch_primeIdele _))
      (fun w k => (ev_adeleMap_eq_one_iff _).2 (ev_primeIdele_ne fun e => k (Finset.mem_singleton.1 (sub (below_mem.1 (e ▸ mem_primesAbove_of_eq a)))))) ?_
    rw [← ei, pi, ← primeClass]; simp [a, b]

end Maass.Legs.ReciprocityClassField.ClassField
