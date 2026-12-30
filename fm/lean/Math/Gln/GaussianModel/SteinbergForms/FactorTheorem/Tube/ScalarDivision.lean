import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.NeumannInterpolation

namespace SteinbergForms.Lam.Tube

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Factor Factor.Koszul Filter Topology MeasureTheory Finset
open SteinbergRankThree (AdicField Bop)
open scoped NNReal Pointwise

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Z : Set LeafGroup} {L : Label K ProductSquare (Fin 2 → Γ) TubeGroup} {R : ℕ} {e : Width}
  {ρ μ : σ → TubeGroup → ProductSquare → ℝ≥0}

theorem moderate_entry (k j) : Moderate fun z : ProductSquare => height (z k j) := Moderate.height.mono fun z => (height_entry _ j).trans (height_entry z k)

theorem moderate_canon (k j) : Moderate fun z : ProductSquare => canon (z k j) := ((moderate_entry k j).pow _).mono fun _ => canon_le _

theorem poly₂ (w) : Poly (metric₂ (σ := σ) w) := .prod univ fun k => .prod univ fun j => (moderate_canon k j).poly (.expo (w k j))

theorem poly_inv_metric (w k) : Poly fun (i : σ) (g : TubeGroup) (z : ProductSquare) => (metric w i (g k) (z k))⁻¹ := by
  simpa only [metric, inv_pow, prod_inv_distrib] using Poly.prod (σ := σ) (H := TubeGroup) univ fun j =>
    (((moderate_entry k j).pow _).mono fun z => inv_canon_le (z k j)).poly (.expo (w j))

def ratio (c : LocalGL₂) (y : Hs₂) (j : Fin 2) : ℝ≥0 := ‖slash (peakDeg m) (c j) peak (y j)‖₊ / canon (y j) ^ peakDeg m

theorem ratio_le_one (c y j) : ratio c y j ≤ 1 := div_le_one_of_le₀ (slash_peak_le ..) (by simp)

theorem slash_peak_ne (γ) (y : Hs m) : slash (peakDeg m) γ peak y ≠ 0 := (isPeak_slash.choose_spec γ).ne_zero y

theorem eventually_ratio (c) {ε : ℝ≥0} (p : 0 < ε) : ∀ᶠ R in atTop, ∀ y ∉ region Hs₂ R, ∃ j, ratio c y j ≤ ε :=
  (eventually_all.2 fun j => (isPeak_slash.choose_spec (c j)).eventually_mem p).mono fun R h y n => by
    contrapose! n; exact mem_region_pi.2 fun j => h j _ ((lt_div_iff₀ (by simp)).1 (n j))

theorem prod_ratio_le (e : Width) : ∀ᶠ i : σ in σ.𝒰, ∀ c y ε, (∃ j, ratio c y j ≤ ε) → ∏ j, ratio c y j ^ expo (e j) i ≤ ε ^ expo (e 0 ⊓ e 1) i := by
  filter_upwards [eventually_all.2 fun j => scaledExponent_mono (s := e 0 ⊓ e 1) (t := e j) (by fin_cases j <;> simp)] with i l c y ε ⟨j, h⟩
  grw [← h, ← pow_le_pow_of_le_one (by simp) (ratio_le_one ..) (l j), ← mul_prod_erase _ _ (mem_univ j)]
  exact mul_le_of_le_one_right' (prod_le_one fun _ _ => pow_le_one' (ratio_le_one ..) _)

def crest (c : LocalGL₂) (e : Width) (i : σ) (y : Hs₂) : Cl := ∏ j, slash (peakDeg m) (c j) peak (y j) ^ expo (e j) i

theorem isMult_crest (c e) : IsMult (crest (σ := σ) c e) :=
  .prod fun j _ => ((isFn_slash (𝕜 := ⊥) isFn_peak _ _).comp (isFn_apply j)).isMult_pow (.expo _)

theorem nnnorm_crest (e : Width) :
    ∀ᶠ i : σ in σ.𝒰, ∀ c g y, ‖crest c e i y‖₊ = (∏ j, ratio c y j ^ expo (e j) i) * metric (peakDeg m • e) i g y := by
  filter_upwards [eventually_all.2 fun j => eventually_exponent_nat_mul (peakDeg m) (e j)] with i h c g y
  simp [-Fin.prod_univ_two, crest, ratio, metric, ← prod_mul_distrib, h, pow_mul, ← mul_pow]

theorem nnnorm_orbit (e : Width) (γ) : ∀ᶠ i : σ in σ.𝒰, ∀ c g y,
    ‖(canonical (peakDeg m • e)).orbit (crest c e) γ i y‖₊ = (∏ j, ratio c (γ⁻¹ • y) j ^ expo (e j) i) * metric (peakDeg m • e) i g y := by
  filter_upwards [nnnorm_crest e, keeps_metric (peakDeg m • e) γ] with i h k c g y
  rw [Cocycle.orbit, nnnorm_mul, h c (γ⁻¹ • g), mul_left_comm, k]

variable (L) in
def theta (Z : Set LeafGroup) (c : LocalGL₂) (e : Width) : L.End :=
  L.scalar (fun γ : Γ => (· 1) ⁻¹' (γ • Z)) fun γ i z => (canonical (peakDeg m • e)).orbit (crest c e) γ i (z 1)

theorem isScalar_theta (h : Thin R Z) (p : e.Pos) (c) :
    IsScalar (fun γ : Γ => (fun g : TubeGroup => g 1) ⁻¹' (γ • Z)) fun γ (i : σ) (z : ProductSquare) => (canonical (peakDeg m • e)).orbit (crest c e) γ i (z 1) := by
  refine (((keeps_metric _).decays_of_ratio (isMetric_metric _).1 (isMult_crest c e).isWeight fun t => ?_).isScalar (isMult_crest c e) h.1 h.2).comap
    (continuous_apply 1) (measurable_pi_apply 1) (isFn_apply 1)
  obtain ⟨ε, q, s⟩ := exists_pos_pow_exponent_le_size (σ := σ) (lt_min (p 0) (p 1)) t
  refine (eventually_ratio c q).exists.imp fun R r _ => ?_
  filter_upwards [s, nnnorm_crest e, prod_ratio_le e] with i s a b g y x
  grw [a c g, b c y ε (r y x.2), s]

theorem isForm_theta (h : Thin R Z) (p : e.Pos) (c) : IsForm L (canonical₂ ![0, peakDeg m • e]) (metric₂ ![0, peakDeg m • e]) (theta L Z c e) := by
  refine (isScalar_theta h p c).isForm L _ (fun γ => ⟨.mulLeft (γ 1), fun a => ⟨?_, .of_forall fun i z => ?_⟩⟩) (isMetric₂ _).1 fun γ =>
    (nnnorm_orbit e γ).mono fun i a g z => ?_
  · ext; simp [Set.mem_smul_set_iff_inv_smul_mem, mul_smul]
  · simp [-canonical_toFun, Cocycle.orbit, canonical₂, Cocycle.mul, mul_smul, mul_assoc]
  · grw [a c (g 1), prod_le_one fun _ _ => pow_le_one' (ratio_le_one ..) _]; simp [metric₂, piWeight]

structure Cover (R : ℕ) where
  peaks : Finset LocalGL₂
  radius : ℕ
  full : ∀ y ∈ region Hs₂ (R + 1), ∃ c : peaks, ∀ j, ratio c y j = 1
  small : ∀ c : peaks, ∀ y ∉ region Hs₂ radius, ∃ j, ratio c y j ≤ (ℓ : ℝ≥0)⁻¹
  le : R + 1 ≤ radius

instance : Nonempty (Cover R) := by
  obtain ⟨s, h⟩ := (few_nnnorm_slash_peak (m := m) (R + 1)).exists_le
  obtain ⟨r, a, b⟩ := ((eventually_all.2 fun c : Fintype.piFinset fun _ : Fin 2 => s => eventually_ratio c.1 (inv_pos.2 ell_pos)).and
    (eventually_ge_atTop (R + 1))).exists
  refine ⟨_, r, fun y x => ?_, a, b⟩
  choose γ c using fun j => exists_smul_mem_chamber (y j)
  choose δ d l using fun j => h (γ j).toGL _ (mem_region_pi.1 x j)
  refine ⟨⟨δ, Fintype.mem_piFinset.2 d⟩, fun j => (ratio_le_one ..).antisymm ?_⟩
  grw [ratio, ← l, nnnorm_slash_div, ← Hs.sl_smul, nnnorm_peak (c j)]; simp

def outside (R : ℕ) (z : ProductSquare) : ℝ≥0 := 1 ⊔ (ℓ : ℝ≥0) ^ (-R : ℤ) * height z

theorem le_outside {z} (n : z ∉ region ProductSquare (R + 1)) : ℓ ≤ outside R z ∧ ℓ * height z ≤ outside R z ^ (R + 2) := by
  have p := ell_pos
  have a : height z ≤ ℓ ^ R * outside R z := by grw [outside, ← le_sup_right]; simp [p.ne']
  have b : ℓ ≤ outside R z := le_of_mul_le_mul_left (a := (ℓ : ℝ≥0) ^ R) ((not_le.1 (mt mem_region_iff_height.2 n)).le.trans a) (by positivity)
  exact ⟨b, by grw [a, b]; exact le_of_eq (by ring)⟩

theorem isNef_outside (R) : IsNef fun (_ : σ) (_ : TubeGroup) => outside R := (Nef.one.sup ((Nef.ell _).mul (nef_height ⊥))).isNef

theorem isMetric_second (w) : IsMetric fun (i : σ) (g : TubeGroup) (z : ProductSquare) => metric w i (g 1) (z 1) :=
  (isMetric_metric w).eval (P := fun _ => Hs₂) (H := fun _ => LeafGroup) 1

namespace Cover

variable (C : Cover R) {u : L.Fun}

theorem tail (h : Thin C.radius Z) (p : e.Pos) (c : C.peaks) (w : IsWeight ρ) (l : L.Le u fun i g z => ρ i g z / metric (peakDeg m • e) i (g 1) (z 1)) :
    L.Le (L.only ((· 1) ⁻¹' Z) (theta L Z c e u - L.mul (fun i z => crest c e i (z 1)) u))
      fun i g z => ((ℓ : ℝ≥0)⁻¹ * outside R z) ^ expo (e 0 ⊓ e 1) i * ρ i g z := by
  classical
  have M : MeasurableSet ((fun g : TubeGroup => g 1) ⁻¹' Z) := measurable_pi_apply 1 h.1
  have := (isScalar_theta h p c).le_tail {1} (w.div (isMetric_second _))
    ((IsWeight.ite M (((IsWeight.const (ℓ : ℝ≥0)⁻¹).mul (isNef_outside R).1).power (.expo (e 0 ⊓ e 1))) (.const 1)).mul w) (fun γ n _ => by
      filter_upwards [nnnorm_orbit e γ, prod_ratio_le e] with i a b g x z _
      rw [a c (g 1), mul_assoc, mul_div_cancel₀ _ (metric_pos ..).ne']; gcongr ?_ * _
      split_ifs with y; swap; · exact prod_le_one fun _ _ => pow_le_one' (ratio_le_one ..) _
      refine b _ _ _ ?_
      by_cases r : z ∈ region ProductSquare (R + 1)
      · exact (C.small c _ fun k => n (mem_singleton.2 (inv_eq_one.1 (h.apart γ⁻¹ _ y (Set.mem_smul_set_iff_inv_smul_mem.1 x.1) _
          (region_mono C.le (mem_region_pi.1 r 1)) k)))).imp fun _ l => le_mul_of_le_of_one_le l le_sup_left
      · exact ⟨0, (ratio_le_one ..).trans ((one_le_inv_mul₀ ell_pos).2 (le_outside r).1)⟩) l
  simpa [-canonical_toFun, theta, Cocycle.orbit, Cocycle.one, only_only M M] using
    this.only (τ := fun i g z => ((ℓ : ℝ≥0)⁻¹ * outside R z) ^ expo (e 0 ⊓ e 1) i * ρ i g z) M (by simp +contextual)

theorem split (p : e.Pos) : ∃ (w : ℝ) (n : σ → ℕ), IsCount n ∧ ∀ ρ u, IsNefTimesTwistPower ρ (fun z : ProductSquare => polarisation.ω (z 1)) w → L.Le u ρ → ∃ x : C.peaks → L.Fun,
    (∀ c, L.Le (x c) fun i g z => outside R z ^ n i * ρ i g z / metric (peakDeg m • e) i (g 1) (z 1)) ∧
      ∑ c : C.peaks, L.mul (fun i z => crest c e i (z 1)) (x c) = u := by
  classical
  let w := ∑ _ : C.peaks, (e 0 ⊔ e 1) + 1
  let r (c : C.peaks) (z : ProductSquare) := ∏ j, ratio c (z 1) j
  let f (c : C.peaks) (z : ProductSquare) := ∏ j, slash (peakDeg m) (c.1 j) peak (z 1 j)
  have F (c z) : polarisation.ω (z 1) * r c z = ‖f c z‖₊ := by simp [r, f, ratio]; field_simp
  have one (c z) : r c z ≤ 1 := prod_le_one fun _ _ => ratio_le_one ..
  have pos (c z) : 0 < r c z := prod_pos fun _ _ => by simp [ratio, slash_peak_ne]
  have inv (c : C.peaks) (j) : IsFn ⊥ fun z : ProductSquare => (slash (peakDeg m) (c.1 j) peak (z 1 j))⁻¹ := (isInv_slash isInv_peak _ _).isFn.comp (isFn_entry 1 j)
  obtain ⟨y, v⟩ := exists_vertex (m := m)
  obtain ⟨c, -⟩ := C.full (fun _ => y) (mem_region_pi.2 fun _ => region_mono (by simp) v)
  have M : Moderate fun z => (univ.sup (r · z))⁻¹ := ((((moderate_canon 1 0).pow (peakDeg m)).mul (.nnnorm (inv c 0))).mul
    (((moderate_canon 1 1).pow (peakDeg m)).mul (.nnnorm (inv c 1)))).mono fun z =>
      (inv_anti₀ (pos c z) (le_sup (f := (r · z)) (mem_univ c))).trans_eq (by simp [r, ratio, div_eq_mul_inv]; ring)
  obtain ⟨n, N, big⟩ := Tame.majorant (σ := σ) (H := TubeGroup) (u := 0) (a := outside R) ⟨M.poly (.expo w), .of_forall fun i _ z x => by
    obtain ⟨c, k⟩ := C.full _ (mem_region_pi.1 x 1)
    simpa using pow_le_one' (inv_le_one_of_one_le₀ (le_sup_of_le (f := (r · z)) (mem_univ c) (by simp [r, k]))) (expo w i)⟩
    (fun _ => le_sup_left) _ fun _ h => (le_outside h).2
  refine ⟨w, n, N, fun ρ u P l => ?_⟩
  let A : AddSubmonoid (C.peaks → L.Fun) := ⟨⟨{x | ∀ c, L.Le (x c) fun i g z => outside R z ^ n i * ρ i g z / metric (peakDeg m • e) i (g 1) (z 1)},
    fun a b c => (a c).add (b c)⟩, fun _ => .zero⟩
  suffices u ∈ A.map (∑ c : C.peaks, L.mul (fun i z => crest c e i (z 1)) ∘ₗ LinearMap.proj (φ := fun _ => L.Fun) c) from
    Exists.imp (fun _ h => ⟨h.1, by simpa using h.2⟩) this
  refine (P.mul_left ((isNef_outside R).power N)).skoda_single (r := fun c _ => r c) (fun c => ⟨.of_bounded fun _ => ⟨1, fun z _ => one c z⟩, fun _ => one c,
    .of_nef (by simpa only [F] using (IsFn.prod (𝕜 := ⊥) fun j _ => (isFn_slash isFn_peak _ _).comp (isFn_entry 1 j) : IsFn ⊥ (f c)).nef.isNef)⟩)
    (by have := p 0; positivity) (lt_add_one _) (le_congr l (big.mono fun i big g z => ?_)) fun c s b => ?_
  · rw [mul_right_comm]; refine le_mul_of_one_le_left' ((inv_le_iff_one_le_mul₀ (pow_pos ((pos c z).trans_le (le_sup (f := (r · z)) (mem_univ c))) _)).1 ?_)
    simpa using big g z
  have I : IsMult fun (i : σ) (z : ProductSquare) => (crest c e i (z 1))⁻¹ := by
    simpa only [crest, inv_pow, prod_inv_distrib] using IsMult.prod (σ := σ) (s := univ) fun j _ => (inv c j).isMult_pow (.expo (e j))
  refine ⟨Pi.single c (L.mul (fun i z => (crest c e i (z 1))⁻¹) s), fun d => ?_, ?_⟩
  · rw [Pi.single_apply]; split_ifs; swap; · exact .zero
    refine le_congr (b.mul ((((isNef_outside R).1.power N).mul P.1).mul (.power (.of_bounded fun _ => ⟨1, fun z _ => one c z⟩) (.expo _))) I) ?_
    filter_upwards [nnnorm_crest e, eventually_all.2 fun j => scaledExponent_mono (s := e j) (t := e 0 ⊔ e 1) (by fin_cases j <;> simp)] with i a l g z
    grw [nnnorm_inv, a c (g 1), ← prod_pow, prod_le_prod fun j _ => pow_le_pow_of_le_one (by simp) (ratio_le_one c (z 1) j) (l j)]
    have : 0 < ∏ j, ratio c (z 1) j ^ expo (e j) i := prod_pos fun _ _ => by simp [ratio, slash_peak_ne]
    exact le_of_eq (by field_simp)
  rw [LinearMap.sum_apply, Fintype.sum_eq_single c (by simp +contextual), LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
    ← Module.End.mul_apply, ← Jets.mul_mul ((isMult_crest c e).comp (isFn_apply (𝕜 := ⊥) 1)) I]
  convert LinearMap.congr_fun (Jets.mul_one' (J := L.toJets)) s
  ext; simp [-Fin.prod_univ_two, crest, prod_eq_zero_iff, slash_peak_ne]

theorem divide (h : Thin C.radius Z) (p : e.Pos) (N : IsNef ρ) (b : u ∈ polys L.toCuts ρ) (t : ℤ) : ∃ x : C.peaks → L.Fun, (∀ c, x c ∈ polys L.toCuts ρ) ∧
    ∃ τ, Tame (region ProductSquare R) t τ ∧ L.Le (L.only ((· 1) ⁻¹' Z) (u - ∑ c : C.peaks, theta L Z c e (x c))) (τ * ρ) := by
  have M : MeasurableSet ((fun g : TubeGroup => g 1) ⁻¹' Z) := measurable_pi_apply 1 h.1
  obtain ⟨w, n, count, S⟩ := C.split (L := L) p
  obtain ⟨μ, a, P, l⟩ : ∃ μ, Poly μ ∧ IsNefTimesTwistPower μ (fun z : ProductSquare => polarisation.ω (z 1)) w ∧ L.Le u (μ * ρ) := by
    obtain ⟨τ, a, l⟩ := b
    obtain ⟨k, a⟩ := (a.mul (poly_inv_metric (fun _ => peakDeg m * w) 1)).out
    refine ⟨_, (((Moderate.const ℓ).mul .height).poly (IsCount.N.const_mul k)).mul (Moderate.poly ?_ (.expo w)),
      .of_nef ((IsNef.ell.mul (nef_height ⊥).isNef).power (IsCount.N.const_mul k)) (polarisation.ample.isNef.eval (P := fun _ => Hs₂) (H := fun _ => LeafGroup) 1) w,
      le_congr l ((a.and (weight_polarisation w)).mono fun i ⟨a, e⟩ g z => mul_le_mul_left ?_ _)⟩
    · simpa using ((moderate_canon 1 0).pow (peakDeg m)).mul ((moderate_canon 1 1).pow (peakDeg m))
    · have := (mul_inv_le_iff₀ (metric_pos ..)).1 (a g z); rwa [← e] at this
  let κ (i : σ) (_ : TubeGroup) (z : ProductSquare) := ((ℓ : ℝ≥0)⁻¹ * outside R z) ^ expo (e 0 ⊓ e 1) i * outside R z ^ n i
  have O : Moderate (outside R) := (Moderate.const 1).sup ((Moderate.const _).mul .height)
  have nef : IsNef κ := ((IsNef.inv_ell.mul (isNef_outside R)).power (.expo _)).mul ((isNef_outside R).power count)
  have poly : Poly κ := (((Moderate.const _).mul O).poly (.expo _)).mul (O.poly count)
  have key (k : ℕ) : ∃ x : C.peaks → L.Fun, (∀ c, x c ∈ polys L.toCuts ρ) ∧
      L.Le (L.only ((· 1) ⁻¹' Z) (u - ∑ c : C.peaks, theta L Z c e (x c))) (κ ^ k * μ * ρ) := by
    induction k with
    | zero => exact ⟨0, by simp, by simpa using l.only (τ := μ * ρ) M (by simp)⟩
    | succ k i =>
      obtain ⟨x, X, l⟩ := i
      have P : IsNefTimesTwistPower (κ ^ k * μ * ρ) (fun z : ProductSquare => polarisation.ω (z 1)) w := by rw [mul_comm]; exact (P.mul_left (nef.pow k)).mul_left N
      obtain ⟨y, Y, E⟩ := S _ _ P l
      refine ⟨x + y, fun c => add_mem (X c) ⟨_, ((O.poly count).mul ((poly.pow k).mul a)).mul (poly_inv_metric (peakDeg m • e) 1),
        (Y c).trans fun i g z => le_of_eq (by simp only [Pi.mul_apply]; ring)⟩, ?_⟩
      convert (Le.sum (F := univ) fun c _ => C.tail h p c (((isNef_outside R).1.power count).mul P.1) (Y c)).neg using 1
      · rw [← map_sum, sum_sub_distrib, E, ← map_neg, neg_sub, map_sub _ (L.only _ _), only_only M M, Set.inter_self, ← map_sub]
        simp only [Pi.add_apply, map_add, sum_add_distrib, sub_sub]
      · ext i g z : 3; simp only [Pi.mul_apply, Pi.pow_apply, κ]; ring
  obtain ⟨E, T⟩ := a.tame (R := R) subset_rfl
  obtain ⟨η, q, s⟩ := exists_pos_pow_exponent_le_size (σ := σ) (lt_min (p 0) (p 1)) (t - E : ℤ)
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one q (inv_lt_one_of_one_lt₀ one_lt_ell)
  refine (key k).imp fun x X => ⟨X.1, _, sub_add_cancel t E ▸ Tame.mul ⟨poly.pow k, s.mono fun i s g z r => ?_⟩ T, X.2⟩
  have : outside R z = 1 := sup_eq_left.2 (by grw [mem_region_iff_height.1 r]; simp [ell_pos.ne'])
  grw [← s, ← l]; simp [κ, this, pow_right_comm]

end Cover

end

end SteinbergForms.Lam.Tube
