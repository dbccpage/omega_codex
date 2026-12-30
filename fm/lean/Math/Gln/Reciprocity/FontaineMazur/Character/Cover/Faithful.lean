import Gln.Reciprocity.FontaineMazur.Character.Cover.LargePrimes
import Gln.Reciprocity.FontaineMazur.Character.Means
import Gln.Reciprocity.FontaineMazur.Character.Compact.CauchyEquality
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.InvariantDensities

open MeasureTheory Filter Topology Module FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Character

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {K Q : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  [Group Q] {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {bad : Finset ℕ}
  {q : Gal(Ω/ℚ) →* Q} {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ} {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)}
  {π : ∀ U : OpenNormalSubgroup Gal(Ω/ℚ), K →* Gal(Ω/ℚ) ⧸ U.toSubgroup} {f : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → K → ℂ}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

def IsList.level (h : IsList bad q w list) : OpenNormalSubgroup Gal(Ω/ℚ) := ⟨⟨q.ker, h.isOpen⟩, q.normal_ker⟩

namespace ReadsList

variable (R : ReadsList σ bad w list G V π f)

include R

theorem finite (hτ : τ ∈ list) : FiniteDimensional ℂ (translates (f τ)) :=
  rank_lt_aleph0_iff.1 ((R.rank_le τ hτ).trans_lt Cardinal.natCast_lt_aleph0)

variable [IsGalois ℚ Ω] [IsAlgClosed Ω] (h : IsList bad q w list)

include h

theorem apply_mul_eq (hτ : τ ∈ list) {κ : K} (eq : f τ κ = f τ 1) (k : K) : f τ (κ * k) = f τ k := by
  have := h.finite.fintype
  obtain ⟨H, -, ar, irr⟩ := h.member τ hτ
  have := finiteIndex_of_isOpen_galois ar.isOpen
  obtain ⟨r, pos, one, rank⟩ := irr.exists_rank
  obtain ⟨n, x, hx⟩ := exists_isTransversal (le_top (a := H))
  obtain rfl : n = H.index := by simpa using hx.card
  obtain ⟨a, mean, ha⟩ := ar.hasMean_norm_sq irr σ
  let t (i) : list := ⟨_, h.conj_mem τ hτ (x i)⟩
  have cont (i) := R.continuous _ (t i).2
  have fin (i) := R.finite (t i).2
  have value (i) : f (t i) 1 = r := by simp [R.one _ (t i).2, t, one]
  have few (i) : finrank ℂ (translates (f (t i))) ≤ (H.index * r ^ 2 : ℝ) := by
    have index := H.index_comap_of_surjective (f := (MulAut.conj (x i)⁻¹).toMonoidHom) (MulAut.conj _).surjective
    have := finiteIndex_of_isOpen_galois (ar.conjugate (x i)).isOpen
    obtain ⟨r', one', -, le⟩ := (ar.conjugate (x i)).isTrace.exists_rank
    obtain rfl : r = r' := by simpa [one] using one'
    exact_mod_cast (finrank_le_of_rank_le (R.rank_le _ (t i).2)).trans (le.trans (by rw [index]))
  have upper : ∫ k, ∑ i, ‖f (t i) k‖ ^ 2 ≤ 1 := by
    refine integral_le_of_hasMean R.base R.cover.isCover (by fun_prop) mean fun ε hε => ?_
    refine (R.eventually_integral_mul_le (U := h.level) h.inertia_le (Φ := fun z => ∑ i, ‖z.2 (t i)‖ ^ 2) (by fun_prop)
      (a := fun p => (a p).re) (fun p φ hφ => ?_) (continuous_const (y := 1)) hε).mono fun p le prime => ?_
    · rw [ha p φ hφ, hx.ind_eq fun γ hγ g => by rw [ar.isTrace.conj γ hγ], Finset.sum_div, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [t]
      rw [h.weight_conj τ hτ, norm_div, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, pow_right_comm,
        Real.sq_sqrt p.cast_nonneg]
      norm_cast
    · have := isProbabilityMeasure_frobenius V prime
      simpa using le prime
  have lower (i) : r ^ 2 ≤ H.index * r ^ 2 * ∫ k, ‖f (t i) k‖ ^ 2 := by
    by_contra! lt
    have := Compact.reproducing (μ := volume) (cont i) (few i) (by simpa [value] using lt.le) (self_mem_translates _)
    rw [Compact.dot_self, value, Complex.conj_natCast, ← sq] at this
    exact lt.ne (mod_cast this)
  obtain ⟨i, mem, -⟩ := hx.existsUnique 1 trivial
  have same : (t i).1 = τ := funext (ar.isTrace.conj _ (by simpa using mem))
  have := i.pos
  rw [← same] at eq ⊢
  refine Compact.apply_mul_eq (μ := volume) (cont i) (few i) ?_ (by positivity) eq k
  rw [value, Complex.norm_natCast]
  by_contra! lt
  have := Finset.sum_lt_sum (fun j _ => lower j) ⟨i, Finset.mem_univ i, lt⟩
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => integrable_of_continuous (by fun_prop)] at this
  grw [upper] at this
  simp at this

theorem eq_one {κ : K} (galois : ∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → π U κ = 1)
    (eq : ∀ τ ∈ list, f τ κ = f τ 1) : κ = 1 := by
  classical
  have := h.finite.fintype
  by_contra ne
  obtain ⟨c, pos, hc⟩ : ∃ c > (0 : ℝ), dist κ 1 = 6 * c := ⟨dist κ 1 / 6, by simpa, by ring⟩
  obtain ⟨s, ⟨U, hU, ε, hε, sub⟩, t, large, rare⟩ := eventually_inf.1 (((R.cover.tendsto_one _
    (Metric.closedBall_mem_nhds 1 pos)).mul_const (Metric.diam (Set.univ : Set K))).eventually_le_const (u := c) (by simpa))
  let one (τ : list) := σ (τ.1 1)
  let vec (p : ℕ) (φ : Gal(Ω/ℚ)) (τ : list) := σ (τ.1 φ) / (√p : ℝ) ^ w τ
  let Φ (z : (Gal(Ω/ℚ) ⧸ U.toSubgroup) × (list → ℂ)) : ℝ := if z.1 = 1 then max 0 (ε - dist z.2 one) else 0
  have := QuotientGroup.discreteTopology U.isOpen
  have cont : Continuous Φ := continuous_prod_of_discrete_left.2 fun g => by dsimp only [Φ]; split_ifs <;> fun_prop
  have nonneg (z) : 0 ≤ Φ z := by dsimp only [Φ]; positivity
  have mono {p} {φ φ' : Gal(Ω/ℚ)} (hφ : IsGoodFrobenius bad p φ) (hφ' : IsGoodFrobenius bad p φ') :
      Φ (φ, vec p φ) ≤ Φ (φ', vec p φ') := by
    obtain ⟨γ, i, hi, rfl⟩ := hφ.exists_eq hφ'
    by_cases mem : (φ : _ ⧸ U.toSubgroup) = 1
    swap; · exact (if_neg mem).trans_le (nonneg _)
    dsimp only [Φ]
    rw [if_pos mem, if_pos (by rw [QuotientGroup.mk_mul_of_mem _ (hU hi)]; simp [mem])]
    gcongr
    refine (dist_pi_le_iff dist_nonneg).2 fun τ => le_of_eq_of_le ?_ (dist_le_pi_dist _ _ ⟨_, h.conj_mem τ τ.2 γ⟩)
    obtain ⟨_, -, ar, -⟩ := h.member τ τ.2
    simp [vec, one, h.weight_conj τ τ.2, ar.unramified i hi]
  let a (p : ℕ) := Φ (Primes.frob Ω p, vec p (Primes.frob Ω p))
  have value (p) (φ : Gal(Ω/ℚ)) (hφ : IsGoodFrobenius bad p φ) : Φ (φ, vec p φ) = a p :=
    have hφ' := isGoodFrobenius_frob (Ω := Ω) hφ.1 hφ.2
    (mono hφ hφ').antisymm (mono hφ' hφ)
  have density : Continuous fun k => Φ (π U k, fun τ => f τ k) := cont.comp (R.continuous_values hU)
  have far : Continuous fun k : K => dist k 1 - 2 * c := by fun_prop
  have key := integral_le_of_hasMean R.base R.cover.isCover (density.fun_mul far) (.const 0) fun η hη => by
    filter_upwards [R.eventually_integral_mul_le hU cont value far hη, large,
      Nat.cofinite_eq_atTop ▸ bad.eventually_cofinite_notMem] with p le large good prime
    refine (le prime).trans (add_le_add_left ?_ _)
    rcases eq_or_ne (a p) 0 with zero | ne
    · simp [zero]
    have near := rare p ⟨sub ⟨prime, good, fun φ hφ => by
      obtain ⟨mem, lt⟩ : φ ∈ U.toSubgroup ∧ dist (vec p φ) one < ε := by simpa [← value p φ hφ, Φ] using ne
      exact ⟨mem, fun τ hτ => (dist_eq_norm _ _).ge.trans ((dist_le_pi_dist (vec p φ) one ⟨τ, hτ⟩).trans lt.le)⟩⟩, large⟩
    have := isProbabilityMeasure_frobenius V prime
    have mean := integral_le_of_rare (μ := V.law p) far (η := -c) (C := Metric.diam (Set.univ : Set K)) fun k => by
      linarith [Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ k) (Set.mem_univ 1)]
    rw [show {k : K | -c < dist k 1 - 2 * c} = (Metric.closedBall 1 c)ᶜ by ext; simp [-neg_lt_sub_iff_lt_add]; grind] at mean
    exact mul_nonpos_of_nonneg_of_nonpos (nonneg _) (by linarith)
  have := Fine.le_of_keeps_density (μ := volume) density (fun _ => nonneg _)
    (by simpa [Φ, one, fun τ : list => R.one τ τ.2]) far (ε := 0) (c := 2 * c) (by simpa using key) (κ := κ)
    (fun k => by simp only [map_mul, galois U hU, one_mul, fun τ : list => R.apply_mul_eq h τ.2 (eq τ τ.2)]) fun k => by
      have := dist_mul_right κ 1 k
      rw [one_mul] at this
      linarith [dist_triangle_right (κ * k) k 1]
  linarith

theorem separates_all {p : ℕ} (prime : p.Prime) (good : p ∉ bad) : V.Separates G p {1}ᶜ := by
  intro η pos
  obtain ⟨e, he, sep⟩ := R.separates_galois p prime good _ (half_pos pos)
  obtain ⟨e', he', sep'⟩ := R.separates p prime good _ (half_pos pos)
  refine ⟨fun u => e u ⊓ e' u, fun u => ⟨⟨le_inf (he u).1.1 (he' u).1.1, inf_le_left.trans (he u).1.2⟩, ?_⟩, fun k ne => ?_⟩
  · linarith [size_sup_add_size_inf (e u) (e' u), (he u).2, (he' u).2, size_mono (sup_le (he u).1.2 (he' u).1.2), P.size_eq prime]
  by_cases! galois : ∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → π U k = 1
  · obtain ⟨y, hy, c, hc, le⟩ := sep' k ⟨galois, by
      by_contra! eq
      exact ne (inv_eq_one.1 (R.eq_one h (fun U hU => by simp [galois U hU]) eq))⟩
    exact ⟨y, hy, c, hc, fun u t ht d hd => le u t ht d ⟨hd.1, hd.2.trans inf_le_right⟩⟩
  · obtain ⟨y, hy, c, hc, le⟩ := sep k galois
    exact ⟨y, hy, c, hc, fun u t ht d hd => le u t ht d ⟨hd.1, hd.2.trans inf_le_left⟩⟩

end ReadsList

end FontaineMazurTheory.Character
