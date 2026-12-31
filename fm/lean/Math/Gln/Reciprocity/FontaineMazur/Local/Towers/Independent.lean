import Gln.Reciprocity.FontaineMazur.Character.Cover.PositiveDensity

noncomputable section

open Filter Topology Finset FontaineMazurTheory.Primes FontaineMazurTheory.Character
open scoped ComplexConjugate Classical

namespace FontaineMazurTheory.Local.Independent

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  (σ : PadicAlgCl ℓ →+* ℂ) (M : OpenNormalSubgroup Gal(Ω/ℚ))

section

variable {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem exists_isArithmetic (h : IsArithmetic bad ⊤ w τ) :
    ∃ (bad' : Finset ℕ) (n : ℕ), n ≠ 0 ∧ IsArithmetic bad' ⊤ w ((n : PadicAlgCl ℓ) • res M.toSubgroup τ) := by
  obtain ⟨bad', inertia, sub⟩ := ((eventually_inertiaOutside_le M.isOpen).and (eventually_ge_atTop bad)).exists
  let := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ M.toSubgroup)
  refine ⟨bad', Fintype.card (Gal(Ω/ℚ) ⧸ M.toSubgroup), Fintype.card_ne_zero, ?_⟩
  convert ((h.mono sub).restrict le_top M.isOpen inertia).induce
  have this x g : res M.toSubgroup τ (x⁻¹ * g * x) = res M.toSubgroup τ g :=
    if_congr (by rw [SetLike.mem_coe, M.isNormal'.mem_comm_iff, mul_inv_cancel_left]; rfl) (h.isTrace.conj x trivial g) rfl
  ext g
  simp [ind, this, finsum_eq_sum_of_fintype]

theorem hasMean_of_smul {n : ℕ} (ne : n ≠ 0) {m : ℂ} (h : HasMean (normalTrace σ w ((n : PadicAlgCl ℓ) • τ)) (n * m)) :
    HasMean (normalTrace σ w τ) m := by
  convert h.mul_const (n : ℂ)⁻¹ using 1
  · ext p; simp [normalTrace]; field_simp
  · field_simp

theorem exists_orthogonal (ramified : ¬inertiaOutside Ω bad ≤ M.toSubgroup) : ∃ e : ℕ → ℝ, (∀ p, -1 ≤ e p) ∧
    (∀ p, frob Ω p ∈ M → 1 ≤ e p) ∧
    ∀ w (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ), IsArithmetic bad ⊤ w τ → HasMean (fun p => e p * normalTrace σ w τ p) 0 := by
  let I := (inertiaOutside Ω bad).map (QuotientGroup.mk' M.toSubgroup)
  let := Fintype.ofFinite I
  have two : (2 : ℝ) ≤ Fintype.card I := by
    have := I.nontrivial_iff_ne_bot.2 fun h => ramified (by simpa using (Subgroup.map_eq_bot_iff _).1 h)
    exact_mod_cast Fintype.one_lt_card (α := I)
  let M' : OpenNormalSubgroup Gal(Ω/ℚ) := ⟨⟨I.comap (QuotientGroup.mk' M.toSubgroup), Subgroup.isOpen_mono
    ((QuotientGroup.ker_mk' _).ge.trans (Subgroup.ker_le_comap ..)) M.isOpen⟩, Subgroup.normal_comap _⟩
  refine ⟨fun p => (if frob Ω p ∈ M then (Fintype.card I : ℝ) else 0) - if frob Ω p ∈ M' then 1 else 0, by grind, by grind, fun w τ h => ?_⟩
  suffices ∃ m, HasMean (normalTrace σ w (res M.toSubgroup τ)) m ∧ HasMean (normalTrace σ w (res M'.toSubgroup τ)) (Fintype.card I * m) by
    obtain ⟨m, a, b⟩ := this
    have e (N : OpenNormalSubgroup Gal(Ω/ℚ)) g : res N.toSubgroup τ g = if g ∈ N then τ g else 0 := rfl
    convert (a.mul_const (Fintype.card I)).add (b.mul_const (-1)) using 1
    · ext p; simp only [normalTrace, e]; split_ifs <;> simp <;> ring
    · ring
  obtain ⟨β, rfl | rfl⟩ := w.even_or_odd'
  swap
  · have (N : OpenNormalSubgroup Gal(Ω/ℚ)) : HasMean (normalTrace σ (2 * β + 1) (res N.toSubgroup τ)) 0 :=
      have ⟨_, n, ne, ar⟩ := exists_isArithmetic N h
      hasMean_of_smul σ ne (by simpa using ar.hasMean_odd (odd_two_mul_add_one β) σ)
    exact ⟨0, this M, by simpa using this M'⟩
  obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
  let t g := τ g * (χ ^ β) g⁻¹
  have mean (N : OpenNormalSubgroup Gal(Ω/ℚ)) {m} (avg : HasAverage (res N.toSubgroup t) m) :
      HasMean (normalTrace σ (2 * β) (res N.toSubgroup τ)) (σ m) := by
    obtain ⟨_, n, ne, ar⟩ := exists_isArithmetic N h
    refine hasMean_of_smul σ ne ?_
    rw [← map_natCast σ n, ← map_mul]
    refine ar.hasMean_even hχ σ ?_
    convert avg.smul n using 2 with g
    simp only [Pi.smul_apply, smul_eq_mul, res, Set.indicator_apply, t]; split_ifs <;> ring
  have tr : IsTrace M.toSubgroup (res M.toSubgroup t) := by
    obtain ⟨n, ρ, e⟩ := h.isTrace.exists_rep
    let ρ' := ρ.comp (Subgroup.inclusion (le_top (a := M.toSubgroup)))
    refine ⟨fun g m => Set.indicator_of_notMem m _, n, ⟨⟨fun g => (χ ^ β) g.1⁻¹ • ρ' g, by simp⟩, fun a b => by simp [smul_smul, mul_pow]⟩, fun g => ?_⟩
    refine (Set.indicator_of_mem g.2 _).trans ((mul_comm ..).trans (.trans ?_ (Matrix.trace_smul ..).symm))
    exact congrArg (_ * ·) (e ⟨g, trivial⟩)
  have : M.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨m, avg⟩ := tr.exists_average
  refine ⟨_, mean M avg, ?_⟩
  choose x mem image using fun c : I => Subgroup.mem_map.1 c.2
  rw [← map_natCast σ, ← map_mul]
  refine mean M' ?_
  convert HasAverage.sum (fun c => avg.translate 1 (x c)⁻¹) univ using 1
  swap; · simp
  ext g
  have each (c : I) : res M.toSubgroup t (1 * g * (x c)⁻¹) = if QuotientGroup.mk' _ g = c.1 then t g else 0 := by
    refine if_congr ?_ ?_ rfl
    · rw [← image, one_mul, SetLike.mem_coe, ← QuotientGroup.eq_one_iff]; exact mul_inv_eq_one (a := QuotientGroup.mk' M.toSubgroup g) (b := QuotientGroup.mk' M.toSubgroup (x c))
    · have := (hχ.isArithmetic.mono (singleton_subset_iff.2 h.ell_mem)).unramified _ (mem c) 1
      rw [one_mul, map_one] at this
      simp [t, h.unramified _ (inv_mem (mem c)), this]
  simp only [Finset.sum_apply, each]
  by_cases m : QuotientGroup.mk' _ g ∈ I
  · rw [Fintype.sum_eq_single ⟨_, m⟩ fun c ne => if_neg fun e => ne (Subtype.ext e.symm), if_pos rfl]
    exact if_pos m
  · exact Eq.trans (if_neg m) (sum_eq_zero fun (c : I) _ => if_neg fun (e : QuotientGroup.mk' M.toSubgroup g = c.1) => m (e ▸ c.2)).symm

theorem exists_norm_sq_le {H} (h : IsArithmetic bad H w τ) : ∃ C > (0 : ℝ), ∀ p φ, IsGoodFrobenius bad p φ →
    ‖σ (τ φ) / (√p : ℝ) ^ w - σ (τ 1)‖ ^ 2 ≤ C * (σ (ind H τ 1) - normalTrace σ w (ind H τ) p).re := by
  have := h.finiteIndex
  obtain ⟨r, rank, -⟩ := h.isTrace.exists_rank
  obtain ⟨d, x, hx⟩ := exists_isTransversal (le_top (a := H))
  refine ⟨2 * r + 1, by positivity, fun p φ hφ => ?_⟩
  let z i := σ (τ ((x i)⁻¹ * φ * x i)) / (√p : ℝ) ^ w
  have key i : ‖z i - r‖ ^ 2 ≤ (2 * r + 1) * (r - z i).re := by
    have le : ‖z i‖ ≤ r := h.norm_div_le σ (hφ.conj (x i)) rank
    have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
    have re := (Complex.re_le_norm _).trans le
    generalize z i = y at sq re
    simp [Complex.sq_norm, Complex.normSq_apply] at sq ⊢
    linarith
  have eq : σ (ind H τ 1) - normalTrace σ w (ind H τ) p = ∑ i, (r - z i) := by
    simp [z, h.induce.normalTrace_eq σ hφ, hx.ind_eq h.isTrace.conj, sum_div, rank]
  obtain ⟨i, hi, -⟩ := hx.existsUnique 1 trivial
  rw [eq, Complex.re_sum, mul_sum, rank, map_natCast, ← h.isTrace.conj (x i) (by simpa using hi) φ]
  exact (key i).trans (single_le_sum (fun i _ => (sq_nonneg _).trans (key i)) (mem_univ i))

end

theorem inertiaOutside_le {ι : Type} [Fintype ι] {H : ι → Subgroup Gal(Ω/ℚ)} {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (ell : ℓ ∈ bad) (h : ∀ a, IsArithmetic bad (H a) (w a) (τ a)) {ε : ℝ} (pos : 0 < ε) {p₀ : ℕ}
    (split : ∀ p ≥ p₀, p.Prime → p ∉ bad →
      (∀ φ, IsGoodFrobenius bad p φ → ∀ a, ‖σ (τ a φ) / (√p : ℝ) ^ w a - σ (τ a 1)‖ ≤ ε) → frob Ω p ∈ M) :
    inertiaOutside Ω bad ≤ M.toSubgroup := by
  by_contra ramified
  obtain ⟨e, ge, one_le, orth⟩ := exists_orthogonal σ M ramified
  obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
  choose C C0 control using fun a => exists_norm_sq_le σ (h a)
  choose r rank _ using fun a => (h a).induce.isTrace.exists_rank
  let z a := normalTrace σ (w a) (ind (H a) (τ a))
  let R : ℝ := 2 + ∑ a, (r a : ℝ)
  let F p := R + ∑ a, (z a p).re
  have power (n : ℕ) : ∀ w (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ), IsArithmetic bad ⊤ w τ →
      HasMean (fun p => F p ^ n * e p * normalTrace σ w τ p) 0 := by
    induction n with
    | zero => simpa using orth
    | succ n ih =>
      intro w' τ' ar
      have := ((ih _ _ ar).mul_const R).add (.sum (fun a =>
        ((ih _ _ (ar.mul (h a).induce)).add (ih _ _ (ar.mul ((h a).induce.dual hχ)))).mul_const 2⁻¹) univ)
      simp only [zero_mul, add_zero, sum_const_zero] at this
      refine this.congr bad fun p good hp => ?_
      have eq : (F p : ℂ) = R + ∑ a, (z a p + conj (z a p)) / 2 := by simp only [F, ← Complex.re_eq_add_conj]; push_cast; rfl
      rw [show (F p : ℂ) ^ (n + 1) * e p * normalTrace σ w' τ' p = F p ^ n * e p * normalTrace σ w' τ' p * F p by ring]
      generalize (F p : ℂ) ^ n = y
      rw [eq, mul_add, mul_sum]
      congr! 2 with a
      simp only [z, normalTrace, Pi.mul_apply, map_mul σ (τ' _), (h a).induce.map_dual hχ σ (good_frob good hp), map_div₀, map_pow,
        Complex.conj_ofReal]
      ring
  obtain ⟨η, ⟨η0, η1⟩, small⟩ : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ a, C a * η ≤ ε ^ 2 :=
    (Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds (eventually_all.2 fun a =>
      ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).eventually_le_const (by positivity)))).exists
  obtain ⟨δ, δ0, δη⟩ := exists_pos_mul_lt (half_pos η0) (Fintype.card ι)
  obtain ⟨u, m, m0, mean, minor⟩ := exists_minorant ell (fun a => (h a).induce) σ δ0
  let B := R + ∑ a, (r a : ℝ)
  have two : 2 ≤ B := by simp only [B, R, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have den : 0 < B - η / 2 := by linarith
  obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one m0 ((div_lt_one den).2 (show B - η < _ by linarith))
  have total : HasMean (fun p => (u p - (F p / (B - η / 2)) ^ n * e p - ((B - η) / (B - η / 2)) ^ n : ℝ))
      (m - ((B - η) / (B - η / 2)) ^ n : ℝ) := by
    convert (mean.add ((power n _ _ (isArithmetic_trivial ell)).mul_const (-((B - η / 2 : ℂ) ^ n)⁻¹))).add
      (.const (-((B - η) / (B - η / 2)) ^ n)) using 1
    · ext p; simp [normalTrace, div_pow]; ring
    · push_cast; ring
  refine (total.share (P := fun _ => False) (sub_pos.2 lt) (bad ∪ range p₀) (fun p out hp => ?_) one_lt_two).exists.elim fun X k => ?_
  swap
  · have := sub_pos.2 lt
    rw [filter_false, sum_empty] at k; exact k.not_gt (by positivity)
  obtain ⟨good, large⟩ : p ∉ bad ∧ p₀ ≤ p := by simpa using out
  have hφ := good_frob (Ω := Ω) good hp
  have bound a := abs_le.1 ((Complex.abs_re_le_norm (z a p)).trans ((h a).induce.norm_div_le σ hφ (rank a)))
  have F0 : 0 ≤ F p := by
    simp only [F, R, add_assoc, ← sum_add_distrib]
    exact add_nonneg zero_le_two (sum_nonneg fun a _ => by linarith [(bound a).1])
  have gap : B - F p = ∑ a, (r a - (z a p).re) := by simp [B, F]
  have near (k : 0 < u p) : B - η / 2 ≤ F p := by
    have := sum_le_card_nsmul univ (fun a => r a - (z a p).re) δ fun a _ => by
      have := (minor p _ hφ).2 k a
      rw [norm_sub_rev, rank, map_natCast] at this
      exact (Complex.re_le_norm _).trans this
    rw [← gap, card_univ, nsmul_eq_mul] at this
    linarith
  have a0 : 0 ≤ (F p / (B - η / 2)) ^ n := by positivity
  rw [if_neg id]
  rcases le_total (F p) (B - η) with k | k
  · have : (F p / (B - η / 2)) ^ n ≤ ((B - η) / (B - η / 2)) ^ n := by gcongr
    have : u p ≤ 0 := not_lt.1 fun l => by linarith [near l]
    nlinarith [ge p]
  have e1 := one_le p <| split p large hp good fun φ hφ a => le_of_sq_le_sq ((control a p φ hφ).trans <| le_trans
    (mul_le_mul_of_nonneg_left (by
      rw [rank, map_natCast]
      exact (single_le_sum (fun a _ => sub_nonneg.2 (bound a).2) (mem_univ a)).trans (by linarith)) (C0 a).le) (small a)) pos.le
  have : u p ≤ (F p / (B - η / 2)) ^ n := (le_or_gt (u p) 0).elim (·.trans a0) fun l =>
    (minor p _ hφ).1.trans (one_le_pow₀ ((one_le_div den).2 (near l)))
  have : 0 ≤ ((B - η) / (B - η / 2)) ^ n := pow_nonneg (div_nonneg (by linarith) den.le) n
  nlinarith

theorem inertiaOutside_le_of_nearOne {Q : Type} [Group Q] {q : Gal(Ω/ℚ) →* Q} {w} {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)}
    (h : IsList bad q w list) (split : ∀ᶠ p in nearOne σ bad w list ⊓ atTop, p.Prime → frob Ω p ∈ M) :
    inertiaOutside Ω bad ≤ M.toSubgroup := by
  obtain ⟨s, ⟨U, le, ε, pos, sub⟩, t, large, split⟩ := eventually_inf.1 split
  obtain ⟨p₀, large⟩ := mem_atTop_sets.1 large
  have := h.finite.fintype
  choose H _ ar _ using fun τ : list => h.member τ τ.2
  refine inertiaOutside_le σ M (ι := Option list) (H := (Option.elim · U.toSubgroup H)) (w := (Option.elim · 0 (w ·.1)))
    (τ := (Option.elim · (res U.toSubgroup 1) (·.1))) h.ell_mem
    (Option.rec ((isArithmetic_trivial h.ell_mem).restrict le_top U.isOpen le) ar) (lt_min pos one_half_pos) (p₀ := p₀)
    fun p ge hp good near => split p ⟨sub ⟨hp, good, fun φ hφ => ⟨?_, fun τ m => (near φ hφ (some ⟨τ, m⟩)).trans inf_le_left⟩⟩, large p ge⟩ hp
  by_contra out
  have := (near φ hφ none).trans inf_le_right
  simp only [Option.elim, res] at this
  rw [Set.indicator_of_notMem out, Set.indicator_of_mem U.toSubgroup.one_mem] at this
  norm_num at this

end FontaineMazurTheory.Local.Independent
