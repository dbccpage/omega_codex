import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.Congruence
import Gln.GaussianModel.Foundations.Theta.Main

noncomputable section
namespace GaussianFoundations.Motives.Fields
open Finset NumberField Filter Topology GaussianFoundations.Theta
open Ideles (Place pnorm)
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {X : Line 𝓜} {p m M D : ℕ} {𝔭 : Place K} {α ε h : ℝ}

theorem conjLine_conjLine (F g) (X : Line 𝓜) : conjLine F (conjLine g X) = conjLine (F * g) X := Line.ext (Finset.map_map ..) rfl
theorem card_conjLine (g) (X : Line 𝓜) : #(conjLine g X).pts = #X.pts := card_map _
theorem zero_mem_conjLine (h : 0 ∈ X.unmarkedPoints) (g) : 0 ∈ (conjLine g X).unmarkedPoints := by simpa using h

theorem IsFrob.le_pnorm {F} (h : IsFrob p 𝔭 F) (prime : p.Prime) : p ≤ pnorm 𝔭 := not_lt.1 fun l => by
  obtain ⟨u, v, e⟩ := (Nat.coprime_of_lt_prime (mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot) l prime).cast (R := 𝓞 K)
  exact 𝔭.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h.mem) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)))

theorem isFrob_pnorm (𝔭 : Place K) : IsFrob (pnorm 𝔭) 𝔭 1 := ⟨Ideal.absNorm_mem _, fun x => by
  let := Ideal.Quotient.field 𝔭.asIdeal
  have := Fintype.ofFinite (𝓞 K ⧸ 𝔭.asIdeal)
  rw [← Ideal.Quotient.eq, one_smul, map_pow, pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, FiniteField.pow_card]⟩

section
open Jet

theorem sols_anti (l : m ≤ M) {f} (h : f ∈ sols X M) : f ∈ sols X m := by
  simp only [mem_sols, obeys_iff_jet (X.off _) one_ne_zero] at h ⊢; exact fun b k e => h b k (e.trans_le l)

theorem step_anti (l : m ≤ M) (a D) : X.step M a D ≤ X.step m a D := fun _ h => mem_step.2 ((mem_step.1 h).imp fun _ => .imp_left (sols_anti l))

theorem step_le_thick (r : 0 ∈ X.unmarkedPoints) (m k D) : X.step m 0 D ≤ X.step (m + k) 0 ((k + 1) * #X.pts + D) := fun v h => by
  obtain ⟨f, s, d, e⟩ := mem_step.1 h
  obtain ⟨U, -, u⟩ := exists_inv (isCoprime_van (notMem_erase 0 X.pts) k) 1
  have := ((Reach.refl 0 (van (X.pts.erase 0) k • f)).smul U).mem_step (m := m + k) (D := D + 1 + k * #(X.pts.erase 0)) (E := (k + 1) * #X.pts + D) r
    (mem_sols.2 fun b => ?_) (van_below.2 (by simpa)) one_pos (by grw [card_erase_le]; linarith)
  · have z := ((sub_mult_iff one_ne_zero).1 (inv_smul_sub u f) 0 one_pos).trans e
    rw [aff_id] at z; rwa [z] at this
  by_cases z : X.mark b = ⊤; simp [z]
  obtain ⟨x, hx, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (mem_sols.1 s b)
  rw [smul_add, LinearMap.lsmul_apply, smul_smul]
  refine Submodule.add_mem_sup (Submodule.smul_mem _ _ hx) (mult_of_dvd ?_ _)
  rw [add_comm, pow_add]
  exact mul_dvd_mul_right (dvd_prod_of_mem (a := b) (fun b : K => T b ^ k) (mem_erase.2 ⟨fun e => z (e ▸ (X.mem_unmarkedPoints.1 r).2), not_imp_comm.1 X.mark_eq_top z⟩)) _

end

theorem rk_sections_le (X : Line 𝓜) (m) {D D' t : ℕ} (l : D ≤ D' + t) : rk (X.sections m D) ≤ rk (X.sections m D') + t := by
  simpa using Differ.rk_sections_le (X := X) (X' := X) (E := ∅) (by simp [Differ]) m l

theorem rk_le_thick (r : 0 ∈ X.unmarkedPoints) (m k D) : rk (X.sections m D) ≤ rk (X.sections (m + k) D) + (k + 1) * #X.pts := by
  refine le_trans ?_ ((rk_sections_le X (m + k) (add_comm ((k + 1) * #X.pts) D).le).trans (by simp))
  simp only [← Lines.sum_rk_step X _ _ (X.mem_unmarkedPoints.1 r).2, sum_range_add]
  exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => rk_nonneg _) (sum_le_sum fun _ _ => rk_mono (step_le_thick r ..))

def val (X : Line 𝓜) (m : ℕ) (α : ℝ) : L.Sub Unit := X.step m 0 ⌊α * m⌋₊

theorem val_mono (X : Line 𝓜) (m) : Monotone (val X m) := fun _ _ _ => Lines.step_mono X m 0 (by gcongr)
theorem le_val (l : D ≤ α * m) : X.step m 0 D ≤ val X m α := Lines.step_mono X m 0 (Nat.le_floor l)

def count (X : Line 𝓜) (α : ℝ) (m : ℕ) : ℝ := (𝔼 g, rk ((conjLine g X).sections m ⌈α * m⌉₊)) / m

theorem count_nonneg : 0 ≤ count X α m := div_nonneg (expect_nonneg fun _ _ => rk_nonneg _) m.cast_nonneg

theorem count_le (a : 0 ≤ α) (m0 : 0 < m) (l : m ≤ M) : count X α M ≤ count X α m + α * (M / m - 1) + 1 / m := by
  have : (0 : ℝ) ≤ M - m := by simpa
  have H g : rk ((conjLine g X).sections M ⌈α * M⌉₊) ≤ rk ((conjLine g X).sections m ⌈α * m⌉₊) + (α * (M - m) + 1) := by
    grw [← Nat.ceil_lt_add_one (by positivity), ← rk_sections_le _ m (D := ⌈α * M⌉₊) (le_of_eq_of_le (by ring_nf) (Nat.ceil_add_le ..))]
    exact rk_mono fun x h => Jet.mem_sections.2 (sols_anti l (Jet.mem_sections.1 h))
  refine (div_le_div_of_nonneg_left (expect_nonneg fun _ _ => rk_nonneg _) (Nat.cast_pos.2 m0) (Nat.cast_le.2 l)).trans ?_
  grw [expect_le_expect fun g _ => H g, expect_add_distrib, Fintype.expect_const, count]; apply le_of_eq; field

variable [Reductions L]

theorem eventually_frobenius (r : 0 ∈ X.unmarkedPoints) (h0 : 0 < h) (l : h * #X.pts < ε) (a : 0 ≤ α) : ∀ᶠ x in atTop ×ˢ atTop, let (p, m) := x
    p.Prime → ∀ 𝔭 F, IsFrob p 𝔭 F → ∀ E j : ℕ, E + j * #X.pts < α * (m : ℕ) →
      j * exc (red ((h * m * Real.log p) • 𝓜.div (some 𝔭)) ((conjLine F X).step m 0 E)) (red _ (X.step (p * m) 0 (p * (⌈α * m⌉₊ + 2 * j * #X.pts)))) +
        rk (X.sections (p * m) ⌈α * (p * m : ℕ)⌉₊) / p ≤ rk ((conjLine F X).sections m ⌈α * m⌉₊) + ε * m := by
  choose C C0 low using fun F => exists_ht_jetMat 𝓜 (conjLine F X).pts
  obtain ⟨δ, d0, rfl⟩ : ∃ δ > 0, h * #X.pts + 3 * δ = ε := ⟨(ε - h * #X.pts) / 3, by linarith, by ring⟩
  have log := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (((X.pts.eventually_all.2 fun b _ => eventually_fermat b).and (eventually_all.2 fun F =>
    (log.const_div_atTop (C F * (α + 1) ^ 2 / h)).eventually_le_const d0)).prod_mk ((eventually_gt_atTop 0).and
      ((tendsto_natCast_atTop_atTop.const_mul_atTop d0).eventually_ge_atTop (2 * #X.pts : ℝ)))).mono ?_
  rintro ⟨p, m⟩ ⟨⟨fermat, small⟩, m0, thick⟩ prime 𝔭 F frob E j d
  dsimp only [Function.comp] at *
  have p0 := prime.pos
  have lp : 0 < Real.log p := Real.log_pos (mod_cast prime.one_lt)
  have H := frobenius (X := X) (X' := conjLine F X) (Δ := h * m * Real.log p) (k := ⌈h * m⌉₊) (E := E) (j := j) (D := ⌈α * m⌉₊)
    (forall_mem_map.2 fun b k => ⟨b, by simp, fermat b k prime 𝔭 F frob⟩) r (zero_mem_conjLine r F) p0 (by positivity)
    (by gcongr; exacts [Nat.le_ceil _, frob.le_pnorm prime]) (by rw [card_conjLine, Nat.lt_ceil]; exact_mod_cast d) m
  have e : ht (plot 𝓜 (jetMat (conjLine F X).pts m ⌈α * m⌉₊)) / (h * m * Real.log p) ≤ δ * m := by
    have := C0 F
    grw [low, show ⌈α * m⌉₊ ≤ (α + 1) * m by grw [Nat.ceil_lt_add_one (by positivity), add_one_mul, ← Nat.one_le_cast.2 m0 |> add_le_add_right <| α * m], ← small F]
    apply le_of_eq; field
  have t := rk_le_thick r (p * m) (p * ⌈h * m⌉₊) (p * ⌈α * m⌉₊)
  have u := rk_sections_le X (p * m) (D := ⌈α * (p * m : ℕ)⌉₊) (D' := p * ⌈α * m⌉₊) (t := 0)
    (Nat.ceil_le.2 (by push_cast; grw [← Nat.le_ceil]; linarith))
  have k : ((p * ⌈h * m⌉₊ : ℕ) + 1 : ℝ) * #X.pts ≤ p * (h * m * #X.pts + δ * m) := by
    grw [← thick, Nat.cast_mul, Nat.one_le_cast.2 p0, Nat.ceil_lt_add_one (by positivity)]; linarith
  grw [e, excess_mono₃ le_rfl ((red _).mono (step_anti (X := X) (Nat.mul_le_mul_left p (m.le_add_right ⌈h * m⌉₊)) 0 _)) |>.ge] at H
  rw [← mul_add] at t; rw [Nat.cast_zero] at u
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith

theorem mean_frobenius (r : 0 ∈ X.unmarkedPoints) (h0 : 0 < h) (l : h * #X.pts < ε) (a : 0 ≤ α) : ∀ᶠ x in atTop ×ˢ atTop, let (p, m) := x
    p.Prime → ∀ 𝔭 F, IsFrob p 𝔭 F → ∀ E j : ℕ, E + j * #X.pts < α * (m : ℕ) →
      j * 𝔼 g, exc (red ((h * m * Real.log p) • 𝓜.div (some 𝔭)) ((conjLine (F * g) X).step m 0 E))
        (red _ ((conjLine g X).step (p * m) 0 (p * (⌈α * m⌉₊ + 2 * j * #X.pts)))) ≤ m * (count X α m - count X α (p * m) + ε) := by
  filter_upwards [eventually_all.2 fun g => eventually_frobenius (zero_mem_conjLine r g) h0 (card_conjLine g X ▸ l) a, (eventually_gt_atTop 0).prod_inr _]
  rintro ⟨p, m⟩ H (m0 : 0 < m) prime 𝔭 F frob E j d
  simp only [card_conjLine, conjLine_conjLine] at H
  replace H := expect_le_expect (s := univ) fun g _ => H g prime 𝔭 F frob E j d
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, ← expect_div, ← le_sub_iff_add_le,
    Fintype.expect_equiv (.mulLeft F) (fun g => rk ((conjLine (F * g) X).sections m _)) (fun g => rk ((conjLine g X).sections m _)) fun _ => rfl] at H
  have := prime.pos
  refine H.trans_eq ?_
  simp only [count, Nat.cast_mul]; field

theorem count_le_count (r : 0 ∈ X.unmarkedPoints) (a : 0 < α) (e : 0 < ε) : ∀ᶠ m in atTop, ∀ᶠ M in atTop, count X α M ≤ count X α m + 3 * ε := by
  obtain ⟨h, h0, l⟩ := exists_pos_mul_lt e #X.pts
  obtain ⟨δ, d0, ed⟩ : ∃ δ > 0, α * (Real.exp δ - 1) = ε :=
    ⟨Real.log (ε / α + 1), Real.log_pos (by simp [*]), by rw [Real.exp_log (by positivity)]; field⟩
  obtain ⟨η, e0, le⟩ := exists_pos_mul_lt d0 (δ + 1)
  filter_upwards [(eventually_swap_iff.1 (mean_frobenius r h0 (mul_comm _ h ▸ l) a.le)).curry, eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_le_const e] with m H m0 small
  obtain ⟨p₀, H⟩ := eventually_atTop.1 H
  have lim := tendsto_atTop_add_const_right _ (-(Real.log m + δ)) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually
    ((PrimeFacts.mertens (K := K) η e0).and (Real.tendsto_exp_atTop.eventually_ge_atTop (p₀ : ℝ))), eventually_gt_atTop 0]
  rintro M ⟨mass, big⟩ M0
  dsimp only [Function.comp] at mass big
  generalize et : Real.log M + -(Real.log m + δ) = t at *
  obtain ⟨⟨v, prime⟩, lo, hi⟩ : {v : Ideles.DegOne K | Real.log (pnorm v.1) ∈ Set.Ioc t (t + δ)}.Nonempty := Set.nonempty_iff_ne_empty.2 fun z => by
    have := (abs_le.1 (mass (t + δ) (by linarith))).1
    rw [z, primeMass, finsum_mem_empty] at this; linarith
  have p0 := prime.pos
  dsimp only at lo hi
  have := H (pnorm v) (mod_cast big.trans ((Real.le_log_iff_exp_le (by positivity)).1 lo.le)) prime v 1 (isFrob_pnorm v) 0 0 (by simp [*])
  rw [Nat.cast_zero, zero_mul, mul_nonneg_iff_of_pos_left (by simpa)] at this
  have log : Real.log (pnorm v * m : ℕ) = Real.log (pnorm v) + Real.log m := by rw [Nat.cast_mul, Real.log_mul] <;> positivity
  have near : M / (pnorm v * m : ℕ) ≤ Real.exp δ := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity)]; linarith
  grw [count_le a.le (Nat.mul_pos p0 m0) (Nat.cast_le.1 ((Real.log_le_log_iff (by positivity) (by positivity)).1 (by linarith))), near,
    show 1 / (pnorm v * m : ℕ) ≤ (1 / m : ℝ) by gcongr; exact Nat.le_mul_of_pos_left _ p0]
  dsimp at this; linarith

theorem cauchySeq_count (r : 0 ∈ X.unmarkedPoints) (a : 0 < α) : CauchySeq (count X α) := by
  have b : IsBoundedUnder (· ≤ ·) atTop (count X α) := ⟨_, (count_le_count r a one_pos).exists.choose_spec⟩
  refine Tendsto.cauchySeq (x := limsup (count X α) atTop) (tendsto_order.2 ⟨fun c l => ?_, fun c l => eventually_lt_of_limsup_lt l b⟩)
  filter_upwards [count_le_count r a (div_pos (sub_pos.2 l) four_pos)] with m H
  linarith [limsup_le_of_le (isCoboundedUnder_le_of_le _ fun _ => count_nonneg) H]

theorem exists_congruent (r : 0 ∈ X.unmarkedPoints) (e : 0 < ε) : ∃ h > 0, ∀ᶠ p : ℕ in atTop, ∀ᶠ m : ℕ in atTop, p.Prime → ∀ 𝔭 F, IsFrob p 𝔭 F → ∀ g,
    ∀ a ∈ Set.Icc (0 : ℝ) #X.pts, exc (red ((h * m * Real.log p) • 𝓜.div (some 𝔭)) (val (conjLine (F * g) X) m a))
      (red _ (val (conjLine g X) (p * m) (a + ε))) ≤ ε := by
  obtain ⟨η, e0, ee⟩ : ∃ η > 0, (3 * #X.pts + 3) * η = ε := ⟨ε / (3 * #X.pts + 3), by positivity, by field⟩
  obtain ⟨δ, d0, ed⟩ : ∃ δ > 0, 4 * δ = η * (ε / Fintype.card (K ≃ₐ[ℚ] K)) := ⟨η * (ε / Fintype.card (K ≃ₐ[ℚ] K)) / 4, by positivity, by ring⟩
  obtain ⟨h, h0, l⟩ := exists_pos_mul_lt d0 #X.pts
  have pos (i : ℕ) : 0 < (i + #X.pts + 1) * η := by positivity
  refine ⟨h, h0, ((Iic ⌈#X.pts / η⌉₊).eventually_all.2 fun i _ => mean_frobenius r h0 (mul_comm _ h ▸ l) (pos i).le).curry.mono fun p H => ?_⟩
  choose N near using fun i => Metric.cauchySeq_iff.1 (cauchySeq_count r (pos i)) δ d0
  filter_upwards [H, (Iic ⌈#X.pts / η⌉₊).eventually_all.2 fun i _ => eventually_ge_atTop (N i),
    (tendsto_natCast_atTop_atTop.const_mul_atTop e0).eventually_ge_atTop 2] with m H big thick prime 𝔭 F frob g a ⟨a0, a1⟩
  have i : ⌈a / η⌉₊ ∈ Iic ⌈#X.pts / η⌉₊ := mem_Iic.2 (by gcongr)
  have lo := (div_le_iff₀ e0).1 (Nat.le_ceil (a / η))
  have hi : ⌈a / η⌉₊ * η ≤ a + η := by grw [Nat.ceil_lt_add_one (by positivity)]; apply le_of_eq; field
  replace H := H _ i prime 𝔭 F frob ⌊a * m⌋₊ ⌊η * m⌋₊ (by
    grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity), add_mul, add_mul _ _ η, ← lo]; linarith)
  replace near := (abs_lt.1 (near _ m (big _ i) (p * m) ((big _ i).trans (Nat.le_mul_of_pos_left _ prime.pos)))).2
  rw [Fintype.expect_eq_sum_div_card] at H
  grw [near.le, ← single_le_sum (fun _ _ => exc_nonneg ..) (mem_univ g)] at H
  refine (excess_mono₃ le_rfl ((red _).mono (le_val (D := p * (⌈(⌈a / η⌉₊ + #X.pts + 1) * η * m⌉₊ + 2 * ⌊η * m⌋₊ * #X.pts)) ?_))).trans ?_
  · push_cast
    grw [Nat.ceil_lt_add_one (a := _ * (m : ℝ)) (by positivity), Nat.floor_le (by positivity), add_mul _ _ η, add_mul _ _ η, hi, ← ee, mul_left_comm _ (p : ℝ)]
    gcongr _ * ?_; linarith
  have j : η * m / 2 ≤ ⌊η * m⌋₊ := by linarith [Nat.lt_floor_add_one (η * m)]
  refine (div_le_div_iff_of_pos_right (c := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)) (by positivity)).1 (le_of_mul_le_mul_left (H.trans ?_) (by linarith))
  grw [← j]; linear_combination (m / 2 : ℝ) * ed

end GaussianFoundations.Motives.Fields
