import Gln.Motives.AbelianVarieties.Shtukas.Scaling.NeutralValueFlag
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.GraphMarks
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Decomposition
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Finset
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false
open Filter Topology

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {K : Level} {A A₀ : Finset ℕ} {x ε : ℝ} {p q : Nat.Primes} {w w' : Weight}
  {C C' : AlgebraicPrime → W.Flag Ω}

theorem exists_colours (T : K.Staged W Ω A x) {v : AlgebraicPrime} (good : K.Good v.p) {f : ℕ} (f0 : 0 < f) (hf : v.frob ^ f ∈ K.H) (σ : GalQ) :
    ∃ c : Finset T.G, c.Nonempty ∧ (∀ x ∈ c, ∃ g, T.r g = x ∧ g • v = σ • v) ∧ #c / Fintype.card T.G = localDegree T.r v ∧
      ∀ φ : T.G → ℝ, 𝔼 x ∈ c, φ x = (∑ j ∈ range f, φ (T.r σ * T.r v.frob ^ j)) / f := by
  classical
  let c : Finset T.G := {x | ∃ g, T.r g = x ∧ g • v = σ • v}
  have mem {x} : x ∈ c ↔ ∃ g, T.r g = x ∧ g • v = σ • v := by simp [c]
  have ne : c.Nonempty := ⟨_, mem.2 ⟨σ, rfl, rfl⟩⟩
  refine ⟨c, ne, fun _ => mem.1, ?_, fun φ => ?_⟩
  · have e (g : GalQ) : (σ⁻¹ * g) • v ∈ orbit T.r v ↔ T.r g ∈ c := by
      rw [mem]
      constructor
      · rintro ⟨k, a, b⟩
        exact ⟨σ * k⁻¹ * (σ⁻¹ * g), by simp [a], by rw [mul_smul, ← b]; simp [mul_smul]⟩
      · rintro ⟨k, a, b⟩
        exact ⟨σ⁻¹ * g * k⁻¹ * σ, by simp [a], by rw [mul_smul, ← b]; simp [mul_smul]⟩
    rw [← mul_one (localDegree _ _), ← T.col.integral_orbit, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {u : AlgebraicPrime | u.p = v.p})
      fun u n => Set.indicator_of_notMem (fun h : u ∈ orbit T.r v => n (p_of_orbit h)) _,
      AlgebraicPrime.setIntegral_over v (T.col.simple_orbit v 1).loc.measurable, ← integral_mul_left_eq_self _ σ⁻¹]
    simp only [Set.indicator_apply, e]
    rw [T.col.integral fun a b h => by simp only [h], expect_eq_sum_div_card]
    simp
  have fix := (AlgebraicPrime.isFrob_frob good.1).smul_eq
  have one : T.r v.frob ^ f = 1 := by rwa [← map_pow, T.ker]
  have turn (j : ℕ) : ∑ x ∈ c, φ (x * T.r v.frob ^ j) = ∑ x ∈ c, φ x := by
    have fix : v.frob ^ j ∈ MulAction.stabilizer GalQ v := pow_mem fix j
    refine sum_equiv (.mulRight (T.r v.frob ^ j)) (fun x => ?_) fun _ _ => rfl
    rw [mem, mem]
    exact ⟨fun ⟨g, a, b⟩ => ⟨g * v.frob ^ j, by simp [a], by rwa [mul_smul, MulAction.mem_stabilizer_iff.1 fix]⟩,
      fun ⟨g, a, b⟩ => ⟨g * (v.frob ^ j)⁻¹, by simp [a], by rwa [mul_smul, MulAction.mem_stabilizer_iff.1 (inv_mem fix)]⟩⟩
  have const (x) (hx : x ∈ c) : ∑ j ∈ range f, φ (x * T.r v.frob ^ j) = ∑ j ∈ range f, φ (T.r σ * T.r v.frob ^ j) := by
    obtain ⟨g, rfl, hg⟩ := mem.1 hx
    obtain ⟨n, hn⟩ := Galois.Unram.decomposition (H := K.H.toSubgroup) (fun v n σ => K.unram v σ n) K.H.isOpen good.1 good.2.2
      (δ := σ⁻¹ * g) (by simp [mul_smul, hg])
    have := (T.ker _).2 hn
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_inv, eq_inv_mul_iff_mul_eq, map_pow] at this
    simp only [← this, mul_assoc, ← pow_add]
    clear this hn
    induction n with
    | zero => simp
    | succ n ih =>
      have := sum_range_succ' (fun j => φ (T.r σ * T.r v.frob ^ (n + j))) f
      rw [sum_range_succ, ih, pow_add _ n f, one] at this
      simpa [add_right_comm n 1, add_assoc n _ 1] using this.symm
  have := sum_congr rfl const
  rw [sum_comm] at this
  simp only [turn, sum_const, card_range, nsmul_eq_mul] at this
  have := ne.card_pos
  rw [expect_eq_sum_div_card, div_eq_div_iff (by positivity) (by positivity)]
  linarith

section
variable (T : K.Staged W Ω A x) (k : IsHorizontalMarking W T.r A₀ 0 w C) (k' : IsHorizontalMarking W T.r A₀ 0 w' C') {n : ℕ} (n0 : 0 < n)
include k k' n0

theorem orbitPair_lip (ω : W.Place) (Δ u v : ℝ) : orbitPair W (horizontal W w C) (horizontal W w' C') n ω Δ (exp u) ≤
    orbitPair W (horizontal W w C) (horizontal W w' C') n ω Δ (exp v) + 4 * |u - v| := by
  have g := (W.red ω Δ).grade Ω
  rw [← sub_le_iff_le_add', orbitPair, orbitPair, ← sub_div, ← sum_sub_distrib, div_le_iff₀' (by positivity)]
  refine (sum_le_card_nsmul _ _ (4 * |u - v|) fun j _ => sub_le_iff_le_add'.2 ?_).trans (by simp)
  simp only [System.Hom.flag_eq_map, ← flagStepPairing_step ((W.R ω Δ).total_eq Ω) (cap_push g (k.cap' _ _)) (cap_push g (k'.cap' _ _))]
  refine ((near_step _ _).flagStepPairing_le (near_step _ _)).trans (add_le_add le_rfl ?_)
  exact (add_le_add ((dist1_map_le g _ _).trans (k.lip ..)) ((dist1_map_le g _ _).trans (k'.lip ..))).trans_eq (by ring)

theorem exists_pairing [HeightAverageLaws] (sub : A₀ ⊆ A) (f : Fine A T.cost q ε) (f' : Fine A T.cost p ε) (logs : ε * ∑ q ∈ A₀, log q ≤ 1)
    (out : q.val ∉ A₀) (mem : p.val ∈ A₀) (good : K.Good p) (z : w.d (.base p) = 0) (z' : w'.d (.base p) = 0)
    (hn : (AlgebraicPrime.base p).frob ^ n ∈ K.H) : ∃ X : ℝ, ∀ (ω : W.Place) (t Δ : ℝ), W.char ω = p → 0 ≤ Δ → Δ ≤ ε ^ 7 * exp t →
      |𝔼 i ∈ range (bands p ε), orbitPair W (horizontal W w C) (horizontal W w' C') n ω Δ (exp (t + i * mesh p ε)) - X| ≤ 120 * ε := by
  have hp : (AlgebraicPrime.base p).p = p := AlgebraicPrime.base_p (.inr p.2)
  have col := exists_colours T (hp.symm ▸ good) n0 hn
  obtain ⟨d0, d1⟩ : 0 < localDegree T.r (.base p) ∧ localDegree T.r (.base p) ≤ 1 := by
    obtain ⟨c, ne, -, e, -⟩ := col 1
    have := ne.card_pos
    exact e ▸ ⟨by positivity, div_le_one_of_le₀ (mod_cast card_le_univ c) (by positivity)⟩
  obtain ⟨V, h0, near⟩ := k.exists_chain T.S sub f logs out (hp.symm ▸ mem) z f' hp d0 d1
  obtain ⟨V', h0', near'⟩ := k'.exists_chain T.S sub f logs out (hp.symm ▸ mem) z' f' hp d0 d1
  have ε0 := f.pos; have P0 := logPrime_pos p; have ε1 : ε ≤ 1 := by linarith [f.small]
  have m0 : 0 < ε ^ 5 * logPrime p * localDegree T.r (.base p) := by positivity
  generalize hm : ε ^ 5 * logPrime p * localDegree T.r (.base p) = m at near near' m0
  refine ⟨flagStepPairing V V' / m, fun ω t Δ hω Δ0 le => ?_⟩
  suffices h : ∀ Δ, 0 < Δ → Δ ≤ ε ^ 7 * exp t → |𝔼 i ∈ range (bands p ε),
      orbitPair W (horizontal W w C) (horizontal W w' C') n ω Δ (exp (t + i * mesh p ε)) - flagStepPairing V V' / m| ≤ 120 * ε by
    rcases Δ0.eq_or_lt with rfl | pos
    swap; · exact h Δ pos le
    simp only [expect_eq_sum_div_card] at h ⊢
    exact le_of_tendsto (((tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
      W.tendsto_pair ω _ _).div_const _).div_const _).sub_const _).abs
      (eventually_of_mem (Ioc_mem_nhdsGT (show 0 < ε ^ 7 * exp t by positivity)) fun Δ hΔ => h Δ hΔ.1 hΔ.2)
  clear Δ0 le Δ
  intro Δ hΔ le
  obtain ⟨c, -, matched, card, mean⟩ := col (W.anchor ω)
  rw [show W.anchor ω • AlgebraicPrime.base p = W.pri ω by rw [Preworld.pri, hω]] at matched
  have g := (W.red ω Δ).grade Ω
  let Y (w) (C : AlgebraicPrime → W.Flag Ω) (e : ℕ × T.G) := (W.red ω Δ).flag (horizontal W w C (exp (t + e.1 * mesh p ε)) (T.col.lift e.2))
  let M (X : ℕ × T.G → (W.R ω Δ).L Ω) := (range (bands p ε) ×ˢ c).inf fun e => T.S.valAt ω Δ p 1 (probe p ε t (ε ^ 5) e) (X e)
  have a : Near _ (fun u => M fun e => step (Y w C e) u) _ := near ω c t Δ hω hΔ le matched card
  have b : Near _ (fun u => M fun e => step (Y w' C' e) u) _ := near' ω c t Δ hω hΔ le matched card
  have e1 : flagStepPairing (fun u => T.S.sp ω Δ (V u)) (fun u => T.S.sp ω Δ (V' u)) = flagStepPairing V V' := by
    have this (u v) : GaussianFoundations.rk (T.S.sp ω Δ (V u) ⊔ T.S.sp ω Δ (V' v)) = GaussianFoundations.rk (V u ⊔ V' v) := by
      have := GaussianFoundations.rk_sup_add_inf (T.S.sp ω Δ (V u)) (T.S.sp ω Δ (V' v))
      simp only [T.S.neutral ω hΔ (h0 u) (h0' v), T.S.rk_sp_of_pos hΔ] at this
      linarith [GaussianFoundations.rk_sup_add_inf (V u) (V' v)]
    simp only [flagStepPairing, this]
  have colen (X) : 1 - GaussianFoundations.rk (M X) = m * 𝔼 e ∈ range (bands p ε) ×ˢ c, (1 - GaussianFoundations.rk (X e)) := by
    have := T.S.gap_valAt (t := t) f' f.thin hω hΔ ε1 le_rfl c X
    rwa [T.S.fil_one f'.mem, GaussianFoundations.excess_of_ge₂ (le_top.trans (T.S.sp ω Δ).top.ge), T.S.rk_sp_of_pos hΔ, len_top, T.S.total_eq, card, hm] at this
  have sup (X X') : 1 - GaussianFoundations.rk (M X ⊔ M X') = m * 𝔼 e ∈ range (bands p ε) ×ˢ c, (1 - GaussianFoundations.rk (X e ⊔ X' e)) := by
    have i : M X ⊓ M X' = M fun e => X e ⊓ X' e := by
      simp only [M, Stage.valAt, (T.S.slot_ker_inf_filtration f' f.thin hΔ ε1 le_rfl _).cond_inf]
      exact Finset.inf_inf.symm
    have : 𝔼 e ∈ range (bands p ε) ×ˢ c, ((1 - GaussianFoundations.rk (X e ⊓ X' e)) + (1 - GaussianFoundations.rk (X e ⊔ X' e))) =
        𝔼 e ∈ range (bands p ε) ×ˢ c, ((1 - GaussianFoundations.rk (X e)) + (1 - GaussianFoundations.rk (X' e))) := expect_congr rfl fun e _ => by linarith [GaussianFoundations.rk_sup_add_inf (X e) (X' e)]
    rw [expect_add_distrib, expect_add_distrib] at this
    have v := GaussianFoundations.rk_sup_add_inf (M X) (M X')
    rw [i] at v
    linear_combination colen X + colen X' - colen (fun e => X e ⊓ X' e) - v - m * this
  have e2 : flagStepPairing (fun u => M fun e => step (Y w C e) u) (fun u => M fun e => step (Y w' C' e) u) =
      m * 𝔼 i ∈ range (bands p ε), orbitPair W (horizontal W w C) (horizontal W w' C') n ω Δ (exp (t + i * mesh p ε)) := by
    have i (u) := (integral_expect (range (bands p ε) ×ˢ c) fun e => int_inner (step_mono (Y w' C' e)) (step (Y w C e) u)).2
    simp only [flagStepPairing, sup, intervalIntegral.integral_const_mul, i]
    rw [(integral_expect _ fun e => int_outer (step_mono (Y w C e)) (step_mono (Y w' C' e))).2, expect_product]
    refine congrArg _ (expect_congr rfl fun i _ => (mean _).trans (congrArg (· / (n : ℝ)) (sum_congr rfl fun j _ => ?_)))
    have e : T.r (T.col.lift (T.r (W.anchor ω) * T.r (AlgebraicPrime.base p).frob ^ j)) = T.r (W.frob ω ^ j * W.anchor ω) := by
      simp [Preworld.frob, hω]
    rw [← k.coloured _ e, ← k'.coloured _ e]
    have cp {Z : W.Flag Ω} (h : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) :
        (W.red ω Δ).flag Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
      rw [System.Hom.flag_eq_map]; exact cap_push g h
    exact flagStepPairing_step ((W.R ω Δ).total_eq Ω) (cp (k.cap' ..)) (cp (k'.cap' ..))
  have l := a.flagStepPairing_le b
  have r := a.symm.flagStepPairing_le b.symm
  rw [e1, e2] at l r
  rw [sub_div' m0.ne', abs_div, abs_of_pos m0, div_le_iff₀ m0]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem Level.exists_good (K : Level) (A : Finset ℕ) {M : ℝ} (two : 2 ≤ M) (cost : K.cost ≤ M) :
    ∃ q : Nat.Primes, K.Good q ∧ q.val ∉ A ∧ logPrime q ≤ 4 * M + ∑ q ∈ A, log q := by
  let B := {q ∈ {2, 3} ∪ K.S ∪ A | q.Prime}
  have pos : 0 < ∏ q ∈ B, q := prod_pos fun q h => (mem_filter.1 h).2.pos
  obtain ⟨q, hq, dvd⟩ := Nat.exists_prime_and_dvd (n := ∏ q ∈ B, q + 1) (by omega)
  have n : q ∉ {2, 3} ∪ K.S ∪ A := fun h => hq.not_dvd_one ((Nat.dvd_add_right (dvd_prod_of_mem id (mem_filter.2 ⟨h, hq⟩))).1 dvd)
  rw [notMem_union] at n
  have le : q ≤ 2 * ∏ q ∈ B, q := (Nat.le_of_dvd (by omega) dvd).trans (by omega)
  refine ⟨⟨q, hq⟩, K.good_of hq n.1, n.2, (log_le_log (Nat.cast_pos.2 hq.pos) (Nat.cast_le.2 le)).trans ?_⟩
  rw [Nat.cast_mul, log_mul (by simp) (by positivity), Nat.cast_prod, log_prod fun q h => mod_cast (mem_filter.1 h).2.ne_zero]
  have : ∑ q ∈ B, log q ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => log_natCast_nonneg q
  push_cast
  linarith [sum_log_union ({2, 3} ∪ K.S) A, K.sum_bad two cost, log_le_self zero_le_two]

variable [HeightAverageLaws]

theorem HasStages.orbit (h : HasStages W) : ∀ᶠ κ : ℕ in atTop, ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {K p M w w'}
    {C C' : AlgebraicPrime → W.Flag Ω} {f : ℕ}, Marks W K p M 0 w C → Marks W K p M 0 w' C' → 0 < f → (AlgebraicPrime.base p).frob ^ f ∈ K.H →
    ∃ X : ℝ, ∀ (ω : W.Place) (t : ℝ), W.char ω = p →
      |(∫ u in t..t + log p, orbitPair W (horizontal W w C) (horizontal W w' C') f ω 0 (exp u)) - X| ≤ log p * M⁻¹ ∧
      ∀ Δ ≤ exp t / M ^ κ, orbitPair W (horizontal W w C) (horizontal W w' C') f ω 0 (exp t) ≤
        orbitPair W (horizontal W w C) (horizontal W w' C') f ω Δ (exp t) + M⁻¹ := by
  obtain ⟨c, c3, h⟩ := h.staged
  filter_upwards [eventually_prec (c + 4)] with κ prec Ω _ _ K p M w w' C C' n m m' n0 hn
  obtain ⟨η, ε, P⟩ := prec M m.two
  obtain ⟨p, rfl⟩ : ∃ q : Nat.Primes, q.val = p := ⟨⟨p, m.good.1⟩, rfl⟩
  obtain ⟨A, supp, good, out, logs⟩ := m.supp
  obtain ⟨A', supp', good', out', logs'⟩ := m'.supp
  have all : ∀ q ∈ A ∪ A' ∪ {p.val}, K.Good q := forall_mem_union.2 ⟨forall_mem_union.2 ⟨good, good'⟩, by simpa using m.good⟩
  have sum : ∑ q ∈ A ∪ A' ∪ {p.val}, log (q : ℕ) ≤ 3 * M := (sum_log_union _ _).trans (by
    rw [sum_singleton]; linarith [sum_log_union A A', m.log_le])
  obtain ⟨q, gq, oq, lq⟩ := K.exists_good (A ∪ A' ∪ {p.val}) m.two m.cost
  obtain ⟨T⟩ := h Ω (insert q.val (A ∪ A' ∪ {p.val})) ((forall_mem_insert ..).2 ⟨gq, all⟩) m.two m.cost
  have two := m.two
  have lp : logPrime p ≤ M := m.log_le
  have fine {r : Nat.Primes} (mem) (l : logPrime r ≤ 7 * M) : Fine (insert q.val (A ∪ A' ∪ {p.val})) T.cost r ε :=
    ⟨mem, P.pos, P.le.trans P.half, P.mul (by nlinarith), T.bound_nonneg₂_cost, P.mul (by linarith [T.cost_le])⟩
  have f := fine (r := p) (by simp) (by linarith)
  have k := m.hor T all fun v n => supp v fun h => n (by simp [h])
  have k' := m'.hor T all fun v n => supp' v fun h => n (by simp [h])
  rw [max_self] at k k'
  have hp : (AlgebraicPrime.base p).p = p := AlgebraicPrime.base_p (.inr p.2)
  obtain ⟨X, hX⟩ := exists_pairing T k k' n0 (subset_insert _ _) (fine (r := q) (by simp) (by linarith)) f (P.mul (by nlinarith)) oq
    (by simp) m.good (supp _ (hp.symm ▸ out)) (supp' _ (hp.symm ▸ out')) hn
  have lip := orbitPair_lip T k k' n0
  have anti (ω s) : Antitone fun Δ => orbitPair W (horizontal W w C) (horizontal W w' C') n ω Δ s := fun a b l =>
    div_le_div_of_nonneg_right (sum_le_sum fun j _ => W.antitone_pair ω _ _ l) n.cast_nonneg
  generalize orbitPair W (horizontal W w C) (horizontal W w' C') n = g at hX lip anti
  have ε0 := P.pos
  refine ⟨logPrime p * X, fun ω t hω => ?_⟩
  obtain ⟨l0, r0⟩ := abs_le.1 (hX ω t 0 hω le_rfl (by positivity))
  refine ⟨?_, fun Δ hΔ => ?_⟩
  · refine (abs_sub_le ..).trans ((add_le_add (f.riemann zero_le_four (lip ω 0) t) le_rfl).trans ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (logPrime_pos p), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_le.2 ⟨l0, r0⟩, P.le, P.small]) (logPrime_pos p).le
  have l1 := (abs_le.1 (hX ω t _ hω (by positivity) le_rfl)).1
  have a := f.point (g := fun u => g ω 0 (exp (t + u)) - g ω (ε ^ 7 * exp t) (exp (t + u)))
    (x := g ω 0 (exp t) - g ω (ε ^ 7 * exp t) (exp t) - 8 * η) (e := 240 * ε) P.η0 (by linarith [P.half, half_le_logPrime p])
    (fun u => sub_nonneg.2 (anti ω _ (by positivity))) (fun u u0 u1 => by
      have a := lip ω 0 t (t + u)
      have b := lip ω (ε ^ 7 * exp t) (t + u) t
      rw [abs_sub_comm] at a
      rw [add_sub_cancel_left, abs_of_nonneg u0] at a b
      linarith) (by rw [expect_sub_distrib]; linarith)
  rw [← le_div_iff₀ P.η0, mul_assoc, mul_div_assoc] at a
  have b := anti ω (exp t) (show Δ ≤ ε ^ 7 * exp t by grw [P.pow (exp_pos t).le hΔ, f.pow_le (a := 30) (b := 7)])
  simp only at b
  linarith [P.div lp, P.small, P.η0]

theorem Marks.eventually {p : ℕ} {M H : ℝ} (m : Marks W K p M H w C) : ∀ᶠ M' in atTop, Marks W K p M' H w C :=
  (eventually_ge_atTop M).mono fun _ l => ⟨m.two.trans l, m.cost.trans l, m.good, m.log_le.trans l, m.sees_d, m.sees,
    m.supp.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans l⟩, m.cap, m.height⟩

theorem HasStages.hasScaling (h : HasStages W) : W.HasScaling := by
  obtain ⟨κ, pos, hor, gra, loc, orb⟩ := ((eventually_gt_atTop 0).and (h.hor.and (h.eventually_graph_frobenius_dist_le.and (h.locality.and h.orbit)))).exists
  refine ⟨κ, pos, hor, gra, loc, ?_, ?_⟩
  · intro Ω _ _ K p M w w' C C' f ω ω' t t' m m' f0 hf hω hω'
    refine eq_of_abs_sub_nonpos (ge_of_tendsto (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * log p)) ?_)
    filter_upwards [m.eventually, m'.eventually] with M m m'
    obtain ⟨X, k⟩ := orb m m' f0 hf
    exact (abs_sub_le _ X _).trans ((add_le_add (k ω t hω).1 ((abs_sub_comm ..).trans_le (k ω' t' hω').1)).trans_eq (by ring))
  · intro Ω _ _ K p M w w' C C' f ω s Δ m m' f0 hf hω hs
    obtain ⟨X, k⟩ := orb m m' f0 hf
    simpa only [exp_log hs] using (k ω (log s) hω).2 Δ

end ShtukaTheory.Scaling
