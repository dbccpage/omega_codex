import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.ReductionOnBubbles
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.AffineInvariance
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.CongruentValues

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp
open GaussianFoundations Maass Lattices Planes Filter Topology Finset Real Points.Line
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (Φ : Planes.Frame W Q) {κ : Type} [Finite κ] {Z : Finset Frac} {d e v ρ : ℝ}

theorem mul_rankOn_le {n} (o : n ≠ 0) (he : 0 ≤ e) (hv : 0 ≤ v) (l : v ≤ d) {A : Qbar → L.Sub Unit} {S : Finset RayPrime} {V : _ → L.Div} {B : _ → Z → L.Sub Unit}
    (a : ∀ z, On Φ.sitesᶜ (A z) ∧ Bdl (A z)) (b : ∀ p z, On Φ.sitesᶜ (B p z)) (dis : (S : Set _).Pairwise fun p q => V p ⊓ V q = 0)
    (h : ∀ p ∈ S, Modulus W (V p) ∧ ρ ≤ rk (red (V p) (code Φ κ d e n Z v) ⊓ .pi fun z => (Φ.mod (V p)).polys κ e ⊓ (red (V p) (B p z)).pow κ)) :
    (∑ p ∈ S, ddeg (V p)) * (rankOn Φ.toActs κ v ⊤ A Z (fun z => z) (fun _ => e) - v + ρ) ≤
      ht (code Φ κ d e n Z v) + ∑ z : Z, e * (ht (A z.1) + ∑ p ∈ S, ddeg (V p) * distAt (V p) (B p z) (A z.1)) := by
  set C := code Φ κ d e n Z v
  let T : L.Sub (Z × κ) := .pi fun z => Φ.polys κ e ⊓ (A z.1).pow κ
  have bdl (z : Z) : Bdl (Φ.polys κ e ⊓ (A z.1).pow κ) := Class.inf _ Φ.neutral_polys.1 (Class.pow _ (a _).2)
  have hT : ht T ≤ ∑ z : Z, e * ht (A z.1) := (ht_pi bdl).trans_le <| sum_le_sum fun z _ => by
    rw [ht_inf_pow Φ.neutral_polys.1 (a _).2 (indep_polys Φ (a _).1), Φ.neutral_polys.2, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (rk_polys_le _ he) (ht_nonneg (a _).2)
  have r : rankOn Φ.toActs κ v ⊤ A Z (fun z => z) (fun _ => e) ≤ exc C T := by
    rw [rankOn, show (⊤ : L.Sub Unit).pow κ = ⊤ by ext; simp, inf_top_eq, show C = Lin.Map.image .. from rfl, Degree.excess_image_eq_preimage, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono fun x m => ?_) _
    simp only [Lin.Sub.mem_inf, mem_conditions, Lin.Map.mem_preimage, T, Lin.Sub.mem_pi] at m ⊢
    exact ⟨m.1, fun z k => have := jet_mem_of_eval Φ (Z := Z) (e := e) o (Φ.polys_mono l m.1) (a z).1 ⟨z, k⟩ (m.2 ⟨z, k⟩).2; this⟩
  have c : rk C ≤ v := (Lin.Map.rk_image_le ..).trans (rk_polys_le _ hv)
  have key (p) (k : p ∈ S) : rankOn Φ.toActs κ v ⊤ A Z (fun z => z) (fun _ => e) - v + ρ ≤ (dist C T - distAt (V p) C T) / 2 + ∑ z : Z, e * distAt (V p) (B p z) (A z.1) := by
    obtain ⟨m, h⟩ := h p k
    have : Fact (W.infty ⊓ V p = 0) := let ⟨_, _, l⟩ := m.finite; fact_infty_of_sum m.nonneg l
    have x : exc (.pi fun z => (Φ.mod (V p)).polys κ e ⊓ (red (V p) (B p z)).pow κ) (red (V p) T) ≤ ∑ z : Z, e * distAt (V p) (B p z) (A z.1) := by
      rw [Lax.map_pi, excess_pi₂]
      refine sum_le_sum fun z _ => ?_
      grw [red_inf_pow (indep_polys Φ (a _).1), Φ.red_polys he, excess_mod_polys_le Φ (b ..) (a _).1 he, distAt_eq m.1, excess_le_dist₂]
    have y := h.trans ((rk_le_rk_add_excess _ (red (V p) C ⊓ red (V p) T)).trans (add_le_add le_rfl ((excess_inf_inf ..).trans (add_le_add (excess_self₃ _).le x))))
    rw [distAt_eq m.1 (X := C)]
    simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at r ⊢; linarith
  have := sum_distAt_liouville (fun p k => (h p k).1.nonneg) dis (bdl_code_jets Φ : Bdl C) (Class.pi _ bdl : Bdl T)
  rw [sum_mul]
  refine (sum_le_sum fun p k => mul_le_mul_of_nonneg_left (key p k) (h p k).1.pos.le).trans ?_
  simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, mul_sum, mul_left_comm _ e]
  rw [sum_comm]; linarith

theorem le_rk_bubbles {p : RayPrime} [p.Principal] {q : ℕ} {h M H σ b m m' : ℝ} (U : Bubbles Z p H m m') (s : Q.scale = q) (pq : p.1 ≤ q) (he : 0 < e) (h0 : 0 < h) (hv : 2 * h ≤ v)
    (lt : v < d) (fit : v ≤ Nat.card κ) (vM : v ≤ M) (heavy : v / p.1 ≤ m * e) (light : m' * e ≤ M * (1 / p.1)) {B : Fin p → Qbar → L.Sub Unit} (o : ∀ b z, On Φ.sitesᶜ (B b z))
    (bez : ∀ i {S : Finset Z} {c u}, Jets S c (fun _ => e) e → ∑ _z ∈ S, e ≤ M * (1 / p.1) → 0 ≤ u → u ≤ M * (1 / p.1) →
      rankOn Φ.toActs κ u ⊤ (B i) S c (fun _ => e) ≤ u * σ + b * (1 / p.1)) :
    letI V := power W p (h / p.1 * Q.scale)
    (v - 2 * h) * (1 - σ) - b ≤ rk (red V (code Φ κ d e (primorial q) Z v) ⊓ .pi fun z => (Φ.mod V).polys κ e ⊓ (red V (B (U.j z) (U.w z))).pow κ) := by
  have p0 := prime_pos p
  have s0 : 0 < Q.scale := s ▸ p0.trans_le (Nat.cast_le.2 pq)
  have loc := Local.ray (W := W) (p := p) (mul_pos (div_pos h0 p0) s0)
  have := loc.fact
  obtain ⟨c, k⟩ := p.2.dvd_primorial_iff.2 pq
  have u0 : 0 ≤ (v - 2 * h) / p.1 := div_nonneg (sub_nonneg.2 hv) p0.le
  have n : (p.1 : Qbar) ≠ 0 := mod_cast p.2.ne_zero
  have n' : datum.emb p.gen ≠ 0 := by simp
  let w (z : Z) : Fld := (z.1.val - (U.j z : ℕ)) / p.1
  let B' (i : Fin p) (x : Qbar) := B i (((i : ℕ) + p.1 * x - datum.emb (centre p i)) / datum.emb p.gen)
  have eq (z : Z) : (z.1 : Qbar) = (U.j z : ℕ) + p.1 * datum.emb (w z) := by simp [w, mul_div_cancel₀ _ n]
  have same (z) : B' (U.j z) (datum.emb (w z)) = B (U.j z) (U.w z) := by simp [B', ← eq, U.eq, mul_div_cancel_left₀ _ n']
  have abs (x) : ‖p.split.toPadic (p.gen * x / p.1)‖ = ‖p.toPadic x‖ := by
    change ‖p.toPadic _‖ = _
    rw [map_div₀, map_mul, map_natCast, norm_div, norm_mul, p.norm_gen, Padic.norm_p]; field
  simp only [k, ← same]
  refine le_trans ?_ (sum_rk_le_code Φ p.2 (loc.kills Φ (div_pos h0 p0).le)
    (map_natCast datum.emb c ▸ loc.unit (p.norm_eq_one_iff.2 (p.dvd_natCast.not.2 fun d => p.2.not_isUnit (squarefree_primorial q _ (k ▸ mul_dvd_mul_left _ d)))))
    he.le u0 (by positivity) (by field) lt fit eq (fun z => loc.powers ?_) (fun a => loc.powers (p.norm_int_le a)) (fun z => loc.unit (p.norm_eq_one_iff.2 (U.unit z)))
    (fun y z n a => loc.distinct (by rw [← U.apart n a, ← abs]; congr 2; simp only [w, U.eq, a]; ring))
    (fun i => le_trans (by gcongr; linarith) (heavy.trans (by grw [(U.count i).1]))) (B := B') fun _ _ => o ..)
  · refine le_trans (le_of_eq (by simp; field)) (card_nsmul_le_sum univ _ ((v - 2 * h) / p.1 - ((v - 2 * h) / p.1 * σ + b * (1 / p.1))) fun i _ => ?_)
    have := (rankOn_affine Φ (A' := B' i) (c' := fun z => datum.emb (w z)) (t := (datum.emb (centre p i) - (i : ℕ)) / p.1) u0 (div_ne_zero n' n)
      (fun z m => (mem_filter.1 m).2 ▸ ⟨by simp [w, U.eq]; ring, same z⟩) fun _ => o ..).trans <|
      bez i (S := {z | U.j z = i}) (c := fun z => U.w z) ⟨fun y a z b c => by_contra fun n => by
        simpa [datum.emb.injective c] using U.apart n ((mem_filter.1 a).2.trans (mem_filter.1 b).2.symm), he, fun _ _ => he.le, by simp⟩
      (by grw [sum_const, nsmul_eq_mul, (U.count i).2, light]) u0 (by rw [mul_one_div]; gcongr; linarith)
    rw [rankOn, show (⊤ : L.Sub Unit).pow κ = ⊤ by ext; simp, inf_top_eq, excess_eq_rank_sub_rank_inf₂,
      Φ.rk_polys u0 ((div_le_self (sub_nonneg.2 hv) (Nat.one_le_cast.2 p.2.pos)).trans (by linarith))] at this
    linarith
  refine le_trans (le_of_eq ?_) (p.norm_int_le ((U.w z).num - Adele.floor ((U.j z : ℕ) * p.inv) * (U.w z).den))
  simp only [map_sub (algebraMap _ _), map_mul (algebraMap _ _), ← Frac.mul_den, ← sub_mul]
  rw [map_mul, norm_mul, U.den, p.norm_eq_one_iff.2 (U.unit z), mul_one, ← abs]
  congr 2; simp [w, U.eq, centre]; ring

theorem exists_rayPrimes (E : ℝ) : ∃ R ≥ 1, ∀ᶠ x : ℝ in atTop, ∃ S : Finset RayPrime, (∀ p ∈ S, p.Principal ∧ (p.1 : ℝ) ∈ Set.Ioc x (R * x)) ∧ E ≤ ∑ p ∈ S, log p.1 / p.1 :=
  ((eventually_ge_atTop 1).and ((tendsto_log_atTop.atTop_div_const (r := (Fintype.card RayClass : ℝ)) (by positivity)).eventually_gt_atTop E)).exists.imp fun _ h =>
    ⟨h.1, ((RayPrime.tendsto_window_principal h.1).eventually_const_le h.2).mono fun _ l => ⟨_, by simp +contextual, l⟩⟩

theorem size_bubble {k : G} {t : Leg} {p : RayPrime} [p.Principal] {s R : ℝ} (h : size k ≤ s) (skew : t.skew ≤ Leg.maxSkew) (R0 : 0 < R) (l : (t * p.1 : ℝ) ∈ Set.Icc R⁻¹ 1) (i) :
    size (k * dil t * upper (centre p i : Adele) * dil p.leg) ≤ s * (2 * (Leg.maxSkew * Leg.maxSkew) * fldRoot R) * (2 + Adele.cellSize) := by
  have := (size_pos k).trans_le h
  have := Leg.one_le_maxSkew
  have := p.leg.skew_pos
  have a : fldRoot (t * p.1) ≤ 1 := by simpa using fldRoot_le_fldRoot (mul_pos t.pos (prime_pos p)) l.2
  have b : (fldRoot (t * p.1))⁻¹ ≤ fldRoot R := inv_le_of_inv_le₀ (by positivity) (fldRoot_inv R ▸ fldRoot_le_fldRoot (inv_pos.2 R0) l.1)
  rw [show k * dil t * upper (centre p i : Adele) * dil p.leg = k * dil (t * p.leg) * upper (p.inv * centre p i) by
    simp only [dil_mul, mul_assoc, dil_mul_upper p.leg]; rw [← mul_assoc p.leg.val, p.inv_eq, Leg.val_mul_inv, one_mul]]
  refine (size_mul_le ..).trans (mul_le_mul ?_ (by grw [size_upper, norm_centre]) (size_pos _).le (by positivity))
  refine (size_mul_le ..).trans (mul_le_mul h ((size_dil_le _).trans ?_) (size_pos _).le (by positivity))
  grw [Leg.coe_mul, p.coe_leg, max_eq_right (a.trans ((one_le_inv₀ (by positivity)).2 a)), Leg.skew_mul_le, skew, p.skew_le, b]

theorem fareyBound (Y : Rules W) : FareyBound Y := by
  classical
  intro M₀ η η0
  obtain ⟨M, M1, lM⟩ := exists_ge_ge 1 M₀
  obtain ⟨N, N1, c, c1, dirs⟩ := exists_directions
  obtain ⟨γ, γ0, small⟩ := exists_pos_mul_lt η0 (2 * (N * M) + M + 5)
  filter_upwards [eventually_rankOn (Y := Y) (N * M) γ0, eventually_ge_atTop 0] with Λ bez Λ0 f d tilt s
  obtain ⟨ε₀, pos, bez⟩ := bez f d tilt
  obtain ⟨σ0, d0⟩ := nonneg_of_tilt f Λ0 (tilt 1)
  obtain ⟨h₀, h00, C, C0, mean⟩ := exists_mean_dist f γ0
  obtain ⟨h, ⟨h0, hγ⟩, thick⟩ := (Eventually.and (Ioc_mem_nhdsGT γ0) (eventually_all.2 fun a => Ioc_mem_nhdsGT (mul_pos h00 ((f.x a).2.pos 0)))).exists
  obtain ⟨C₀, C00, height⟩ := exists_ht_code W
  obtain ⟨C₂, C20, sized⟩ := exists_sized f
  filter_upwards [Ioc_mem_nhdsGT pos, Ioc_mem_nhdsGT one_pos] with ε ⟨ε0, thin⟩ ⟨_, ε1⟩
  obtain ⟨K, K1, Kε⟩ : ∃ K ≥ 1, K * ε = M := ⟨M / ε, (one_le_div ε0).2 (by linarith), by field⟩
  have YC := Y.one_le
  have H0 := fldDeg_pos
  obtain ⟨l, l1, el⟩ := exists_ge_ge 1 (8 * Leg.maxSkew * translationSize * s * (2 + Leg.maxSkew * (c * fldRoot K ^ 2)) * c)
  obtain ⟨E, E0, eE⟩ : ∃ E > 0, M * (M * (2 * c ^ 3 * fldRoot K ^ 2 + C₀) + 3 * ε) + N * M * (Fintype.card f.α * Y.C + C) * (C₂ * l) = γ * h * E :=
    ⟨_, by positivity, (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨R, R1, primes⟩ := exists_rayPrimes (E * fldDeg)
  obtain ⟨s', es⟩ : ∃ s', s * (2 * (Leg.maxSkew * Leg.maxSkew) * fldRoot R) * (2 + Adele.cellSize) = s' := ⟨_, rfl⟩
  have all := (bez _ (isCompact_size_le s')).and (sized.and (eventually_all.2 fun a => eventually_fits (f.x a).2))
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_comap.1 all), eventually_ge_atTop 1, dirs] with A all A1 dirs
  obtain ⟨w₀, -, dirs⟩ := dirs (K * R) (by positivity)
  obtain ⟨H, H1, eH⟩ := exists_ge_ge 1 (8 * Leg.maxSkew * translationSize * s' * (2 + Leg.maxSkew * w₀) * (c * fldRoot A) / fldRoot (1 : Leg))
  have t := tendsto_natCast_atTop_atTop (R := ℝ).comp RayPrime.tendsto_val
  filter_upwards [t.atTop_div_const (r := A * R) (by positivity) |>.eventually <| eventually_forall_ge_atTop.2 <| (eventually_ge_atTop 1).and <|
    (tendsto_log_atTop.const_mul_atTop (r := γ * h / fldDeg) (by positivity)).eventually_ge_atTop (C * (C₂ * H)),
    ((t.atTop_div_const (r := A) (by positivity)).const_mul_atTop (r := K) (by positivity)).eventually dirs,
    (t.atTop_div_const (r := A * R) (by positivity)).eventually primes] with q large ⟨Z, inj, card, dir, cls⟩ ⟨S, range, total⟩
  simp only [Function.comp_apply] at large card dir cls range
  have x1 := (large _ le_rfl).1
  have Aq : A ≤ q.1 := (le_mul_of_one_le_right (by positivity) R1).trans ((one_le_div (by positivity)).1 x1)
  have q0 := prime_pos q
  have y1 : 1 ≤ q.1 / A := (one_le_div (by positivity)).2 Aq
  have heavy : M ≤ #Z * (ε / q.1) := by grw [← card.1, ← Kε]; exact le_of_eq (by field)
  have light : #Z * (ε / q.1) ≤ N * M := by grw [card.2, ← Kε]; exact le_of_eq (by field)
  have root : fldRoot (K * (q.1 / A)) = fldRoot K * (fldRoot q.1 * (fldRoot A)⁻¹) := by
    rw [fldRoot_mul (by positivity) (by positivity), div_eq_mul_inv, fldRoot_mul q0 (by positivity), fldRoot_inv]
  have skew : (Leg.real A / q.leg).skew ≤ Leg.maxSkew := (Leg.skew_mul_le _ q.leg⁻¹).trans (by simpa using q.skew_le)
  have norm : ((.real A / q.leg : Leg) : ℝ) = A / q.1 := by rw [Leg.coe_div, Leg.coe_real (by positivity), q.coe_leg]
  generalize Leg.real A / q.leg = T at skew norm ⊢
  have root' : fldRoot T = fldRoot A * (fldRoot q.1)⁻¹ := by rw [norm, div_eq_mul_inv, fldRoot_mul (by positivity) (by positivity), fldRoot_inv]
  refine ⟨Z.image fun z : Frac => (z : Qbar), ?_, fun k mk Q _ Φ sc off κ _ v hv => ?_⟩
  · rw [card_image_of_injOn (f := fun z : Frac => (z : Qbar)) (datum.emb.injective.comp_injOn inj)]; exact (le_div_iff₀ q0).1 (mul_div_assoc (#Z : ℝ) .. ▸ lM.trans heavy)
  suffices rankOn Φ.toActs κ v ⊤ (fun z => f.val ⟨k * dil T, q.leg, 1, z⟩) Z (fun z => z) (fun _ => ε / q.1) ≤ f.corank * v + d + η by rwa [rankOn, conditions, inf_image]
  wlog fit : v ≤ Nat.card κ generalizing v
  · have k := (not_le.1 fit).le
    have := this (Nat.card κ) ⟨by simp, k.trans hv.2⟩ le_rfl
    rw [rankOn, Φ.polys_eq_top le_rfl] at this
    rw [rankOn, Φ.polys_eq_top k]; exact this.trans (by gcongr)
  have vM := hv.2.trans lM
  obtain tiny | v2 := lt_or_ge v (2 * h)
  · refine ((excess_le_rk₂ ..).trans ((rk_mono inf_le_left).trans (rk_polys_le _ hv.1))).trans ?_
    linarith only [tiny, hγ, small, γ0, d0, mul_nonneg σ0 hv.1, show 0 ≤ (2 * (N * M) + M) * γ by positivity]
  have v0 : 0 < v := by linarith only [v2, h0]
  have lt : v < v / q.1 * (q.1 + 1) := by rw [mul_add_one, div_mul_cancel₀ _ q0.ne']; exact lt_add_of_pos_right _ (by positivity)
  rw [show R * (q.1 / (A * R)) = q.1 / A by field] at range
  have θ (p : RayPrime) : 0 < h / p.1 * Q.scale := by have := p.2.pos; rw [sc]; positivity
  have key (p) (m : p ∈ S) : letI V := power W p (h / p.1 * Q.scale); ∃ P : Z → Problem,
      (∀ z, ∃ l' ≥ 0, Sized f (P z) l' ∧ f.Cong V h₀ (P z) ⟨k * dil T, q.leg, 1, z.1⟩ ∧ C * l' ≤ γ * ddeg V) ∧ (v - 2 * h) * (1 - (f.corank + γ)) - (d + 2 * γ) ≤
        rk (red V (code Φ κ (v / q.1 * (q.1 + 1)) (ε / q.1) (primorial q.1) Z v) ⊓ .pi fun z => (Φ.mod V).polys κ (ε / q.1) ⊓ (red V (f.val (P z))).pow κ) := by
    obtain ⟨_, p₁, p₂⟩ := range p m
    have deep := (large _ p₁.le).2
    have p0 := prime_pos p
    have n : ((q.leg / p.leg : Leg) : ℝ) = q.1 / p.1 := by rw [Leg.coe_div, p.coe_leg, q.coe_leg]
    have r := (le_div_comm₀ p0 (by positivity)).1 p₂
    obtain ⟨bez, sized, fits⟩ := all _ r _ n
    rw [n] at bez sized
    obtain ⟨U⟩ := cls p (p₂.trans (le_mul_of_one_le_left (by positivity) K1)) (by grw [← p₁.le]; exact le_of_eq (by field))
    have mem (i) := (size_bubble (p := p) (R := R) mk skew (by positivity) (by
      rw [norm]; constructor <;> [grw [← p₁.le]; grw [p₂]] <;> exact le_of_eq (by field)) i).trans_eq es
    refine ⟨fun z => ⟨k * dil T * upper (centre p (U.j z) : Adele) * dil p.leg, q.leg / p.leg, 1, U.w z⟩, fun z => ⟨C₂ * H * (q.1 / p.1), by positivity,
      sized H H1 _ _ ?_, fun a => ?_, ?_⟩, ?_⟩
    · simpa only [dil_one, mul_one] using (Frac.short (t := 1) (mem (U.j z)) (Leg.skew_one.trans_le Leg.one_le_maxSkew) Leg.coe_one.le (U.den z ▸ (dir z z.2).1)
        (by simpa [fldRoot] using U.size z)).mono (eH.trans (le_mul_of_one_le_right (by positivity) (one_le_fldRoot (A1.trans r))))
    · have a0 := (f.x a).2.pos 0
      have := (congruent_bubble (W := W) (B := k * dil T) (f.x a) p (div_pos h0 a0).le (fits a) (centre p (U.j z)) (U.den z ▸ U.unit z)).mono ((div_le_iff₀ a0).2 (thick a).2)
      rwa [mul_div_cancel, Leg.coe_mul, n, Member.coe_leg, show h / (f.x a).2.scale 0 * ((f.x a).2.scale 0 * (q.1 / p.1)) = h / p.1 * Q.scale by rw [sc]; field,
        show intEmb (centre p (U.j z)) + intEmb p.gen * U.w z = z.1 by rw [U.eq]; simp [intEmb]] at this
    · rw [divisorDegree_power, sc]; linear_combination (q.1 / p.1 : ℝ) * deep
    refine le_rk_bubbles Φ (B := fun i z => f.val ⟨k * dil T * upper (centre p i : Adele) * dil p.leg, q.leg / p.leg, 1, z⟩) U sc
      (Nat.cast_le.1 (p₂.trans (div_le_self q0.le A1))) (div_pos ε0 q0) h0 v2 lt fit (vM.trans (le_mul_of_one_le_left (by positivity) N1))
      (by grw [vM, ← Kε]; exact le_of_eq (by field)) (by rw [← Kε]; exact le_of_eq (by field)) (fun _ _ => off _) fun i S c u J => ?_
    have := bez _ (mem i) Φ (sc ▸ q0) off κ (S := S) (c := c) (e := fun _ => ε / q.1) (v := u)
    rw [sc, div_right_comm, div_self q0.ne'] at this
    exact this ⟨J.inj, by positivity, J.nonneg, fun _ _ => by gcongr⟩
  have : Nonempty Problem := ⟨1, 1, 1, 1⟩
  choose! P cong low using key
  have dis : (S : Set RayPrime).Pairwise fun a b => power W a (h / a.1 * Q.scale) ⊓ power W b (h / b.1 * Q.scale) = 0 := fun a _ b _ => power_inf (θ a).le (θ b).le
  have main := mul_rankOn_le Φ (primorial_pos q.1).ne' (div_pos ε0 q0).le hv.1 lt.le (A := fun z => f.val ⟨k * dil T, q.leg, 1, z⟩) (B := fun p z => f.val (P p z))
    (fun _ => ⟨off _, f.val_mem_class _⟩) (fun _ _ => off _) dis fun p m => ⟨modulus_power (θ p), low p m⟩
  have sz (z : Z) := (all _ Aq _ q.coe_leg).2.1 l l1 _ _ <| (Frac.short (X := c * fldRoot K ^ 2) mk skew (norm.trans_le (div_le_one_of_le₀ Aq q0.le)) (dir z z.2).1
    (by grw [(dir z z.2).2, root, root']; exact le_of_eq (by field))).mono (by grw [← el, root', q.coe_leg]; exact le_of_eq (by field))
  rw [q.coe_leg] at sz
  replace main := main.trans <| add_le_add (height Φ (c := 2 * c ^ 3 * fldRoot K ^ 2) sc q.2.pos (div_pos ε0 q0).le v0 fit (vM.trans heavy)
    (one_le_mul_of_one_le_of_one_le c1 (one_le_fldRoot A1)) (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (one_le_fldRoot (one_le_mul_of_one_le_of_one_le K1 y1))))
    dir (by rw [root]; exact le_of_eq (by field)) inj) <| sum_le_card_nsmul _ _ _ fun z _ => mul_le_mul_of_nonneg_left
      (add_le_add (sz z).ht_val (mean (by positivity) (sz z) dis fun p m => ⟨modulus_power (θ p), cong p m z⟩)) (div_pos ε0 q0).le
  have deg : h * q.1 * E ≤ ∑ p ∈ S, ddeg (power W p (h / p.1 * Q.scale)) := by
    grw [(le_div_iff₀ (by positivity)).2 total]; rw [sum_div, mul_sum]; exact sum_le_sum fun _ _ => le_of_eq (by rw [divisorDegree_power, sc]; ring)
  generalize ∑ p ∈ S, ddeg (power W p (h / p.1 * Q.scale)) = D at main deg
  generalize rankOn Φ.toActs κ v _ _ Z _ _ = x at main ⊢
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) deg
  rw [card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc (#Z : ℝ), div_mul_cancel₀ _ q0.ne'] at main
  replace main : _ ≤ q.1 * M * (M * (2 * c ^ 3 * fldRoot K ^ 2 + C₀) + 3 * ε) + N * M * (Fintype.card f.α * Y.C * (C₂ * l * q.1) + (2 * γ * D + C * (C₂ * l * q.1))) :=
    main.trans (add_le_add (by gcongr) (mul_le_mul_of_nonneg_right light (by positivity)))
  have : x - v + ((v - 2 * h) * (1 - (f.corank + γ)) - (d + 2 * γ)) ≤ 2 * (N * M) * γ + γ :=
    le_of_mul_le_mul_left (by linear_combination main + (q.1 : ℝ) * eE + γ * deg) D0
  linarith only [this, small, hγ, mul_le_mul_of_nonneg_right vM γ0.le, mul_nonneg h0.le σ0, mul_pos h0 γ0]

end RankTwoForms.Integers.Orbits.Sharp
