import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Rational

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {ε e a s θ h : ℝ} {Q : Set ℕ} {V y A R : ℝ → G.Sub}

open Bary

theorem Bary.relVal_left_le (S T R : G.Sub) : relVal (G.tensor.left S) R ≤ dist T S + relVal (G.tensor.left T) R := by
  have := relVal_triangle (G.tensor.left S) (G.tensor.left T) R
  rw [Tensor.relVal_left, G.dim_eq] at this
  linarith [dist_eq_relVal_add_relVal T S, relVal_nonneg T S]

theorem Bary.relAt_le {p : ℕ} {t : ℝ} {S T S' T' : G.Sub} (hS : dist S S' ≤ ε) (hT : dist T T' ≤ ε) :
    relAt P p t S T ≤ relAt P p t S' T' + 2 * ε := by
  rw [dist_eq_relVal_add_relVal] at hS hT
  linarith [relAt_le_add (P := P) (p := p) (t := t) S T S' T', relVal_nonneg S' S, relVal_nonneg T T']

theorem Bary.eventually_long (hθ : 0 < θ) (hε : 0 < ε) (h : ℝ) : ∀ᶠ L : ℝ in atTop, 0 < L ∧ h / (θ * L) ≤ ε :=
  (eventually_gt_atTop 0).and ((tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hθ)).eventually_le_const hε)

theorem Bary.distAt_round_le {L x v : ℝ} {p : ℕ} (inv : ∀ u, a ≤ u → InvariantAt P univ ε θ A u) (hp : p ∈ primes x a L)
    (far : a + (L + θ⁻¹) ≤ x) (round : v ∈ Icc a (a + L) ∧ x - log p ∈ Icc v (v + θ)) :
    distAt P p (θ * exp (x - log p)) (A v) (A x) ≤ 2 * ε := by
  have := (inv _ (mem_primes.1 hp).2.1).distAt_le p trivial (le_of_mem_primes hp far)
  rw [sub_add_cancel] at this
  exact (distAt_triangle ..).trans
    ((add_le_add (distAt_le_dist.trans ((inv v round.1.1).dist_le _ round.2)) this).trans (two_mul ε).ge)

theorem exists_barycentre (base : G.HasBaseCurve P) (hθ : 0 < θ) (hε : 0 < ε) (h : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (a : ℝ) (V : ℝ → G.Sub), (∃ r > (0 : ℝ), ∀ u ∈ Icc a (a + L), ∀ v ∈ Icc u (u + r), dist (V u) (V v) ≤ ε) →
      ∃ R : ℝ → G.Sub, Rational P atTop R ∧ ∀ᶠ x in atTop,
        val (R x) ≤ primeMean x a L (fun _ u => val (V u)) + 10 * ε ∧ ∀ S : G.Sub, NearHeight S ε (h * exp x) →
          relVal (G.tensor.left S) (R x) ≤ primeMean x a L (fun p u => relAt P p (θ * exp u) S (V u)) + 10 * ε := by
  filter_upwards [eventually_long hθ hε h] with L ⟨hL, long⟩ a V ⟨r, hr, cont⟩
  obtain ⟨ρ, J, -, step, round⟩ := exists_round hr a L
  refine ⟨_, rational_graph base hθ hL (step.comp V), ?_⟩
  filter_upwards [eventually_weight hL a hε] with x ⟨one, two⟩
  have near (p) (hp : p ∈ primes x a L) : dist (V (ρ (x - log p))) (V (x - log p)) ≤ ε :=
    have := round _ (mem_primes.1 hp).2
    cont _ this.1 _ this.2
  simp only [primeMean_eq]
  refine ⟨(val_graph_le hθ hL).trans ((avg_le_add (g := fun p => val (V (x - log p))) (e := ε) hL fun p hp => ?_).trans
    (by nlinarith)), fun S ⟨T, close, hT⟩ => ?_⟩
  · linarith [(abs_le.1 ((abs_val_sub_val_le ..).trans (near p hp))).2]
  · refine (relVal_left_le S T _).trans ((add_le_add close (relVal_graph_le hθ hL hT)).trans ?_)
    nlinarith [avg_le_add hL fun p hp => relAt_le (P := P) (p := p) (t := θ * exp (x - log p)) close (near p hp)]

theorem exists_closure (base : G.HasBaseCurve P) (hε : 0 < ε) (he : 0 ≤ e) (hV : Invariant P atTop ∅ ε V)
    (hy : Invariant P atTop ∅ ε y) (share : HasShare Q s) (pos : 0 < s) (val_le : ∀ᶠ u in atTop, val (V u) ≤ a)
    (into : ∃ θ > (0 : ℝ), ∀ᶠ u in atTop, ∀ p ∈ Q, θ⁻¹ ≤ p → relAt P p (θ * exp u) (y (u + log p)) (V u) ≤ e) :
    ∃ R : ℝ → G.Sub, Rational P atTop R ∧
      ∀ᶠ u in atTop, val (R u) ≤ (a + 10 * ε) / s ∧ relVal (G.tensor.left (y u)) (R u) ≤ e + 10 * ε := by
  obtain ⟨θ, hθ, into⟩ := into
  obtain ⟨r, hr, hV⟩ := hV
  obtain ⟨k, hk, hy⟩ := hy
  obtain ⟨L, hL, long⟩ := (eventually_long hθ (mul_pos hε pos) k⁻¹).exists
  obtain ⟨b, late⟩ := eventually_atTop.1 (hV.and (val_le.and into))
  obtain ⟨ρ, J, -, step, round⟩ := exists_round hr b L
  lift s to NNReal using pos.le
  refine ⟨_, rational_family base hθ hL (step.comp V) (inv_ne_zero (NNReal.coe_pos.1 pos).ne') 0, ?_⟩
  filter_upwards [((tendsto_weight hL b).const_mul a).eventually_le_const (show a * 1 < a + 10 * ε by linarith), hy,
    eventually_ge_atTop (b + (L + θ⁻¹)), (tendsto_atTop_add_const_right _ (-(b + L)) tendsto_id).eventually (share L hL)]
    with x total hy far share
  rw [Bary.family, RealFiltration.translate_zero]
  constructor
  · refine (val_graph_le_mean ((RealFiltration.smul_zero _).ge.trans
      (RealFiltration.smul_le_smul_of_le _ (bary_nonneg hθ)))).trans ?_
    rw [RealFiltration.mean_smul, mean_bary hθ hL, NNReal.coe_inv, inv_mul_eq_div]
    gcongr
    exact (avg_le hL fun p hp => (late _ (round _ (mem_primes.1 hp).2).1.1).2.1).trans total
  obtain ⟨T, close, hT⟩ := hy.height
  rw [div_eq_inv_mul] at hT
  have enough : s ≤ avg x b L (Q.indicator 1) := (le_div_iff₀ hL).2 <| by
    rwa [id, ← sub_eq_add_neg, show x - (b + L) + L = x - b by ring] at share
  obtain ⟨w, hw⟩ : ∃ w : NNReal, avg x b L (Q.indicator 1) = w := ⟨⟨_, pos.le.trans enough⟩, rfl⟩
  rw [hw] at enough
  have test := relVal_graph_smul_le (P := P) (S := fun p => V (ρ (x - log p))) hθ hL hT Q (c := s⁻¹) (w := w)
    (pos.trans_le enough) (inv_anti₀ pos enough) hw.le
  have error : avg x b L (Q.indicator fun p => relAt P p (θ * exp (x - log p)) T (V (ρ (x - log p)))) ≤ (e + 2 * ε) * w := by
    rw [← hw, ← avg_mul]
    refine avg_mono hL fun p hp => ?_
    by_cases mem : p ∈ Q
    swap; · simp [mem]
    have range := (mem_primes.1 hp).2
    have := (late _ range.1).2.2 p mem (le_of_mem_primes hp far)
    rw [sub_add_cancel] at this
    simp only [indicator_of_mem mem, Pi.one_apply]
    exact (relAt_le close ((late _ (round _ range).1.1).1.dist_le _ (round _ range).2)).trans (by linarith)
  refine (relVal_left_le _ T _).trans ((add_le_add close (le_of_mul_le_mul_left (c := e + 3 * ε) (test.trans ?_)
    (pos.trans_le enough))).trans (by linarith))
  rw [hw]; nlinarith

theorem Invariant.every_prime {l : Filter ℝ} [IsRange l] (base : G.HasBaseCurve P) (hε : 0 < ε)
    (hA : Invariant P l univ ε A) :
    ∃ θ > (0 : ℝ), ∀ᶠ u in l, ∀ p j : ℕ, distAt P p (θ * exp u) (A u) (A (u + j * log p)) ≤ 100 * ε := by
  obtain ⟨θ, hθ, hA⟩ := hA
  obtain ⟨L, hL, long⟩ := (eventually_long hθ hε θ⁻¹).exists
  obtain ⟨r, hr, x₁, fibres⟩ := exists_congruent base hθ hL hε one_ne_zero 0 θ⁻¹ (⌊L / θ⌋₊ + 1)
  obtain ⟨x₀, far⟩ := eventually_atTop.1 <| (eventually_weight hL 0 (show 0 < 3 * ε by positivity)).and <|
    (eventually_ge_atTop (L + θ⁻¹)).and (eventually_ge_atTop x₁)
  refine ⟨r, hr, ?_⟩
  filter_upwards [(IsRange.tendsto_add l (-x₀)).eventually (IsRange.forall_ge hA)] with u inv p j
  obtain ⟨a, rfl⟩ : ∃ a, u = a + x₀ := ⟨u - x₀, by ring⟩
  rw [add_neg_cancel_right] at inv
  choose! V close height using fun v hv => (inv v hv).height
  simp only [div_eq_inv_mul] at height
  obtain ⟨ρ, J, card, step, round⟩ := exists_round hθ a L
  have near (x) (hx : a + x₀ ≤ x) :
      dist (graph (bary P θ x a L fun p => V (ρ (x - log p)))) (G.tensor.left (A x)) ≤ 39 * ε := by
    obtain ⟨w, large, -⟩ := far (x - a) (by linarith)
    rw [← weight_eq] at w
    have ge : a ≤ x := by linarith [inv_pos.2 hθ]
    obtain ⟨small, holds⟩ := Bary.of_congruent (P := P) (S := fun p => V (ρ (x - log p))) (A := A x) hθ hL w fun p hp =>
      have := round _ (mem_primes.1 hp).2
      (distAt_triangle ..).trans ((add_le_add (distAt_le_dist.trans (close _ this.1.1))
        (Bary.distAt_round_le inv hp (by linarith) this)).trans (by linarith))
    generalize graph (bary P θ x a L _) = R at small holds
    have balance := val_sub_val R (G.tensor.left (A x))
    rw [Tensor.val_left, G.dim_eq] at balance
    linarith [holds _ _ (height x ge), relVal_left_le (A x) (V x) R, close x ge, dist_eq_relVal_add_relVal (V x) (A x),
      relVal_nonneg (A x) (V x), dist_eq_relVal_add_relVal R (G.tensor.left (A x))]
  have cong := (fibres a _ J card (step.comp V) (fun v hv =>
    have := height _ (round v hv).1.1
    ⟨this.1, le_trans (by gcongr; exact (round v hv).1.2) this.2⟩) (a + x₀) (by linarith [(far x₀ le_rfl).2.2])).2 p j
  rw [family_one] at cong
  rw [← distAt_map (G.rename IndexRelabelling.even), ← G.left_eq]
  exact (distAt_le_add ..).trans ((add_le_add (add_le_add cong (near _ le_rfl))
    (near _ (le_add_of_nonneg_right (by positivity)))).trans (by linarith))

theorem exists_of_slope (base : G.HasBaseCurve P) (hR : Rational P atTop R) (hh : 0 < h) (hε : 0 < ε) :
    ∃ R' : ℝ → G.Sub, Rational P atTop R' ∧ ∀ᶠ u in atTop, (R' u).DegGE (-(2 * h * exp u)) ∧ val (R' u) ≤ val (R u) + ε ∧
      ∀ (S : G.Sub) (k : ℝ), S.DegGE (-(k * exp u)) → relVal (G.tensor.left S) (R' u) ≤ relVal S (R u) + k / h + ε := by
  obtain ⟨θ, hθ, inv⟩ := rational_iff.1 hR (ε / 8) (by positivity)
  obtain ⟨a, inv⟩ := eventually_atTop.1 inv
  obtain ⟨L, hL, rfl⟩ : ∃ L > 0, h = θ * L := ⟨h / θ, by positivity, by field_simp⟩
  obtain ⟨ρ, J, -, step, round⟩ := exists_round hθ a L
  refine ⟨_, rational_graph base hθ hL (step.comp R), ?_⟩
  filter_upwards [eventually_weight hL a (show 0 < 2 * (ε / 8) by positivity), eventually_ge_atTop (a + (L + θ⁻¹))]
    with x w far
  obtain ⟨small, holds⟩ := Bary.of_congruent (P := P) (S := fun p => R (ρ (x - log p))) hθ hL w fun p hp =>
    Bary.distAt_round_le inv hp far (round _ (mem_primes.1 hp).2)
  exact ⟨degGE_graph ((htLE_primeRange_barycentre hθ hL w.2).mono (by nlinarith [exp_pos x])), by linarith,
    fun S k hS => by linarith [holds S k hS]⟩

end FontaineMazurTheory.Monodromy
