import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Basic
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.FibreTheoremWeilPairing
import Gln.Reciprocity.FontaineMazur.Fibres.Continuity

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice RealFiltration
open scoped NNReal

namespace FontaineMazurTheory.Monodromy.Bary

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {θ a L ε r : ℝ} {J : Finset ℝ} {V : ℝ → G.Sub} {α β : Type*}

def StepOn (z : ℝ → α) (a L : ℝ) (J : Finset ℝ) : Prop :=
  ∀ u ∈ Icc a (a + L), ∀ v ∈ Icc u (a + L), (∀ t ∈ J, t ∉ Icc u v) → z u = z v

theorem StepOn.comp {z : ℝ → α} (h : StepOn z a L J) (f : α → β) : StepOn (fun u => f (z u)) a L J :=
  fun u hu v hv k => congrArg f (h u hu v hv k)

theorem StepOn.finite {z : ℝ → α} (h : StepOn z a L J) : (z '' Icc a (a + L)).Finite := by
  let key (u : ℝ) (t : J) : Prop × Prop := (t.1 < u, t.1 ≤ u)
  have same {u v} (hu : u ∈ Icc a (a + L)) (hv : v ∈ Icc a (a + L)) (lt : u < v) (e : key u = key v) : z u = z v :=
    h u hu v ⟨lt.le, hv.2⟩ fun t ht mem => by
      have := congrFun e ⟨t, ht⟩
      simp only [key, Prod.mk.injEq, eq_iff_iff] at this
      exact (this.1.2 ((this.2.2 mem.2).trans_lt lt)).not_ge mem.1
  refine (finite_iUnion fun k => Subsingleton.finite (s := z '' {u ∈ Icc a (a + L) | key u = k}) ?_).subset ?_
  · rintro _ ⟨u, ⟨hu, rfl⟩, rfl⟩ _ ⟨v, ⟨hv, e⟩, rfl⟩
    rcases lt_trichotomy u v with lt | rfl | lt
    exacts [same hu hv lt e.symm, rfl, (same hv hu lt e).symm]
  · rintro _ ⟨u, hu, rfl⟩; exact mem_iUnion.2 ⟨key u, u, ⟨hu, rfl⟩, rfl⟩

theorem exists_round (hr : 0 < r) (a L : ℝ) : ∃ (ρ : ℝ → ℝ) (J : Finset ℝ), J.card ≤ ⌊L / r⌋₊ + 1 ∧ StepOn ρ a L J ∧
    ∀ u ∈ Icc a (a + L), ρ u ∈ Icc a (a + L) ∧ u ∈ Icc (ρ u) (ρ u + r) := by
  have low {u} (hu : a ≤ u) : ⌊(u - a) / r⌋₊ * r ≤ u - a :=
    (le_div_iff₀ hr).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 hu) hr.le))
  refine ⟨fun u => a + ⌊(u - a) / r⌋₊ * r, (Finset.range (⌊L / r⌋₊ + 1)).image fun n : ℕ => a + n * r,
    Finset.card_image_le.trans (by simp), fun u hu v hv none => ?_, fun u hu => ?_⟩
  · have out := none (a + ⌊(v - a) / r⌋₊ * r) (Finset.mem_image.2
      ⟨_, Finset.mem_range_succ_iff.2 (Nat.floor_mono (by gcongr; linarith [hv.2])), rfl⟩)
    have : ⌊(u - a) / r⌋₊ = ⌊(v - a) / r⌋₊ := le_antisymm (Nat.floor_mono (by gcongr; exact hv.1)) <|
      Nat.le_floor <| (le_div_iff₀ hr).2 <| not_lt.1 fun lt => out ⟨by linarith, by linarith [low (hu.1.trans hv.1)]⟩
    simp only [this]
  · have := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one ((u - a) / r))
    exact ⟨⟨le_add_of_nonneg_right (by positivity), by linarith [low hu.1, hu.2]⟩, by linarith [low hu.1], by linarith⟩

def marking (V : ℝ → G.Sub) (a L : ℝ) : Fibres.Marking Unit G.toBundle := fun u _ =>
  if u ∈ Icc (-L) 0 then .indicator (V (u + (a + L))) else 0

theorem bary_eq_eta (hθ : 0 < θ) (hL : 0 < L) (x : ℝ) : bary P θ x a L (fun p => V (x - log p)) =
    L⁻¹.toNNReal • Fibres.eta (unitPlaces P) (θ * exp (a + L)) (marking V a L) (x - (a + L)) () := by
  have mem (p : ℕ) : x - (a + L) - log p ∈ Icc (-L) 0 ↔ x - log p ∈ Icc a (a + L) := by simp only [mem_Icc]; grind
  have unit : θ * exp (a + L) * exp (x - (a + L)) = θ * exp x := by rw [mul_assoc, ← exp_add, add_sub_cancel]
  rw [Fibres.eta_eq _ (by positivity) (s := primes x a L) (fun p hp ne => mem_primes.2 ⟨hp, (mem p).1 <|
      by_contra fun out => ne (funext fun _ => if_neg out)⟩) fun p hp => (mem_primes.1 hp).1,
    ← RealFiltration.mul_smul, bary, unit, ← Real.toNNReal_mul (by positivity)]
  refine congrArg₂ _ (congrArg _ (by field_simp)) (barycentre_eq_barycentre fun y => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨prime, range⟩ := mem_primes.1 hp
  rw [Fintype.sum_unique, marking, if_pos ((mem p).2 range), exp_sub, exp_log (Nat.cast_pos.2 prime.pos), mul_div_assoc,
    show x - (a + L) - log p + (a + L) = x - log p by ring]
  rfl

theorem hasSize_marking {b M : ℝ} (step : StepOn V a L J) (hb : 0 < b) (one : 1 ≤ M) (long : L ≤ log M)
    (card : J.card + 2 ≤ M) (height : ∀ u ∈ Icc a (a + L), (V u).DegGE (-(b * M))) :
    Fibres.HasSize b M (marking V a L) where
  eq_zero u out := funext fun _ => if_neg fun mem => out ⟨by linarith [mem.1], mem.2⟩
  isBounded u _ := by
    unfold marking; split_ifs
    exacts [(Pairing.isBounded_indicator _).mono one, Pairing.isBounded_zero.mono (by linarith)]
  htLE u _ := by
    unfold marking; split_ifs with mem
    exacts [htLE_indicator.2 (height _ ⟨by linarith [mem.1], by linarith [mem.2]⟩), htLE_zero.mono (by positivity)]
  jumps := by
    refine ⟨J.image (· - (a + L)) ∪ {-L, 0}, le_trans ?_ card, fun u v le none => funext fun _ => ?_⟩
    · exact_mod_cast (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le Finset.card_le_two)
    have low := none (-L) (by simp)
    have high := none 0 (by simp)
    have same : u ∈ Icc (-L) 0 ↔ v ∈ Icc (-L) 0 := by simp only [mem_Icc] at low high ⊢; clear * - low high le; grind
    refine if_ctx_congr same (fun hv => congrArg _ ?_) fun _ => rfl
    have hu := same.2 hv
    exact step _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith, by linarith [hv.2]⟩ fun t ht mem =>
      none (t - (a + L)) (by simp [ht]) ⟨by linarith [mem.1], by linarith [mem.2]⟩

theorem dist_graph_affine_le (c : ℝ≥0) (d : ℝ) (y z : RealFiltration G.Sub) :
    dist (graph ((c • y).translate d)) (graph ((c • z).translate d)) ≤ c * dist y z :=
  (dist_graph_le ..).trans (by rw [dist_translate_translate, EuclideanCone.dist_smul_smul])

theorem relAt_graph_le {y z : RealFiltration G.Sub} {p : ℕ} {t s : ℝ} {c : ℝ≥0} (hp : p.Prime) (ht : 0 < t) (hs : 0 < s)
    (hc : c ≠ 0) (small : 2 * defect (t • P p) y z ≤ s ^ 4 * (t * log p)) (d : ℝ) :
    relAt P p (s * t) (graph ((c • y).translate d)) (graph ((c • z).translate d)) ≤ (1 + c) * s := by
  have pos := log_prime_pos hp
  refine (relAt_le_iff hp (by positivity)).2 <| (lengthMod_graph_le (s := c * s) (e := s ^ 2 * (t * log p))
    (depth_nonneg P p (by positivity)) (by positivity) fun b => ?_).trans (le_of_eq (by rw [size_depth hp]; ring))
  have : (b - c * s - d) / c = (b - d) / c - s := by field_simp; ring
  rw [step_translate, step_translate, step_smul hc, step_smul hc, this, ← smul_smul]
  refine (lengthMod_step_le_defect (depth_nonneg P p ht.le) y z _ hs.le).trans (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [G.dim_eq, size_depth hp]
  nlinarith [mul_pos ht pos]

variable (P) in
def family (θ a L : ℝ) (V : ℝ → G.Sub) (c : ℝ≥0) (d x : ℝ) : G.Sub :=
  graph ((c • bary P θ x a L fun p => V (x - log p)).translate d)

theorem exists_congruent (base : G.HasBaseCurve P) (hθ : 0 < θ) (hL : 0 < L) (hε : 0 < ε) {c : ℝ≥0} (hc : c ≠ 0) (d k : ℝ)
    (n : ℕ) : ∃ r > (0 : ℝ), ∃ x₀ : ℝ, ∀ (a : ℝ) (V : ℝ → G.Sub) (J : Finset ℝ), J.card ≤ n → StepOn V a L J →
      (∀ u ∈ Icc a (a + L), (V u).DegGE (-(k * exp (a + L)))) → ∀ x, a + x₀ ≤ x →
      (∀ v ∈ Icc x (x + r), dist (family P θ a L V c d x) (family P θ a L V c d v) ≤ ε) ∧
      ∀ p j : ℕ, distAt P p (r * exp x) (family P θ a L V c d x) (family P θ a L V c d (x + j * log p)) ≤ ε := by
  obtain ⟨C, γ, two, fibres⟩ := exists_hasFibres_unit base
  obtain ⟨κ, κ_def⟩ : ∃ κ, c * L⁻¹.toNNReal = κ := ⟨_, rfl⟩
  have hκ : κ ≠ 0 := κ_def ▸ mul_ne_zero hc (by simpa)
  obtain ⟨s, hs, s_le⟩ := exists_pos_mul_lt (half_pos hε) (1 + κ : ℝ)
  obtain ⟨M, hγ, long, card, tall, fine⟩ : ∃ M : ℝ, γ ≤ M ∧ L ≤ log M ∧ n + 2 ≤ M ∧ k / θ ≤ M ∧ 2 / s ^ 4 ≤ M :=
    ((eventually_ge_atTop _).and <| (tendsto_log_atTop.eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <|
      (eventually_ge_atTop _).and (eventually_ge_atTop _)).exists
  have one : 1 ≤ M := by linarith
  obtain ⟨t, ht, t_le⟩ := exists_pos_mul_lt hθ (C * (γ + log M))
  obtain ⟨r, hr, r_one, r_depth, r_small⟩ : ∃ r > (0 : ℝ), r ≤ 1 ∧ r ≤ s * t ∧ r ≤ ε / (κ * (14 * M ^ 2)) :=
    ⟨min 1 (min (s * t) (ε / (κ * (14 * M ^ 2)))), by positivity, by simp⟩
  obtain ⟨x₀, spread, far⟩ := ((Fibres.eventually_spread hr).and (tendsto_exp_atTop.eventually_ge_atTop (M ^ C))).exists
  refine ⟨r, hr, L + x₀, fun a V J hJ step height x hx => ?_⟩
  have hb : 0 < θ * exp (a + L) := by positivity
  have size := hasSize_marking step hb one long (le_trans (by gcongr) card) fun u hu =>
    ⟨(height u hu).1, le_trans (by nlinarith [(div_le_iff₀ hθ).1 tall, exp_pos (a + L)]) (height u hu).2⟩
  simp only [family, bary_eq_eta hθ hL, ← RealFiltration.mul_smul, κ_def]
  refine ⟨fun v hv => (dist_graph_affine_le ..).trans ?_, fun p j => ?_⟩
  · refine (mul_le_mul_of_nonneg_left (size.dist_eta_le _ G.dim_eq hb one spread r_one (by linarith [hv.1]) (by linarith)
      (abs_le.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩) _) κ.coe_nonneg).trans ?_
    linarith [(le_div_iff₀ (by positivity)).1 r_small]
  by_cases hp : p.Prime
  swap; · exact (distAt_of_not_prime hp).trans_le hε.le
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa using hε.le
  have sum := fibres.far hb hγ size (x := x - (a + L)) (far.trans (exp_le_exp.2 (by linarith))) hp (by simp) hj
    (δ := t * exp x) (by positivity) (by rw [mul_assoc θ, ← exp_add, add_sub_cancel]; nlinarith [exp_pos x])
  simp only [Finset.univ_unique, Finset.expect_singleton, Fibres.mismatch, Finset.sum_singleton,
    sub_add_eq_add_sub x (a + L)] at sum
  have pos := log_prime_pos hp
  have key {y z : RealFiltration G.Sub}
      (le : defect ((t * exp x) • P p) y z + defect ((t * exp x) • P p) z y ≤ t * exp x * log p / M) :
      relAt P p (r * exp x) (graph ((κ • y).translate d)) (graph ((κ • z).translate d)) ≤ ε / 2 := by
    refine (relAt_mono_depth (by rw [← mul_assoc]; gcongr)).trans
      ((relAt_graph_le (t := t * exp x) hp (by positivity) hs hκ ?_ d).trans s_le.le)
    have : t * exp x * log p / M ≤ t * exp x * log p / (2 / s ^ 4) := by gcongr
    rw [div_div_eq_mul_div] at this
    linarith [defect_nonneg (depth_nonneg P p (t := t * exp x) (by positivity)) z y]
  exact (add_le_add (key sum) (key ((add_comm ..).trans_le sum))).trans (add_halves ε).le

theorem rational_family (base : G.HasBaseCurve P) (hθ : 0 < θ) (hL : 0 < L) (step : StepOn V a L J) {c : ℝ≥0} (hc : c ≠ 0)
    (d : ℝ) : Rational P atTop (family P θ a L V c d) := by
  have two := (eventually_weight hL a one_pos).mono fun _ h => h.2
  refine .of_approx fun η hη => ?_
  obtain ⟨e, he, e_le⟩ := exists_pos_mul_lt hη (c * 2 : ℝ)
  choose f fin near using fun S : G.Sub => G.dense_finDeg.exists_dist_lt S (pow_pos he 2)
  refine ⟨family P θ a L (fun u => f (V u)) c d, rational_iff.2 fun ε hε => ?_, two.mono fun x two => ?_⟩
  · obtain ⟨m, bound⟩ := (step.comp fun S => Bundle.Sub.deg (f S)).finite.bddBelow
    obtain ⟨r, hr, x₀, h⟩ := exists_congruent base hθ hL hε hc d (-m / exp (a + L)) J.card
    refine .of_bounds (k := c * (θ * L)) (N := 0) hr hr ?_
    filter_upwards [two, eventually_ge_atTop (a + x₀)] with x two far
    obtain ⟨cont, cong⟩ := h a _ J le_rfl (step.comp f) (fun u hu => ⟨fin _, by simpa using bound ⟨u, hu, rfl⟩⟩) x far
    exact ⟨cont, .of_degGE (degGE_graph ((((htLE_primeRange_barycentre hθ hL two).smul c).translate d).mono (le_of_eq (by ring)))) hε.le,
      fun p _ _ _ => by simpa using cong p 1⟩
  · refine (dist_graph_affine_le ..).trans ((mul_le_mul_of_nonneg_left
      (dist_bary_le hθ hL (fun p => (dist_comm ..).trans_le (near _).le) he.le) c.coe_nonneg).trans ?_)
    nlinarith [mul_nonneg c.coe_nonneg he.le]

theorem family_one : family P θ a L V 1 0 = fun x => graph (bary P θ x a L fun p => V (x - log p)) := by
  ext; simp only [family, RealFiltration.one_smul, RealFiltration.translate_zero]

theorem rational_graph (base : G.HasBaseCurve P) (hθ : 0 < θ) (hL : 0 < L) (step : StepOn V a L J) :
    Rational P atTop fun x => graph (bary P θ x a L fun p => V (x - log p)) :=
  family_one (P := P) (V := V) ▸ rational_family base hθ hL step one_ne_zero 0

end FontaineMazurTheory.Monodromy.Bary
