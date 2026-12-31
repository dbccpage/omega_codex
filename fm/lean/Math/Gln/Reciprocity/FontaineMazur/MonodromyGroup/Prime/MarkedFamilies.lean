import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Prime.Sandwich
import Gln.Reciprocity.FontaineMazur.Ground.Slope.LatticeHarderNarasimhan
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Morphism
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Gluing
import Gln.Reciprocity.FontaineMazur.Primes.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Rational
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Bundle Primes

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V V₁ V₂ z : ℝ → G.Sub} {N₁ N₂ s s' ε θ a L : ℝ}

namespace TwiceMarked

theorem mul_relVal_step_le (Y Z : G.Lat) (a b : ℝ) : (b - a) * relVal (Y.hn.step b) (Z.hn.step a) ≤ dist Y Z := by
  have len := mapLength_le_add (Y.hn.step b) (Z.hn.step a) Y Z Z Z
  rw [mapLength_eq_zero_iff.2 (mapsInto_of_lat_le le_rfl _ _), relVal_eq_zero_iff.2 (le_refl Z)] at len
  linarith [(Morphism.of_mapLength_le len).relVal_le (Y.slopesGE_step_harderNarasimhan b) (Z.slopesLE_step_harderNarasimhan a) bot_le le_top,
    dist_eq_relVal_add_relVal Y Z, relVal_nonneg Z Y]

theorem supported {s : Finset ℕ} {d : ℕ → Λ} (apart : Depth.Apart s d) (S : ℕ → G.Sub) :
    ∀ i ∈ s, ((S i).red (d i)).SupportedOn (d i) := fun i hi => (Sub.boundedBy_red (apart.1 i hi) _).supportedOn

theorem red_inf_red {s t : Finset ℕ} {d : ℕ → Λ} (apart : Depth.Apart s d) (le : t ⊆ s) (S T : G.Sub) :
    S.red (∑ i ∈ t, d i) ⊓ T.red (∑ i ∈ s \ t, d i) = Lat.glue s fun i => (if i ∈ t then S else T).red (d i) := by
  have key {w : Finset ℕ} (le : w ⊆ s) (S : ℕ → G.Sub) (X : G.Lat) := Lat.le_glue_iff (X := X) (apart.subset le)
    (supported (apart.subset le) S) fun i hi => Sub.red_le_o (apart.1 i (le hi)) _
  refine eq_of_forall_le_iff fun X => ?_
  rw [← Lat.glue_red (apart.subset le), ← Lat.glue_red (apart.subset Finset.sdiff_subset), le_inf_iff, key le,
    key Finset.sdiff_subset, key subset_rfl]
  grind

def primes (a L x : ℝ) : Finset ℕ := between (exp (x - (a + L))) (exp (x - a))

theorem mem_primes {x : ℝ} {p : ℕ} : p ∈ primes a L x ↔ p.Prime ∧ a ≤ x - log p ∧ x - log p ≤ a + L := by
  rw [primes, mem_between_exp]
  exact and_congr_right fun _ => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

theorem eventually_large (a L N : ℝ) : ∀ᶠ x in atTop, ∀ p ∈ primes a L x, N < p := by
  filter_upwards [eventually_ge_atTop (N + a + L)] with x hx p hp
  linarith [(mem_between.1 hp).2.1, add_one_le_exp (x - (a + L))]

theorem eventually_size (P : PrimeDepths Λ) (θ a : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : ∀ᶠ x in atTop,
    |size (∑ p ∈ primes a L x, (θ * exp (x - log p)) • P p) - θ * L * exp x| ≤ ε * exp x := by
  have lim := ((hasDensity_one.tendsto_sum_exp_mul hL).comp
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-(a + L)) tendsto_id))).const_mul θ
  filter_upwards [Metric.tendsto_nhds.1 lim ε hε] with x h
  simp only [Function.comp, id, ← exp_add, ← sub_eq_add_neg, show L + (x - (a + L)) = x - a by ring, mul_one, one_mul] at h
  have : size (∑ p ∈ primes a L x, (θ * exp (x - log p)) • P p) = θ * (∑ p ∈ primes a L x, log p / p) * exp x := by
    rw [P.size_sum_smul fun p hp => (mem_primes.1 hp).1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [exp_sub, exp_log (Nat.cast_pos.2 (mem_primes.1 hp).1.pos)]
    ring
  rw [this, ← sub_mul, abs_mul, abs_exp]
  exact mul_le_mul_of_nonneg_right h.le (exp_pos x).le

theorem barycentre_indicator {s : Finset ℕ} {d : ℕ → Λ} (apart : Depth.Apart s d) (S : ℕ → G.Sub) :
    (barycentre s d fun i => .indicator (S i)) =
      (Lat.glue s fun i => (S i).red (d i)).hn.translate (size (∑ i ∈ s, d i)) := by
  have := Lat.sum_smul_vadd_glue apart (supported apart S) fun _ => 1
  simp only [one_smul] at this
  rw [← harderNarasimhan_dataLat_eq_barycentre apart fun i _ => Pairing.isBounded_indicator (S i), ← Lat.harderNarasimhan_vadd, this]
  exact congrArg Lat.hn (Lat.glue_congr fun i hi => filtLat_indicator (apart.1 i hi) _)

theorem sandwich_glue (base : G.HasBaseCurve P) (hθ : 0 < θ) (hL : 0 < L) (lt : s < s')
    (jumps : ∃ J : Finset ℝ, ∀ u ∈ Icc a (a + L), ∀ v ∈ Icc u (a + L), (∀ t ∈ J, t ∉ Icc u v) → z u = z v) :
    Sandwich P (fun x => G.tensor.left ((Lat.glue (primes a L x) fun p =>
        (z (x - log p)).red ((θ * exp (x - log p)) • P p)).hn.step (s' * exp x)))
      fun x => G.tensor.left ((Lat.glue (primes a L x) fun p =>
        (z (x - log p)).red ((θ * exp (x - log p)) • P p)).hn.step (s * exp x)) := by
  obtain ⟨J, step⟩ := jumps
  obtain ⟨g, hg, rfl⟩ : ∃ g > (0 : ℝ), s' = s + 3 * g := ⟨(s' - s) / 3, by linarith, by ring⟩
  have hc : (θ * L / g).toNNReal ≠ 0 := (toNNReal_pos.2 (by positivity)).ne'
  refine fun ε hε => ⟨_, Bary.rational_family base hθ hL step hc (-((s + g + θ * L) / g)), ?_⟩
  filter_upwards [eventually_size P θ a hL.le hg] with x total
  rw [abs_le] at total
  have steps (t : ℝ) :
      (((θ * L / g).toNNReal • Bary.bary P θ x a L fun p => z (x - log p)).translate (-((s + g + θ * L) / g))).step t =
        (Lat.glue (primes a L x) fun p => (z (x - log p)).red ((θ * exp (x - log p)) • P p)).hn.step
          ((t * g + s + g + θ * L) * exp x - size (∑ p ∈ primes a L x, (θ * exp (x - log p)) • P p)) := by
    rw [RealFiltration.step_translate, RealFiltration.step_smul hc, Bary.bary,
      RealFiltration.step_smul (toNNReal_pos.2 (by positivity)).ne', barycentre_indicator (Bary.apart P hθ x _),
      RealFiltration.step_translate, coe_toNNReal _ (by positivity), coe_toNNReal _ (by positivity)]
    congr 2
    field_simp
    ring
  constructor <;> refine (relVal_nonpos_iff.2 ?_).trans hε.le
  · refine le_trans ?_ (left_step_le_graph _)
    rw [steps]
    exact G.tensor.left_mono (RealFiltration.antitone_step _ (by linarith))
  · refine (graph_le_left_step _).trans ?_
    rw [steps]
    exact G.tensor.left_mono (RealFiltration.antitone_step _ (by linarith))

theorem distAt_round_le {x : ℝ} {p : ℕ} (hθ : 0 < θ) (inv : ∀ u ≥ a - θ, InvariantAt P univ ε θ V u) (ge : a ≤ x - log p)
    (large : θ⁻¹ ≤ p) : distAt P p (θ * exp (x - log p)) (V (⌊(x - log p) / θ⌋ * θ)) (V x) ≤ 2 * ε := by
  have lower := Int.sub_floor_div_mul_nonneg (x - log p) hθ
  have upper := Int.sub_floor_div_mul_lt (x - log p) hθ
  have congr := (inv (x - log p) (by linarith)).distAt_le p trivial large
  rw [sub_add_cancel] at congr
  rw [two_mul]
  exact (distAt_triangle _ (V (x - log p)) _).trans (add_le_add
    (distAt_le_dist.trans ((inv _ (by linarith)).dist_le _ ⟨by linarith, by linarith⟩)) congr)

end TwiceMarked

open TwiceMarked in
theorem exists_twice_marked (base : G.HasBaseCurve P) (h₁ : Rational P atTop V₁) (h₂ : Rational P atTop V₂) (pos₁ : 0 < N₁)
    (pos₂ : 0 < N₂) (lt : s < s') (hε : 0 < ε) (p : ℕ) :
    ∃ B : ℝ → G.Sub, Rational P atTop B ∧ ∀ᶠ u in atTop, ∃ δ₁ δ₂ : Λ, 0 ≤ δ₁ ∧ P p ⊓ δ₂ = 0 ∧
      |size δ₁ - N₁ * exp u| ≤ ε * exp u ∧ |size δ₂ - N₂ * exp u| ≤ ε * exp u ∧
      relVal (G.tensor.left (((V₁ u).red δ₁ ⊓ (V₂ u).red δ₂).hn.step (s' * exp u))) (B u) ≤ ε ∧
      relVal (B u) (G.tensor.left (((V₁ u).red δ₁ ⊓ (V₂ u).red δ₂).hn.step (s * exp u))) ≤ ε := by
  obtain ⟨g, hg, rfl⟩ : ∃ g > (0 : ℝ), s' = s + 3 * g := ⟨(s' - s) / 3, by linarith, by ring⟩
  obtain ⟨e, he, eq⟩ : ∃ e > (0 : ℝ), 2 * e * (N₁ + N₂ + ε / 2) = g * (ε / 2) :=
    ⟨g * (ε / 2) / (2 * (N₁ + N₂ + ε / 2)), by positivity, by field_simp⟩
  obtain ⟨θ, hθ : 0 < θ, inv₁, inv₂⟩ := (eventually_mem_nhdsWithin.and
    ((rational_iff.1 h₁ e he).eventually.and (rational_iff.1 h₂ e he).eventually)).exists
  obtain ⟨a, inv⟩ : ∃ a, ∀ u ≥ a - θ, InvariantAt P univ e θ V₁ u ∧ InvariantAt P univ e θ V₂ u :=
    have ⟨a, h⟩ := eventually_atTop.1 (inv₁.and inv₂)
    ⟨a + θ, fun u hu => h u (by linarith)⟩
  obtain ⟨L₁, hL₁, rfl⟩ : ∃ L > (0 : ℝ), N₁ = θ * L := ⟨N₁ / θ, by positivity, by field_simp⟩
  obtain ⟨L₂, hL₂, rfl⟩ : ∃ L > (0 : ℝ), N₂ = θ * L := ⟨N₂ / θ, by positivity, by field_simp⟩
  let z (u : ℝ) := (if u ≤ a + L₁ then V₁ else V₂) (⌊u / θ⌋ * θ)
  have jumps : ∃ J : Finset ℝ, ∀ u ∈ Icc a (a + (L₁ + L₂)), ∀ v ∈ Icc u (a + (L₁ + L₂)), (∀ t ∈ J, t ∉ Icc u v) → z u = z v := by
    refine ⟨insert (a + L₁) ((Finset.Icc ⌊a / θ⌋ ⌊(a + (L₁ + L₂)) / θ⌋).image fun n : ℤ => n * θ), fun u hu v hv h => ?_⟩
    have mono {u v : ℝ} (le : u ≤ v) : ⌊u / θ⌋ ≤ ⌊v / θ⌋ := Int.floor_mono (div_le_div_of_nonneg_right le hθ.le)
    have side : u ≤ a + L₁ ↔ v ≤ a + L₁ :=
      ⟨fun le => le_of_not_ge fun ge => h _ (Finset.mem_insert_self _ _) ⟨le, ge⟩, hv.1.trans⟩
    have cell : ⌊u / θ⌋ = ⌊v / θ⌋ := (mono hv.1).antisymm (Int.le_floor.2 ((le_div_iff₀ hθ).2 (le_of_not_ge fun ge =>
      h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨mono (hu.1.trans hv.1), mono hv.2⟩)))
        ⟨ge, sub_nonneg.1 (Int.sub_floor_div_mul_nonneg v hθ)⟩)))
    simp only [z, side, cell]
  obtain ⟨B, hB, between⟩ := sandwich_glue (s := s + g) (s' := s + 2 * g) base hθ (add_pos hL₁ hL₂) (by linarith) jumps
    _ (half_pos hε)
  refine ⟨B, hB, ?_⟩
  filter_upwards [between, eventually_large a (L₁ + L₂) θ⁻¹, eventually_large a (L₁ + L₂) p,
    eventually_size P θ a hL₁.le (half_pos hε), eventually_size P θ a (add_pos hL₁ hL₂).le (half_pos hε)]
    with x between large other first whole
  have sub : primes a L₁ x ⊆ primes a (L₁ + L₂) x := between_mono (exp_le_exp.2 (by linarith)) le_rfl
  have apart := (P.apart (primes a (L₁ + L₂) x)).smul (f := fun q : ℕ => θ * exp (x - log q)) fun _ _ => by positivity
  have pos := exp_pos x
  rw [abs_le] at first whole
  refine ⟨∑ q ∈ primes a L₁ x, (θ * exp (x - log q)) • P q,
    ∑ q ∈ primes a (L₁ + L₂) x \ primes a L₁ x, (θ * exp (x - log q)) • P q, (apart.subset sub).sum_nonneg,
    Depth.inf_sum_eq_zero (P.nonneg p) fun q hq => ?_, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · simpa only [one_smul] using Depth.smul_inf_smul_eq_zero (P.disjoint (Nat.cast_lt.1 (other q (Finset.sdiff_subset hq))).ne)
      zero_le_one (mul_pos hθ (exp_pos (x - log q))).le
  · rw [Finset.sum_sdiff_eq_sub sub, size_sub]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [red_inf_red apart sub]
  have near := (Lat.dist_glue apart (supported apart fun q => z (x - log q))
    (supported apart fun q => if q ∈ primes a L₁ x then V₁ x else V₂ x)).trans_le (c := g * exp x * (ε / 2)) <| calc
    _ ≤ 2 * e * size (∑ q ∈ primes a (L₁ + L₂) x, (θ * exp (x - log q)) • P q) := by
      rw [P.size_sum_smul fun q hq => (mem_primes.1 hq).1, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨prime, ge, -⟩ := mem_primes.1 hq
      rw [dist_red_eq_mul_distAt, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp only [z, mem_primes, prime, ge, true_and]
      split_ifs
      exacts [distAt_round_le hθ (fun u h => (inv u h).1) ge (large q hq).le,
        distAt_round_le hθ (fun u h => (inv u h).2) ge (large q hq).le]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left whole.2 he.le, congrArg (· * exp x) eq]
  generalize (Lat.glue (primes a (L₁ + L₂) x) fun q => (z (x - log q)).red _) = W at near between
  generalize Lat.glue (E := G.toBundle) (primes a (L₁ + L₂) x) _ = W' at near ⊢
  have close {Y Z : G.Lat} {b c : ℝ} (near : dist Y Z ≤ g * exp x * (ε / 2)) (eq : c - b = g) :
      relVal (G.tensor.left (Y.hn.step (c * exp x))) (G.tensor.left (Z.hn.step (b * exp x))) ≤ ε / 2 := by
    have := (mul_relVal_step_le Y Z (b * exp x) (c * exp x)).trans near
    rw [← sub_mul, eq] at this
    simpa using le_of_mul_le_mul_left this (mul_pos hg pos)
  exact ⟨(relVal_triangle _ _ _).trans ((add_le_add (close (dist_comm W W' ▸ near) (by ring)) between.1).trans (add_halves ε).le),
    (relVal_triangle _ _ _).trans ((add_le_add between.2 (close near (by ring))).trans (add_halves ε).le)⟩

end FontaineMazurTheory.Monodromy
