import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.ShortestVectorDeterminesLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.PolytopalDivisorPrimes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.ConvexDivisorCancellation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.LinePolarisation
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.BaseDivisors

noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders Filter Topology NumberField
open Robustness.Polytopes (IsHull)
open Infinity.True (IsBasic)

local notation "Cvx" => Grand.Limit.IsConvex

variable {n : ℕ} [NeZero n] {θ : ℝ}

theorem exists_moved (g : GL (Fin n) 𝔸) (φ) : ∃ ψ, ∀ c : Chain n, (g • c).G φ = c.G ψ :=
  ⟨g⁻¹ • φ - φ 0 • g⁻¹ • Chain.origin n - (∫ x, φ x) • g⁻¹ • Grand.Test.mirror (Chain.origin n), fun _ => by simp [Chain.smul_G]⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]

variable (n) in
theorem exists_pure : ∃ M, ∀ ⦃c : Chain n⦄ ⦃s σ⦄, c.IsFixed → IsPlain c → |σ - s| ≤ 1 / 10 → graph c σ ≠ 0 → IsPure s M σ (square c) := by
  refine (exists_turning n).imp fun M keeps c s σ f plain near on => ?_
  have back : IsPlain c.mirror := fun N ne => by
    obtain ⟨h, -, -, stays⟩ := exists_frame f on
    have zero : (Tube.view c h).zp N = 0 := by simp [Chain.zp, Tube.view, plain N ne]
    have := (stays.mirror_zp_eq_of_min_lt_duration ne ((min_le_left ..).trans_lt (zero.trans_lt stays.duration_pos))).trans zero
    rw [Tube.view_mirror_zParameter, mul_eq_zero_iff_left (𝔸.absDet_pos _).ne'] at this
    simp [c.mirror.anomaly_nat ne, this, stays.sharp_view.2]
  exact ⟨⟨fun N ne => by simpa [square] using plain N ne, fun N ne => by rw [square, Tube.mirror_anomaly _ (mod_cast ne), back N ne, mul_zero]⟩,
    ⟨turns f, turns_mirror f⟩, keeps f plain.sharp, near, fun t => densityTime_square (c := c) ▸ not_imp_comm.1 (((graph_cases f on).resolve_left fun ⟨v, l, _⟩ =>
      l.ne' (by simp [Chain.zFin, Chain.zp, plain _ c.leg_prime.ne_zero])).2 t)⟩

theorem exists_plus (s : ℝ) (φ) (pos : 0 < θ) : ∃ χ, ∀ ⦃c : Chain n⦄ ⦃σ⦄, c.IsFixed → IsPlain c → |σ - s| ≤ 1 / 10 → graph c σ ≠ 0 → |c.G χ - max (c.G φ) 0| ≤ θ * graph c σ := by
  obtain ⟨⟨M, pure⟩, ψ, first⟩ := And.intro (exists_pure n) (exists_moved (squareFrame n) φ)
  obtain ⟨χ, part⟩ := exists_part s M ψ (half_pos pos)
  refine (exists_moved (squareFrame n)⁻¹ χ).imp fun _ second c σ f plain near on => ?_
  have := part (pure f plain near on)
  rwa [densityTime_square, ← first, square, second, smul_inv_smul, mul_div_cancel₀ _ two_ne_zero] at this

def Tiny {P₀ P : Type} [Divisors P₀] [Divisors P] (π : P → P₀) (K : Set P₀) (θ : ℝ) (e : P₀ → ℝ) : Prop := ∃ R, IsDiff R ∧ (∀ p, R (π p) ≤ θ * majorant p) ∧ ∀ p ∈ K, |e p| ≤ R p

def Fits {P₀ P : Type} [Divisors P₀] [Divisors P] (π : P → P₀) (K : Set P₀) (𝒰 : Submodule ℚ (P → ℝ)) (Z : P → ℝ) : Prop := ∀ θ > 0, ∃ Q A S, (IsHull Q ∧ IsHull A ∧ IsHull S) ∧
  (IsMax 𝒰 (S ∘ π) ∧ 0 ≤ S) ∧ (∀ p, |Z p - Q (π p)| ≤ θ * majorant p) ∧ Tiny π K θ (Q + A - S)

variable {P₀ P : Type} {d₀ d : ℕ} [Meets d₀ P₀] [Divisors P] {X₀ : Summit.Model P₀ (d₀ + 1)} {X : Summit.Model P d} {π : P → P₀} {c : P₀ → Chain n} {u : P₀ → ℝ} {Z : P → ℝ} {s : ℝ}
  (chains : IsChains c) (hom : X₀.Hom X (· ∘ π)) (zone : ∀ p, IsPlain (c p) → 0 < u p → ∃ σ, |σ - s| ≤ 1 / 10 ∧ graph (c p) σ ≠ 0)
include chains hom zone

theorem exists_unit : ∃ R, (IsHull R ∧ R ∘ π ≤ majorant) ∧ ∀ ⦃Z⦄, IsBasic (c ∘ π) 0 Z → ∀ θ > 0, ∃ Q χ, IsHull Q ∧ (∀ p, |Z p - Q (π p)| ≤ θ * majorant p) ∧
    ∀ p, IsPlain (c p) → 0 < u p → |Q p - (c p).G χ| ≤ θ * R p := by
  have zero : IsHull (0 : P₀ → ℝ) := .of_unit (zero_mem _)
  obtain ⟨R, top, R0, C, C0, above⟩ : ∃ R, (IsHull R ∧ R ∘ π ≤ majorant) ∧ (∀ p, 0 ≤ R p) ∧ ∃ C > 0, ∀ p σ, |σ - s| ≤ 1 / 10 → graph (c p) σ ≠ 0 → C * graph (c p) σ ≤ R p := by
    have hull := (IsHull.of_unit (chains.unit (thetaUnit n 0).1)).sup zero
    obtain ⟨m, size⟩ := (hom.isPull.convex hull.convex).exists_size
    obtain ⟨⟨t, t0, small⟩, _, decays⟩ := And.intro (exists_pos_mul_lt one_pos m) (decays_profile n 0)
    obtain ⟨x, x0, low⟩ := (isCompact_closedBall s (1 / 10)).exists_forall_le' decays.continuous.continuousOn fun σ _ => profile_pos (le_two n) σ
    refine ⟨_, ⟨hull.smul t0.le, fun p => (mul_le_mul_of_nonneg_left (le_of_abs_le (size p)) t0.le).trans (by nlinarith only [small, majorant_pos p])⟩,
      fun _ => mul_nonneg t0.le (le_max_right ..), t * x, by positivity, fun p σ near on => ?_⟩
    rw [mul_assoc, mul_comm x]
    exact mul_le_mul_of_nonneg_left (le_max_of_le_left ((mul_le_mul_of_nonneg_left (by simpa using low σ near) (graph_nonneg ..)).trans
      (le_hasSum (hasSum_thetaUnit (chains.fixed p) (isFinite_of_graph (chains.fixed p) on) 0) σ fun _ _ => mul_nonneg (graph_nonneg ..) (profile_pos (le_two n) _).le))) t0.le
  refine ⟨R, top, fun Z basic => ?_⟩
  have m0 (p : P) := (majorant_pos p).le
  induction basic with intro θ pos
  | unit f => exact ⟨_, f, .of_unit (chains.unit f), fun p => by simpa using mul_nonneg pos.le (m0 p), fun p _ _ => by simpa using mul_nonneg pos.le (R0 p)⟩
  | line => exact ⟨0, 0, zero, fun p => by simpa using mul_nonneg pos.le (m0 p), fun p _ _ => by simpa using mul_nonneg pos.le (R0 p)⟩
  | add _ _ a b =>
    obtain ⟨⟨A, φ, a, a₁, a₂⟩, B, ψ, b, b₁, b₂⟩ := And.intro (a _ (half_pos pos)) (b _ (half_pos pos))
    refine ⟨_, φ + ψ, a.add b, fun p => ?_, fun p x y => ?_⟩ <;> simp only [Pi.add_apply, map_add] <;> grw [add_sub_add_comm, abs_add_le]
    exacts [by linarith only [a₁ p, b₁ p], by linarith only [a₂ p x y, b₂ p x y]]
  | @smul _ t z _ a =>
    obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos t
    obtain ⟨A, φ, a, a₁, a₂⟩ := a δ δ0
    refine ⟨_, t • φ, a.smul z, fun p => ?_, fun p x y => ?_⟩ <;> simp only [Pi.smul_apply, map_smul, smul_eq_mul] <;> rw [← mul_sub, abs_mul, abs_of_nonneg z]
    exacts [by grw [a₁, ← mul_assoc, small]; exact m0 p, by grw [a₂ p x y, ← mul_assoc, small]; exact R0 p]
  | sup _ _ a b =>
    obtain ⟨⟨A, φ, a, a₁, a₂⟩, B, ψ, b, b₁, b₂⟩ := And.intro (a _ (half_pos pos)) (b _ (half_pos pos))
    obtain ⟨χ, plus⟩ := exists_plus s (φ - ψ) (mul_pos (half_pos pos) C0)
    refine ⟨_, χ + ψ, a.sup b, fun p => ((abs_max_sub_max_le_max ..).trans (max_le (a₁ p) (b₁ p))).trans (by grw [half_le_self pos.le]; exact m0 p), fun p x y => ?_⟩
    obtain ⟨σ, near, on⟩ := zone p x y
    replace plus := plus (chains.fixed p) x near on
    grw [mul_assoc, above p σ near on, map_sub, ← sub_self ((c p).G ψ), max_sub_sub_right, sub_sub_eq_add_sub, ← map_add, abs_sub_comm] at plus
    exact ((abs_sub_le ..).trans (add_le_add ((abs_max_sub_max_le_max ..).trans (max_le (a₂ p x y) (b₂ p x y))) plus)).trans_eq (by ring)
  | limit v _ near a =>
    obtain ⟨A, φ, a, a₁, a₂⟩ := a _ (half_pos pos) _ (half_pos pos)
    exact ⟨A, φ, a, fun p => ((abs_sub_le ..).trans (add_le_add (near _ (half_pos pos) p) (a₁ p))).trans_eq (by ring), fun p x y => by grw [a₂ p x y, half_le_self pos.le]; exact R0 p⟩

theorem fits_of_basic (𝒰) (basic : IsBasic (c ∘ π) 0 Z) : Fits π {p | IsPlain (c p) ∧ 0 < u p} 𝒰 Z := fun θ pos =>
  let ⟨_, ⟨hull, top⟩, near⟩ := exists_unit chains hom zone; let ⟨Q, χ, poly, first, second⟩ := near basic θ pos
  ⟨Q, _, 0, ⟨poly, .of_unit (neg_mem (chains.unit χ)), .of_unit (zero_mem _)⟩, ⟨⟨Unit, inferInstance, 0, fun _ => zero_mem 𝒰, by simp⟩, le_rfl⟩, first, _, isDiff_of (hull.smul pos.le),
    fun p => mul_le_mul_of_nonneg_left (top p) pos.le, fun p k => by simpa [sub_eq_add_neg] using second p k.1 k.2⟩

omit zone in
set_option maxHeartbeats 1600000 in
theorem eventually_cancels (vol : X₀.vol = Tests.volume) (diff : IsDiff u) {w : P₀ → ℝ} (unit : w ∈ units P₀) {g E : P → ℝ} (more : (w - u)⁺ ∘ π ≤ g)
    {𝒰} (fits : ∀ j : ℕ, Fits π {p | IsPlain (c p) ∧ 0 < u p} 𝒰 ((j : ℝ) • (Z - E))) (E0 : 0 ≤ E) (null : HasNarrowDenominator X E (fibres (c ∘ π) · + g)) (cZ : Cvx Z) :
    ∀ᶠ H in Fibres.polars P, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → Cancels X 𝒰 (fibres (c ∘ π) · + g) (w ∘ π) H Z := by
  have cM : Cvx (majorant : P → ℝ) := Divisors.majorant_mem
  have zero : IsHull (0 : P₀ → ℝ) := .of_unit (zero_mem _); have band : IsHull w⁺ := (IsHull.of_unit unit).sup zero; have supportCondition := diff.sup (isDiff_of zero)
  have key (j : ℕ) {θ : ℝ} (pos : 0 < θ) : ∃ U F S, (Cvx (U + S - j • Z) ∧ IsMax 𝒰 S ∧ Cvx S ∧ 0 ≤ S) ∧ (∀ p, 0 ≤ F p ∧ -F p ≤ U p ∧ U p ≤ 4 * θ * majorant p + F p) ∧ 
      HasNarrowDenominator X (F ⊓ (w ∘ π)⁺) (fibres (c ∘ π) · + g) := by
    obtain ⟨Q, A, S, ⟨poly, hA, hS⟩, ⟨own, S0⟩, first, R, hull, top, second⟩ := fits j θ pos
    have rest : 0 ≤ (j : ℝ) • E := smul_nonneg j.cast_nonneg E0
    let e := Q + A - S
    have diff : IsDiff e := (isDiff_of (poly.add hA)).sub (isDiff_of hS)
    refine ⟨fun p => j * Z p + A (π p) - S (π p) + 2 * θ * majorant p, (e ⊔ (0 - e) - R)⁺ ∘ π + (j : ℝ) • E, S ∘ π,
      ⟨((hom.isPull.convex hA.convex).add (cM.const_mul (c := 2 * θ) (by positivity))).congr fun _ => by simp; ring, own, hom.isPull.convex hS.convex, fun _ => S0 _⟩, fun p => ?_,
      HasNarrowDenominator.mono (F := (e ⊔ (0 - e) - R)⁺ ∘ π ⊓ (w ∘ π)⁺ + (j : ℝ) • E) (.add (fun δ δ0 => ?_) (null.mono E0 j le_rfl) fun _ _ o _ =>
        add_le_add (add_le_add le_rfl (chainWeight_le_factorial _ (Nat.factorial_dvd_factorial o))) le_rfl) (add_nonneg (le_inf (fun _ => le_max_right ..) (posPart_nonneg _)) rest) 1
        (by rw [one_smul, inf_add]; exact inf_le_inf_left _ (le_add_of_nonneg_right rest))⟩
    · have x := abs_le.1 (first p); have y := top p
      have z := max_le_iff.1 (sub_le_iff_le_add.1 (le_posPart (max (e (π p)) (0 - e (π p)) - R (π p))))
      specialize rest p; dsimp [e] at x y z rest ⊢; exact ⟨add_nonneg (posPart_nonneg _) rest, by linarith only [x.1, y, z.2, rest], by linarith only [x.2, y, z.1]⟩
    obtain ⟨m, size⟩ := (hom.isPull.convex (Divisors.majorant_mem (P := P₀))).exists_size
    obtain ⟨t, t0, small⟩ := exists_pos_mul_lt δ0 m
    obtain ⟨k, eff⟩ := fading_plain vol chains.unit ((((diff.sup ((isDiff_of zero).sub diff)).sub hull).sup (isDiff_of zero)).inf supportCondition)
      (fun p x => (le_or_gt (u p) 0).elim (fun l => min_le_of_right_le (max_le l le_rfl)) fun l => min_le_of_left_le (max_le (by rw [zero_sub]; exact sub_nonpos.2 (second p ⟨x, l⟩)) le_rfl)) t0
    refine ⟨k, k + 1, (eff.pull hom).mono fun p => sub_le_sub ((mul_le_mul_of_nonneg_left (le_of_abs_le (size p)) t0.le).trans (by dsimp; nlinarith only [small, majorant_pos p]))
      (posPart_mono (?_ : (_ : ℝ) ≤ _))⟩
    have key (f a b : ℝ) {g : ℝ} (z : 0 ≤ g) : min f a⁺ - (k + 1) • (g + (a - b)⁺) ≤ min f b⁺ - k • g := by
      have : min f a⁺ ≤ min f b⁺ + (a - b)⁺ := by simp only [posPart_def]; clear * -; grind
      simp only [nsmul_eq_mul]; push_cast; linarith only [this, z, show 0 ≤ k * (a - b)⁺ by positivity]
    exact (sub_le_sub_left (nsmul_le_nsmul_right (add_le_add le_rfl (more p)) _) _).trans (key _ _ _ (fibres_nonneg ..))
  choose U F S cv bound fades using fun i : ℕ × ℕ => key i.1 (Nat.one_div_pos_of_nat (n := i.2))
  have cm (i : ℕ × ℕ) : Cvx ((4 * (1 / (i.2 + 1)) : ℝ) • majorant + S i) := (cM.const_mul (by positivity)).add (cv i).2.2.1
  have cU (i) := Divisors.smul_mem (d.cast_add_one_pos (α := ℝ)).le (Divisors.sup_mem (show Cvx (U i + S i) from ((cv i).1.add (cZ.const_mul i.1.cast_nonneg)).congr (by simp)) (cm i))
  have cu (k : ℕ) : Cvx (k • (w ∘ π)⁺) := nsmul_mem (S := (convex P).Convex) (hom.isPull.convex band.convex) k
  filter_upwards [eventually_deg cM, eventually_countable_forall.2 fun i => (eventually_deg (cU i)).and (eventually_countable_forall.2 fun k => (eventually_deg (cu k)).and
    (eventually_deg (Divisors.sup_mem (cU i) (Divisors.add_mem (cu k) (Divisors.smul_mem (d.cast_add_one_pos (α := ℝ)).le (cm i)))))),
    eventually_countable_forall.2 fun i => eventually_deg (cv i).2.2.1] with H mM mem mS ⟨δ, δ0, large⟩ j θ pos
  obtain ⟨t, -, (dom : Cvx (t • H.1 - majorant))⟩ := id mM
  have tiny (x : ℝ) {y : ℝ} (pos : 0 < y) := ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4).const_mul (d + 1 : ℝ)).mul_const x).eventually_le_const (u := y) (by simpa)
  obtain ⟨i, first, second⟩ := ((tiny t (half_pos pos)).and (tiny 1 (mul_pos pos δ0))).exists
  obtain ⟨η, η0, eq⟩ : ∃ η > (0 : ℝ), 4 * (1 / (i + 1 : ℝ)) = η := ⟨_, by positivity, rfl⟩
  specialize mem (j, i); specialize bound (j, i); dsimp only at mem bound; rw [eq] at first second mem bound
  have low := (Deg H).smul_mem (d + 1 : ℝ) (add_mem ((Deg H).smul_mem η mM) (mS (j, i))); have F0 : 0 ≤ F (j, i) ⊓ (w ∘ π)⁺ := le_inf (bound · |>.1) (posPart_nonneg _)
  refine ⟨U (j, i), ⟨_, sub_mem mem.1 low⟩, ⟨_, mS (j, i)⟩, (cv _).1, (cv _).2,
    ⟨⟨θ / 2, half_pos pos, (Limit.IsConvex.add (cU (j, i)) ((dom.const_mul (c := (d + 1) * η) (by positivity)).add (Limit.IsConvex.const_mul H.2 (sub_nonneg.2 first)))).congr
    fun _ => by dsimp [Model.Over.lower, Tests.Space.polar]; rw [eq]; ring⟩, sub_nonneg.2 (smul_le_smul_of_nonneg_left le_sup_right (by positivity)), fun p => ?_⟩, fun k => ?_,
    (fades _).mono F0 (d + 1) fun p => ?_, (fades _).mono F0 1 (by rw [one_smul]; exact inf_le_inf_right _ fun p => max_le (neg_le.1 (bound p).2.1) (bound p).1)⟩
  · have x : δ * majorant p ≤ H.1 p := large p
    rw [← Nat.cast_smul_eq_nsmul ℝ]; dsimp; grw [← le_max_left, ← x]; push_cast; nlinarith only [second, majorant_pos p]
  · convert sub_mem (add_mem mem.1 (mem.2 k).1) (mem.2 k).2 using 1
    ext p; simp only [Pi.inf_apply, Pi.sub_apply, Pi.add_apply, Pi.sup_apply]; grind
  dsimp; rw [mul_min_of_nonneg _ _ (by positivity), ← mul_sub, max_add_add_right, add_sub_add_right_eq_sub]; gcongr
  exacts [sub_le_iff_le_add'.2 (max_le (bound p).2.2 (le_add_of_nonneg_right (bound p).1)), le_mul_of_one_le_left (posPart_nonneg _) (by simp)]

end FormsAsCovers.Summit.Prime.Strong.Cancel
