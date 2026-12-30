import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Defs
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Frobenius
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Denominators
import Gln.Reciprocity.FontaineMazur.Local.Transport.Shrinking
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.PolynomialSize

noncomputable section

open Real Filter MeasureTheory NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Character (IsGoodFrobenius)
open FontaineMazurTheory.Traces (Points logRange)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Rep T B ι} {bad : Finset ℕ}

theorem IsTwist.exists_denominators (h : IsTwist V bad) (pole : HasPole V bad) : ∃ (p : ℕ) (φ : Gal(Ω/ℚ)) (c L : ℝ),
    IsGoodFrobenius bad p φ ∧ 0 < c ∧ ∀ l ≥ (0 : ℝ), ∃ i : ℕ, 0 < i ∧ |i * log p - l| ≤ L ∧ φ ^ i ∈ V.sub ∧
      HasDenominator V (φ ^ i) (c * l - L) := by
  obtain ⟨p, φ, f, good, mem, pole⟩ := pole
  obtain ⟨C, traces⟩ := h.traces
  have hp : p.Prime := good.1
  have : CharZero B.Adic := charZero_of_inj_zero fun n e => by_contra fun ne =>
    Transport.algebraMap_ne_zero B (Nat.cast_ne_zero.2 ne) (by rwa [map_natCast])
  have f0 : 0 < f := Nat.pos_of_ne_zero fun e => pole (by rw [e, pow_zero, V.adic_one]; exact isIntegral_one)
  have mem' j : φ ^ (f * j) ∈ V.sub := pow_mul φ f j ▸ pow_mem mem j
  have pow j : V.adic (φ ^ f) ^ j = V.adic (φ ^ (f * j)) := by
    induction j with
    | zero => simp [V.adic_one]
    | succ j ih => rw [pow_succ, ih, mul_add_one, pow_add, V.adic_mul (mem' j) mem]
  have int (a : 𝓞 B.E) : IsIntegral ℤ (algebraMap _ B.Adic a) := (RingOfIntegers.isIntegral a).map (algebraMap (𝓞 B.E) B.Adic).toIntAlgHom
  obtain ⟨r, c, L, c0, all⟩ := exists_denominator_trace pole fun j =>
    have ⟨a, e, _⟩ := traces p φ _ good (mem' j)
    ⟨p ^ (f * j), pow_pos hp.pos _, by rw [pow, Nat.cast_pow, e]; exact int a⟩
  have step : 0 < f * log p := mul_pos (mod_cast f0) (log_pos (mod_cast hp.one_lt))
  refine ⟨p, φ, c / (f * log p), max L ((r + 1) * (f * log p)), good, div_pos c0 step, fun l l0 => ?_⟩
  obtain ⟨k, le, big⟩ := all (⌊l / (f * log p)⌋₊ + 1)
  have low := (le_div_iff₀ step).1 (Nat.floor_le (div_nonneg l0 step.le))
  have high := (Nat.lt_floor_add_one (l / (f * log p))).le
  generalize ⌊l / (f * log p)⌋₊ = j at *
  refine ⟨f * (j + 1 + k), by positivity, le_max_of_le_right ?_, mem' _, fun d pos b e =>
    le_trans (exp_le_exp.2 ?_) (big d pos (by rw [pow, e]; exact int b))⟩
  · have a := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 le) step.le
    have b := mul_nonneg (k.cast_nonneg (α := ℝ)) step.le
    rw [div_le_iff₀ step] at high
    push_cast; rw [abs_le]; constructor <;> linarith
  · push_cast; rw [div_mul_eq_mul_div, mul_div_assoc]
    exact sub_le_sub (mul_le_mul_of_nonneg_left high c0.le) (le_max_left ..)

variable (T) in
theorem exists_share {H : Subgroup Gal(Ω/ℚ)} (hH : IsOpen (H : Set Gal(Ω/ℚ))) : ∃ c > (0 : ℝ), ∀ (N : Level Ω) {p : ℕ} {φ},
    p.Prime → p ∉ Primes.ramified N.Fixed → Primes.IsFrobenius p φ →
    c ≤ volume.real {v | T.prime v = p ∧ ∃ γ ∈ H, N.res (T.gal (T.sheet v)) = N.res (γ * φ * γ⁻¹)} := by
  classical
  have := H.quotient_finite_of_isOpen hH
  have index : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine ⟨log 2 * (H.index : ℝ)⁻¹, by positivity, fun N p φ hp good frob => ?_⟩
  obtain ⟨_, _, cover⟩ := T.galoisCover N
  let X : Set Gal(N.Fixed/ℚ) := {g | ∃ γ ∈ H, g = N.res (γ * φ * γ⁻¹)}
  have meas : MeasurableSet X := X.toFinite.measurableSet
  have eq : volume.real {v | T.prime v = p ∧ N.res (T.gal (T.sheet v)) ∈ X} = ((Cover.galoisLaw N.Fixed).weighted p).real X := by
    rw [← cover.map_eq (p := p) ⟨hp, good⟩]
    refine ((map_measureReal_apply (measurable_res T N) meas).trans ?_).symm
    rw [measureReal_restrict_apply (measurable_res T N meas), Set.inter_comm]; rfl
  refine le_of_le_of_eq ?_ eq.symm
  rw [← integral_indicator_one meas, Cover.FrobeniusLaw.weighted, integral_smul_nnreal_measure, Cover.galoisLaw_measure,
    Cover.integral_galoisMeasure, if_neg good, Primes.sum_law_mul_eq_expect good (frob.law_pos N.Fixed hp), NNReal.smul_def,
    coe_toNNReal _ (log_natCast_nonneg p), smul_eq_mul, Fintype.expect_eq_sum_div_card]
  refine mul_le_mul (log_le_log two_pos (mod_cast hp.two_le)) ?_ (by positivity) (log_natCast_nonneg p)
  have card : (Fintype.card Gal(N.Fixed/ℚ) : ℝ) ≤ H.index * ∑ τ, if τ ∈ H.map N.res then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← (H.map N.res).index_mul_card]
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_of_dvd index (H.index_map_dvd N.res_surjective))
  rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine card.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => ?_) (by positivity))
  split_ifs with m
  · obtain ⟨γ, m, rfl⟩ := m
    exact (Set.indicator_of_mem (s := X) ⟨γ, m, by simp only [map_mul, map_inv]⟩ 1).ge
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

variable [Registers G]

theorem Refines.bary_eq {W W' A : Type} [Fintype W] [Fintype W'] [Finite A] [Nonempty A] {C : Probe T.toSites W}
    {C' : Probe T.toSites W'} {f : W' → W} (h : Refines C' C f) (z : W → G.points.Point A) :
    bary C'.apart (fun k => z (f k)) = bary C.apart z := by
  classical
  rw [bary, bary, h.total]
  congr 1
  refine Registers.Point.ext ?_
  rw [Registers.Point.filt_gradient, Registers.Point.filt_gradient]
  refine (isBarycentre_barycentre C'.apart _).unique ?_
  convert isBarycentre_barycentre C.apart (fun k => Registers.Point.filt (z k)) using 2 with y
  rw [← Finset.sum_fiberwise _ f]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show T.chart (C.fn k) = _ from (h.sum_eq k).symm, pairing_sum_depth (fun l _ => C'.apart.nonneg l (Finset.mem_univ l))
    fun l _ m _ => C'.apart.disjoint l (Finset.mem_univ l) m (Finset.mem_univ m)]
  exact Finset.sum_congr rfl fun l m => by rw [(Finset.mem_filter.1 m).2]

theorem isMarkValue_bary_of_forall {W A : Type} [Fintype W] [Finite A] [Nonempty A] {d : W → Λ} (h : Depth.Apart Finset.univ d)
    {z : W → G.points.Point A} {M u₀ u : ℝ} (M0 : 0 ≤ M) (pos : 0 < totalSize d) (le : totalSize d ≤ exp u)
    (value : ∀ k, IsMarkValue u₀ M (Registers.Point.filt (z k))) : IsMarkValue u ((M + 2) ^ 2) (Registers.Point.filt (bary h z)) := by
  refine ⟨Registers.Point.mean_filt _, fun R one => ?_⟩
  choose y near bounded _ using fun k => (value k).approx R one
  have sum {f : W → ℝ} {e} (le : ∀ k, f k ≤ e) : ∑ k, size (d k) * f k ≤ totalSize d * e := by
    rw [totalSize, Finset.sum_mul]
    exact Finset.sum_le_sum fun k m => mul_le_mul_of_nonneg_left (le k) (size_nonneg (h.nonneg k m))
  have coe : ((totalSize d)⁻¹.toNNReal : ℝ) = (totalSize d)⁻¹ := coe_toNNReal _ (by positivity)
  refine ⟨(totalSize d)⁻¹.toNNReal • barycentre .univ d y, ?_, ((isBounded_barycentre h fun k _ => bounded k).smul _).mono ?_,
    ((htLE_barycentre h y).smul _).mono ?_⟩
  · change dist ((totalSize d)⁻¹.toNNReal • Registers.Point.filt (Registers.Point.gradient h z)) _ ≤ _
    rw [Registers.Point.filt_gradient, EuclideanCone.dist_smul_smul, coe, inv_mul_le_iff₀ pos]
    exact (dist_barycentre_le h _ _).trans (sum near)
  · rw [coe, inv_mul_le_iff₀ pos]; exact sum fun _ => by gcongr; nlinarith
  have norm := sum (f := fun k => ‖y k‖) (e := M + 2) fun k => by
    linarith [(abs_le.1 ((Step.abs_norm_sub_le _ _).trans (near k))).1, (value k).norm_le M0, inv_le_one_of_one_le₀ one]
  have := pow_le_pow_left₀ (Finset.sum_nonneg fun k m => mul_nonneg (size_nonneg (h.nonneg k m)) (EuclideanCone.norm_nonneg (y k))) norm 2
  grw [coe, inv_mul_le_iff₀ pos, ← le, ← one.le]
  linarith [sq_nonneg (totalSize d * (M + 2))]

variable (G) in
theorem isMarkValue_bary (s : ℕ) : ∃ C : ℕ, ∀ {W A : Type} [Fintype W] [AddCommGroup A] [Finite A] {d : W → Λ}
    (h : Depth.Apart Finset.univ d) {M u : ℝ}, 2 ≤ M → log (Nat.card A) ≤ M → 0 < totalSize d → totalSize d ≤ exp u →
    ∀ kind (L : W → Set A), IsMarkValue u (M ^ C) (Registers.Point.filt (bary h fun k => datum G.points s kind (G.points.ofSet (L k)))) := by
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt (2 * ((((1 : ℝ≥0) : ℝ) + 1) * (3 * s + 1) * tailConstant) ^ 2) one_lt_two
  refine ⟨(n + 1 + 1) * 2, fun {W A} _ _ _ d h M u two card pos le kind L => ?_⟩
  refine (isMarkValue_bary_of_forall h (M := M ^ (n + 1)) (u₀ := u) (by positivity) pos le fun k => ?_).mono ?_
  · rw [← one_smul ℝ≥0 (datum _ _ _ _)]
    exact isMarkValue_datum G (by linarith) card (by grw [big.le, pow_succ]; gcongr) kind _ u
  · rw [pow_mul, pow_succ M (n + 1)]
    gcongr; nlinarith [le_self_pow₀ (show 1 ≤ M by linarith) n.add_one_ne_zero]

theorem IsBoundedBelowRealPlaces.exists_points_concentrated_near {𝒱 : Set T.Place} (band : IsBoundedBelowRealPlaces T 𝒱) {H : Subgroup Gal(Ω/ℚ)} (hH : IsOpen (H : Set Gal(Ω/ℚ)))
    (complex : ∀ c ∈ H, ∀ e : Ω →+* ℂ, ¬ComplexEmbedding.IsConj e c) (bad : Finset ℕ) :
    ∃ c : ℝ, ∀ {M : ℝ} {N : Level Ω}, 2 ≤ M → N.toSubgroup ≤ H → logRootDiscr N.Fixed ≤ M → Primes.ramified N.Fixed ⊆ bad → ∀ u : ℝ,
    ∃ (W : ℝ → Type) (_ : ∀ y, Fintype (W y)) (C : ∀ y, Probe T.toSites (W y)) (v : ∀ y, W y → T.Place),
      (∀ y ≥ c * log M, IsFine T N (C y) (v y) ∧ exp (u + y - c) ≤ totalSize (C y).depth ∧ ∀ k w, (C y).fn k w ≠ 0 →
        (T.prime w).Prime ∧ T.prime w ∉ bad ∧ T.gal (T.sheet w) ∈ H ∧ |log (T.prime w) - y| ≤ c ∧ (C y).fn k w ≤ exp (u + c)) ∧
      ∀ {A : Type} [Finite A] [Nonempty A] (act : Gal(Ω/ℚ) → Equiv.Perm A), (∀ a ∈ H, ∀ b ∈ H, act (a * b) = act a * act b) →
        (∀ a ∈ N, act a = 1) → ∀ Z : G.points.Point A, IsMarkValue u M (Registers.Point.filt Z) →
        ∀ y ≥ c * log M, ∀ y' ≥ c * log M, ∀ t ≤ u, (G.pairingAt (exp t • T.depth 𝒱)).dis
          (bary (C y).apart fun k => G.points.relabel (act (T.gal (T.sheet (v y k)))) Z)
          (bary (C y').apart fun k => G.points.relabel (act (T.gal (T.sheet (v y' k)))) Z) ≤ c := by
  obtain ⟨c, c80, main⟩ := band.disagreement_bary_le_one hH complex
  obtain ⟨κ, κ0, density⟩ := exists_strip_density T hH
  obtain ⟨M₀, all⟩ := eventually_atTop.1 (main.and (density.and ((bad.eventually_all.2 fun p _ => eventually_gt_atTop (p : ℝ)).and
    ((tendsto_inv_atTop_zero.pow 3).eventually_le_const (u := κ / 2) (by simpa using κ0)))))
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt M₀ one_lt_two
  obtain ⟨c', c1, cn, cκ⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (c * (n + 1))).and (eventually_ge_atTop (-log (κ / 2))))).exists
  refine ⟨c', fun {M N} two le discr ram u => ?_⟩
  have M1 : 1 ≤ M := by linarith
  have up : M ≤ M ^ (n + 1) := le_self_pow₀ M1 n.add_one_ne_zero
  obtain ⟨main, density, small, half⟩ := all (M ^ (n + 1))
    (big.le.trans ((pow_le_pow_left₀ zero_le_two two n).trans (pow_le_pow_right₀ M1 n.le_succ)))
  have L := log_nonneg (M1.trans up)
  have far {y} (h : c' * log M ≤ y) : c * log (M ^ (n + 1)) ≤ y := by
    rw [log_pow]; push_cast; nlinarith [log_nonneg M1]
  choose W _ C v fine strip using fun y => exists_isStrip T u y hH N
  refine ⟨W, ‹_›, C, v, fun y hy => ⟨fine y, ?_, fun k w ne => ?_⟩, fun act mul one Z value y hy y' hy' t ht => ?_⟩
  · have := (abs_le.1 (density y (by nlinarith [far hy]) u)).1
    rw [(strip y).total hH, sub_eq_add_neg, exp_add, ← le_div_iff₀' (exp_pos _)]
    linarith [(le_log_iff_exp_le (half_pos κ0)).1 (neg_le.1 cκ)]
  · obtain ⟨hp, mem, ⟨low, high⟩, top⟩ := (strip y).place ne
    exact ⟨hp, fun m => by nlinarith [log_lt_log (Nat.cast_pos.2 hp.pos) (small _ m), far hy], mem,
      abs_le.2 ⟨by linarith, by linarith⟩, top.trans (exp_le_exp.2 (by linarith))⟩
  have const y k w (ne : (C y).fn k w ≠ 0) := (act_congr le mul one ((fine y).res_eq ne) ((strip y).place ne).2.1).2.symm
  exact (main le (discr.trans up) (fun p m => (small p (ram m)).le) mul one (value.mono up) (far hy) (far hy') (strip y) (strip y')
    (const y) (const y') t ht).trans c1

end FontaineMazurTheory.Local.Infinity.Poles
