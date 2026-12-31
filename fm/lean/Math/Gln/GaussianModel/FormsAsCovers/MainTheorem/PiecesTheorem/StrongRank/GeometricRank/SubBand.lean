import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RationalPositionBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.DeterminantBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.PolytopalDivisorPrimes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Summit.Main NumberField FormsAsCovers.Graph
open Grand (Chain HasField Fld fdeg)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Cover (HasUnitProfiles)

local notation "Cvx" => Grand.Limit.IsConvex

def fibreAt {n} (c : Chain n) (N : ℕ) : ℝ := if N = 0 then c.z else c.zp N

theorem exists_fibre {n} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {P : Type} {c : P → Chain n} (fixed : ∀ p, (c p).IsFixed) (𝒩 : Submodule ℝ (P → ℝ))
    (legs : ∀ 𝔭, (fun p => Summit.Cover.leg c 𝔭 p - step 𝔭 / fdeg n * (c p).z) ∈ 𝒩) (N) : ∃ η ∈ 𝒩, ∀ p, max (η p) 0 = fibreAt (c p) N := by
  have a0 (𝔭) : 0 < step (n := n) 𝔭 / fdeg n := div_pos GraphBandOrders.step_pos FormsAsCovers.Cover.Link.field_degree_pos
  have l0 (𝔭 p) : 0 ≤ Summit.Cover.leg c 𝔭 p := mul_nonneg (Chain.zFin_nonneg ..) GraphBandOrders.step_pos.le
  have off {p} (l : 0 < (c p).z) (𝔭) : Summit.Cover.leg c 𝔭 p = 0 := mul_eq_zero_of_left ((c p).zFin_of_z_pos l 𝔭) _
  obtain rfl | ne := eq_or_ne N 0
  · obtain _ | ⟨⟨q⟩⟩ := isEmpty_or_nonempty P; · exact ⟨0, zero_mem _, isEmptyElim⟩
    refine ⟨_, 𝒩.smul_mem (step (c q).prime / fdeg n)⁻¹ (neg_mem (legs (c q).prime)), fun p => ?_⟩
    rw [Pi.smul_apply, Pi.neg_apply, neg_sub, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ (a0 _).ne']
    obtain z | z := (c p).z_nonneg.eq_or_lt'
    · exact (max_eq_right (sub_nonpos.2 (z.trans_le (mul_nonneg (inv_pos.2 (a0 _)).le (l0 ..))))).trans z.symm
    rw [off z, mul_zero, sub_zero]; exact max_eq_left z.le
  have fin := Set.Finite.preimage (f := FinitePlace.mk (K := Fld n)) (fun _ _ _ _ => FinitePlace.mk_eq_iff.1) (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 ne : (N : Fld n) ≠ 0))
  have pos (𝔭) : 0 ≤ |Real.log (FinitePlace.mk 𝔭 (N : Fld n))| / step 𝔭 := div_nonneg (abs_nonneg _) GraphBandOrders.step_pos.le
  refine ⟨_, 𝒩.sum_mem (t := fin.toFinset) fun 𝔭 _ => 𝒩.smul_mem (|Real.log (FinitePlace.mk 𝔭 (N : Fld n))| / step 𝔭) (legs 𝔭), fun p => ?_⟩
  simp only [fibreAt, ne, ite_false, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain z | z := (c p).z_nonneg.eq_or_lt'; swap
  · exact (max_eq_right (Finset.sum_nonpos fun 𝔭 _ => mul_nonpos_of_nonneg_of_nonpos (pos 𝔭) (sub_nonpos.2 ((off z 𝔭).trans_le (mul_pos (a0 𝔭) z).le)))).trans ((c p).zp_eq_zero_of_z_pos z N).symm
  simp only [z, mul_zero, sub_zero]
  rw [max_eq_left (Finset.sum_nonneg fun 𝔭 _ => mul_nonneg (pos 𝔭) (l0 ..)), Finset.sum_eq_single (c p).prime (fun 𝔭 _ ne => by erw [Summit.Cover.leg, Chain.zFin_of_ne _ ne]; simp)
    (by simp +contextual), ← abs_of_nonneg (show 0 ≤ (c p).zp N from le_max_right ..), Horoball.primeOrder_eq_neg_mul_log (fixed p) z ne, abs_neg, abs_mul, abs_of_nonneg (Chain.zFin_nonneg ..)]
  erw [Summit.Cover.leg]; field [GraphBandOrders.step_pos.ne']

variable {G : Given} {C : Choices G} {s : ℝ}

variable (C) in
def IsLowUnit (u : C.T.P → ℝ) : Prop := ∃ ψ, u = ((C.T.ballBase C.target.square.full).val · ψ)

variable (C) in
structure ConcaveBand (s : ℝ) where
  (u v W : C.T.P → ℝ)
  η : ℕ → C.T.P → ℝ
  c : ℝ
  pos : 0 < c
  unit : u ∈ Grand.Limit.units C.T.P ∧ v ∈ Grand.Limit.units C.T.P ∧ ∀ N, η N ∈ Grand.Limit.units C.T.P
  low : IsLowUnit C u ∧ IsLowUnit C v ∧ ∀ N, IsLowUnit C (η N)
  fibre (N : ℕ) (p : C.T.P) : max (η N p) 0 = fibreAt (C.pr p).det N
  eq : W = (u ⊓ v - c • (η (C.N * C.tube_family.d) ⊔ 0)) ⊔ 0
  isConcaveBand : Generic.IsConcaveBandAtFinitePlaces W C.N C.pr (-s)
  zone (p : C.T.P) : (C.pr p).det.z = 0 → 0 < (u ⊓ v) p → ∃ σ, |σ - -s| ≤ 1 / 10 ∧ graph (C.pr p).det σ ≠ 0
  inside : ∃ c : ℝ, ∀ p ∈ Fibres.sharp C.pr, W p ≤ c * (C.bandData.B s p)⁺

def ConcaveBand.wanted (b : ConcaveBand C s) : Bool ⊕ ℕ × {t : ℚ // 0 < t} → C.T.P → ℝ := Sum.elim (cond · b.u (b.v - b.u)) fun x => (x.2.1 : ℝ) • b.u - b.η x.1

theorem ConcaveBand.wanted_mem (b : ConcaveBand C s) : ∀ i, b.wanted i ∈ Grand.Limit.units C.T.P
  | .inl true => b.unit.1
  | .inl false => sub_mem b.unit.2.1 b.unit.1
  | .inr x => sub_mem (Submodule.smul_mem _ _ b.unit.1) (b.unit.2.2 x.1)

open FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core Total in
theorem val_equation (χ p) : C.T.val p (C.target.square.full.hom.exp (C.T.equation C.target.square.full (-χ))) = FormsAsCovers.Period.Over.extra (C.T.place p).2 χ := by
  refine (congrArg (C.T.val p) (expMap_single (𝓕 := FormsAsCovers.Period.Over.factors C.𝓖 C.𝓗 C.surface.factor) (g := lower) none (0, -χ))).trans ((map_neg (FormsAsCovers.Period.Over.val _) _).trans ?_)
  change -((C.T.place p).1.chain.val (0 + legs G.n 0) + (C.T.place p).1.det.val 0 + FormsAsCovers.Period.Over.extra _ (-χ)) = _
  simp [FormsAsCovers.Period.Over.extra]

variable (C) in
theorem extra_mem (χ) : letI u p := FormsAsCovers.Period.Over.extra (C.T.place p).2 χ; u ∈ Grand.Limit.units C.T.P ∧ IsLowUnit C u := by
  have eq (p) : FormsAsCovers.Period.Over.extra (C.T.place p).2 χ = C.T.val p (C.target.square.full.hom.exp (C.T.equation C.target.square.full (-χ))) :=
    (val_equation ..).symm
  simp only [eq]; exact ⟨(C.T.counted.mem_units _).2 ⟨_, rfl⟩, _, rfl⟩

variable (C) in
set_option maxHeartbeats 1600000 in
theorem eventually_exists_concaveBand_isAbove : ∀ᶠ k : ℕ in atTop, ∀ {Y : GaussianFoundations.Flow} {τ : C.T.P → (Y → ℝ) →ₗ[ℝ] ℝ} {good}, HasUnitProfiles (C.pr · |>.det) τ good → Summit.Cover.Lies (C.pr · |>.det) τ →
    (∀ ψ u, good ψ u → ∃ χ, u = fun p => FormsAsCovers.Period.Over.extra (C.T.place p).2 χ) → ∀ s : ℚ, ∃ b : ConcaveBand C s, ∀ i, Summit.Cover.IsAbove good (k + 10)⁻¹ s (b.wanted i) := by
  have bell := C.classes.bell
  obtain ⟨r, r0, high⟩ := Metric.eventually_nhds_iff.1 ((bell.smooth.continuous.tendsto 0).eventually_const_lt (half_lt_self bell.pos))
  filter_upwards [(tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (10 : ℝ) tendsto_natCast_atTop_atTop)).eventually_lt_const
    (lt_min (half_pos r0) (show 0 < 1 / 20 by simp))] with k (narrow : (k + 10 : ℝ)⁻¹ < _) Y τ good ⟨𝒩, all, thetas, legs⟩ lies unit s
  rw [lt_min_iff] at narrow
  obtain ⟨θ, peak, u, mem, eq, ⟨ω, mild, ω0, v, mem', sum⟩, -⟩ := thetas s k
  choose η named fibre using exists_fibre lies.fixed (𝒩.comap (.inr ..)) legs
  have w1 : (k + 10 : ℝ)⁻¹ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by simp) (by simp)
  have w0 : 0 < (k + 10 : ℝ)⁻¹ := by positivity
  generalize (k + 10 : ℝ)⁻¹ = w at peak w0 w1 narrow
  have above {x} (m : x ∈ 𝒩) {κ} (p : 0 < κ) (l : ∀ y, |Y.pos y - s| ≤ w → κ ≤ x.1 y) : Summit.Cover.IsAbove good w s x.2 := ⟨κ, p, fun t ψ k => all _ (𝒩.smul_mem t m) ψ fun y =>
    le_max_iff.2 ((lt_or_ge 0 (ψ y)).imp_left fun q => (k y q).2.trans (mul_le_mul_of_nonneg_left (l y (k y q).1) (pos_of_mul_pos_left (q.trans_le (k y q).2) p.le).le))⟩
  replace unit {x} (m : x ∈ 𝒩) : x.2 ∈ Grand.Limit.units C.T.P ∧ IsLowUnit C x.2 := (unit _ _ (all x m _ le_rfl)).elim fun χ e => e ▸ extra_mem C χ
  obtain ⟨a, a0, le⟩ := ((neg_neg (s : ℝ)).symm ▸ peak : Summit.Cover.IsPeak w (- -s) θ).exists_le lies w0 w1
  have zone (p) (z : (C.pr p).det.z = 0) (l : 0 < (u ⊓ (u + v + (u + v))) p) : ∃ t : ℝ, |t - -s| ≤ 2 * w ∧ graph (C.pr p).det t ≠ 0 ∧ u p ≤ a * graph (C.pr p).det t := by
    suffices ∃ t, graph (C.pr p).det t ≠ 0 from this.elim fun _ on => (eq p (isFinite_of_graph (lies.fixed p) on) ▸ le p) (lt_inf_iff.1 l).1
    obtain ⟨M, -, top⟩ := Summit.Cover.exists_mild (add_mem peak.mem mild)
    have tame : (fun x => |M| * Real.exp (x / 2 - |x|)) ∘ Y.pos ∈ Summit.Cover.mild Y := ⟨|M|, fun _ => by simp⟩
    have := (sum p z).trans ((lies.mono (add_mem peak.mem mild) tame fun y => (le_of_abs_le (top y)).trans (by dsimp; gcongr; exact le_abs_self M)).trans_eq (lies.plain p (by fun_prop) tame))
    by_contra! off
    simp only [band, off, zero_mul, tsum_zero] at this
    exact (add_nonpos this this).not_gt (lt_inf_iff.1 l).2
  have both := add_mem (add_mem mem mem') (add_mem mem mem'); have top := bell.pos; have ne := C.tube_family.ne
  obtain ⟨c, less, ec⟩ : ∃ c, a ≤ c ∧ c * (C.classes.ψ 0 / 2) = a := ⟨_, le_div_self a0.le (half_pos top) (by linarith only [bell.le 0]), div_mul_cancel₀ _ (half_pos top).ne'⟩
  have c0 := a0.trans_le less; have _ : NeZero C.tube_family.d := ⟨ne⟩
  have cut (p) : max (η (C.N * C.tube_family.d) p) 0 = (C.pr p).chain.zp C.N + (C.pr p).chain.zp C.tube_family.d := by
    rw [fibre, fibreAt, ite_eq_right (NeZero.ne _), Cancel.chainWeight_mul _ (NeZero.ne _) ne, Infinity.True.Base.zp_det_eq_zp_chain, Infinity.True.Base.zp_det_eq_zp_chain]
  refine ⟨⟨u, u + v + (u + v), _, η, c, c0, ⟨(unit mem).1, (unit both).1, fun N => (unit (named N)).1⟩,
    ⟨(unit mem).2, (unit both).2, fun N => (unit (named N)).2⟩, fibre, rfl, ?_,
    fun p z l => (zone p z l).imp fun _ k => ⟨by linarith only [k.1, narrow], k.2.1⟩, 8 * c, fun p (z : _ = _) => max_le ?_ (by positivity)⟩, ?_⟩
  · have level (N) : Cvx fun p => (C.pr p).chain.zp N := Divisors.sup_mem (Divisors.unit_mem (C.family.chains.unit _)) Grand.Limit.IsConvex.zero
    have cv := Divisors.add_mem (Divisors.sup_mem (Divisors.unit_mem (neg_mem (unit mem).1)) (Divisors.unit_mem (neg_mem (unit both).1))) (Divisors.smul_mem c0.le (level C.tube_family.d))
    convert Generic.isConcaveBand (Fibres.places C.family (by linarith only [G.rank])) (level C.N) (σ := -s) (neg_mem (Tests.Space.mem_div (Y := FormsAsCovers.Near.Copy.whole _) cv)) cv
      (fun _ _ _ => (neg_neg _).symm) c0 fun p t near on => ?_ using 2
    · ext p; dsimp; rw [cut, max_neg_neg]; ring
    refine le_trans (b := (u ⊓ (u + v + (u + v))) p) (by dsimp; rw [max_neg_neg]; linarith only [mul_nonneg c0.le (show 0 ≤ (C.pr p).chain.zp C.tube_family.d from le_max_right ..)]) ?_
    obtain l | l := le_or_gt ((u ⊓ (u + v + (u + v))) p) 0; · exact l.trans (mul_nonneg c0.le (graph_nonneg ..))
    obtain ⟨x, close, z, l⟩ := zone p (isFinite_of_graph (lies.fixed p) on).1 l
    rw [GraphBandOrders.graph_apart (lies.fixed p) on z (by clear * - close near w1; grind)]
    exact min_le_of_left_le (l.trans (mul_le_mul_of_nonneg_right less (graph_nonneg ..)))
  · obtain l | l := le_or_gt ((u ⊓ (u + v + (u + v))) p) 0; · exact (sub_le_self _ (mul_nonneg c0.le (le_max_right ..))).trans (l.trans (by positivity))
    obtain ⟨x, close, on, l⟩ := zone p ((Infinity.Pole.legs_det _).1.trans z) l
    have same : graph (Summit.Exact.scale (-s) (C.pr p)).det (x - -s) = graph (C.pr p).det x := (Summit.Exact.scale_graph _).trans (congrArg _ (sub_add_cancel ..))
    have := le_hasSum (C.classes.outer.strict.hasSum (q := Summit.Exact.place C.k (-s) p) (isFinite_of_graph (Pair.det_fixed _) (same ▸ on))) (x - -s)
      fun _ _ => mul_nonneg (graph_nonneg ..) (bell.nonneg _)
    change graph (Summit.Exact.scale (-s) (C.pr p)).det _ * _ ≤ 4 * (2 * _) + ((Summit.Exact.scale (-s) (C.pr p)).det.zp _ + (Summit.Exact.scale (-s) (C.pr p)).det.zp _) at this
    have := (mul_le_mul_of_nonneg_left (high (y := x - -s) (by rw [Real.dist_0_eq_abs]; linarith only [close, narrow])).le (graph_nonneg ..)).trans this
    simp only [same, Infinity.True.Base.zp_det_eq_zp_chain, Summit.Exact.scale_chain_coordinate, ← cut] at this
    grw [← le_posPart, Choices.bandData, C.classes.class_params_eq.2.2.2]; dsimp; grw [min_le_left, l, ← ec]; linarith only [mul_le_mul_of_nonneg_left this c0.le]
  rintro ((_ | _) | ⟨N, t, t0⟩)
  · exact above (sub_mem both mem) one_half_pos fun y l => by dsimp; linarith only [peak.big l, show 0 ≤ ω y from ω0 y]
  · exact above mem one_half_pos fun _ => peak.big
  exact above (sub_mem (𝒩.smul_mem (t : ℝ) mem) (named N)) (κ := t * (1 / 2)) (by positivity) fun y l => by grw [peak.big l]; simp

end FormsAsCovers.Summit.Prime.Strong
