import Gln.GaussianModel.TensorProducts.FibreProductData
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit NumberField IsDedekindDomain Real Matrix
open FormsAsCovers.Graph (IsGauss RankOne graph step IsProgression)
open FormsAsCovers.Tube (view coords)
open scoped ContDiff

class OverRat (n : ℕ) [HasField n] : Prop where
  out (n) : fdeg n = 1

variable {n q : ℕ} {P : Type} [Divisors P]

theorem IsChains.isUnits {c : P → Chain n} (h : IsChains c) : FormsAsCovers.Tests.Flat.IsUnits c := ⟨h.1, h.2⟩

protected theorem IsChains.mirror {c : P → Chain n} (h : IsChains c) : IsChains fun p => (c p).mirror := ⟨h.isUnits.mirror.1, h.isUnits.mirror.2⟩

protected theorem IsChains.smul {c : P → Chain n} (h : IsChains c) (g : GL (Fin n) 𝔸) : IsChains fun p => g • c p :=
  ⟨(h.isUnits.smul g).1, (h.isUnits.smul g).2⟩

namespace OverRat

attribute [scoped instance low] ratField

instance inst [NeZero n] : @OverRat n (ratField n) := ⟨Module.finrank_self ℚ⟩
instance : @RankOne 1 (ratField 1) := ⟨rfl⟩

variable [HasField n] [OverRat n]

instance instBase : OverRat (FormsAsCovers.Graph.base n) := ⟨out n⟩
instance : IsGauss (Fld n) := ⟨.inl (out n)⟩
instance : IsPrincipalIdealRing (𝓞 (Fld n)) := IsGauss.isPrincipal _
instance : Subsingleton (Fin (fdeg n)) := out n ▸ inferInstance

theorem exists_rat (a : Fld n) : ∃ k : ℚ, a = k :=
  ((finrank_eq_one_iff_of_nonzero' (1 : Fld n) one_ne_zero).1 (out n) a).imp fun _ h => by simpa [Rat.smul_def] using h.symm

variable (n) in
def intEquiv : 𝓞 (Fld n) ≃+* ℤ := (RingOfIntegers.mapRingEquiv (RingEquiv.ofBijective (Rat.castHom (Fld n))
  ⟨Rat.cast_injective, fun a => (exists_rat a).imp fun _ => Eq.symm⟩).symm).trans Rat.ringOfIntegersEquiv

theorem cast_intEquiv (a) : (intEquiv n a : 𝓞 (Fld n)) = a := (intEquiv n).injective (by simp)

theorem isFixed (c : Chain n) : c.IsFixed := fun a φ => by
  obtain ⟨k, e⟩ := exists_rat a⁻¹.1
  have z : k ≠ 0 := fun z => a⁻¹.ne_zero (by rw [e, z, Rat.cast_zero])
  rw [← inv_inv a, map_inv, Chain.multGL_eq_scalarGL z e]
  simp [Chain.scalarGL_smul, c.G_shrink z]

theorem linear (g : GL (Fin n) 𝔸) : g ∈ linearGL n := mem_linearIn.2 fun a => by
  obtain ⟨k, rfl⟩ := exists_rat a
  rw [← eq_ratCast (algebraMap ℚ (Fld n)), AlgHom.commutes, Algebra.commutes]

variable (n) in
theorem twist_eq_one : twist n = 1 := Units.ext <| by
  have one (i) : restrictionCoordinateSign n i = 1 := by
    obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
    rw [restrictionCoordinateSign_restrictionIndexEquiv, Subsingleton.elim p.2 0, fieldBasisSign_zero]
  simp [val_twist, one]

theorem fmirror_eq_mirror (c : Chain n) : c.fieldMirror = c.mirror := by rw [c.fmirror_eq, twist_eq_one, one_smul]
theorem fmirror_test (φ : Test (Fin n) ℝ) : Test.realPartFourierTransform φ = Test.mirror φ := by rw [Test.fmirror_eq, twist_eq_one, one_smul]
theorem fmirror_exponent (φ : Exponent n) : Exponent.exponentFieldMirror φ = Exponent.mirror φ := Exponent.ext (fmirror_test _)

theorem exists_view (g : GL (Fin n) 𝔸) : ∃ h : GL (Fin n) 𝔸, absDet h = absDet g ∧ ∀ c : Chain n, view c h = g⁻¹ • c := ⟨g * (ratGL (coords n).mat)⁻¹, by simp, by simp [view]⟩

theorem graph_eq [RankOne n] (c : Chain n) : graph c = densityTime c := funext fun σ => by
  obtain ⟨h, d, e⟩ := exists_view (n := n) 1
  simpa [e, position, d] using (FormsAsCovers.Graph.GraphBandOrders.densityTime_view (isFixed c) (linear h) σ).symm

theorem _root_.GaussianTensorProducts.IsChains.toForm {c : P → Chain n} (h : IsChains c) : FormsAsCovers.Graph.IsChains c := ⟨fun _ => isFixed _, h.1, h.2⟩

theorem exists_prime (v : HeightOneSpectrum (𝓞 (Fld n))) :
    ∃ q : ℕ, q.Prime ∧ v.asIdeal = .span {(q : 𝓞 (Fld n))} ∧ step v = log q ∧ ∀ c : Chain n, c.zFin v * step v = c.zp q := by
  obtain ⟨a, b, e, p, gen, h⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_generator v
  have pr := Int.prime_iff_natAbs_prime.1 ((MulEquiv.prime_iff (intEquiv n)).2 p)
  have span : v.asIdeal = .span {((intEquiv n a).natAbs : 𝓞 (Fld n))} := gen.trans <| Ideal.span_singleton_eq_span_singleton.2 <| by
    simpa only [eq_intCast, cast_intEquiv, Int.cast_natCast] using (Int.associated_natAbs (intEquiv n a)).map (Int.castRingHom (𝓞 (Fld n)))
  refine ⟨_, pr, span, ?_, fun c => ?_⟩
  · rw [step, span, Ideal.absNorm_span_natCast, RingOfIntegers.rank, show Module.finrank ℚ (Fld n) = 1 from out n, pow_one]
  by_cases z : c.z = 0
  · have o : (intEquiv n a : ℚ) ≠ 0 := by simpa using p.ne_zero
    have o' := Nat.cast_ne_zero (R := ℚ).2 pr.ne_zero
    rw [← h (isFixed c) z, c.fieldAnomaly_rat (k := intEquiv n a) (by rw [e, ← cast_intEquiv a]; simp), ← FormsAsCovers.Tube.anomaly_eq z pr.ne_zero]
    have := (c.anomaly_mul o' o').symm.trans (Eq.trans (by simp) (c.anomaly_mul o o))
    linarith
  · rw [(mul_eq_zero.1 (c.z_mul_fibreWeight _)).resolve_left z, (not_lt.1 (mt FormsAsCovers.Graph.GraphBandOrders.sharp_of_pos z)).antisymm (c.zFin_nonneg v), zero_mul]

variable (n) in
theorem exists_place (pr : q.Prime) : ∃ v : HeightOneSpectrum (𝓞 (Fld n)), step v = log q ∧ ∀ c : Chain n, c.zFin v * step v = c.zp q := by
  have p : Prime (q : 𝓞 (Fld n)) := (MulEquiv.prime_iff (intEquiv n)).1 (by simpa using Nat.prime_iff_prime_int.1 pr)
  obtain ⟨l, k, e, h⟩ := exists_prime ⟨_, (Ideal.span_singleton_prime p.ne_zero).2 p, by simpa using p.ne_zero⟩
  obtain rfl : q = l := (Nat.prime_dvd_prime_iff_eq pr k).1 (Int.natCast_dvd_natCast.1
    (by simpa only [map_natCast] using map_dvd (intEquiv n) (Ideal.span_singleton_eq_span_singleton.1 e).dvd))
  exact ⟨_, h⟩

end OverRat

section
open scoped OverRat
open OverRat (graph_eq)
open FormsAsCovers.Graph.GraphBandOrders (step_pos)
variable {c : Chain 1} {σ s : ℝ} {ψ : ℝ → ℝ}

theorem isProgression_dwell (pr : q.Prime) (a : 0 < c.zp q) (b : 0 < c.mirror.zp q) : IsProgression (densityTime c) (log q) (c.zp q) (c.mirror.zp q) := by
  obtain ⟨v, s, e⟩ := OverRat.exists_place 1 pr
  rw [← OverRat.fmirror_eq_mirror, ← e] at b
  rw [← e] at a
  rw [← graph_eq, ← s, ← e, ← e, ← OverRat.fmirror_eq_mirror]
  exact FormsAsCovers.Graph.isProgression (OverRat.isFixed c) (pos_of_mul_pos_left a step_pos.le) (pos_of_mul_pos_left b step_pos.le)

theorem dwell_cases (z : densityTime c σ ≠ 0) : (∃ q, q.Prime ∧ 0 < c.zp q ∧ 0 < c.mirror.zp q) ∨
    (∀ q, q.Prime → c.zp q = 0 ∧ c.mirror.zp q = 0) ∧ ∀ s ≠ σ, densityTime c s = 0 := by
  rw [← graph_eq] at z ⊢
  rw [← OverRat.fmirror_eq_mirror]
  obtain ⟨v, a, b⟩ | ⟨h, k⟩ := FormsAsCovers.Graph.graph_cases (OverRat.isFixed c) z
  · obtain ⟨q, pr, -, -, e⟩ := OverRat.exists_prime v
    exact .inl ⟨q, pr, e _ ▸ mul_pos a step_pos, e _ ▸ mul_pos b step_pos⟩
  · refine .inr ⟨fun q pr => ?_, k⟩
    obtain ⟨v, -, e⟩ := OverRat.exists_place 1 pr
    simp only [← e, h v, zero_mul, and_self]

theorem isFinite_of_dwell (z : densityTime c σ ≠ 0) : c.z = 0 ∧ c.mirror.z = 0 := FormsAsCovers.Graph.isFinite_of_graph (OverRat.isFixed c) (graph_eq c ▸ z)

theorem dwell_apart (a : densityTime c σ ≠ 0) (b : densityTime c s ≠ 0) (l : |σ - s| < 1 / 2) : σ = s :=
  FormsAsCovers.Graph.GraphBandOrders.graph_apart (OverRat.isFixed c) (graph_eq c ▸ a) (graph_eq c ▸ b) l

theorem summable_dwell {C : ℝ} (l : ∀ σ, |ψ σ| ≤ C * exp (σ / 2)) : Summable fun σ => densityTime c σ * ψ σ :=
  graph_eq c ▸ FormsAsCovers.Graph.summable_graph (OverRat.isFixed c) l

theorem exists_thetaUnits : ∃ (Φ : ℝ → ℝ) (φ : ℝ → Exponent 1) (C : ℝ), Continuous Φ ∧ (∀ σ, 0 < Φ σ ∧ Φ σ ≤ C * exp (-3 * |σ|)) ∧
    (∀ k, ∃ C, ∀ t, (φ t).gauge k ≤ C * exp (2 * k * |t|)) ∧
      ∀ t (c : Chain 1), c.z = 0 → c.mirror.z = 0 → HasSum (fun σ => densityTime c σ * Φ (σ - t)) (c.val (φ t)) := by
  obtain ⟨M, d⟩ := FormsAsCovers.Graph.GraphBandOrders.decays_profile 1 3
  exact ⟨_, FormsAsCovers.Graph.thetaUnit 1, M, d.continuous, fun σ => ⟨FormsAsCovers.Graph.GraphBandOrders.profile_pos one_le_two σ, (le_abs_self _).trans (d.abs_le σ)⟩,
    fun k => (FormsAsCovers.Graph.GraphBandOrders.IsPair.gauge_le _ _ _ k).imp fun _ h _ => h.2 _ _,
    fun t c a b => graph_eq c ▸ FormsAsCovers.Graph.hasSum_thetaUnit (OverRat.isFixed c) ⟨a, b⟩ t⟩

theorem IsChains.exists_flatBand {c : P → Chain 1} (h : IsChains c) (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) :
    ∃ C, ∀ t, ∃ H K : P → ℝ, IsConvex H ∧ IsConvex K ∧ SizeLE H (C * exp (C * |t|)) ∧ SizeLE K (C * exp (C * |t|)) ∧
      ∀ p, (c p).z = 0 ∧ (c p).mirror.z = 0 → ∑' σ, densityTime (c p) σ * ψ (σ - t) = H p ∧ ∑' σ, densityTime (c p) σ * ψ (σ - t) = -K p := by
  simpa only [FormsAsCovers.Graph.band, graph_eq, FormsAsCovers.Graph.IsFinite] using h.toForm.exists_bandOrder_translate_eq d s

end

variable {c : Chain n} {g h : GL (Fin n) 𝔸} {s t : ℝ}

theorem smul_mirror_anomaly (k) : (g • c).mirror.anomaly k = (absDet g)⁻¹ * c.mirror.anomaly k := by
  obtain rfl | z := eq_or_ne k 0
  · simp [Chain.anomaly, Chain.shrink]
  · simpa using FormsAsCovers.Tube.mirror_anomaly (g := g⁻¹) (c := c) k z

theorem smul_mirror_z : (g • c).mirror.z = (absDet g)⁻¹ * c.mirror.z := by
  simp only [Chain.z, smul_mirror_anomaly, ← mul_div_assoc, mul_max_of_nonneg _ _ (inv_pos.2 (absDet_pos g)).le, mul_neg, mul_zero]

theorem smul_mirror_fibreAt : (g • c).mirror.zp q = (absDet g)⁻¹ * c.mirror.zp q := by
  simp only [Chain.zp, smul_mirror_anomaly, mul_max_of_nonneg _ _ (inv_pos.2 (absDet_pos g)).le, mul_zero]

theorem position_mul : position (g * h) = position g + position h := by simp [position, log_mul, (absDet_pos _).ne', add_comm]

protected theorem Obeys.smul {τ : ℝ → ℝ} (o : Obeys c τ) (g : GL (Fin n) 𝔸) : Obeys (g • c) fun σ => τ (σ - position g) := fun h => by
  obtain ⟨h, rfl⟩ := mul_left_surjective g h
  simpa only [position_mul, add_sub_cancel_left, _root_.mul_inv_rev, mul_smul, inv_smul_smul] using o h

theorem stretch_add : stretch n (s + t) = stretch n s * stretch n t := by simp only [stretch, ← map_mul, add_div, exp_add, Units.mk0_mul]

theorem det_stretch (z : n ≠ 0) : (stretch n t).1.det = exp t := by simp [stretch, ← exp_nat_mul, mul_div_cancel₀, z]

theorem dilation_add : dilation n (s + t) = dilation n s * dilation n t := by simp [dilation, Chain.join, joinGL_mul, stretch_add]

@[simp] theorem dilation_zero : dilation n 0 = 1 := by simpa using dilation_add (n := n) (s := 0) (t := 0)

theorem dilation_neg : dilation n (-t) = (dilation n t)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← dilation_add])

theorem absDet_dilation (z : n ≠ 0) : absDet (dilation n t) = exp t := (absDet_joinGL _ ⟨1, rfl⟩).trans (by simp [det_stretch z])

theorem dwell_dilation (σ) : densityTime (dilation n t • c) σ = densityTime c (σ + t) := by
  simpa [det_stretch c.dim_ne_zero, dilation] using FormsAsCovers.Graph.GraphBandOrders.densityTime_join (c := c) (σ := σ + t) (stretch n t) 1

protected theorem Obeys.dilation {d} {b : Chain d} (o : Obeys c (densityTime b)) (t) : Obeys (dilation n t • c) (densityTime (dilation d t • b)) := by
  simpa [funext dwell_dilation, position, absDet_dilation c.dim_ne_zero] using o.smul (dilation n t)

end GaussianTensorProducts
