import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.BogomolovHulls
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Defs
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.RuzsaHullBounds
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.TameSubsystem

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {η θ ε σ Λ B C c u a b : ℝ}

namespace Family
variable {𝓢} (𝓕 : Family V 𝓢) {X Y K : ℕ → Sys Ω} {κ : ℕ → ℝ} {p : ℕ → Sys Ω × ℝ}

def IsTame (X : ℕ → Sys Ω) : Prop := ∀ ε > 0, ∃ C, ∀ᶠ n in 𝓕.𝒰, V.Narrow (X n) (C * 𝓕.unit n) ε

structure Comparable (Y : ℕ → Sys Ω) (κ : ℕ → ℝ) : Prop where
  «over» : 𝓕.Over Y
  pos : ∀ᶠ n in 𝓕.𝒰, 0 < κ n
  out : ∀ ε > 0, ∃ᶠ i in 𝓕.late, V.Compares ε (Y i.1, κ i.1) i.2

def Steady (Y : ℕ → Sys Ω) (κ : ℕ → ℝ) : Prop := ∀ ⦃K σ c Λ⦄, 0 ≤ Λ → 𝓕.HasShare K Y σ →
  (∀ᶠ n in 𝓕.𝒰, (Y n).size - (K n).size ≤ c * (κ n * 𝓕.unit n ^ 2) * (Y n).rank) → 𝓕.hull Y Λ ≤ σ * 𝓕.hull K Λ + c

theorem isTame_const (tame : V.IsTame) {X : Sys Ω} (x : X.Over V.const V.field) : 𝓕.IsTame fun _ => X := fun ε e =>
  let ⟨w, h⟩ := tame X x ε e; ⟨|w|, 𝓕.one_le.mono fun _ l => h.mono ((le_abs_self w).trans (le_mul_of_one_le_right (abs_nonneg w) l)) le_rfl⟩

variable {𝓕}

theorem IsTame.over (x : 𝓕.IsTame X) : 𝓕.Over X := let ⟨_, h⟩ := x 1 one_pos; h.mono fun _ h => h.1

theorem IsTame.mul (x : 𝓕.IsTame X) (y : 𝓕.IsTame Y) : 𝓕.IsTame fun n => X n * Y n := fun ε e => by
  obtain ⟨⟨C, c⟩, D, d⟩ := And.intro (x _ (half_pos e)) (y _ (half_pos e))
  exact ⟨C + D, (c.and d).mono fun n h => by simpa [add_mul] using h.1.mul h.2⟩

theorem IsTame.hull_le (x : 𝓕.IsTame X) (e : 0 < ε) : ∀ᶠ Λ in atTop, 𝓕.hull X Λ ≤ ε * Λ := by
  obtain ⟨σ, s0, s1, le⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ ≤ ε / 3 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨C, c⟩ := x σ s0
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((1 + C / σ) ^ 2 / σ)] with Λ l big
  refine (hull_le_hullAt x.over.sourced one_pos l.le).trans (hullAt_le_of_eventually x.over.sourced one_pos l.le (c.mono fun n ⟨_, G, g, h⟩ => ?_))
  have := V.pads_neBot one_pos
  have u := 𝓕.unit_pos n
  obtain ⟨q, b⟩ := (V.bound (Λ := 𝓕.unit n ^ 2 * Λ) 0 g (mul_pos one_pos u) one_pos s0 s1 (by positivity)).exists
  filter_upwards [b, 𝓕.pad_over one_pos n] with p b ⟨o, z⟩
  rw [pow_zero, mul_one, ← mul_assoc p.2, Nat.cast_zero] at b
  unfold term
  linear_combination (norm := (apply le_of_eq; field))
    ((h.mul_left o).hull_le (Λ := p.2 * 𝓕.unit n ^ 2 * Λ) (by positivity) + b) / (p.2 * 𝓕.unit n ^ 2) + σ * big + 3 * Λ * le

variable [Complete Ω]

theorem Rational.isTame (x : 𝓕.Rational X) : 𝓕.IsTame X := fun _ => x.exists_narrow

theorem IsTame.comparable (x : 𝓕.IsTame X) (w : 0 < η) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), ∀ Y, ∀ σ > 0,
    𝓕.HasShare Y (fun n => (p n).1 * X n) σ → 𝓕.Comparable Y fun n => (p n).2 := by
  have := 𝓕.scales
  have (j : ℕ) (z : 0 < (j : ℝ)⁻¹) : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), ∀ᶠ q in V.pads ((j : ℝ)⁻¹ * 𝓕.unit n),
      V.Compares (j : ℝ)⁻¹ (p.1 * X n, p.2) q := by
    obtain ⟨R, r⟩ := x ((j : ℝ)⁻¹ / 8) (by positivity)
    filter_upwards [r, 𝓕.large.eventually (V.eventually_compares z j.cast_inv_le_one w z R 𝓢)] with n r h using h _ r
  filter_upwards [eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 fun z => pads_of_eventually (this j z), 𝓕.eventually_isPad w]
    with p h pad Y σ s y
  have o := pad.over.mul x.over
  refine ⟨y.over o s, pad.pos, fun ε e no => ?_⟩
  obtain ⟨j, no, z, lt⟩ := (tendsto_inv_nat.eventually ((𝓕.eventually_iff_eventually_pads.1 no).and (Ioo_mem_nhdsGT (mul_pos e s)))).exists
  obtain ⟨n, no, h, lt, x, o, p0, y⟩ := (no.and ((h j z).and (((y.share.const_mul ε).eventually_const_lt lt).and (o.and
    ((y.over o s).and (pad.pos.and y.sub)))))).exists
  have := 𝓕.pads_neBot z n
  obtain ⟨q, no, h, -, q0⟩ := (no.and (h.and (𝓕.pad_over z n))).exists
  exact no (h.sub x o y p0 q0 e ((le_div_iff₀ x.pos).1 (lt.le.trans_eq (mul_div_assoc' ..))))

theorem Comparable.numbers' (h : 𝓕.Comparable Y κ) (e : 0 < ε) : ∃ D r σ, Ruzsa.Numbers (𝓕.hullIn Y κ) (𝓕.hull Y) ε D r σ := by
  have o := (𝓕.tendsto_fst_ultrafilter.eventually (h.over.and h.pos)).and 𝓕.eventually_over_and_pos
  have : ∃ᶠ i in 𝓕.late, ∃ D r σ,
      Ruzsa.Numbers (fun Λ => (Y i.1).hull V.const (κ i.1 * 𝓕.unit i.1 ^ 2 * Λ) / (κ i.1 * 𝓕.unit i.1 ^ 2)) (𝓕.term Y · i) ε D r σ := by
    refine (h.out ε e).mp ?_
    filter_upwards [o] with ⟨n, q⟩ ⟨⟨y, z⟩, o, q0⟩ ⟨M, m, om, m0, hi, lo⟩
    dsimp only [Ruzsa.Numbers, term] at *
    have u := 𝓕.sq_unit_pos n
    have c (x : ℝ) : x * 𝓕.unit n ^ 2 * (m / 𝓕.unit n ^ 2) = x * m := by rw [mul_assoc, mul_div_cancel₀ _ u.ne']
    exact Ruzsa.exists_numbers V.polarised_const_rich y.top om o.top (mul_pos z u) (mul_pos q0 u) (div_pos m0 u) e.le (by rw [c]; exact hi) (by rw [c]; exact lo)
  refine Ruzsa.numbers_of_tendsto this ?_ (fun l => ?_) (fun l => ?_) tendsto_const_nhds
  · exact o.mono fun i o => isHull_term (i := i) o.1.1.source o.2
  · exact ((tendsto_hullIn h.over h.pos l).comp 𝓕.tendsto_fst_ultrafilter :)
  · exact tendsto_term h.over.sourced l

theorem Comparable.numbers (h : 𝓕.Comparable Y κ) : ∃ D r σ, Ruzsa.Numbers (𝓕.hullIn Y κ) (𝓕.hull Y) 0 D r σ := by
  have : ∀ᶠ ε in 𝓝[>] 0, ∃ D r σ, Ruzsa.Numbers (𝓕.hullIn Y κ) (𝓕.hull Y) ε D r σ := eventually_nhdsWithin_of_forall fun _ => h.numbers'
  exact Ruzsa.numbers_of_tendsto this.frequently (.of_forall fun _ => h.over.isHull) (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem Comparable.radius_le (h : 𝓕.Comparable Y κ) (p : 0 < a) (l : a ≤ b) :
    meanRadius (𝓕.hullIn Y κ) a ≤ meanRadius (𝓕.hull Y) b + a ^ 2 / (2 * b) :=
  let ⟨_, _, _, n⟩ := h.numbers; n.radius_le (isHull_hullIn h.over.sourced h.pos) h.over.isHull p l

theorem Comparable.steady (h : 𝓕.Comparable Y κ) (u0 : 0 < u) (full : u ≤ 𝓕.hullIn Y κ u) (few : ∀ Λ ≥ 0, 𝓕.hull Y Λ ≤ u) (x : 𝓕.Over X)
    (size : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ B * (X n).rank) : 𝓕.Steady (fun n => Y n * X n) κ := fun K σ c Λ l k cor => by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => σ * 𝓕.hull K Λ + (ε * (Λ + 20 * u * B) + (1 + ε) * c))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT one_half_pos] with ε ⟨e, e1⟩
  obtain ⟨L, L0, big, le⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (2 / (ε ^ 2) ^ 2)).and (eventually_ge_atTop (Λ / u)))).exists
  have e2 : 0 < ε ^ 2 * u := by positivity
  have z : 0 ≤ 2 * L * u := by positivity
  refine le_of_tendsto_of_tendsto_of_frequently (tendsto_term (h.over.mul x).sourced l)
    (((k.share.comp 𝓕.tendsto_fst_ultrafilter).mul (tendsto_term k.sourced l)).add_const _) ((h.out ((ε ^ 2) ^ 2) (by positivity)).mp ?_)
  filter_upwards [𝓕.tendsto_fst_ultrafilter.eventually (h.over.and (h.pos.and (x.and (size.and (k.sub.and (cor.and
    ((tendsto_hullIn h.over h.pos u0.le).eventually_const_le ((sub_lt_self _ e2).trans_le full)))))))), 𝓕.eventually_over_and_pos,
    (tendsto_term h.over.sourced z).eventually_le_const ((few _ z).trans_lt (lt_add_of_pos_right _ e2))]
    with ⟨n, q⟩ ⟨y, k0, x, size, s, cor, full⟩ ⟨o, q0⟩ few ⟨M, m, om, m0, hi, lo⟩
  simp only [term, Function.comp, Pi.mul_apply] at *
  have t := 𝓕.unit_pos n
  have r (x) : q.2 / κ n * (κ n * x) = q.2 * x := by field
  have price : 0 ≤ q.2 * 𝓕.unit n ^ 2 * Λ := by positivity
  rw [le_div_iff₀ (by positivity), mul_assoc] at full
  rw [div_le_iff₀ (by positivity)] at few big le
  have f := Pads.raw_pad_mul_le_raw_subsystem (ρ := q.2 / κ n) (u := κ n * (𝓕.unit n ^ 2 * u)) (L := L) V.polarised_const_rich y.top o.top om e e1 (by positivity) (by positivity)
    (mul_pos k0 m0) (by linarith) (by linarith) (by rw [r, mul_comm (Y n)]; convert few using 1 <;> ring_nf)
    (by rw [r, mul_comm M]; linear_combination lo + q.2 * m * ε ^ 2 * pow_le_one₀ (n := 2) e.le (by linarith)) hi x.top s price
    (by rw [r]; linear_combination q.2 * 𝓕.unit n ^ 2 * le)
  rw [mul_comm _ q.1, mul_comm _ q.1, (o.mul (y.mul x)).raw_eq_rank_mul_hull, ← Sys.rank_mul_hull (Sys.source_mem_mul o.source s.source) price] at f
  have := o.pos
  have := y.pos
  have := x.pos
  grw [size, cor] at f
  simp only [Sys.rank_mul] at f ⊢
  linear_combination (norm := (apply le_of_eq; field)) f / (q.1.rank * (Y n).rank * (X n).rank * q.2 * 𝓕.unit n ^ 2)

theorem Steady.hull_le (h : 𝓕.Steady Y κ) (y : 𝓕.Over Y) (z : ∀ᶠ n in 𝓕.𝒰, 0 < κ n) (l : 0 ≤ Λ) : 𝓕.hull Y Λ ≤ 𝓕.hullIn Y κ Λ := by
  simpa using Stabilises.hull_le (𝓕 := 𝓕) (p := fun n => (1, κ n)) (X := Y) (by simpa) z l (by simp only [Stabilises, one_mul]; exact h)

variable (𝓕) in
theorem pad_full (w : 0 < η) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), η ^ 2 ≤ 𝓕.hullIn (fun n => (p n).1) (fun n => (p n).2) (η ^ 2) := by
  refine (eventually_forall_pos (fun ε e => ?_) fun _ _ _ _ _ _ => by linarith).mono fun p => le_of_forall_pos_le_add
  filter_upwards [𝓕.eventually_isPad w, pads_of_eventually (.of_forall fun n => V.full (mul_pos w (𝓕.unit_pos n)) (mul_pos e (𝓕.sq_unit_pos n)))]
    with p pad h
  refine sub_le_iff_le_add.1 (ge_of_tendsto (tendsto_hullIn pad.over pad.pos (sq_nonneg η)) ((h.and pad.pos).mono fun n ⟨h, z⟩ => ?_))
  rw [le_div_iff₀ (mul_pos z (𝓕.sq_unit_pos n))]
  convert h using 1 <;> ring_nf

variable (𝓕) in
theorem eventually_pads_hull_le_sq (w : 0 < η) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), ∀ Λ ≥ 0, 𝓕.hull (fun n => (p n).1) Λ ≤ η ^ 2 := by
  have {Λ} (l : 0 < Λ) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), ∀ ε > 0, 𝓕.hull (fun n => (p n).1) Λ ≤ η ^ 2 + ε := by
    refine eventually_forall_pos (fun ε e => ?_) fun _ _ _ _ _ _ => by linarith
    obtain ⟨σ, s0, s1, lt⟩ := exists_small_lt (f := fun σ => (σ + η) ^ 2 + σ * Λ) (g := fun _ => η ^ 2 + ε) (by fun_prop) (by fun_prop) (by simpa)
    filter_upwards [𝓕.eventually_isPad w, pads_of_eventually (.of_forall fun n =>
      V.bound 1 V.width_one (mul_pos s0 (𝓕.unit_pos n)) (mul_pos w (𝓕.unit_pos n)) s0 s1.le (mul_pos (𝓕.sq_unit_pos n) l))] with p pad h
    refine (hull_le_hullAt pad.over.sourced s0 l.le).trans (hullAt_le_of_eventually pad.over.sourced s0 l.le (h.mono fun n h => ?_))
    filter_upwards [h, 𝓕.pad_over s0 n] with q h ⟨_, z⟩
    rw [pow_one, mul_one, ← mul_assoc q.2, Nat.cast_one] at h
    exact (div_le_iff₀ (mul_pos z (𝓕.sq_unit_pos n))).2 (by linear_combination h + q.2 * 𝓕.unit n ^ 2 * lt.le)
  filter_upwards [𝓕.eventually_isPad w, eventually_countable_forall.2 fun j : ℕ => this j.cast_add_one_pos] with p pad h Λ l
  exact (hull_mono pad.over l (Nat.lt_floor_add_one Λ).le).trans (le_of_forall_pos_le_add (h _))

theorem eventually_steady (w : 0 < η) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), ∀ {X B}, 𝓕.Over X → (∀ᶠ n in 𝓕.𝒰, (X n).size ≤ B * (X n).rank) →
    𝓕.Steady (fun n => (p n).1 * X n) fun n => (p n).2 := by
  filter_upwards [𝓕.eventually_isPad w, Rational.one.isTame.comparable w, 𝓕.pad_full w, 𝓕.eventually_pads_hull_le_sq w] with p pad h full few X B
  exact (h _ 1 one_pos (by simpa using HasShare.refl pad.over)).steady (pow_pos w 2) full few

theorem IsTame.hullIn_eq (x : 𝓕.IsTame X) (size : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ B * (X n).rank) (w : 0 < η) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·),
    ∀ Λ ≥ 0, 𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ = 𝓕.hull (fun n => (p n).1 * X n) Λ := by
  filter_upwards [𝓕.eventually_isPad w, x.comparable w, eventually_steady w] with p pad h s Λ l
  have y := pad.rational.isTame.mul x
  have ge Λ := (s x.over size).hull_le (Λ := Λ) y.over pad.pos
  obtain ⟨_, _, _, n⟩ := (h _ 1 one_pos (.refl y.over)).numbers
  exact (n.hull_le y.over.isHull ge (fun _ => y.hull_le) l).antisymm (ge Λ l)

theorem hullIn_eq_const (tame : V.IsTame) {X : Sys Ω} (x : X.Over V.const V.field) (w : 0 < η) : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·),
    ∀ Λ ≥ 0, 𝓕.hullIn (fun n => (p n).1 * X) (fun n => (p n).2) Λ = 𝓕.hull (fun n => (p n).1 * X) Λ :=
  (𝓕.isTame_const tame x).hullIn_eq (.of_forall fun _ => (div_mul_cancel₀ _ x.pos.ne').ge) w

end Family
open Family

theorem Variety.IsSharp.of_pads (sharp : V.IsSharp) {P : Sys Ω × ℝ → Prop}
    (h : ∀ᶠ p in (single sharp).pads (η * (single sharp).unit ·), ∀ᶠ n in (single sharp).𝒰, P (p n)) : ∀ᶠ p in V.pads η, P p := by
  simpa using (eventually_of_pads (P := fun _ => P) h).exists

theorem Variety.IsSharp.eventually_hull_le [Complete Ω] (sharp : V.IsSharp) (tame : V.IsTame) {X : Sys Ω} (x : X.Over V.const V.field) (w : 0 < η)
    (t : 0 < θ) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ p in V.pads η, ∀ᶠ q in V.pads θ,
      (p.1 * X).hull V.const (p.2 * Λ) / p.2 ≤ (q.1 * (p.1 * X)).hull V.const (q.2 * Λ) / q.2 + ε := sharp.of_pads <| by
  filter_upwards [(single sharp).eventually_isPad w, hullIn_eq_const tame x w] with p pad h
  have o := (pad.rational.isTame.mul (isTame_const _ tame x)).over
  filter_upwards [(tendsto_hullIn o pad.pos l).eventually_le_const (lt_add_of_pos_right _ (half_pos e)),
    eventually_lt_term o.sourced t l (sub_lt_self _ (half_pos e))] with n a b
  simp only [term, single_unit, one_pow, mul_one, h Λ l] at a b
  exact b.mono fun q b => by linarith

end SteinbergRankThree.Hodge
