import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.Degrees
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.GroundFieldBases
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.EvenProducts
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FrobeniusScaling.PaddingImage
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.HullHomogeneity

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Bases Cuts

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {X Y : Sys Ω} {a : Fin 2 → ℝ} {ε η η' τ c Λ : ℝ} {i : Fin 2}

theorem eventually_covers {𝓕 : Varieties (fun _ : ℕ => Ω) (Fin 2)} {C V B} {m : ℕ} (A : ∀ n, Spanning (𝓕.term n).height C) (v : 𝓕.Even V (Pi.single i c))
    (b : 𝓕.Box B a) (p : ∀ i, 0 < a i) (l : τ * c < a i) (lt : m < τ) (e : τ / (τ - m) ^ 2 < ε) (q : 0 < η) :
    ∀ᶠ n in 𝓕.𝒰, ∃ s, ∃ ν > 0, ∃ ν' > 0, ∃ O, layerOf (𝓕.const n) ((A n).prod s) ν ν' = O ∧ 0 < O.rank ∧
      Member.weight s * ((A n).prod s).rank ≤ η * 𝓕.unit n * O.rank ∧ Sys.Covers (𝓕.const n) ε (O * B n) (V n ^ m) := by
  obtain ⟨Z, z, thin⟩ := 𝓕.exists_thin
  have w := add_zero (Pi.single i c : Fin 2 → ℝ) ▸ v.mul z
  obtain ⟨j, t⟩ := exists_timed w.over (thin V) (m.cast_nonneg.trans lt.le)
  obtain ⟨L⟩ := nonempty_layerBase A fun r : ℕ => b.even.over.mul (w.over.pow r)
  have pad : 𝓕.IsPad (L.O * B) L.κ a := by simpa using L.isPad (j := 0) (by simpa) p
  have cut := pad.hasCut_exact t w (fun r => mul_assoc L.O .. ▸ L.absorbed r) l
  filter_upwards [HasCut.covers (θ := 0) (ε := ε) (by simpa using cut) t one_pos lt (by simpa), L.small η q, L.box.even.over, v.over, z.over] with n k s o v z
  refine ⟨_, _, (L.prices n).1, _, (L.prices n).1.trans (L.prices n).2, _, (L.eq n).symm, o.pos, s.2, ?_⟩
  simp only [Pi.mul_apply, mul_pow] at k
  simpa using k.trans (Sys.covers_mul (𝓕.term n).rich (v.pow m) (z.pow m))

variable (S) in
structure IsSmallDegreeAlgebraic (η : ℝ) (X : Sys Ω) : Prop where
  alg : S.spanning.Alg X
  deg (i : Fin 2) : Bases.deg S.height X i ≤ η

namespace IsSmallDegreeAlgebraic

theorem layer {s ν ν'} (p : 0 < ν) (q : 0 < ν') (r : 0 < (layerOf S.const (S.prod s) ν ν').rank)
    (h : Member.weight s * (S.prod s).rank ≤ η * (layerOf S.const (S.prod s) ν ν').rank) : IsSmallDegreeAlgebraic S η (layerOf S.const (S.prod s) ν ν') := by
  have c {ν} (p : 0 < ν) := (isMinimiser (S.over_prod s).source p.le (S.prod s).kernel).mem
  refine ⟨Spanning.alg_sys.2 ⟨c p, Class.sup _ (S.spanning.alg s).formula (S.formula_const (c q)), by simpa [layerOf] using r⟩, fun i => ciSup_le fun Λ => ?_⟩
  exact le_trans (by simpa using Diagonals.Scale.tilt_layer S (m := 1) s p.le q.le Λ.cast_nonneg i) ((div_le_iff₀ r).2 h)

omit [Complete Ω]

theorem mono (x : IsSmallDegreeAlgebraic S η X) (l : η ≤ η') : IsSmallDegreeAlgebraic S η' X := ⟨x.alg, fun i => (x.deg i).trans l⟩

theorem act (x : IsSmallDegreeAlgebraic S η X) (m : Member) (h : ∀ i, m.scale i ≤ c) : IsSmallDegreeAlgebraic S (c * η) ((S.act m).sysMap X) :=
  ⟨S.alg_act x.alg m, fun i => (S.deg_act_le x.alg m i).trans (mul_le_mul (h i) (x.deg i) (Bases.deg_nonneg ..) ((m.pos i).le.trans (h i)))⟩

theorem prod {s} (h : ∀ i, Member.degree s i ≤ η) : IsSmallDegreeAlgebraic S η (S.prod s) :=
  ⟨S.spanning.alg s, fun i => ciSup_le fun Λ => (S.tilt_prod s i Λ.cast_nonneg).trans (h i)⟩

theorem mul (x : IsSmallDegreeAlgebraic S η X) (y : IsSmallDegreeAlgebraic S η' Y) : IsSmallDegreeAlgebraic S (η + η') (X * Y) :=
  ⟨x.alg.mul y.alg, fun i => (x.alg.rat.deg_mul y.alg.rat i).trans (add_le_add (x.deg i) (y.deg i))⟩

end IsSmallDegreeAlgebraic

variable (S) in
theorem exists_boxes (p : ∀ i, 0 ≤ a i) : ∃ s : ℕ → Multiset Member, (∀ i, Tendsto (fun n => Member.degree (s n) i) atTop (𝓝 (a i))) ∧
    ∀ (m : Member) (k : ℕ → ℕ), Tendsto k far atTop → S.variety.family.Box (fun n => (S.act m).sysMap (S.prod (s (k n)))) fun i => m.scale i * a i := by
  let u (i) (n : ℕ) : Member := ⟨1, fun j => .real (((if j = i then a i else 0) + 1 / (n + 1)) / (n + 1))⟩
  have t (i j) : Tendsto (fun n : ℕ => (n + 1 : ℕ) * (u i n).scale j) atTop (𝓝 (if j = i then a i else 0)) :=
    (add_zero (ite (j = i) (a i) 0) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_add _).congr fun n => by
      rw [Member.scale, Leg.coe_real (by have := p i; positivity)]; push_cast; field_simp
  refine ⟨fun n => .replicate (n + 1) (u 0 n) + .replicate (n + 1) (u 1 n), fun i => ?_, fun m k h => ?_⟩
  · convert (t 0 i).add (t 1 i) using 2
    · simp only [Member.degree, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    · fin_cases i <;> simp
  refine (S.box_members (𝓕 := S.variety.family) (m := fun i n => u i (k n) * m) (fun _ => rfl) (fun _ => (tendsto_add_atTop_nat 1).comp h) fun i j => ?_).congr
    (.of_forall fun n => by simp [-Multiset.replicate_succ])
  simpa +contextual [mul_assoc, mul_comm (m.scale _)] using ((t i j).comp h).mul_const (m.scale j)

variable (S) in
theorem raises_pow (i : Fin 2) (p : 0 < c) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ (m : Member) (k : ℕ), m.scale i ≤ δ → m.scale i.rev ≤ δ * m.scale i →
    k * m.scale i ≤ c → Raises S.variety (fun j => (Pi.single i c : _ → ℝ) j + ε) ε (S.sys m ^ k) := by
  obtain ⟨η, η0, raise⟩ := raises_of_covers S.variety e
  have a0 (j) : 0 < (Pi.single i c : _ → ℝ) j + ε / 2 := by rw [Pi.single_apply]; positivity
  obtain ⟨s, -, box⟩ := exists_boxes S fun j => (a0 j).le
  replace box := box 1
  simp only [S.act_one_sys, Member.one_scale, one_mul] at box
  obtain ⟨θ, t0, te⟩ : ∃ θ > 0, θ * c < ε / 2 := by simpa only [mul_comm c] using exists_pos_mul_lt (half_pos e) c
  obtain ⟨M, M0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat ((1 + θ) / θ ^ 2)).eventually_lt_const (half_pos e))).exists
  refine of_seq fun δ _ t bad => ?_
  push Not at bad
  choose m k small skew le bad using bad
  let q (n) := ⌈c / M / (m n).scale i⌉₊
  have lo (n) : c / M ≤ q n * (m n).scale i := (div_le_iff₀ ((m n).pos i)).1 (Nat.le_ceil _)
  have z := squeeze_zero (fun n => ((m n).pos i).le) small t
  have d : Tendsto (fun n => q n * (m n).scale i) far (𝓝 (c / M)) := .squeeze tendsto_const_nhds (by simpa using z.const_add (c / M)) lo fun n => by
    have := (m n).pos i
    exact (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le this.le).trans_eq (by field_simp)
  have v := S.even_members (𝓕 := S.variety.family) (a := Pi.single i (c / M)) (m := m) (k := q) (fun _ => rfl)
    (tendsto_nat_ceil_atTop.comp ((tendsto_nhdsWithin_iff.2 ⟨z, .of_forall fun n => (m n).pos i⟩).inv_tendsto_nhdsGT_zero.const_mul_atTop (by positivity))) fun j => by
      obtain rfl | ⟨rfl, n⟩ : j = i ∨ j = i.rev ∧ i.rev ≠ i := by fin_cases i <;> fin_cases j <;> decide
      · simpa using d
      simpa [n] using squeeze_zero (f := fun n => q n * (m n).scale i.rev) (fun n => mul_nonneg (by simp) ((m n).pos _).le)
        (fun n => by grw [skew n]; exact (mul_left_comm ..).le) (zero_mul (c / M) ▸ t.mul d)
  have (n : ℕ) := (not_eventually.1 (mt (raise (X := S.sys (m n) ^ k n) (half_pos e) (box id Nat.hyperfilter_le_atTop) ((S.over_sys _).pow _))
    (by simpa only [add_assoc, add_halves] using bad n))).and_eventually (Nat.hyperfilter_le_atTop (eventually_ge_atTop n)) |>.exists
  choose r no late using this
  obtain ⟨n, t, ν, ν0, ν', ν1, _, rfl, o, w, h⟩ := (eventually_covers (𝓕 := S.variety.family) (m := M) (τ := (1 + θ) * M) (ε := ε / 2) (fun _ => S.spanning) v
    (box r (tendsto_atTop_mono late Nat.hyperfilter_le_atTop)) a0 (by simp; field_simp; linarith) (lt_mul_left (by positivity) (by linarith))
    (big.trans_eq' (by rw [add_mul, one_mul, add_sub_cancel_left]; field_simp)) (mul_pos η0 (half_pos e))).exists
  obtain ⟨j, eq⟩ : ∃ j, q n * M = k n + j := Nat.exists_eq_add_of_le <| (Nat.cast_le (α := ℝ)).1 <| le_of_mul_le_mul_right (a := (m n).scale i)
    (by push_cast; linarith [le n, (div_le_iff₀ (by positivity)).1 (lo n)]) ((m n).pos i)
  rw [← pow_mul, eq, pow_add] at h
  exact no n ⟨_, have o := IsSmallDegreeAlgebraic.layer ν0 ν1 o (w.trans_eq (by rw [Variety.family_unit, mul_one]; rfl)); ⟨o.alg.rat, o.deg⟩,
    add_zero (ε / 2) ▸ h.trans (Sys.covers_mul S.rich ((S.over_sys _).pow _) ((S.over_sys _).pow _))⟩

variable (S) in
theorem covers_small (Ω' : Lin) [Tensor Ω'] [Complete Ω'] (p : 0 < η) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ (V : Variety Ω' (Fin 2)) (φ : Change S.variety V) (D : Sys Ω'),
    D.Over V.const V.field → (∀ i, ∀ Λ ≥ 0, (V.height i).tilt D Λ ≤ δ) → ∃ W, IsSmallDegreeAlgebraic S η W ∧ Sys.Covers V.const ε (φ.sys W) D := by
  refine of_seq fun δ _ t bad => ?_
  push Not at bad
  choose V φ D o small bad using bad
  let 𝓕 : Varieties (fun _ : ℕ => Ω') (Fin 2) := { 𝒰 := hyperfilter ℕ, term := V, unit _ := 1, unit_pos _ := one_pos }
  have d : 𝓕.Over D := .of_forall o
  have r := d.rational (a := 0) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun ε e => d.tilt_le Λ.cast_nonneg <|
    (t.eventually_le_const e).mono fun n h => (small n i _ (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans (by simpa [𝓕])
  obtain ⟨s, lim, box⟩ := exists_boxes S (a := fun _ => η / 3) fun _ => by positivity
  replace box := Changes.box (𝓖 := 𝓕) { term := φ } (box 1 id Nat.hyperfilter_le_atTop)
  simp only [S.act_one_sys, Member.one_scale, one_mul] at box
  have k := eventually_covers (𝓕 := 𝓕) (m := 1) (i := 0) (c := 0) (τ := 2 + 4 / ε) (ε := ε) (fun n => (φ n).spanning)
    (by simpa using r.1.even_zero fun i => (r.2 i).antisymm (Varieties.deg_nonneg ..)) box (fun _ => by positivity) (by simpa) (by push_cast; linarith [div_pos four_pos e])
    (by rw [show 2 + 4 / ε - (1 : ℕ) = 1 + 4 / ε by ring]; field_simp; nlinarith) (half_pos p)
  obtain ⟨n, ⟨t, ν, ν0, ν', ν1, _, rfl, o, w, h⟩, b⟩ := (k.and (Nat.hyperfilter_le_atTop
    (eventually_all.2 fun i => (lim i).eventually_le_const (u := η / 2) (by linarith)))).exists
  have r (X : Sys Ω) : ((φ n).sys X).rank = X.rank := (Sys.rank_sys ..).trans ((φ n).exc_apply_apply trivial trivial)
  simp only [𝓕, Varieties.const, Change.spanning_prod, Exact.layerOf_sys (φ n) (S.over_prod t) ν0 ν1, r, mul_one, pow_one] at o w h
  have o := IsSmallDegreeAlgebraic.layer ν0 ν1 o w
  refine bad n _ (add_halves η ▸ o.mul (.prod b)) ?_
  rwa [show (φ n).sys _ = (φ n).sys _ * (φ n).sys _ from Sys.map_mul _ S.variety.le o.alg.over (S.over_prod _)]

open Varieties in
theorem absorbed_of_pows {𝓕 : Varieties (fun _ : ℕ => Ω) (Fin 2)} {B T κ} {a : Fin 2 → ℝ} (b : 𝓕.Box B a) (a0 : ∀ i, 0 < a i) (t : 𝓕.Over T) (p : ∀ n, 0 < κ n)
    (h : ∀ m : ℕ, ∀ Λ ≥ 0, 𝓕.hullIn (T * B ^ m) κ Λ = min ((m + 1) ^ 2 * (a 0 * a 1)) Λ) : 𝓕.Absorbed T κ := fun ε e => by
  obtain ⟨m, big, m0⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop e).eventually_gt_atTop 3).and (eventually_gt_atTop 0)).exists
  have o := t.mul (b.even.over.pow m); have q := mul_pos (a0 0) (a0 1); have m1 : (1 : ℝ) ≤ m := by simpa
  have z : 0 ≤ m ^ 2 * (a 0 * a 1) := by positivity
  have z' := mul_nonneg zero_le_two z
  filter_upwards [Stable.box_pow b m ε e, ((tendsto_hullIn o p z').sub (tendsto_hullIn o p z)).eventually_le_const (u := ε * (m ^ 2 * (a 0 * a 1))) (by
    grw [h m _ z', min_le_left, h m _ z, min_eq_right (by gcongr; simp), ← sub_mul, ← mul_assoc ε]; gcongr; nlinarith)] with n ⟨V, v, eq⟩ k
  refine ⟨V, _, fun i => mul_pos (by positivity) (a0 i), v, ?_⟩
  rw [← sub_div, div_le_iff₀ (p n), sub_le_iff_le_add'] at k
  rw [eq, Fin.prod_univ_two, show κ n * (m * a 0 * (m * a 1)) = m ^ 2 * (a 0 * a 1) * κ n by ring, ← mul_assoc 2, ← mul_assoc ε]
  exact k

end RankTwoForms.Heights.ExactFrameFilter
