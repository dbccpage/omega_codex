import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.ConstantExponentSublattices
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.NewtonYomdin
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.Main

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology Points Component Descent MeasureTheory

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {U : Set Lattices.Lat} {X T B : Samp K Q.P} {A b β d s t ε ζ ξ Λ : ℝ}

theorem InPiece.iso {w} (h : InPiece Q w ξ b X) (i : X.Iso T) (l : b ≤ β) : InPiece Q w ξ β T :=
  have ⟨s, t, O, σ, p, o, r, a, b, j⟩ := h; ⟨s, t, O, σ, p, o, r, a, b.trans l, j.trans i⟩

theorem eventually_inProduct (p : 0 ≤ b) (e : 0 < ε) (ω) : ∀ᶠ p in late, InProduct Q (b + ε) (Q.plain (turned ω p 0 b)) :=
  (eventually_abs_degree_turned_sub_le b e).mono fun _ h => ⟨_, sub_le_iff_le_add'.1 (le_of_abs_le (h ω 0 ⟨le_rfl, p⟩ b ⟨p, le_rfl⟩ 1)), .refl _⟩

theorem Reaches.of_fibre {μ} (h : b * μ * 𝓢.w (X * B).rank ≤ ((X * B).map red).hull (𝓢.w.restrict (𝓢.plane ⁻¹' U)) (Λ * μ)) (l : 0 ≤ Λ * μ) :
    Reaches 𝓢 X B U μ b Λ := fun θ m => h.trans (Samp.hull_fibre_le_hullAt _ _ θ _ m.1)

variable (𝓢) in
def Framed (X : Seed 𝓢 → Samp K Q.P) (A b : ℝ) : Prop := ∀ 𝒰 : Ultrafilter (Seed 𝓢), ↑𝒰 ≤ seeds 𝓢 → 𝓢.IsFrame 𝒰 X Seed.κ b A

theorem Framed.eventually {X} {P : Seed 𝓢 → Prop} (h : Framed 𝓢 X A b)
    (k : ∀ (𝒰 : Ultrafilter (Seed 𝓢)) [Unbounded (𝒰 : Filter (Seed 𝓢))], 𝓢.IsFrame 𝒰 X Seed.κ b A → ∀ᶠ x in 𝒰, P x) : ∀ᶠ x in seeds 𝓢, P x :=
  mem_iff_ultrafilter.2 fun 𝒰 l => have := unbounded (x := id) l; k 𝒰 (h 𝒰 l)

theorem eventually_sinks {X : ℝ → Seed 𝓢 → Samp K Q.P} (h : ∀ A > 0, Framed 𝓢 (X A) A b) (u : MeasurableSet U) (s0 : 0 ≤ s) (l : s * volume.real U < b)
    (e : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ A in atTop, ∀ᶠ x in seeds 𝓢, letI X := X A x
    ∃ J, Sinks 𝓢.w (𝓢.plane ⁻¹' U) X.kernel (lat X.source) J s (ε * 𝓢.w X.rank) ∧
      (s * volume.real U - ε) * (A * x.κ) * 𝓢.w X.rank ≤ (𝓢.w.restrict (𝓢.plane ⁻¹' U)).hullAt θ (s * (A * x.κ)) J X.kernel := by
  have q := sub_pos.2 l
  filter_upwards [Frames.small (fun θ => (s + θ) * (2 * θ)) ((b - s * volume.real U) * (ε / 2)) (by simpa using mul_pos q (half_pos e)),
    Ioc_mem_nhdsGT (half_pos e)] with θ small ⟨t0, t1⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop t0).eventually_gt_atTop ((θ + b) * (s + θ))] with A a0 (a1 : _ < θ * A)
  refine (h A a0).eventually fun 𝒰 _ h => (eventually_sections_generate_balanced (Δ := 2 * θ * A) u h s0 l.le t0 (half_pos e) (by linarith)).mono ?_
  intro x ⟨J, hi, lo, inside, outside, hull⟩
  have r := h.flat.rank_pos x; have := x.pos
  refine ⟨J, ⟨hi, lo, ?_⟩, le_trans ?_ (hull.trans_eq (by ring_nf))⟩
  · rw [← mul_le_mul_iff_of_pos_left (mul_pos a0 q)] at inside ⊢
    simp only [Set.preimage_compl] at inside outside
    linarith [mul_lt_mul_of_pos_left small (mul_pos a0 r)]
  · grw [t1]; linarith

variable (F : 𝓢.Fits Q)
include F

theorem framed (b0 : 0 < b) (A) (a0 : 0 < A) : Framed 𝓢 (·.frame A b) A b := fun _ l => isFrame (x := id) l F a0 b0

theorem Seed.old (x : Seed 𝓢) (i : (x.frame A b).Iso T) : T.HasMeanExchangeableKernel 𝓢.w := have ⟨_, _, h⟩ := x.piece_frame A b
  ((h.isPiece.mono le_sup_left).iso i).old F.generic

theorem eventually_pair (u : MeasurableSet U) (v : volume.real U < 1) (d0 : 0 < d) (l : d * volume.real U < b) (e : 0 < ε) :
    ∀ᶠ A in atTop, ∀ᶠ x in seeds 𝓢, ∃ T, (x.frame A b).Iso T ∧ IsSublatticeOfExponent (𝓢.w.restrict (𝓢.plane ⁻¹' U)) (x.frame A b) T (𝓢.w (x.frame A b).rank) d ε ∧
      ∀ V ∈ [U, .univ], HasSection 𝓢.w T (𝓢.plane ⁻¹' V) (d / (1 - volume.real U)) ε := by
  have q := sub_pos.2 v
  have h := framed F (l.trans_le' (by positivity))
  obtain ⟨_, one⟩ := (eventually_sinks h u d0.le l (ε := ε / 3) (by positivity)).exists
  obtain ⟨_, two⟩ := (eventually_sinks (s := d * volume.real U / (1 - volume.real U)) h u.compl (by positivity)
    (by rwa [probReal_compl_eq_one_sub u, div_mul_cancel₀ _ q.ne']) (ε := ε / 3) (by positivity)).exists
  filter_upwards [one, two] with A one two
  filter_upwards [one, two] with x ⟨J, j, _⟩ ⟨Y, y, _⟩
  obtain ⟨T, i, form⟩ := exists_form _ j.le j.ge
  have r := mul_pos e (x.rank_pos A b)
  have rank (z) := (congrFun i.rank_eq z).symm.trans (x.rank_frame A b z)
  obtain ⟨_, k⟩ := (j.pair y).form form
  rw [show d + d * volume.real U / (1 - volume.real U) = d / (1 - volume.real U) by field_simp; ring] at k
  refine ⟨T, i, ⟨x.rank_frame A b, J, form, j.le, j.ge, by linarith [j.inside]⟩, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩
  · exact k.hasSection (x.old F i) rank (by positivity) e.le (by linarith)
  · exact Sinks.hasSection (by simpa using Sinks.empty (div_pos d0 q).le) (x.old F i) rank (by positivity) e.le r

theorem IsComplete.counts (h : IsComplete 𝓢 B U t b Λ) (bal : Q.Poised 𝓢.w) (hB : InProduct Q β B) (u : MeasurableSet U) (v : volume.real U < 1)
    (t0 : 0 < t) (l0 : 0 ≤ Λ) {b'} (lt : b' < b) (d0 : 0 < d) {n : ℕ} (n0 : 0 < n) {Θ : Finset ℝ} (mem : ∀ θ ∈ Θ, θ ∈ Set.Ioc 0 1) (e : 0 < ε) (x0 : 0 < ξ) :
    Counts 𝓢.w (InPiece Q 𝓢.w ξ) 𝓢.plane B U b' Λ (t + t) (β + t + 5) d n Θ ε := by
  obtain ⟨s, deg, iso⟩ := hB
  obtain ⟨L, L0, L1, L2⟩ : ∃ L > 0, ε⁻¹ ≤ L ∧ n * d ≤ L := ⟨max ε⁻¹ (n * d), by positivity, by simp⟩
  obtain ⟨η, ⟨e0, e1⟩, e2, e3⟩ := (Eventually.and (Ioc_mem_nhdsGT (half_pos e)) <| (Frames.small (n * ·) 1 (by simp)).and <|
    Θ.eventually_all.2 fun θ _ => Frames.small (2 * L * n * · / θ) 1 (by simp)).exists
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, d * volume.real U + η = c := ⟨_, by positivity, rfl⟩
  obtain ⟨a, pairs, a0⟩ := ((eventually_pair F u v d0 (b := c) (by linarith) e0).and (eventually_gt_atTop 0)).exists
  have shift := tendsto_atTop_add_const_right _ (n * a) tendsto_id
  obtain ⟨A, h, high, A1, A0, A2⟩ := (Eventually.and h <| (shift.eventually (absorbs (𝓢 := 𝓢) (b := t + n * c) s (by positivity) L0.le one_pos)).and <|
    (shift.eventually_gt_atTop ((1 + (t + n * c)) * (n * d + 1))).and <| (eventually_gt_atTop 0).and <|
    (tendsto_id.const_mul_atTop (sub_pos.2 lt)).eventually_ge_atTop (b' * (n * a))).exists
  simp only [id] at high A1 A2
  let k (z : Seed 𝓢) (A a : ℝ) := ⌊A / z.p.1⌋₊ + n * ⌊a / z.p.1⌋₊
  have frame : Framed 𝓢 (fun z => z.M * Q.plain (pair (members z.ω z.p) (k z A a) (k z t c))) (A + n * a) (t + n * c) := fun 𝒰 l => by
    have p := degrees (x := id) l A0.le t0.le; have q := degrees (x := id) l a0.le c0.le
    exact (bases (x := id) l).isFrame F ⟨(p.1.add (q.1.const_mul _)).congr fun _ => by simp only [k, id]; push_cast; ring,
      (p.2.add (q.2.const_mul _)).congr fun _ => by simp only [k, id]; push_cast; ring⟩
  have pages := Θ.eventually_all.2 fun θ i => frame.eventually fun 𝒰 _ h => eventually_sections_generate_balanced (s := n * d) (Δ := 2 * (A + n * a)) (ε := n * η) u h
    (by positivity) (by rw [← hc]; nlinarith [mul_nonneg n.cast_nonneg e0.le]) (mem θ i).1 (by positivity) (by have := (mem θ i).1; grw [(mem θ i).2, (mem θ i).2]; linarith)
  obtain ⟨-, x, y, z, -, ⟨⟨low, piece⟩, -⟩, ⟨-, ⟨⟨T, i, sunk, sections⟩, piece'⟩, -⟩, ⟨-, -, high, pages⟩, py, pz, unit, eq⟩ :=
    (exists_seeds F bal ((h.and (eventually_inPiece A0.le t0.le x0 t0)).and <| (pairs.and (eventually_inPiece a0.le c0.le x0 e0)).and (high.and pages)) n 0).exists
  have := x.pos; have r₁ := x.rank_pos A t; have r₂ := y.rank_pos a c
  refine ⟨_, T, (A + n * a) * x.κ, by positivity, piece, piece'.iso i (by linarith), fun V m => (sections V m).weaken (by linarith), fun θ m => ?_⟩
  have p := (mem θ m).1
  constructor
  · have := (x.frame A t * B).mean_rank_nonneg 𝓢.w
    refine le_trans (by simp only [← mul_assoc]; gcongr ?_ * _ * _; linarith) ((low θ (mem θ m)).trans ?_)
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have floor {A a : ℝ} (p : 0 < A) (q : 0 < a) : k z A a ≤ ⌊(A + n * a) / z.p.1⌋₊ := Nat.le_floor <| by
    have := z.fst_pos
    simp only [k]; push_cast; grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity), add_div, mul_div_assoc]
  rw [Seed.frame, mul_assoc z.M, ← Q.plain_add, mul_assoc (_ + (1 : ℝ))] at high
  replace high := Frames.hull_le_of_le (s := pair (members z.ω z.p) (k z A a) (k z t c) + s) (add_le_add (add_le_add
    (Multiset.replicate_mono _ (floor A0 a0)) (Multiset.replicate_mono _ (floor t0 c0))) le_rfl) (by rw [unit]; positivity) high
  obtain ⟨J, hi, lo, inside, -, hull⟩ := pages θ m
  have eq : z.M * Q.plain (pair (members z.ω z.p) (k z A a) (k z t c)) = x.frame A t * y.frame a c ^ n := by
    simp only [eq, k, py, pz, Seed.frame, turned, pair, Q.plain_add, Q.plain_replicate, mul_pow, pow_add, pow_mul']; ac_rfl
  rw [Q.plain_add, ← mul_assoc z.M, ((Samp.Iso.refl _).mul iso).hull_eq _ (by rw [unit]; positivity)] at high
  simp only [eq, unit] at hi lo inside hull high
  obtain ⟨E, -, form⟩ := exists_form _ hi lo
  have one := (IsSublatticeOfExponent.refl (x.rank_frame A t)).mul (sunk.pow r₂.le n) r₁.le (by positivity)
  have rank (z) : B.rank z = (1 / 2) ^ s.card := by rw [← iso.rank_eq, Q.rank_plain]
  have mean := (Samp.HasRank.of_forall (w := 𝓢.w) one.1).mean_eq
  simp only [zero_add, Weight.IsMean.mass_eq, one_mul] at one mean
  have two : IsSublatticeOfExponent _ _ E _ _ _ := ⟨one.1, J, form, hi, lo, mean ▸ inside⟩
  have key := (one.mul (.refl rank) (by positivity) (by positivity)).hullAt_le (two.mul (.refl rank) (by positivity) (by positivity))
    (Λ := n * d * ((A + n * a) * x.κ)) (L := L * ((A + n * a) * x.κ)) p (by positivity) (by gcongr) (by positivity)
  rw [show (A + n * a) * (n * d) * x.κ = n * d * ((A + n * a) * x.κ) by ring] at hull
  grw [← Frames.mul_hullAt_le E rank p (by positivity) (by positivity), form.hullAt, ← hull,
    Samp.hull_le_of_le _ (𝓢.w.restrict_le _) (show 0 ≤ L * ((A + n * a) * x.κ) by positivity), high, Frames.mean_rank_mul_plain, mean] at key
  rw [mul_right_comm _ B, div_eq_inv_mul, show 𝓢.w (x.frame A t * T ^ n * B).rank = 𝓢.w (x.frame A t).rank * 𝓢.w (y.frame a c).rank ^ n * (1 / 2) ^ s.card by
    rw [(Samp.HasRank.of_forall rank).mean_mul, ← ((Samp.Iso.refl _).mul (i.pow n)).rank_eq, mean]]
  grw [L1]
  have pos : 0 ≤ (A + n * a) * x.κ * (𝓢.w (x.frame A t).rank * 𝓢.w (y.frame a c).rank ^ n * (1 / 2) ^ s.card) := by positivity
  linear_combination key + mul_le_mul_of_nonneg_left (by linear_combination deg + e2.le + (e3 θ m).le - n * hc :
    n * c + Member.degree s 1 + 2 * L * n * η / θ ≤ n * d * volume.real U + β + 2) pos

end RankTwoForms.Leaf.Near
