import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Purity
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Presentations

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology MeasureTheory
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} {S : Set Position}

namespace Approach
variable [SteinbergRankThree.Datum] (A : Approach X 𝒱)

def factor (s : Φ) : ℝ := ((𝓕.scaling s).scale 0 * if A.swap = 1 then A.scale 0 else -(A.ratio * A.scale 1)) ^ m

theorem swap_eq : A.swap = 1 ∨ A.swap = .swap 0 1 := by generalize A.swap = σ; revert σ; decide

theorem Limit.factor_eq {A : Approach X 𝒱} (L : A.Limit) (s) : (L.chart s).factor A.ratio = A.factor s := by
  have a := A.scale_pos 0; have b := A.scale_pos 1; have c := (𝓕.scaling s).scale_pos 0; have d := (𝓕.scaling s).scale_pos 1
  refine (congrArg₂ (· * · ^ m) L.fibre.unit_eq ?_).trans (one_mul _)
  obtain e | e := A.swap_eq <;> simp [Langton.Scale.slant, e, Equiv.Perm.one_def] <;> field_simp

theorem sign_pos (s) : 0 < sign A.width * A.factor s := by
  have a := A.scale_pos 0; have b := A.scale_pos 1; have c := (𝓕.scaling s).scale_pos 0; have d := NeZero.pos SteinbergRankThree.Datum.ℓ
  obtain e | e := A.swap_eq <;> simp [sign, factor, width_eq, e, b.ne', ← mul_pow, -Nat.cast_pow] <;> positivity

variable {A} in
theorem Sees.translate {α : Type} {f k : Position → α} (h : A.Sees f) {x : NormOneGroup D FullAdeleRing} (one : A.G.c.𝔭.full.glAt x = 1) (e : ∀ g, k (.of g) = f (.of (g * x))) : A.Sees k := by
  obtain ⟨⟨g, u⟩, rfl⟩ : ∃ w, A.G.c.lift w = x := by rw [Types.lift_eq]; exact ContinuousMulEquiv.surjective ..
  obtain rfl : u = 1 := Matrix.SpecialLinearGroup.toGL_injective ((A.G.c.mat_lift (g, u)).symm.trans (by simp [Local.Choice.mat, one]))
  replace e (w) : k (Types.place A.G.c w) = f (Types.place A.G.c (w * (g, 1))) := by rw [Types.place, e, ← map_mul]; rfl
  refine ⟨fun {u} m w => by rw [e, e, ← h.level m (w * (g, 1))]; simp [mul_assoc], fun {z w} ⟨δ, c, t⟩ => ?_⟩
  have flip (z : Cover.Points.Pos A.G.c.𝔭) : Cover.Points.flip z * (g, 1) = Cover.Points.flip ((z.1 * g, z.2) : Cover.Points.Pos A.G.c.𝔭) := Prod.ext rfl (mul_one _)
  rw [e, e, flip, flip]
  refine h.twin ⟨δ, fun K _ s => (c K s).imp fun a e => ?_, t⟩
  rw [show (w.1 * g).1⁻¹ * A.G.c.𝔭.unitAddr δ * (z.1 * g).1 = g.1⁻¹ * (w.1.1⁻¹ * A.G.c.𝔭.unitAddr δ * z.1.1) * g.1 by simp [mul_assoc], Units.val_mul, Units.val_mul, map_mul, map_mul, e,
    ← Algebra.commutes, mul_assoc, ← map_mul]; simp

end Approach

namespace TransportedApproach
variable (R : TransportedApproach X 𝒱)

variable {R} in
theorem Sees.translate {α : Type} {f k : Position → α} (h : R.Sees f) {x : NormOneGroup D FullAdeleRing} (one : letI := R.datum; R.A.G.c.𝔭.full.glAt x = 1) (e : ∀ g, k (.of g) = f (.of (g * x))) :
    R.Sees k := by
  let := R.datum
  obtain ⟨δ, y, eq⟩ := R.shift
  refine Approach.Sees.translate h (x := y⁻¹ * G.conj (Alg.unitOf FullAdeleRing δ) x * y) (by simp [one]) (((mul_right_surjective y).comp (G.conj (Alg.unitOf FullAdeleRing δ)).surjective).forall.2 fun g => ?_)
  rw [Function.comp, ← eq, show _ * y * _ = G.conj (Alg.unitOf FullAdeleRing δ) (g * x) * y by simp [mul_assoc], ← eq]; simp only [Homeomorph.symm_apply_apply, e]

structure _root_.SteinbergForms.Canonical.Bundle (𝓜 : 𝓕.Framed) where
  {l : Filter ℕ}
  [unbounded : Unbounded l]
  {size : ℝ}
  {B : SteinbergForms.Frame Fn 𝔾c 𝓜.P}
  {ψ : Cell 𝔾c}
  {rel : ℕ → Fn.Sub Unit}
  late : Sections.Late 𝓜.v.toGround size l B ψ rel
  v : Width
  wide (k) : n ^ 3 * (6 * n * (|size| + 1)) ≤ v k

structure Gives (Z : R.Side) (b : Bundle 𝓜) (x : ℕ × ℕ → ℝ) : Prop where
  off : letI := R.datum; ∃ U, (∀ i, Disjoint U (R.A.fibre i).Y.sites) ∧ b.B.sites ⊆ U ∧ ∀ k, On U (b.rel k)
  out : letI := R.datum; letI y k := term 𝓜 b.B b.ψ (b.rel k); ∃ F, R.A.Presented R.s Z b.v F b.l y ∧ ∀ j, x j = R.A.far R.s Z b.v F y j / R.A.factor R.s

attribute [instance] Bundle.unbounded

variable [IsRich E'] [IsRich Fn] {R : Bool → TransportedApproach X 𝒱} (h : Linked R)

omit [IsRich E'] [IsRich Fn] in
theorem eventually_far (R : TransportedApproach X 𝒱) : ∀ᶠ W in atTop, letI := R.datum; ∀ (L : R.Limit) {Z : R.Side}, L.In {i | (R.A.fibre i).Y.toric.Separated (Z i) R.ratio (R.A.M i / 20)} →
    ∃ c > 0, ∀ S : Set Site, S.Countable → L.fibre.sites ⊆ S →
      Nonempty (L.fibre.Far (Z <| L.π ·) R.ratio W c S) ∧ ∀ T > 0, Nonempty (L.fibre.Wide (L.side Z) S R.ratio W c T) := (Sequence.Limit.exists_far n R.ratio).mono fun W h L Z sep => by
  let := R.datum
  have a := L.c_pos; have b := NeZero.pos R.ratio
  have p : 0 < (60 * R.ratio * L.c)⁻¹ := by positivity
  exact ⟨_, p, fun S c l => h L.fibre (𝒯 := fun i => (R.A.fibre (L.π i)).Y.toric) p c l fun i => by convert (sep i).out using 1; field_simp; ring⟩

include h

set_option maxHeartbeats 600000 in
theorem Linked.aligned (L : ∀ p, (R p).Limit) : Aligned (L · |>.chart) (R · |>.ratio) := by
  have := X.generating
  obtain ⟨S, q, mem, null, sees, joined⟩ : ∃ S q, S ∈ 𝓝 q ∧ Position.haar (frontier S) = 0 ∧ (∀ p, (R p).Sees (· ∈ S)) ∧ letI := (R true).datum
      ∃ E, ∃ κ > 0, ∀ {Z}, (R true).A.Cuts ((R true).f.symm ⁻¹' S) Z → ∀ᶠ i in 𝒱, ((R true).A.fibre i).Y.Joined (Z i) E κ ((R true).A.M i) := by
    let := (R true).datum
    obtain ⟨⟨f, sees, a, b, ne⟩, δ, y, eq⟩ := And.intro h.form (R true).shift
    obtain ⟨S, m, null, dep, k⟩ := Approach.Sees.exists_joined (f := f.comp (R true).f.symm) (p := (R true).f a) (q := (R true).f b) (sees true) (by simpa)
      (𝒞 := {k | ∀ p, (R p).Sees (k <| (R true).f ·)}) (fun k m => by simpa [Sees] using m true) fun r => by
        obtain ⟨t, e, -⟩ := Position.exists_shift 1 ((realSplit D ∅ CM.place).sl r)
        refine ⟨(f.comp (R true).f.symm).comp t, fun p => (sees p).translate (x := G.conj (Alg.unitOf FullAdeleRing δ)⁻¹ (y * (realSplit D ∅ CM.place).sl r * y⁻¹))
          (letI := (R p).datum; by rw [G.val_conj]; simp [(((R p).A.G.c.𝔭.isAt_split _).apart_real _).glAt_gl]) fun g => congrArg f ((R true).f.symm_apply_eq.2 ?_), by simp [e]⟩
        rw [eq, eq, e]; congr 1; exact Subtype.ext (by simp [mul_assoc])
    exact ⟨_, a, (R true).f.continuous.tendsto a m, by rwa [← Homeomorph.preimage_frontier, (R true).law.measure_preimage isClosed_frontier.nullMeasurableSet],
      fun p => letI := (R p).datum; dep.sees fun _ m => m p, by simpa [Set.preimage_preimage] using k⟩
  choose Z cuts using fun p => letI := (R p).datum; Approach.Sees.exists_cuts (S := (R p).f.symm ⁻¹' S) (sees p) <|
    (congrArg _ ((R p).f.symm.preimage_frontier S).symm).trans ((((R p).law.symm (R p).f.toMeasurableEquiv).measure_preimage_equiv _).trans null)
  obtain ⟨D, κ, pos, joined⟩ := joined
  obtain ⟨L, good, one, ⟨G⟩⟩ := h.exists_ground fun p => letI := (R p).datum; (cuts p).separated.and (joined (cuts true))
  obtain ⟨W, large, far⟩ := ((eventually_ge_atTop m).and (eventually_all.2 (R · |>.eventually_far))).exists
  exact Forms.aligned (m := m) (C := (L · |>.chart)) (q := (R · |>.ratio)) (G.spans h) (G.cuts h fun p => ⟨cuts p, sees p⟩)
    (fun p => letI := (R p).datum; let ⟨w, _, f, k, _⟩ := (L p).exists_corner (R p).s (good p · |>.1); ⟨w, f, k⟩) (o := true)
    (letI := (R true).datum; (L true).meets _ (good true · |>.1) (cuts true) ((R true).f.symm.continuous.tendsto' ((R true).f q) q (by simp) mem) one pos (good true · |>.2))
    (fun p => letI := (R p).datum; let ⟨c, z, k⟩ := far p (L p) (good p · |>.1); ⟨_, c, z, (k _ (L p).fibre.countable le_rfl).2⟩) large

set_option maxHeartbeats 800000 in
theorem Linked.tendsto {Z : ∀ p, (R p).Side} (cuts : ∀ p, (R p).Cuts S (Z p)) {b x} (gives : ∀ p, (R p).Gives (Z p) b ((x : Bool → _) p)) :
    Tendsto (x true - x false) (b.l.curry 𝒱) (𝓝 0) := by
  have := X.generating
  obtain ⟨W, large, far⟩ := ((eventually_ge_atTop m).and (eventually_all.2 (R · |>.eventually_far))).exists
  obtain ⟨s₀, H⟩ := ChartLimitComparison.tendsto_numbers m W large
  let c (p k) := letI := (R p).datum; (R p).A.scale k * (𝓕.scaling (R p).s).scale ((R p).A.swap k)
  let σ (p) := letI := (R p).datum; (R p).A.swap
  have pc (p k) : 0 < c p k := letI := (R p).datum; mul_pos ((R p).A.scale_pos k) (Scaling.scale_pos ..)
  obtain ⟨r, big, same⟩ : ∃ r, (∀ p k, max s₀ 1 ≤ (𝓕.scaling r).scale (σ p k) * c p k) ∧ (𝓕.scaling r).scale (σ true 0) * c true 0 = (𝓕.scaling r).scale (σ true 1) * c true 1 := by
    obtain ⟨t, z, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun p => eventually_all.2 fun k =>
      ((tendsto_id.atTop_div_const (pc true ((σ true).symm (σ p k)))).atTop_mul_const (pc p k)).eventually_ge_atTop (max s₀ 1))).exists
    refine ⟨𝓕.Fr fun k => Real.log (t / c true ((σ true).symm k)), ?_⟩
    simp only [𝓕.scale_Fr, Real.exp_log (div_pos z (pc _ _))]; exact ⟨l, by simp [(pc _ _).ne']⟩
  have pr := (𝓕.scaling r).scale_pos
  replace h := h.twist r
  obtain ⟨L, sep, -, ⟨G⟩⟩ := h.exists_ground fun p => letI := (R p).datum; (cuts p).cuts.separated
  have scale (p k) : (L p).chart.scale k = (𝓕.scaling r).scale (σ p k) * c p k := by simp only [c, σ, 𝓕.scale_mul, Pi.mul_apply]; ring
  simp only [← scale, max_le_iff] at big same
  choose a pa far using fun p => far p (L p) (sep p)
  choose F pres eq using (gives · |>.out)
  have z : 0 ≤ 6 * n * (|b.size| + 1) := by positivity
  have := H (C := (L · |>.chart)) (q := (R · |>.ratio)) (G.spans h) (h.aligned L) (big · · |>.1) same (G.cuts h (Z := Z) fun p => ⟨(cuts p).1, (cuts p).2⟩)
    (fun p => letI := (R p).datum; let ⟨w, _, f, k, _⟩ := (L p).exists_corner _ (sep p); ⟨w, f, k⟩) pa (b.v / (𝓕.scaling r).scale)
    (fun k => div_nonneg (le_trans (by positivity) (b.wide k)) (pr k).le) (fun k => 6 * n * (|b.size| + 1) / (𝓕.scaling r).scale k + 2) (fun k => by have := pr k; dsimp; positivity)
    (A := fun k p y => (L p).gauss.val y (𝓕.act r⁻¹ (term 𝓜 b.B b.ψ (b.rel k))))
    (x := fun p => letI := (R p).datum; (R p).A.far (R p).s (Z p) b.v (F p) fun k => term 𝓜 b.B b.ψ (b.rel k)) (l := b.l) (k := 𝒱)
    (fun k => ⟨G.mem h _, rk (term 𝓜 b.B b.ψ (b.rel k)), ⟨rk_nonneg _, (rk_mono le_top).trans (by simp)⟩, fun p y => letI := (R p).datum
      ((L p).rk_val y _).trans ((Emb.rk_eq ..).trans (Emb.rk_eq ..))⟩) fun p => by
      let := (R p).datum
      have e (B : Fn.Sub Unit) : 𝓕.act (r * (R p).s) (𝓕.act r⁻¹ B) = 𝓕.act (R p).s B := by rw [← Action.mul_apply, inv_mul_cancel_left]
      simp only [Gauss.twist_val, Point.comp_apply, SitedFieldEmbedding.toPoint_apply, e]
      refine (L p).presents b.late (gives p).off b.wide (far p · · · |>.1) (pres p) (big p · |>.2) (funext fun k => ?_) fun k => ?_ <;> have := (pr ((R p).A.swap k)).ne'
      · simp only [Approach.widths_eq, 𝓕.scale_mul, Pi.mul_apply, Pi.div_apply]; field_simp
      simp only [Pi.add_apply, Pi.smul_apply, Approach.widths_eq, mul_add _ _ (2 : ℝ)]
      exact add_le_add (le_of_eq (by simp only [𝓕.scale_mul, Pi.mul_apply, Pi.one_apply, smul_eq_mul]; field_simp)) (le_mul_of_one_le_left two_pos.le (big p k).2)
  have factor (p) : (L p).chart.factor (R p).ratio = (𝓕.scaling r).scale 0 ^ m * letI := (R p).datum; (R p).A.factor (R p).s := letI := (R p).datum
    ((L p).factor_eq _).trans (by simp only [Approach.factor, 𝓕.scale_mul, Pi.mul_apply, mul_pow, mul_assoc])
  refine (mul_zero ((𝓕.scaling r).scale 0 ^ m) ▸ this.const_mul _).congr fun j => ?_
  simp only [Pi.sub_apply, eq, factor, mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ (pow_pos (pr 0) m).ne']

end TransportedApproach
end SteinbergForms.Canonical
