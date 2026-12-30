import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.SharpSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.LowerBound

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {V : Finset Rim} {A₀ : Leaf.Annulus} {b : Back L} {R : Room L} {D E F : Divisor (m + 1)} {μ ν θ τ ε h r : ℝ} {Y₁ : Set (Pt (m + 1))} {β : Rim →₀ ℝ} {d : Leaf.Side → ℝ}

open ValuedField in
theorem exists_bezout (a c : Bop K) : ∃ u w, Deep 0 u ∧ Deep 0 w ∧ (a * u + c * w).lattice = a.lattice ⊔ c.lattice := by
  obtain ⟨p, -, e⟩ := Bop.exists_lattice_off (M := a.lattice ⊔ c.lattice) countable_empty (by sites) (by simp [Bop.lattice_within])
  obtain ⟨y, o, k⟩ := exists_mulVec_eq (a := .fromCols (.of fun _ _ : Unit => a) (.of fun _ _ : Unit => c)) (x := fun _ => p)
    (by simpa [Montel.act_fromCols, Bop.lattice] using e.le)
  exact ⟨_, _, Bop.deep_zero_iff.2 (o (.inl ())), Bop.deep_zero_iff.2 (o (.inr ())), by simpa [← congrFun k (), Matrix.mulVec, dotProduct] using e⟩

theorem exists_sum {α : Type} (s : Finset α) (a : α → Bop K) : ∃ y : α → Bop K, (∀ j, Deep 0 (y j)) ∧ ∀ j ∈ s, (a j).lattice ≤ (∑ j ∈ s, a j * y j).lattice := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ => .zero, by simp⟩
  | insert i s n h =>
    obtain ⟨y, d, l⟩ := h
    obtain ⟨u, w, p, q, e⟩ := exists_bezout (a i) (∑ j ∈ s, a j * y j)
    refine ⟨fun j => if j ∈ s then y j * w else u, fun j => by beta_reduce; split; exacts [(d j).mul q, p], ?_⟩
    simp +contextual only [Finset.sum_insert n, n, ite_true, ite_false, ← mul_assoc, ← Finset.sum_mul, e, Finset.forall_mem_insert]
    exact ⟨le_sup_left, fun j k => le_sup_of_le_right (l j k)⟩

open ValuedField in
theorem exists_solution {a c : Bop K} {N : ℕ} {Δ : ℝ} (p : 0 ≤ Δ) (x : Deep 0 a) (y : Deep 0 c)
    (h : ∀ u w, Deep 0 u → Deep 0 w → ∀ k < N, (a * u - c * w).count ((k + 1) * Δ) ≤ c.count (k * Δ) + ε) :
    ∃ u w, Shrinks u (N * Δ * ε) ∧ Deep 0 w ∧ Deep (N * Δ) (a * u - c * w) := by
  obtain ⟨u, w, du, dw, e⟩ := exists_bezout a c
  have l (k) (l : k ≤ N) : (a * u + c * w).len (k * Δ) - c.len (k * Δ) ≤ k * Δ * ε := by
    induction k with
    | zero => simp [((x.mul (θ := 0) du).add (y.mul dw)).len, y.len]
    | succ k i =>
      have := mul_le_mul_of_nonneg_left (h u (-w) du dw.neg k l) p; have s : k * Δ ≤ (k + 1) * Δ := by linarith
      rw [mul_neg, sub_neg_eq_add] at this; push_cast
      linarith [i (by omega), ((a * u + c * w).len_sub_len_mem s).2, (c.len_sub_len_mem s).1]
  obtain ⟨u, w, o, d, s⟩ := Montel.exists_solution (.of fun _ _ : Unit => c) (.of fun _ _ => a) (N * Δ)
  replace l := l N le_rfl; rw [Bop.len, e] at l
  exact ⟨u, w (), s.mono (by simpa [Montel.act_fromCols, Bop.lattice, Bop.len] using l), Bop.deep_zero_iff.2 (o _), by simpa [Matrix.mulVec, dotProduct] using d ()⟩

theorem Rack.small {T c} {X : L.Listing (gauss m) V} (J : Rack X d T c) (j) {e φ} (n : Nearly T ε e) (h : Cells.Low (L.left e φ) (X.leaves j) (X.piece j) τ) :
    Small τ (ε * (J.block j).rank) ((J.jets j).read φ) := by
  refine ⟨(1 - e) * J.block j * (J.jets j).read φ, (J.deep j h).of_eq (((J.wide j).read_left φ n.off).trans ?_), ?_⟩
  · rw [mul_assoc, Jet.mul_read, sub_mul, one_mul, sub_sub_cancel]; rfl
  · have := (J.block j).rank_nonneg
    grw [Bop.rank_mul_le_left, (Bop.On.one.sub n.off).rank_mul (J.blocks.on j) disjoint_compl_left, n.rank]

structure Source (T : Set Site) (c : Bop K) (Y : Set (Pt (m + 1))) (θ : ℝ) (ψ : Pt (m + 1) → ℝ) (φ : L.Fun) : Prop where
  «on» : φ.On T
  cut : L.left c φ = φ
  isSection : φ.IsSection Y θ
  le : φ.IsBoundedByPow univ Y fun z => Leaf.pw (ψ z)

def girth (F : Divisor (m + 1)) (μ τ s : ℝ) (k : Leaf.Side) : ℝ := Sum.elim F.deg (fun _ => τ / μ) k + s

theorem girth_pos (a : F.Ample) (p : 0 < μ) (q : 0 < τ) {s} (o : 0 ≤ s) (k) : 0 < girth F μ τ s k := add_pos_of_pos_of_nonneg (k.rec a fun _ => div_pos q p) o

variable (V F μ) in
def density : ℝ := V.card * (F.deg 0 * F.deg 1) ^ m / μ

theorem tendsto_girth : Tendsto (fun s => ∑ c ∈ V, c.volume m (girth F μ τ s)) (𝓝 0) (𝓝 (density V F μ * τ)) :=
  Continuous.tendsto' (by unfold Rim.volume girth; fun_prop) _ _ (by simp [Rim.volume, girth, density]; ring)

namespace IsEdgeSlopeWeight
variable [Fence W] (two : 2 ≤ m) (C : IsEdgeSlopeWeight A₀ μ V β h) (pμ : 0 < μ) (hF : F ∈ poles W) (ample : F.Ample)
include two C pμ hF ample

theorem eventually_count (pν : 0 < ν) (lν : ν ≤ μ) (pτ : 0 ≤ τ) (thick : ∀ k, girth F μ τ 0 k ≤ d k) (lr : r < density V F μ * τ) :
    ∀ᶠ X in lists L V, ∀ {T c} (J : Rack X d T c) {Y} θ, 0 < X.unit * c.rank → T.Countable → A₀.Inner ν W Y → (∀ j, X.piece j ⊆ Y) →
      ∃ φ, Source T c Y θ (low · F) φ ∧ X.unit * c.rank * r ≤ (J.read φ).count τ := by
  obtain rfl | pτ := pτ.eq_or_lt
  · exact .of_forall fun X _ _ _ _ _ p _ _ _ => ⟨0, ⟨.zero, by simp, .zero, .zero⟩, (mul_nonpos_of_nonneg_of_nonpos p.le (by linarith)).trans (Bop.count_nonneg ..)⟩
  have pos := girth_pos ample pμ pτ le_rfl
  obtain ⟨s, ps, l, a, c⟩ := (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Iio 0) <| (tendsto_girth.eventually_const_lt lr).and <|
    (eventually_all.2 fun k => lt_mem_nhds (neg_lt_zero.2 (ample k))).and (lt_mem_nhds (neg_lt_zero.2 (div_pos pτ pμ)))).exists
  rw [mem_Iio] at ps
  have pw : 0 < τ / μ + s / 2 := by linarith
  filter_upwards [eventually_frame (d := d) (d' := girth F μ τ s) (β := (τ / μ + s / 2) • β) two pν
    (fun c i => ⟨(C.holds c i).1.1.trans (by simpa), fun h k => ((C.holds c i).1.2 h k).trans' (by simp; linarith)⟩) hF
    (fun c n => C.misses c (fun i => by simp [(C.holds c i).2] at n; linarith) fun e => by simp [e] at n)
    (fun k => ⟨by cases k <;> simp only [girth, Sum.elim_inl, Sum.elim_inr] <;> grind, (thick k).trans_lt' (by simpa [girth])⟩)
    (by rintro (k | k) i; exacts [by simpa [girth], by simp [girth, (C.holds k (by simpa [sides] using i)).2]; linarith])
    (show 0 < -s / 2 * μ from mul_pos (by linarith) pμ) ((τ / μ + s / 2) * h), eventually_zone (W := W) (C.holds · · |>.1)] with X H zone T c J Y θ p n y sub
  obtain ⟨φ, o, cut, sec, le, k⟩ := H J Y θ _ (mul_pos p (sub_pos.2 l)) n y fun j =>
    have z := zone j _ (X.point_mem j).2; ⟨sub j (X.point_mem j).2, by simp [z.2 _ hF, ← mul_add, C.inside _ z.1.1]⟩
  refine ⟨op (Bop.power K τ).1 • φ, ⟨o.smul (Bop.on_power ..), by rw [map_smul, cut], sec.smul (deep_iff_nnnorm_le_power.1 (Deep.power τ).mono), (le.smul _).weaken fun z i => ?_⟩,
    by rw [map_smul, op_smul_eq_mul, count_mul_power, sub_self]; linarith⟩
  grw [deep_iff_nnnorm_le_power.1 (Deep.power τ), ← Leaf.pw_add, Leaf.negPower_le_negPower, map_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (C.mem _ (set_anti A₀ pν.le (y.2.choose_spec.2 i).1)).1 pw.le, div_mul_cancel₀ τ pμ.ne']

variable (b W A₀ V) in
def Detects (t : AffinoidFractionData b R A Y) (ψ ψ₁ : Pt (m + 1) → ℝ) (F : Divisor (m + 1)) (d : Leaf.Side → ℝ) (Y₁ : Set (Pt (m + 1))) (ν θ τ : ℝ) (X : L.Listing (gauss m) V) : Prop :=
  ∀ {c} (J : Rack X d R.all c) {S P a u w ζ}, t.Makes ψ a → Source R.all c {z ∈ region A W t.quality | z.base ∈ A₀.set ν} t.quality ψ₁ S →
    Source R.all c {z ∈ region A W t.quality | z.base ∈ A₀.set ν} t.quality (low · F) P → Deep 0 u → Deep 0 w →
    Small θ ζ (mix J.block (fun j => a (X.point j)) * J.read S * u - J.read P * w) →
    ∃ k : Bop K, Deep 0 k ∧ (1 - k).rank ≤ ζ + t.err ∧ ∀ x ∈ b.home ×ˢ Y₁, ∃ e, Nearly R.all (3 * t.err) e ∧
      Cells.Low (L.left e (L.left (a x) (op (u * k) • S) - op (w * k) • P)) (x.1 • t.leaves) (blob x.2 t.modulus) (low x.2 (F + border m) + τ)

variable {ψ ψ₁ : Pt (m + 1) → ℝ}

variable (W A₀ μ F) in
structure Placed (A : Leaf.Annulus) (Y Y₁ : Set (Pt (m + 1))) (ψ ψ₁ : Pt (m + 1) → ℝ) : Prop where
  inside : ∃ ν > 0, A₀.set 0 ⊆ A.set ν
  interior : Interior A (coords m) Y
  interior' : Interior A W Y₁
  subset : Y₁ ⊆ Y
  base : ∀ z ∈ Y₁, z.base ∈ A₀.set μ
  mild : Mild A W ψ
  mild' : Mild A W ψ₁
  sum (z) : low z F ≤ ψ₁ z + ψ z

variable (b) in
theorem eventually_detects (pτ : 0 < τ) (lθ : τ < θ) (pd : ∀ k, 0 < d k) (thick : ∀ k, girth F μ τ 0 k < d k) : ∀ᶠ ν in 𝓝[>] 0, ∀ {R A Y},
    Placed W A₀ F μ A Y Y₁ ψ ψ₁ → ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ᶠ X in lists L V, (∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ Y₁) → Detects W V A₀ b t ψ ψ₁ F d Y₁ ν θ τ X := by
  have c : ContinuousAt (fun s => (τ + 4 * s) / (μ - 2 * s)) 0 := by fun_prop (disch := simp [pμ.ne'])
  obtain ⟨δ, pδ, H⟩ := Metric.eventually_nhds_iff.1 <| Eventually.and (gt_mem_nhds (lt_min (half_pos pμ) (show 0 < (θ - τ) / 4 by linarith))) <|
    (sides V).eventually_all.2 fun k _ => ContinuousAt.eventually_lt (f := fun s => Sum.elim (F.deg · + s * (m + 1)) (fun _ => (τ + 4 * s) / (μ - 2 * s)) k)
      (by cases k <;> dsimp <;> fun_prop) (continuousAt_const (y := d k)) (by simpa [girth] using thick k)
  obtain ⟨s, ps, ls⟩ := exists_margin (lt_min pδ one_pos)
  obtain ⟨ls, s1⟩ := le_min_iff.1 ls
  obtain ⟨l, H⟩ := @H s (by simp [abs_of_pos ps]; linarith)
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  have pw : 0 < (τ + 4 * s) / (μ - 2 * s) := div_pos (by linarith) (by linarith)
  have ew := div_mul_cancel₀ (τ + 4 * s) (show μ - 2 * s ≠ 0 by linarith)
  generalize (τ + 4 * s) / (μ - 2 * s) = w at H pw ew
  obtain ⟨κ, ⟨κ0, κ1⟩, hκ⟩ := exists_slack 0 H
  filter_upwards [Ioo_mem_nhdsGT ps] with ν hν R A Y P
  obtain ⟨ν', pν', inside⟩ := P.inside
  have down : (shrink A₀ s).set 0 ⊆ A₀.set 0 := by simpa using set_anti A₀ ps.le
  have lo {D} (h : D ∈ poles W) : Mild A W (low · D) := by simpa only [sub_zero] using mild_low h 0
  obtain ⟨r, disc, pr⟩ := ((eventually_disc A₀ μ).and self_mem_nhdsWithin).exists
  obtain ⟨B, -, -, det⟩ := Make.eventually_detects two L (clear_of P.interior') (shrink A₀ s) C.nonempty (widen_mem hF s)
    (fun k => by have := ample k; simp; positivity) ps κ0 (l := 1 - κ) ⟨by linarith, by linarith⟩ (show 0 < τ + 4 * s by linarith) ps
  filter_upwards [det P.interior' P.subset pν' (down.trans inside)
    ((P.mild'.map₂ (lo hF) continuous_min.neg).map₂ (mild_total (widen_mem hF s) (w • β) (w * h - s)) continuous_max) P.mild
    (lo (Submodule.smul_mem _ (s : ℝ) border_mem)), eventually_narrow ps, eventually_wide pr, eventually_blob_subset P.interior, eventually_err one_pos]
    with t H narrow wide blobs err
  filter_upwards [H (shrink A₀ s) V (w • β) (w * h - s) d ⟨.inl ⟨rfl, rfl⟩, C.apart, fun c i => ⟨by
      classical exact ⟨(C.holds c i).1.1.trans (by simp [shrink]; linarith), Finset.forall_mem_image.2 fun h k => ((C.holds c i).1.2 h k).trans' (by simp; linarith)⟩,
      by simp [(C.holds c i).2, pw.le]⟩, fun c i => (em _).imp_right fun n => .inl fun y k => C.misses c n (fun e => by simp [e] at i) y (down k)⟩ pd
    (fun k i => le_trans (by obtain k | k := k; exacts [by simp, by simp [(C.holds k (by simpa [sides] using i)).2]]) (hκ k i).le),
    eventually_zone (W := W) (C.holds · · |>.1)] with X H zone mem c J S Q a u y ζ makes hS hQ du dy small
  have sub : B ∩ above (shrink A₀ s) (region A W t.quality) ⊆ {z ∈ region A W t.quality | z.base ∈ A₀.set ν} :=
    fun z ⟨_, i⟩ => ⟨i.1, set_anti A₀ hν.2.le (by simpa using i.2)⟩
  have le {z} (i : z ∈ above (shrink A₀ s) (region A W t.quality)) {x : ℝ} (l : low z (F + (s : ℝ) • border m) ≤ x) :
      low z (F + (s : ℝ) • border m) + baseWeightValuation z.base (w • β) + (w * h - s) + s ≤ x ∧
      (z.base ∉ (shrink A₀ s).set s → low z (F + (s : ℝ) • border m) + baseWeightValuation z.base (w • β) + (w * h - s) + s + (τ + 4 * s) ≤ x) := by
    rw [(baseWeightValuation _).map_smul, smul_eq_mul, set_shrink]
    exact ⟨by linarith only [l, mul_le_mul_of_nonneg_left (C.mem _ (down i.2)).2 pw.le], fun n => by
      linarith only [l, ew, mul_le_mul_of_nonneg_left (C.outside _ ⟨add_pos ps ps, by linarith⟩ _ n) pw.le]⟩
  obtain ⟨k, dk, rk, H⟩ := H (fun j => ⟨(mem j).1, fun z i => ⟨(mem j).2 i, by simpa using set_anti A₀ (by linarith : s ≤ μ) (zone j z i).1.1⟩, by
      have z := zone j _ (X.point_mem j).2; simp [z.2 _ hF, z.2 _ border_mem, ← add_sub_assoc, ← mul_add, C.inside _ z.1.1, ps.le]⟩) J makes
    ⟨P.mild', hS.on, .zero, hS.cut, hS.isSection.mono sub le_rfl, hS.le.onto sub, ⟨.zero, .zero⟩, fun z i => ⟨by simp [neg_le], by simp, le i <|
      (P.sum z).trans' (by simpa using mul_nonpos_of_nonneg_of_nonpos ps.le (low_border_le ((interior_region _).log_ne i.1)))⟩⟩
    ⟨lo hF, hQ.on, t.fractionData.on_narrow, hQ.cut, hQ.isSection.mono sub le_rfl, hQ.le.onto sub, narrow, fun z i => ⟨by simp [neg_le], by simp, le i (map_add ..).le⟩⟩
    du dy (small.mono (k := le_rfl))
  refine ⟨k, dk, rk.trans (add_le_add le_rfl (mul_le_of_le_one_right err.1.1.le (Bop.rank_le_one _))), fun x i =>
    (H x ⟨i.1, i.2, by simpa using set_anti A₀ (by linarith : s ≤ μ) (P.base _ i.2)⟩).imp fun e h => ⟨h.1, ?_⟩⟩
  have base {z} (k : z ∈ t.shape.ball x.2 t.discs.inner) := disc _ (P.base _ i.2) _ (k.2.trans (t.discs.inner_lt.trans wide.1).le)
  exact (h.2 (-s) fun z k => by simp [← add_sub_assoc, ← mul_add, C.inside _ (base k.1)]).of_le (l := by
      simp only [map_add, map_smul, smul_eq_mul]; linarith [mul_le_mul_of_nonpos_right (by linarith : (s : ℝ) ≤ 1) (low_border_le (P.interior'.log_ne i.2))]) .rfl fun z k =>
    have k := blobs _ (P.subset i.2) k; ⟨k, by simpa using set_anti A₀ (by linarith : s ≤ μ) (base k)⟩

variable (b) in
theorem eventually_count_elementaryDivisors_le (pτ : 0 < τ) (lr : density V F μ * τ < r) {κ : ℝ} (pκ : 0 < κ) : ∀ᶠ ν in 𝓝[>] 0, ∀ {R A Y}, Placed W A₀ F μ A Y Y₁ ψ ψ₁ →
    ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ᶠ X in lists L V, X.unit = κ → (∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ Y₁) → ∀ {T c} (J : Rack X d R.all c) {S P a u w}, L.sites ⊆ T →
      T ⊆ R.all → (R.all \ T).Infinite → IsProj c → c.On (T \ L.sites) → κ * c.rank * r ≤ 1 → t.Makes ψ a →
      Source R.all c {z ∈ region A W t.quality | z.base ∈ A₀.set ν} t.quality ψ₁ S →
      Source R.all c {z ∈ region A W t.quality | z.base ∈ A₀.set ν} t.quality (low · F) P → Deep 0 u → Deep 0 w →
      (mix J.block (fun j => a (X.point j)) * J.read S * u - J.read P * w).count τ ≤ κ * c.rank * r + 4 * t.err := by
  obtain ⟨s, ps, l⟩ := (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0) (tendsto_girth.eventually_le_const lr)).exists
  have pos := girth_pos ample pμ pτ (le_of_lt ps); have p := mul_pos (half_pos ps) pμ
  filter_upwards [C.eventually_detects b (Y₁ := Y₁) (ψ := ψ) (ψ₁ := ψ₁) two pμ hF ample (add_pos pτ p) (lt_add_one _) pos
    (by rintro (k | k) <;> simpa [girth, add_div, pμ.ne'] using ps)] with ν H R A Y P
  filter_upwards [H P, eventually_err one_pos] with t H err
  filter_upwards [H, eventually_rack pos pκ, eventually_fine t.leaves_mem t.modulus_pos, eventually_zone (W := W) (C.holds · · |>.1)]
    with X H rack fine zone unit mem T c J S Q a u w s₁ s₂ s₃ pc oc fit makes hS hQ du dw
  have := c.rank_nonneg
  obtain ⟨J'⟩ := rack unit T _ c s₁ s₂ R.isSwap.left s₃ pc oc (by grw [l, fit])
  have eq {d} (J : Rack X d R.all c) (u w) : mix J.block (fun j => a (X.point j)) * J.read S * u - J.read Q * w =
      ∑ j, (J.jets j).read (L.left (a (X.point j)) (op u • S) - op w • Q) := by
    rw [J.mix_read (fun _ => makes.off _) hS.on, J.read_apply, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [map_sub, map_smul, op_smul_eq_mul, fun x => hS.on.left_eq ((union_eq_left.2 (s₁.trans s₂)).symm ▸ makes.off x)]
  obtain ⟨k, dk, rk, H⟩ := H mem J' (ζ := κ * c.rank * r) makes hS hQ du dw <| Bop.small_of_rank <| by
    grw [eq, Bop.rank_sum_le, ← l, ← unit, ← J'.rank_sum, J'.blocks.rank_sum]
    exact Finset.sum_le_sum fun j _ => (J'.jets j).mul_read _ ▸ Bop.rank_mul_le_left ..
  have h := Small.sum (F := .univ) fun j _ => let ⟨_, n, h⟩ := H (X.point j) ⟨(mem j).1 (X.point_mem j).1, (mem j).2 (X.point_mem j).2⟩
    J.small j (τ := τ + s / 2 * μ) (φ := L.left (a (X.point j)) (op (u * k) • S) - op (w * k) • Q) n
      (h.of_le ((fine j).1.trans inter_subset_right) (fine j).2 (by rw [(zone j _ (X.point_mem j).2).2 _ (add_mem hF border_mem), zero_add]))
  rw [← eq, ← Finset.mul_sum, ← J.blocks.rank_sum] at h
  refine (((h.add (Bop.small_of_rank ((Bop.rank_mul_le_right (mix J.block (fun j => a (X.point j)) * J.read S * u - J.read Q * w) _).trans rk))).of_eq
    (by noncomm_ring)).count_le (lt_add_of_pos_right _ p)).trans ?_
  linarith [mul_le_of_le_one_right err.1.1.le (∑ j, J.block j).rank_le_one]

end IsEdgeSlopeWeight
end SteinbergForms.Filling.Stokes.Make
