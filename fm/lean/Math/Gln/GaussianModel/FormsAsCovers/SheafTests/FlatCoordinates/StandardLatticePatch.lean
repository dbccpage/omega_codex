import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.Defs

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.𝔸 Grand.Limit Tube Set Filter Topology NumberField Global
variable {n N k : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {ε : ℝ} {e u : P → ℝ} {g : P → Label n}

theorem ConvexAt.mem : ConvexAt S u → (fun p : S => u p) ∈ (space S).Convex
  | ⟨v, a, b⟩ => ⟨v, a, funext fun p => b p.2⟩

theorem mem_div {H} (a : IsConvex H) (b : ConvexAt S fun p => H p + u p) : (fun p : S => u p) ∈ (space S).Div :=
  ((space S).Div.add_mem_iff_right (Submodule.subset_span (ConvexAt.of a).mem)).1 (Submodule.subset_span b.mem)

theorem mem_div_iff {u : S → ℝ} : u ∈ (space S).Div ↔ ∃ v : P → ℝ, (∃ H, Dominates H v) ∧ ∀ p, u p = v p := by
  refine ⟨fun h => ?_, fun ⟨v, ⟨_, d⟩, e⟩ => funext e ▸ mem_div d.convex (.of d.convex_add)⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h.imp fun _ ⟨a, e⟩ => ⟨⟨_, a.dominates⟩, congrFun e⟩
  | zero => exact ⟨_, ⟨_, IsConvex.zero.dominates⟩, fun _ => rfl⟩
  | add _ _ _ _ a b => obtain ⟨⟨_, ⟨_, a⟩, e⟩, _, ⟨_, b⟩, f⟩ := And.intro a b; exact ⟨_, ⟨_, a.add b⟩, by simp [e, f]⟩
  | smul r _ _ a => obtain ⟨_, ⟨_, a⟩, e⟩ := a; exact ⟨_, ⟨_, a.mul (c := r) le_rfl⟩, by simp [e]⟩

def trim (e u : P → ℝ) (p : P) : ℝ := min (e p) (max (u p) 0)

theorem dominated_trim (a : ∃ H, Dominates H e) (b : ∃ H, Dominates H u) : ∃ H, Dominates H (trim e u) :=
  let ⟨_, a⟩ := a
  let ⟨_, b⟩ := dominated_max b ⟨_, IsConvex.zero.dominates⟩
  ⟨_, (a.add_convex b.convex).min (a.convex.add_dominates b)⟩

namespace IsLevel
variable (L : IsLevel c N ε e g) (U : IsUnits c) (z : ∀ p ∈ S, (c p).z = 0) (ε₁ : 2 * ε ≤ 16⁻¹) (ε₂ : n * (2 * ε) ≤ 8⁻¹)
include L

theorem le_duration {p} (z : (c p).z = 0) (l : 0 < e p) : e p ≤ duration (seen (c p) (g p)) := (L.le z l).trans (sub_le_self _ ((c p).fibreWeight_nonneg N))

theorem isFrame {x : Fin k → P → ℝ} (hk : 0 < k) (pos : ∀ p ∈ S, 0 < e p → (∀ i, 0 ≤ x i p) ∧ ∃ i, x i p = 0)
    (div : ∀ i, ∃ v, (∃ H, Dominates H v) ∧ ∀ p ∈ S, 0 < e p → trim e (x i) p = trim e v p)
    (flat : ∀ i j, ConvexAt {p | (p ∈ S ∧ 0 < e p) ∧ |x i p - x j p| ≤ e p} fun p => x i p - x j p) :
    (space S).IsFrame (e ·) fun i p => trim e (x i) p where
  div i := mem_div_iff.2 <| let ⟨v, a, b⟩ := div i; ⟨_, dominated_trim L.dominated a, fun p =>
    (L.nonneg p).eq_or_lt'.elim (fun h => by simp [trim, h]) (b p p.2)⟩
  nonneg _ p := le_min (L.nonneg p) (le_max_right ..)
  le _ _ := min_le_left ..
  zero p := (L.nonneg p).eq_or_lt'.elim (fun h => ⟨⟨0, hk⟩, by simp [trim, h]⟩) fun l => (pos p p.2 l).2.imp fun _ h => by simp [trim, h, l.le]
  flat i j := by
    obtain ⟨v, a, b⟩ := flat i j
    refine ⟨_, (ConvexAt.of a).mem, fun p m => ?_⟩
    obtain ⟨⟨l, q⟩, l', -⟩ : (x i p < e p ∧ 0 < e p) ∧ x j p < e p ∧ 0 < e p := by simpa [trim] using m
    have h := (pos p p.2 q).1
    simpa [trim, h, l.le, l'.le] using b ⟨⟨p.2, q⟩, abs_sub_le_of_nonneg_of_le (h i) l.le (h j) l'.le⟩

include U z ε₁ ε₂

theorem weighs {H C} (d : Dominates H u) (nn : 0 ≤ C) (l : ∀ p ∈ S, |u p| ≤ C * e p) :
    ∃ H', IsConvex H' ∧ ∀ K (w : Label n → ℝ), LipschitzWith K w → (∀ y, |w y| ≤ 1) → ConvexAt S fun p => H' p + w (g p) * u p :=
  exists_weighs (x := std) (C := C) (fun _ => U) (fun _ => norm_std.ge) d (fun p m _ => z p m) fun p m ne => by
    have q : 0 < e p := pos_of_mul_pos_right ((abs_pos.2 ne).trans_le (l p m)) nn
    have a := L.near.dist_le ⟨z p m, q⟩
    have b : n * dist (g p) std ≤ 8⁻¹ := by grw [a, ε₂]
    obtain ⟨r, s, -⟩ := exists_spans (L.near.stays ⟨z p m, q⟩) b
    refine ⟨a.trans ε₁, fun i => ?_⟩
    obtain ⟨x, y⟩ := (s 1).lone (z p m) le_rfl b (Finset.mem_univ i)
    exact ⟨_, x, (l p m).trans (mul_le_mul_of_nonneg_left (by linarith [L.le_duration (z p m) q]) nn)⟩

theorem isLabel : (space S).IsLabel (e ·) (g ·) where
  div := mem_div_iff.2 ⟨_, L.dominated, fun _ => rfl⟩
  nonneg p := L.nonneg p
  compact := ⟨_, isCompact_closedBall std (2 * ε), fun p l => L.near.dist_le ⟨z p p.2, l⟩⟩
  weighs := fun {u} d ⟨C, nn, l⟩ => by
    obtain ⟨v, ⟨_, d⟩, eq⟩ := mem_div_iff.1 d
    obtain ⟨H, -, h⟩ := L.weighs U z ε₁ ε₂ d nn fun p m => eq ⟨p, m⟩ ▸ l _
    refine ⟨(H ·), fun w b => ?_⟩
    obtain ⟨f, K, lip, b, same⟩ := w.exists_lipschitz (isCompact_closedBall std (2 * ε)) b
    have : weigh (fun p : S => g p) w u = fun p : S => f (g p) * v p := funext fun p => by
      obtain q | q := (L.nonneg p).eq_or_lt'
      · simp [weigh, ← eq, show u p = 0 by simpa [q] using l p]
      · rw [weigh, eq, same (L.near.dist_le ⟨z p p.2, q⟩)]
    rw [this]
    exact ⟨(h K f lip b).mem, ((h K (-f) lip.neg (by simpa)).congr (v := fun p => H p - f (g p) * v p) fun _ _ => by simp [sub_eq_add_neg]).mem⟩

theorem exists_right {x : P → ℝ} {K T} (lip : LipschitzOnWith K covol T) (h : ∀ ⦃g : Label n⦄, dist g std ≤ 2 * ε → g ∈ T ∧ covol g ∈ Icc (3 / 4) (3 / 2))
    (cx : ConvexAt {p | (c p).z = 0 ∧ 0 < e p} fun p => (covol (g p))⁻¹ * x p) :
    ∃ v, (∃ H, Dominates H v) ∧ ∀ p ∈ S, 0 < e p → trim e x p = trim e v p := by
  obtain ⟨y, cy, ey⟩ := cx
  obtain ⟨f, lip, ef⟩ := lip.extend_real
  obtain ⟨_, d⟩ := dominated_trim ⟨_, L.dominated.choose_spec.const_mul zero_le_two⟩ ⟨_, cy.dominates⟩
  obtain ⟨H, cH, w⟩ := L.weighs U z ε₁ ε₂ d zero_le_two fun p _ =>
    (abs_of_nonneg (le_min (by linarith [L.nonneg p]) (le_max_right ..))).trans_le (min_le_left ..)
  obtain ⟨v, ⟨_, dv⟩, ev⟩ := mem_div_iff.1 (mem_div cH (w _ _ ((((lipschitzWith_smul (2⁻¹ : ℝ)).comp lip).min_const 1).max_const 0)
    fun _ => by rw [abs_of_nonneg] <;> simp))
  refine ⟨_, ⟨_, dv.const_mul zero_le_two⟩, fun p m l => ?_⟩
  obtain ⟨a, b, b'⟩ := h (L.near.dist_le ⟨z p m, l⟩)
  have pos : 0 < covol (g p) := by linarith
  have : 2 * v p = min (covol (g p) * (2 * e p)) (max (x p) 0) := by
    rw [← ev ⟨p, m⟩]
    simp only [Function.comp, ← ef a, smul_eq_mul, trim, ← ey ⟨z p m, l⟩]
    rw [min_eq_left (by linarith), max_eq_left (by linarith), mul_assoc, mul_inv_cancel_left₀ two_ne_zero, mul_min_of_nonneg _ _ pos.le,
      mul_max_of_nonneg _ _ pos.le, mul_inv_cancel_left₀ pos.ne', mul_zero]
  have big : e p ≤ covol (g p) * (2 * e p) := by nlinarith
  simp only [trim, this]
  rw [max_eq_left (le_min (l.le.trans big) (le_max_right ..)), ← min_assoc, min_eq_left big]

end IsLevel

open scoped Matrix.Norms.Operator

theorem norm_transpose_sub (g : Label n) : dist g std ≤ ‖(Matrix.of g).transpose - 1‖ ∧ ‖(Matrix.of g).transpose - 1‖ ≤ n * dist g std := by
  have e i j : ‖((Matrix.of g).transpose - 1 : Matrix _ _ ℝ) i j‖₊ = nndist (g j i) (std j i) := by
    simp [nndist_eq_nnnorm, std, Matrix.one_apply, Pi.single_apply]
  simp only [Matrix.linfty_opNorm_def, e, dist_nndist]
  norm_cast
  exact ⟨nndist_pi_le_iff.2 fun j => nndist_pi_le_iff.2 fun i => Finset.le_sup_of_le (Finset.mem_univ i)
      (Finset.single_le_sum (f := fun j => nndist (g j i) (std j i)) (by simp) (Finset.mem_univ j)),
    Finset.sup_le fun i _ => (Finset.sum_le_sum fun j _ => (nndist_le_pi_nndist _ _ i).trans (nndist_le_pi_nndist g std j)).trans (by simp)⟩

theorem twice_trim {a b : Fin k → ℝ} {e E τ : ℝ} {j} (pos : 0 < e) (x : ∀ i, 0 ≤ a i) (y : ∀ i, 0 ≤ b i) (B : E + a j + b j < τ → ∃ i ≠ j, E + a i + b i ≤ E + a j + b j)
    (l : min e (max (a j) 0) + min e (max (b j) 0) < e) (l' : min e (max (a j) 0) + min e (max (b j) 0) < τ - E) :
    ∃ i ≠ j, min e (max (a i) 0) + min e (max (b i) 0) ≤ min e (max (a j) 0) + min e (max (b j) 0) := by
  simp only [max_eq_left (x _), max_eq_left (y _)] at *
  have : min e (a j) + min e (b j) = a j + b j := by grind [x j, y j]
  exact (B (by linarith)).imp fun i => .imp_right fun _ => by linarith [min_le_right e (a i), min_le_right e (b i)]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem position_frameOf (g : Label n) : position (frameOf g) = -Real.log |(frame g).1.det| := by
  simp [position, frameOf, reframe, Chain.join, absDet_joinGL]

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem look_move (c : Chain n) (h) : look c (move 1 h) = seen c h := by rw [move, one_mul]; rfl

theorem IsLevel.isChart {δ : ℝ} {τ : P → ℝ → ℝ} {π : Patch (space S) (frank n) (Label n)} (L : IsLevel c N δ e g) (z : ∀ p ∈ S, (c p).z = 0) (δ₀ : 0 < δ)
    (δ₂ : n * (2 * δ) ≤ 8⁻¹) (δ₃ : n * (2 * δ) ≤ ε) (linear : ∀ {p}, p ∈ S → 0 < e p → frameOf (g p) ∈ linearGL n) (he : π.e = fun p : S => e p)
    (hg : π.label = fun p : S => g p) (ha : π.a = fun i (p : S) => trim e (fun p => left (seen (c p) (g p)) i) p)
    (hb : π.b = fun i (p : S) => trim e (fun p => right (seen (c p) (g p)) i) p)
    (hm : π.main = fun p : S => τ p (position (frameOf (g p))) - duration (seen (c p) (g p))) : IsChart (fun p : S => c p) (τ ·) N δ ε 1 π := by
  have st {p : S} (l : 0 < e p) := L.near.stays ⟨z p p.2, l⟩
  have near {p : S} (l : 0 < e p) := mul_le_mul_of_nonneg_left (L.near.dist_le ⟨z p p.2, l⟩) n.cast_nonneg
  constructor <;> simp only [he, hg, ha, hb, hm, look_move, trim] <;> intro p l
  · exact val_frame ((near l).trans δ₂)
  · rw [val_frame ((near l).trans δ₂)]
    exact (norm_transpose_sub _).2.trans ((near l).trans δ₃)
  · exact linear p.2 l
  · exact st l
  · exact L.accurate (z p p.2) l
  · exact L.le (z p p.2) l
  · exact fun _ => congrArg (min _) (max_eq_left ((st l).age_nonneg _))
  · exact fun _ => congrArg (min _) (max_eq_left ((st l).mirror.age_nonneg _))
  · rw [position_frameOf, move, one_mul]
  intro k s acc lt
  replace k := (norm_transpose_sub (Matrix.of.symm l.1.transpose)).1.trans k
  obtain ⟨h, d, rfl⟩ : ∃ g, dist g std ≤ δ ∧ frame g = l :=
    ⟨_, k, Units.ext (val_frame ((mul_le_mul_of_nonneg_left (k.trans (by linarith only [δ₀])) n.cast_nonneg).trans δ₂))⟩
  rw [← move, look_move] at s acc lt ⊢
  exact ⟨congrArg frame (L.label_eq d s), (L.eq d s acc).trans (max_eq_left (sub_nonneg.2 lt.le))⟩

theorem IsUnits.exists_chart (U : IsUnits c) (two : 2 ≤ frank n) (hN : N ≠ 0) {τ : P → ℝ → ℝ} (f : ∀ p ∈ S, (c p).IsFixed) (z : ∀ p ∈ S, (c p).z = 0)
    (trop : ∀ p ∈ S, Tropical (c p) (τ p)) (pos : 0 < ε) :
    ∃ δ > 0, ∃ π : Patch (space S) (frank n) (Label n), IsChart (fun p : S => view (c p) 1) (τ ·) N δ ε 1 π := by
  have : NeZero N := ⟨hN⟩
  have V : IsUnits fun p => view (c p) 1 := U.smul _
  have z p (m : p ∈ S) : (view (c p) 1).z = 0 := view_z.trans (z p m)
  have nz (e : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)) i : e (Pi.single i 1) ≠ 0 := by simp
  obtain ⟨K, T, mT, lip⟩ := (contDiffAt_covol (n := n)).exists_lipschitzOnWith
  apply Eventually.exists (f := 𝓝[>] 0)
  have D {Q} := tendsto_double.eventually (p := Q)
  filter_upwards [self_mem_nhdsWithin, V.exists_level N, eventually_small 2 (r := 16⁻¹), D (eventually_small n (r := 8⁻¹)), D (eventually_small n pos),
    D (eventually_near (Eventually.and mT eventually_covol)), D (eventually_near (eventually_linear (n := n))),
    D (eventually_all.2 fun i => V.convex_age (nz (coords n).vec i)),
    D (eventually_all.2 fun i => eventually_all.2 fun j => V.flat_age (nz (coords n).vec i) (nz (coords n).vec j)),
    D (eventually_all.2 fun i => eventually_all.2 fun j => V.flat_mirror (nz (coords n).covec i) (l' := Pi.single j 1) (by simp)),
    D (eventually_all.2 fun i => eventually_all.2 fun j => V.flat_coage (nz (coords n).covec i) (nz (coords n).covec j))]
    with δ δ₀ ⟨e, g, L⟩ δ₁ δ₂ δ₃ vol lin ca fa cb fb
  have st {p} (m : p ∈ S) (l : 0 < e p) := L.near.stays ⟨z p m, l⟩
  have near {p} (m : p ∈ S) (l : 0 < e p) := L.near.dist_le ⟨z p m, l⟩
  have linear {p} (m : p ∈ S) (l : 0 < e p) := lin (near m l) _ (f p m) 1 (one_mem _) (st m l)
  have same p : view (c p) (frameOf (g p)) = seen (view (c p) 1) (g p) := by rw [← view_frameOf, one_mul]
  have sub (Q : P → Prop) : Near (fun p => view (c p) 1) (2 * δ) {p | (p ∈ S ∧ 0 < e p) ∧ Q p} g := ⟨fun m => near m.1.1 m.1.2, fun m => st m.1.1 m.1.2⟩
  refine ⟨δ₀, ⟨(e ·), (g ·), fun i p => trim e (fun p => left (seen (view (c p) 1) (g p)) i) p, fun i p => trim e (fun p => right (seen (view (c p) 1) (g p)) i) p,
    fun p => τ p (position (frameOf (g p))) - duration (seen (view (c p) 1) (g p)), two, L.isLabel V z δ₁ δ₂, ?_, ?_, fun p j a b => ?_⟩, ?_⟩
  · exact L.isFrame (by omega) (fun p m l => ⟨fun _ => (st m l).age_nonneg _, same p ▸ (same p ▸ st m l).exists_left (f p m) (linear m l)⟩)
      (fun i => (ca i _ g L.near).imp fun v ⟨a, b⟩ => ⟨⟨_, a.dominates⟩, fun p m l => by simp only [trim, ← b ⟨z p m, l⟩, Tube.left]⟩)
      fun i j => (fa i j _ g (sub _)).1
  · exact L.isFrame (by omega) (fun p m l => ⟨fun _ => (st m l).mirror.age_nonneg _, same p ▸ (same p ▸ st m l).exists_right (f p m) (linear m l)⟩)
      (fun i => L.exists_right V z δ₁ δ₂ lip vol (convexAt_age (fun _ m => (L.near.stays m).mirror) (fun _ => inv_nonneg.2 (abs_nonneg _))
        fun j => (cb i j _ g L.near).1))
      fun i j => (fb i j _ g (sub _) 1 fun p m => m.2.trans ((L.le_duration (z p m.1.1) m.1.2).trans (one_mul _).ge)).1
  · have l : 0 < e p := a.trans_le' (add_nonneg (le_min (L.nonneg p) (le_max_right ..)) (le_min (L.nonneg p) (le_max_right ..)))
    have B := (trop p p.2 _ (linear p.2 l) (same p ▸ st p.2 l)).lt j
    rw [same] at B
    exact twice_trim l (fun _ => (st p.2 l).age_nonneg _) (fun _ => (st p.2 l).mirror.age_nonneg _) B a b
  exact L.isChart z δ₀ δ₂ δ₃ linear rfl rfl rfl rfl rfl

end FormsAsCovers.Tests.Flat
