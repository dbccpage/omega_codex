import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.OddRowSpanning
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.InteriorLengthsOffset
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.InteriorLengths

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k : ℕ} {distant : Bool} {E : Middle.Scene 𝔠 X N distant} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}

local notation "𝐉" => Function.Embedding.trans TestsBoundedBy.even third

namespace Setting
variable (A : Setting E H c T k 𝓣 ε) (W : ∀ q, Window (A.g q) c.T) (ϑ : ℕ → P → ℝ) (K : ℕ) (w x ξ : ℝ)

def window (q) {v : Deg H} (flat : ∀ t : ℝ, Cvx (t • v)) (u : c.T ≤ A.x) (l : c.T ≤ A.y) : Window (A.g q) c.T := have := c.mem.2
  ⟨(A.r q).Q + (A.r q).Z, (A.r q).Q - v, add_nonneg (A.r q).nonneg.1 (A.r q).nonneg.2.1, ((A.r q).cQ.add (flat (-1))).congr, ((A.r q).cZ.add (flat 1)).congr,
    (cvx (A.r q).ample).congr (by rw [(A.r q).eq]; module), ((A.r q).pos (A.x - c.T) (A.y - c.T) (1 - c.T) (by rw [A.polarisation_eq_neg_row, (A.r q).eq]; module)).1⟩

abbrev cover (j : Bool) (q : E.I × ℕ) : Inner.Cover X := (A.S q).cover 𝐉 j (W q)

structure IsClose : Prop where
  units : E.HasUnits ϑ
  sum (q) : (W q).q = (A.r q).Q + (A.r q).Z
  theta (q) : ((A.r q).Q - (W q).e).1 = ϑ (E.clock.term q.1)
  flat (i) (t : ℝ) : IsConvex (t • ϑ i)
  mem : 0 < x ∧ x ≤ K
  slight : Inner.Slight E.T.𝒰 (A.cover W true) fun q => (K : ℝ) • (E.Q (E.clock.idx q.1) - E.Q A.j₀) + ξ • E.Q A.j₀ - x • (W q).e.1
  offset : 0 ≤ A.x ∧ A.x ≤ ξ
  range : K ≤ c.K
  low : 2 * c.T ≤ w
  levels (b : E.window) : w ≤ A.level b - A.y ∧ A.level b - A.y ≤ K - 1

abbrev place (o t a : ℝ) (b : E.window) (q : E.I × ℕ) : Deg H :=
  (t - A.x) • (A.r q).Q + (A.level b - A.y) • (A.r q).Z + a • ((A.r q).Q - (W q).e) + o • (t • (A.hodge q - (A.r q).Q) + ξ • (A.r q).Q)

abbrev turned (a t : ℚ) (b : E.window) (q : E.I × ℕ) : A.Sub q := A.whole.lat (A.level b) ((a : ℝ) • ϑ (E.clock.term q.1) + (t : ℝ) • E.Q (E.clock.idx q.1)) q

variable {q : E.I × ℕ} {o o' t t' a a' s w' δ Λ : ℝ} (j : Bool) (b : E.window)

theorem le_of_add_smul_hodge_eq (l : A.IsLargeIndexLevel q) {D D' : Deg H} (u v : ℝ) (e : D + (u • (A.hodge q - (A.r q).Q) + v • (A.r q).Q) = D') (u0 : 0 ≤ u := by linarith) (v0 : 0 ≤ v := by linarith) : D.1 ≤ D'.1 :=
  e ▸ le_add_of_nonneg_right (add_nonneg (smul_nonneg u0 (sub_nonneg.2 (A.le_hodge l))) (smul_nonneg v0 (A.r q).nonneg.1))

variable {A W ϑ K w x ξ} (h : A.IsClose W ϑ K w x ξ)
include h

namespace IsClose

theorem slight_of {u : E.I × ℕ → P → ℝ} (t a s : ℝ) (e : ∀ q, u q = (t • (A.hodge q - (A.r q).Q) + a • (A.r q).Q - s • (W q).e).1) (s0 : 0 ≤ s) (one : t * x ≤ K * s) (two : a * x ≤ ξ * s) :
    Inner.Slight E.T.𝒰 (A.cover W j) u := by
  have x0 := h.mem.1
  suffices Inner.Slight E.T.𝒰 (A.cover W true) u from fun θ z => (this θ z).mono fun q (k : X.Effective (θ • (W q).q.1 - (u q)⁺)) => k
  refine (h.slight.smul (div_nonneg s0 x0.le)).mono (A.eventually_isLargeIndexLevel.mono fun q l => (e q).trans_le (le_trans ?_ (le_posPart _)))
  rw [Pi.smul_apply, A.eqQ q, show (K : ℝ) • (E.Q _ - _) + _ - _ = ((K : ℝ) • (A.hodge q - (A.r q).Q) + ξ • (A.r q).Q - x • (W q).e).1 by push_cast; rfl, ← Submodule.coe_smul]
  exact A.le_of_add_smul_hodge_eq l (K * s / x - t) (ξ * s / x - a) (by match_scalars <;> field_simp <;> ring)
    (sub_nonneg.2 ((le_div_iff₀ x0).2 one)) (sub_nonneg.2 ((le_div_iff₀ x0).2 two))

theorem convex_smul_sub (a : ℝ) (q) : Cvx (a • ((A.r q).Q - (W q).e)) := by rw [Cvx, Submodule.coe_smul, h.theta]; exact h.flat ..

theorem convex_place (m : o ∈ Set.Icc 0 1) (l : A.x ≤ t) (a q) : Cvx (A.place W ξ o t a b q) :=
  ((((A.r q).pos ((1 - o) * (t - A.x) + o * (ξ - A.x)) (A.level b - A.y) 0 rfl (add_nonneg (mul_nonneg (sub_nonneg.2 m.2) (sub_nonneg.2 l)) (mul_nonneg m.1 (sub_nonneg.2 h.offset.2)))
    (by linarith [(h.levels b).1, h.low, c.mem.1])).1.add (h.convex_smul_sub a q)).add ((A.convex_hodge q).smul (mul_nonneg m.1 (h.offset.1.trans l)))).congr

theorem place_le (l : t ≤ s) (k : K - 1 ≤ s) (a q) : Cvx (s • (A.g q).p - A.place W ξ 0 t a b q) := by
  obtain ⟨⟨_, _⟩, _, _, _⟩ := And.intro (h.levels b) (And.intro h.low (And.intro c.mem.1 h.offset.1))
  exact ((((A.g q).le.smul (x := s) (by linarith)).add ((A.r q).pos (s - t + A.x) (s - A.level b + A.y) s rfl).1).add (h.convex_smul_sub (-a) q)).congr (by rw [(A.r q).eq]; module)

theorem within {u v} (m : o ∈ Set.Icc 0 1) (e : t' + a' = t + a) (l : A.x ≤ t') (k : t' ≤ K) (lo : u ≤ a - a') (hi : a - a' + x ≤ v) :
    Inner.Within E.T.𝒰 (A.cover W j) (A.place W ξ 0 t a b) u v (A.place W ξ o t' a' b) := by
  obtain rfl := eq_sub_of_add_eq e.symm
  obtain ⟨⟨o0, o1⟩, t0, ξ0, x0⟩ := And.intro m (And.intro (h.offset.1.trans l) (And.intro (h.offset.1.trans h.offset.2) h.mem.1.le))
  have z := sub_nonneg.2 lo
  have le := le_sub_iff_add_le'.2 hi
  refine ⟨.of_forall (h.convex_place b m l a'), h.slight_of j (-(o * t')) (-(o * ξ)) _ (fun q => ?_) z ?_ ?_, h.slight_of j (o * t') (o * ξ) _ (fun q => ?_) (x0.trans le) ?_ ?_⟩
  · change (A.place W ξ 0 _ a b q + u • (W q).e - A.place W ξ o t' a' b q).1 = _; exact congrArg _ (by module)
  iterate 2 rw [neg_mul]; exact (neg_nonpos.2 (by positivity)).trans (by positivity)
  · change (A.place W ξ o t' a' b q - (A.place W ξ 0 _ a b q + v • (W q).e)).1 = _; exact congrArg _ (by module)
  exacts [mul_le_mul ((mul_le_of_le_one_left t0 o1).trans k) le x0 K.cast_nonneg, mul_le_mul (mul_le_of_le_one_left ξ0 o1) le x0 ξ0]

theorem isCell (o o' t' a') (lo : w + A.x ≤ t) (hi : t + a ≤ K - 1) (a0 : 0 ≤ a) (le : w' ≤ w) (e : t' + a' = t + a := by linarith) (u : a ≤ a' := by linarith) (v : a' ≤ s + a := by linarith)
    (l : A.x ≤ t' := by linarith) (m : o ∈ Set.Icc 0 1 := by simp) (m' : o' ∈ Set.Icc 0 1 := by simp) :
    Fine.IsCell E.T.𝒰 (A.cover W j) K w' s a x (A.place W ξ 0 t a b) (A.place W ξ o t' a' b) (A.place W ξ o' (t + a) 0 b) :=
  have := h.mem.1; have := (h.levels b).1
  ⟨.of_forall fun q => ⟨show Cvx (A.place W ξ 0 t a b q - w' • (W q).q) from (((A.r q).pos (t - A.x - w') (A.level b - A.y - w') 0 rfl).1.add (h.convex_smul_sub a q)).congr (by rw [h.sum]; module),
    h.place_le b (by linarith) le_rfl a q⟩, h.within j b m e l (by linarith) (by linarith) (by linarith),
    h.within j b m' (add_zero _) (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem lat_theta {D : Deg H} (cv : Cvx D) (l : A.IsLargeIndexLevel q) (a : ℝ) :
    A.whole.lat (A.level b) (a • ϑ (E.clock.term q.1) + D.1) q = (A.S q).Γ (a • ((A.r q).Q - (W q).e) + D + (A.level b • (A.r q).Z + (A.r q).w)) := by
  refine .trans ?_ (A.whole.lattice_eq_of_convex ((h.convex_smul_sub a q).add cv) (A.le_level b) l)
  rw [Submodule.coe_add, Submodule.coe_smul, h.theta]

theorem lattice_eq (k : A.x ≤ t) (l : A.IsLargeIndexLevel q) (a) : ((A.S q).lattice 𝐉).row (A.place W ξ 0 t a b q) = A.whole.lat (A.level b) (a • ϑ (E.clock.term q.1) + (t • (A.r q).Q).1) q := by
  rw [h.lat_theta b ((A.r q).cQ.smul (h.offset.1.trans k)) l, (A.S q).lattice_eq _ ((W q).cvx (h.convex_place b (by simp) k a q)), A.polarisation_eq_neg_row]; exact congrArg _ (by module)

theorem turned_mem {t : ℚ} (k : A.x ≤ t) (l : A.IsLargeIndexLevel q) (a : ℚ) :
    A.turned ϑ a t b q ∈ Set.Icc (((A.S q).lattice 𝐉).row (A.place W ξ 0 t a b q)) (((A.S q).lattice 𝐉).row (A.place W ξ 1 t a b q)) := by
  obtain ⟨_, _⟩ := h.offset
  have cv := (A.convex_hodge q).smul (h.offset.1.trans k)
  have x {o} (m : o ∈ Set.Icc 0 1) := (W q).cvx (h.convex_place b m k a q)
  have y {o} (m : o ∈ Set.Icc 0 1) := cvx (ample_of (A.g q).ample c.quarter (x m) X.self)
  have z := cvx (A.ample_row (q := q) (A.le_level b) ((h.convex_smul_sub a q).add cv))
  rw [(A.S q).lattice_eq _ (x (by simp)), (A.S q).lattice_eq _ (x (by simp)), show A.turned ϑ a t b q = _ from h.lat_theta b cv l a]
  exact ⟨((A.S q).free.grows (y (by simp)) z (A.le_of_add_smul_hodge_eq l t 0 (by rw [A.polarisation_eq_neg_row]; module))).1, ((A.S q).free.grows z (y (by simp)) (A.le_of_add_smul_hodge_eq l 0 ξ (by rw [A.polarisation_eq_neg_row]; module))).1⟩

theorem kernel_eq (k : A.x ≤ t) (l : t ≤ c.K) (q) : ((A.S q).kernel 𝐉 j).row (A.place W ξ 0 t 0 b q) = (A.S q).Ker j ((A.r q).row t (A.level b)) :=
  ((A.S q).kernel_eq _ j ((W q).cvx (h.convex_place b (by simp) k 0 q)) (h.place_le b l (by linarith [h.range]) 0 q)).trans (congrArg _ (by rw [A.polarisation_eq_neg_row]; module))

theorem sub_le {t : ℚ} (k : A.x ≤ t) (l : A.IsLargeIndexLevel q) : A.sub j t (A.level b) q ≤ ((A.S q).kernel 𝐉 j).row (A.place W ξ 1 t 0 b q) := by
  refine le_inf ((A.sub_le j t b q).trans (by simpa only [turned, Rat.cast_zero, zero_smul ℝ (ϑ _), zero_add] using (h.turned_mem b k l 0).2))
    (iSup_le fun i => iSup_le fun _ => le_iInf₂ fun s broad => ?_)
  obtain ⟨⟨⟨s0, _⟩, _, _⟩, _, _, _⟩ := And.intro (And.intro (A.shift_mem j i) h.offset) (And.intro (A.mem b).2 (And.intro A.one c.mem.2))
  have low := A.low_le j i ⟨A.le_level b, (A.mem b).2⟩ q
  have am := A.ample_row (q := q) (A.le_level b) ((A.r q).cQ.smul s0)
  rw [Rat.cast_sub]
  generalize ((A.piece j i).s : ℝ) = y at *
  have cv : Cvx ((c.K + 1) • (A.g q).p - (A.g q).h - (A.r q).row y (A.level b)) :=
    (((A.g q).near.2.add ((A.g q).le.smul c.K0)).add ((A.r q).pos (c.K - y) (c.K - A.level b) (c.K - 1) rfl).1).congr (by rw [(A.r q).eq]; module)
  have top := ample_of (a := (c.K + 1) • (A.g q).p - (A.g q).h) am one_pos cv.congr (A.Y' q).flat
  exact (gen_broad (broad.mono (A.le_of_add_smul_hodge_eq (D := (c.K + 1) • (A.g q).p - A.place W ξ 1 t 0 b q) (D' := (c.K + 1) • (A.g q).p - (A.g q).h - (A.r q).row y (A.level b) - (t - y) • A.hodge q)
    l y ξ (by rw [A.polarisation_eq_neg_row]; module))) cv (sub_add_cancel ..)).trans (Submodule.comap_mono (gen_le (((A.S q).side j).shows.closed top) fun _ m =>
      low.trans (((A.S q).side j).shows.maps am top (pull_mem _ _ m))))

theorem good (k : w + A.x ≤ t) (l : t ≤ c.K) : Level.Good c t (A.level b) :=
  ⟨A.half, A.one, ⟨by linarith [h.low, h.offset.1], l⟩, by linarith [(A.mem b).1, c.mem.1], (A.mem b).2⟩

theorem near {t : ℚ} (k : w + A.x ≤ t) (hi : t ≤ (K - 1 : ℝ)) (l : A.IsLargeIndexLevel q) : Rk (((A.S q).kernel 𝐉 j).row (A.place W ξ 0 t 0 b q)) (A.sub j t (A.level b) q) ≤ 2 * .ofReal c.η := by
  have le : t ≤ c.K := by linarith [h.range]
  rw [h.kernel_eq j b (by linarith [h.low, c.mem.1]) le]; exact A.ker_near (h.good b k le) j l

omit h in
theorem dom (t t' a : ℝ) (q) : In |t - t'| (A.g q).p (A.place W ξ 0 t' a b q - A.place W ξ 0 t a b q) :=
  have x := ((A.g q).le.add ((A.r q).cZ.add (cvx (A.r q).ample))).smul (abs_nonneg (t - t'))
  ⟨(x.add ((A.r q).cQ.smul (sub_nonneg.2 (le_abs_self (t - t'))))).congr (by rw [(A.r q).eq]; module),
    (x.add ((A.r q).cQ.smul (sub_nonneg.2 (neg_le_abs (t - t'))))).congr (by rw [(A.r q).eq]; module)⟩

variable {j}

set_option maxHeartbeats 1600000 in
theorem isInner (γ) {v τ s a : ℚ} (flat : Fine.IsPlateau E.T.𝒰 (A.cover W j) K Λ δ w' s a x) (Λ0 : 0 ≤ Λ) (δ0 : 0 ≤ δ) (a0 : 0 ≤ a) (s0 : 0 ≤ s) (le : w' ≤ w) (narrow : s ≤ w)
    (lo : w + A.x ≤ v) (hi : (τ + a : ℝ) ≤ K - 1) (short : N * (cost d (c.range d) * c.s + (δ + 2 * c.η)) ≤ 1 / 2) (small : N * (δ + 2 * c.η) ≤ v / 2) :
    (A.input γ).IsInner j (N * Λ) v τ s a := by
  obtain ⟨q₀, -⟩ := A.eventually_isLargeIndexLevel.exists
  obtain ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (And.intro h.offset (And.intro h.low h.range)) (And.intro (And.intro c.η0 c.K0) (And.intro c.mem.1 (d.cast_nonneg (α := ℝ))))
  have dim (q) {a} := (((A.S q).deep j).mono (K := 2 * c.range d) ((A.g q).ap _) (by nlinarith)).dim_le (a := a) ((A.g q).ap _) (by nlinarith)
  have size := ENNReal.toReal_nonneg.trans (dim q₀ (In.of .zero ((A.g q₀).cp.smul (x := c.range d) (by positivity)).congr))
  refine (A.input γ).isInner_of_true (ϑ := ϑ) ⟨h.units.1, h.units.2⟩ a0 s0 (by positivity) (by positivity) Λ0 short small fun t ⟨t₁, t₂⟩ t' ⟨t₃, t₄⟩ (b : E.window) => ?_
  rify at t₁ t₂ t₃ t₄ a0 s0
  have cell := h.isCell (t := t) (s := s) j b 1 0 t a (by linarith) (by linarith) a0 le
  filter_upwards [A.eventually_isLargeIndexLevel, h.units.le, flat cell (h.isCell (t := t') j b 0 1 t' a (by linarith) (by linarith) a0 le) (abs_nonneg _) (.of_forall (dom b t t' a)),
    flat cell (h.isCell (t := t) j b 0 1 (t - s) (s + a) (by linarith) (by linarith) a0 le) (abs_nonneg _) (.of_forall (dom b t t a))] with q l unit ⟨_, one, _⟩ ⟨_, two, three⟩
  suffices letI ℓ t := Rk (A.turned ϑ a t b q) (A.sub j (t + a) (A.level b) q); ℓ t ≤ .ofReal (cost d (c.range d) * c.s + (δ + 2 * c.η)) ∧
      ℓ t ≤ ℓ t' + .ofReal (Λ * |(t - t' : ℝ)| + (δ + 2 * c.η)) ∧ Rk (A.turned ϑ a t b q) (A.sub j (t + a) (A.level b) q ⊔ A.turned ϑ (s + a) (t - s) b q) ≤ .ofReal (δ + 2 * c.η) by
    simp only [← Rk_site γ (A.turned ..), OrderIso.map_sup] at this; simp only [Middle.Input.turned, Middle.Input.row, A.input_Γ, A.input_Z]; exact this
  have near := h.near (t := t + a) j b (by push_cast; linarith) (by push_cast; linarith) l
  have up := h.sub_le (t := t' + a) j b (by push_cast; linarith) l
  have top := (h.turned_mem (t := t) b (by linarith) l a).2
  have cut := (h.turned_mem (t := t - s) b (by push_cast; linarith) l (s + a)).1
  replace three := (three rfl).1
  simp only [sub_self (t : ℝ), abs_zero, mul_zero, zero_add δ] at two three
  simp only [Rat.cast_add (α := ℝ), Rat.cast_sub (α := ℝ)] at near up cut
  have key := (Rk.triangle ..).trans (add_le_add (Rk.mono_left top) near)
  rw [ENNReal.ofReal_add size (by positivity), ENNReal.ofReal_add (p := Λ * _) (by positivity) (by positivity), ENNReal.ofReal_add δ0 (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]
  refine ⟨key.trans ((add_le_add (two.trans (add_le_add ?_ le_rfl)) le_rfl).trans (add_assoc ..).le),
    key.trans ((add_le_add (one.trans (add_le_add (Rk.mono (h.turned_mem b (by linarith) l a).1 up) ENNReal.ofReal_add_le)) le_rfl).trans_eq (by ring)),
    (Rk.triangle ..).trans (add_le_add ((Rk.mono_left top).trans three) ((Rk.mono_left (sup_comm ..).le).trans ((Rk.sup_sup ..).trans ((add_le_add near (Rk.eq_zero cut).le).trans (add_zero _).le))))⟩
  have cv := h.convex_place (o := 0) (t := t - s) b (by simp) (by linarith) (s + a) q
  have high := h.place_le (t := t - s) (s := c.K) b (by linarith) (by linarith) (s + a) q
  refine (Rk.mono ((A.S q).lattice_eq _ ((W q).cvx cv)).le (((A.S q).kernel_eq 𝐉 j ((W q).cvx cv) high).ge.trans ((A.cover W j q).row_mono _ ?_))).trans
    ((((A.S q).side j).shows.len (ample_of (A.g q).ample c.quarter ((W q).cvx cv) _)).1.trans ((ENNReal.le_ofReal_iff_toReal_le (((A.S q).deep j).finite _) size).2
      (dim q (((In.of cv high).mono (A.g q).cp (by nlinarith)).congr (sub_add_cancel ..).symm))))
  exact (le_add_of_nonneg_right (smul_nonneg (add_nonneg s0 a0) (sub_nonneg.2 ((h.theta q).trans_le unit)))).trans
    (A.le_of_add_smul_hodge_eq (D := A.place W ξ 0 (t - s) (s + a) b q + (s + a : ℝ) • (A.hodge q - ((A.r q).Q - (W q).e))) (D' := A.place W ξ 1 (t + a) 0 b q) l (t - s) ξ (by module))

theorem plateau {t a : ℚ} (flat : Fine.IsPlateau E.T.𝒰 (A.cover W j) K Λ δ w' 0 a x) (a0 : (0 : ℝ) ≤ a) (le : w' ≤ w) (lo : w + A.x ≤ t) (hi : (t + a : ℝ) ≤ K - 1)
    (mem : t' ∈ Set.Icc (t + a : ℝ) (t + a + ξ)) (top : t' ≤ c.K) : ∀ᶠ q in E.T.𝒰, letI U := A.turned ϑ a t b q; letI Ker t := (A.S q).Ker j ((A.r q).row t (A.level b))
    Rk U (A.whole.lat (A.level b) ((a : ℝ) • ϑ (E.clock.term q.1) + ((t : ℝ) • (A.r q).Q).1) q ⊔ Ker (t + a)) ≤ .ofReal δ ∧
      Rk (U ⊓ (A.sub j (t + a) (A.level b) q ⊔ Ker t')) (Ker (t + a)) ≤ .ofReal δ := by
  obtain ⟨⟨⟨_, _⟩, _, _⟩, _, _⟩ := And.intro (And.intro mem (And.intro h.low h.range)) (And.intro c.mem.1 h.offset.1)
  filter_upwards [A.eventually_isLargeIndexLevel, flat (h.isCell j b 1 0 t a lo hi a0 le) (h.isCell j b 0 1 t a lo hi a0 le) (abs_nonneg _) (.of_forall (dom b t t a))] with q l ⟨_, _, key⟩
  simp only [sub_self (t : ℝ), abs_zero, mul_zero, zero_add δ, forall_const] at key
  have u := (h.turned_mem (t := t) b (by linarith) l a).2
  have v := h.sub_le (t := t + a) j b (by push_cast; linarith) l
  simp only [Rat.cast_add (α := ℝ)] at v
  rw [← h.lattice_eq b (by linarith) l, ← h.kernel_eq j b (by linarith) (by linarith), ← h.kernel_eq j b (by linarith) top]
  exact ⟨(Rk.mono_left u).trans key.1, (Rk.mono_left (inf_le_inf u (sup_le v ((A.cover W j q).row_mono _
    (A.le_of_add_smul_hodge_eq (D := A.place W ξ 0 t' 0 b q) (D' := A.place W ξ 1 (t + a) 0 b q) l (t + a) (t + a + ξ - t') (by module)))))).trans key.2⟩

end IsClose
end Setting
end FormsAsCovers.Summit.Robustness.Covers
