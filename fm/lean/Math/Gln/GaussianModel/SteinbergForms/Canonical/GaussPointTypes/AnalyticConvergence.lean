import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.ThreeCircles
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.ApproximateSolutions
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Saturation
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.GaugePlurisubharmonicity

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Bop Filter Topology SteinbergForms.Filling.Chow SteinbergForms.Sheets
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots ell_gt ell_gt_zero ell_inv_lt)
open Fintype (card)

theorem exists_liminf {X : Type*} (l : Filter X) [l.NeBot] {f : X → ℝ} {B} (p : ∀ x, 0 ≤ f x) (b : ∀ᶠ x in l, f x ≤ B) :
    ∃ r, (∀ s < r, ∀ᶠ x in l, s < f x) ∧ ∀ s > r, ∃ᶠ x in l, f x < s :=
  ⟨liminf f l, fun _ h => eventually_lt_of_lt_liminf h (isBoundedUnder_of ⟨0, p⟩), fun _ => frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_eventually_le l b)⟩

theorem exists_tendsto {X : Type*} {l : Filter X} {f : X → ℝ} (p : ∀ x, 0 ≤ f x) (h : ∀ ε > 0, ∀ᶠ x in l, ∀ᶠ y in l, f y ≤ f x + ε) : ∃ r, Tendsto f l (𝓝 r) := by
  obtain rfl | _ := l.eq_or_neBot
  · simp
  obtain ⟨r, lo, hi⟩ := exists_liminf l p (h 1 one_pos).exists.choose_spec
  refine ⟨r, tendsto_order.2 ⟨lo, fun s k => ?_⟩⟩
  obtain ⟨x, a, b⟩ := ((hi ((r + s) / 2) (by linarith)).and_eventually (h ((s - r) / 2) (by linarith))).exists
  exact b.mono fun y b => by linarith

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {𝒦 : Ultrafilter ℕ} {α β ι κ J : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype J]
  {m : ℕ} {d s ε δ θ : ℝ} {a : α → ℝ}

theorem subnorm_gap {k} (l : m ≤ k) (j : ℕ) : HasFlatMinorants (polys k) (weak (polys k)) fun y => Real.logb ℓ (max (gap m y.1) ((ℓ : ℝ)⁻¹ ^ j)) := by
  have p1 := ell_gt_zero
  have le (y) : gap m y ≤ 1 := by simpa [gap, level] using ultra (level m y) 0 (level m .unity)
  have e (y ε) : (ℓ : ℝ) ^ ((Real.logb ℓ (max (gap m y) ((ℓ : ℝ)⁻¹ ^ j)) + ε) * 1) = max (gap m y) ((ℓ : ℝ)⁻¹ ^ j) * (ℓ : ℝ) ^ ε := by
    rw [mul_one, Real.rpow_add p1, Real.rpow_logb p1 ell_gt.ne' (by positivity)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
  have pow (y) : level (k + m) y ^ ℓ ^ k = level m y := by simp [level, ← Roots.apply_nat_mul, pow_add]
  have mem : (fun y : Disc => level m y.1) ∈ polys (k + m) := by
    simpa [Pi.pow_def, pow] using pow_mem (Algebra.self_mem_adjoin_singleton Half.Cl fun y : Disc => level (k + m) y.1) (ℓ ^ k)
  generalize k + m = k at mem
  refine ⟨0, fun ε q => ⟨_, eventually_weak mem (r := (ℓ : ℝ)⁻¹ ^ j) (by positivity), fun o _ => ?_⟩⟩
  obtain ⟨f, i, a, b⟩ : ∃ f ∈ polys k, (∀ y, ‖f y‖ ≤ max (gap m y.1) ((ℓ : ℝ)⁻¹ ^ j)) ∧ max (gap m o.1) ((ℓ : ℝ)⁻¹ ^ j) = ‖f o‖ := by
    obtain c | c := max_choice (gap m o.1) ((ℓ : ℝ)⁻¹ ^ j) <;> rw [c]
    · exact ⟨_, sub_mem mem (Subalgebra.algebraMap_mem _ (level m .unity)), by simp [gap]⟩
    · exact ⟨_, Subalgebra.algebraMap_mem _ ((ℓ : Half.Cl) ^ j), by simp [Roots.norm_ell]⟩
  refine ⟨f, i, 1, one_pos, fun y => ?_, fun o _ y u => ?_, ?_⟩
  · grw [a, le, pow_le_one₀ (by positivity) ell_inv_lt.le]; simp
  · grw [e, a, ← Real.one_le_rpow ell_gt.le q.le, gap, ultra _ (level m o.1) _, show ‖level m y.1 - level m o.1‖ ≤ _ from u]; simp [gap, le_total]
  · grw [sub_eq_add_neg, e, b, Real.rpow_le_one_of_one_le_of_nonpos ell_gt.le (by linarith), mul_one]

variable (K 𝒦) in
structure Circle where
  P : Power K 𝒦
  F : Sheets.Fibre P
  M : ℝ
  one_le : 1 ≤ M
  circle : F.OnCircle M

variable (K 𝒦) in
def shrink : Filter (Circle K 𝒦) := comap (·.M) atTop

theorem tendsto_shrink : Tendsto (·.M) (shrink K 𝒦) atTop := tendsto_comap
theorem Circle.pos (x : Circle K 𝒦) : 0 < x.M := one_pos.trans_le x.one_le

abbrev Near (m : ℕ) := {u : ℚ_[ℓ] // ‖u - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ m}
instance : Nonempty (Near m) := ⟨1, by simp⟩

structure IsPsh (A : ℕ → Disc → Matrix J α (Bop K)) : Prop where
  norm (k y j i) : ‖A k y j i‖ ≤ 1
  sites : ∃ S : Set Site, S.Countable ∧ ∀ k y j i, (A k y j i).On S
  subnorm (t) : ∀ᶠ k in atTop, ∀ a : α → Disc → ℝ, (∀ i, HasFlatMinorants (polys k) (weak (polys k)) (-a i ·)) → (∀ i y, a i y ∈ Set.Icc 0 t) →
    HasFlatMinorants (polys k) (weak (polys k)) fun y => -cokernelSize (A k y) (a · y)

namespace IsPsh
variable {A : ℕ → Disc → Matrix J α (Bop K)} (h : IsPsh A) {x y : Circle K 𝒦}

def sample (x : Circle K 𝒦) (u : ℚ_[ℓ]) : Matrix J α (terms (ℕ × x.P.J) K) := .of fun j i =>
  ⟨fun n => A n.1 (toDisc (u • x.F.pt n)) j i, fun _ => Bop.norm_le_iff.1 (by simpa using h.norm ..), h.sites.imp fun _ k => ⟨k.1, fun _ => k.2 ..⟩⟩

def value (x : Circle K 𝒦) (u : ℚ_[ℓ]) : Matrix J α (Bop x.P.V.K) := (h.sample x u).map (limOp x.P.V)

theorem norm_value (x : Circle K 𝒦) (u j i) : ‖h.value x u j i‖ ≤ 1 := norm_limOp_le ..

def length (a : α → ℝ) (x : Circle K 𝒦) (u : ℚ_[ℓ]) : ℝ := cokernelSize (h.value x u) (a · * x.M) / x.M

theorem length_nonneg (a) (x : Circle K 𝒦) (u) : 0 ≤ h.length a x u := div_nonneg (solutionLength_nonneg ..) x.pos.le

variable (m) in
def least (a : α → ℝ) (x : Circle K 𝒦) : ℝ := ⨅ u : Near m, h.length a x u

theorem least_le (a) (x : Circle K 𝒦) (u : Near m) : h.least m a x ≤ h.length a x u := ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => h.length_nonneg ..⟩ u

variable [NeZero m]

set_option maxHeartbeats 400000 in
theorem least_le_add (b : ∀ i, a i ∈ Set.Ioc 0 d) (d0 : 0 ≤ d) (big : m + 1 ≤ x.M) (l : x.M ≤ y.M) (u : Near m) :
    h.least m a y ≤ h.length a x u + card α * d * (2 * m + 4) / x.M := by
  refine le_of_forall_lt_imp_le_of_dense fun s lt => ?_
  have p1 := ell_gt_zero
  have px := x.pos
  have py := y.pos
  obtain s0 | s0 := le_total s 0
  · exact s0.trans (add_nonneg (h.length_nonneg ..) (by positivity))
  have lim (x : Circle K 𝒦) (u) := tendsto_cokernelSize x.P.V (h.sample x u) fun i => (mul_pos (b i).1 x.pos).le
  have lip {K : Lin} [Tensor K] [ValuedField K] (B : Matrix J α (Bop K)) {s t c} (p : 0 ≤ c) (l : s ≤ t + c) :
      cokernelSize B (a · * s) ≤ cokernelSize B (a · * t) + card α * (d * c) := cokernelSize_le_add_card_mul _ (by positivity) fun i => by nlinarith [(b i).1, (b i).2]
  replace lt (u : Near m) := (lt_div_iff₀ py).1 (lt.trans_le (h.least_le a y u))
  have s1 : s ≤ card α * d := by
    have := (lt u).trans_le (lip _ py.le (zero_add _).ge)
    simp only [mul_zero, cokernelSize_zero] at this; nlinarith
  obtain ⟨j, j0, j1⟩ : ∃ j : ℕ, j + m + 1 ≤ y.M ∧ y.M < j + m + 2 :=
    ⟨⌊y.M - m - 1⌋₊, by linarith [Nat.floor_le (show 0 ≤ y.M - m - 1 by linarith)], by linarith [Nat.lt_floor_add_one (y.M - m - 1)]⟩
  obtain ⟨c, c0, c1⟩ : ∃ j : ℕ, j + m + 1 ≤ x.M ∧ x.M < j + m + 2 :=
    ⟨⌊x.M - m - 1⌋₊, by linarith [Nat.floor_le (show 0 ≤ x.M - m - 1 by linarith)], by linarith [Nat.lt_floor_add_one (x.M - m - 1)]⟩
  let G (z) := -Real.logb ℓ (max (gap m z) ((ℓ : ℝ)⁻¹ ^ (j + 2)))
  have log (n : ℕ) : (n : ℝ) = -Real.logb ℓ ((ℓ : ℝ)⁻¹ ^ n) := by simp [Real.logb_pow, Real.logb_self_eq_one ell_gt]
  have hi {z} (n : ℕ) (k : (ℓ : ℝ)⁻¹ ^ n ≤ max (gap m z) ((ℓ : ℝ)⁻¹ ^ (j + 2))) : G z ≤ n := log n ▸ neg_le_neg (Real.logb_le_logb_of_le ell_gt (by positivity) k)
  have lo {z} (n : ℕ) (k : max (gap m z) ((ℓ : ℝ)⁻¹ ^ (j + 2)) ≤ (ℓ : ℝ)⁻¹ ^ n) : n ≤ G z := log n ▸ neg_le_neg (Real.logb_le_logb_of_le ell_gt (by positivity) k)
  have G0 (z) : 0 ≤ G z := mod_cast lo 0 (max_le (by simpa [gap, level] using ultra (level m z) 0 (level m .unity))
    (pow_le_pow_of_le_one (by positivity) ell_inv_lt.le (by simp)))
  have source := eventually_all.2 fun n : Fin (ℓ ^ (j + 2)) => eventually_uiter.1 ((lim y _).eventually_const_lt (lt ⟨_, graph_near m n⟩))
  rw [length, ← add_div, le_div_iff₀ px]
  refine ge_of_tendsto ((lim x u).add_const _) (eventually_uiter.2 ?_)
  filter_upwards [source, x.P.free (h.subnorm (d * (j + 2 : ℕ))), x.P.free (circles (m := m) (j := j + 2) y.circle py.le (by push_cast; linarith)),
    x.P.free (eventually_ge_atTop m)] with k source sub tree mk
  specialize sub (fun i z => a i * G z.1) (fun i => by simpa [G] using (subnorm_gap mk (j + 2)).affine (b i).1 0)
    fun i z => ⟨mul_nonneg (b i).1.le (G0 _), mul_le_mul (b i).2 (hi _ (le_max_right ..)) (G0 _) d0⟩
  specialize tree _ (card α * (d * m) - s * (j + 2)) sub (fun _ => neg_nonpos.2 (solutionLength_nonneg ..)) fun n => (source n).mono fun i k' => by
    have g := lo (z := (toDisc (graph m n • y.F.pt (k, i))).1) (j + 2) (max_le (by
      rw [coe_toDisc_pt (norm_unit (graph_near m n)), gap_smul (graph_near m n)]; exact gap_le (y.circle.near _) (by push_cast; linarith)) le_rfl)
    have := k'.trans_le (lip _ m.cast_nonneg (t := G _) (by grw [← g]; push_cast; linarith))
    exact neg_le.1 ((neg_sub ..).trans_le (sub_le_iff_le_add.2 (le_trans (by
      gcongr; linarith [show (1 : ℝ) ≤ m from mod_cast NeZero.one_le]) this.le)))
  filter_upwards [eventually_all.2 fun n : Fin (ℓ ^ (c + 2)) => x.circle.spread k (graph m n • (Roots.unity : Roots Half.Cl))] with i far
  have e : gap m (toDisc (u.1 • x.F.pt (k, i))).1 = gap m (x.F.pt (k, i)) := by rw [coe_toDisc_pt (norm_unit u.2), gap_smul u.2]
  have cj : (c : ℝ) ≤ j + 2 := by linarith
  have near := gap_le (m := m) (j := c + 1) (x.circle.near (k, i)) (by push_cast; linarith)
  specialize tree (toDisc (u.1 • x.F.pt (k, i))) c (mod_cast cj) (by rwa [e])
  have g := hi (z := (toDisc (u.1 • x.F.pt (k, i))).1) (c + 2 + 1) <| le_max_of_le_left <| by
    rw [e]; by_contra! l
    obtain ⟨n, l⟩ := exists_graph l
    exact ((far n).trans l).not_gt (strictAnti_radius (by push_cast; linarith))
  show _ ≤ cokernelSize (A k (toDisc (u.1 • x.F.pt (k, i)))) _ + _
  generalize toDisc _ = z at tree g
  have m0 := m.cast_nonneg (α := ℝ)
  push_cast at tree g
  have key : c * s - card α * (d * m) ≤ cokernelSize (A k z) (a · * G z.1) :=
    le_of_mul_le_mul_left (a := (j + 2 : ℝ)) (by nlinarith [mul_le_mul_of_nonneg_right cj (show 0 ≤ card α * (d * m) by positivity)]) (by positivity)
  nlinarith [lip (A k z) (s := G z.1) (t := x.M) two_pos.le (by linarith), mul_le_mul_of_nonneg_left c1.le s0, mul_le_mul_of_nonneg_left s1 m0]

theorem eventually_least_le (b : ∀ i, a i ∈ Set.Ioc 0 d) (d0 : 0 ≤ d) (e : 0 < ε) :
    ∀ᶠ x in shrink K 𝒦, ∀ᶠ y in shrink K 𝒦, ∀ D > 0, ∀ u : Near m, h.least m (a · * D) y ≤ h.length (a · * D) x u + ε * D := by
  filter_upwards [tendsto_shrink.eventually_ge_atTop (m + 1 : ℝ), (tendsto_shrink.const_div_atTop (card α * d * (2 * m + 4))).eventually_le_const e] with x big l
  filter_upwards [tendsto_shrink.eventually_ge_atTop x.M] with y k D p u
  grw [h.least_le_add (d := d * D) (fun i => ⟨mul_pos (b i).1 p, by grw [(b i).2]⟩) (by positivity) big k u, ← l]
  exact le_of_eq (by ring)

variable (m 𝒦) in
theorem tendsto_least (p : ∀ i, 0 < a i) : ∃ r, Tendsto (h.least m a) (shrink K 𝒦) (𝓝 r) := by
  obtain ⟨d, d0, l⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (a i))).exists
  refine exists_tendsto (fun _ => le_ciInf fun _ => h.length_nonneg ..) fun ε e =>
    (h.eventually_least_le (m := m) (fun i => ⟨p i, l i⟩) d0 e).mono fun x k => k.mono fun y k => ?_
  exact sub_le_iff_le_add.1 (le_ciInf fun u => by simpa using k 1 one_pos u)

def loss (f : GaussianFoundations.Mat α ι) (D : ℝ) (x : Circle K 𝒦) (u : ℚ_[ℓ]) : ℝ :=
  excess ((toMap (h.value x u)).submodulePreimage (ball (D * x.M))) (toMap (h.value x u)).ker (D * x.M) f

structure _root_.SteinbergForms.Canonical.Types.Shape (a : α → ℝ) (f : GaussianFoundations.Mat α ι) : Prop where
  mem (i) : a i ∈ Set.Ioc 0 2
  eq {K : Lin} [Tensor K] [ValuedField K] {D} : 0 < D → (box (D - a · * D) : K.Mod α) = ball (-D) ⊓ (ball 0).comap f

theorem ker_le (f : K.Map α J) (t) : sub f.ker ≤ f.submodulePreimage (ball t) := (preact_sub f ⊥).ge.trans (preact_mono _ (by simp))

theorem length_eq {f : GaussianFoundations.Mat α ι} (k : Shape a f) {D} (p : 0 < D) (x : Circle K 𝒦) (u) :
    h.length (a · * D) x u = len (rough ((toMap (h.value x u)).submodulePreimage (ball (D * x.M))) (D * x.M) f) (ball (D * x.M)) / x.M := by
  simp only [length, solutionLength_eq_len_box_inf_preact _ _ (D * x.M), mul_assoc]
  rw [k.eq (mul_pos p x.pos), rough, inf_right_comm]

theorem loss_eq {f : GaussianFoundations.Mat α ι} (k : Shape a f) {D} (p : 0 < D) (x : Circle K 𝒦) (u) :
    h.loss f D x u = h.length (a · * D) x u / D - (2 * rk (toMap (h.value x u)).ker - rk ((toMap (h.value x u)).ker.map f)) := by
  rw [h.length_eq k p, div_div, mul_comm x.M]; rfl

theorem eventually_loss (f : GaussianFoundations.Mat α ι) (x : Circle K 𝒦) (u) (e : 0 < ε) : ∀ᶠ D in atTop, h.loss f D x u ≤ ε := by
  have n := h.norm_value x u
  unfold loss
  generalize h.value x u = B at *
  have t := ((((tendsto_solutionLength_div_rk_ker n).comp (tendsto_id.const_mul_atTop two_pos)).const_mul 2).sub_const (2 * rk (toMap B).ker)).add
    ((tendsto_test_atTop f (toMap B).ker).const_sub (rk ((toMap B).ker.map f)))
  refine (tendsto_id.atTop_mul_const x.pos).eventually (p := fun D => excess ((toMap B).submodulePreimage (ball D)) (toMap B).ker D f ≤ ε) ?_
  filter_upwards [t.eventually_le_const (by simpa), eventually_gt_atTop 0] with D l p
  refine (excess_le f (ker_le ..) (ball_le_preact n _) p).trans (le_of_eq_of_le ?_ l)
  simp only [Function.comp, id, solutionLength_eq_len_box_inf_preact _ _ D, box_const, show D - 2 * D = -D by ring]
  field_simp

theorem loss_le {f : GaussianFoundations.Mat α ι} (k : Shape a f) (e : 0 < ε) :
    ∀ᶠ D in atTop, ∀ᶠ y in shrink K 𝒦, ∀ u : Near m, h.length (a · * D) y u ≤ h.least m (a · * D) y + ε * D → h.loss f D y u ≤ 5 * ε := by
  obtain z | _ := (shrink K 𝒦).eq_or_neBot
  · simp [z]
  obtain ⟨ρ, b, eq⟩ : ∃ ρ : Circle K 𝒦 → Near m → ℝ, (∀ x u, ρ x u ∈ Set.Icc (0 : ℝ) (2 * Nat.card α)) ∧
      ∀ D > 0, ∀ x (u : Near m), h.loss f D x u = h.length (a · * D) x u / D - ρ x u := by
    refine ⟨_, fun x u => ?_, fun D p x u => h.loss_eq k p x u⟩
    generalize (toMap (h.value x u)).ker = B
    constructor <;> linarith [rk_nonneg B, rk_nonneg (B.map f), rk_le_card B, rk_map_le f B]
  have le (x u) : ⨅ u, ρ x u ≤ ρ x u := ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => (b ..).1⟩ u
  obtain ⟨r, lo, hi⟩ := exists_liminf (shrink K 𝒦) (fun x => le_ciInf fun u => (b x u).1) (.of_forall fun x => (le x (Classical.arbitrary _)).trans (b ..).2)
  obtain ⟨x, l, mono⟩ := ((hi (r + ε) (by simpa)).and_eventually (h.eventually_least_le (m := m) k.mem two_pos.le e)).exists
  obtain ⟨u, l⟩ := exists_lt_of_ciInf_lt l
  filter_upwards [h.eventually_loss f x u e, eventually_gt_atTop 0] with D small p
  filter_upwards [mono, lo (r - ε) (by simpa)] with y mono lo v near
  rw [eq D p, sub_le_iff_le_add, div_le_iff₀ p] at small ⊢
  nlinarith [mono D p u, le y v]

variable {A : ℕ → Disc → Matrix J (β ⊕ (ι ⊕ κ)) (Bop K)} (h : IsPsh A)

theorem box_eq {s t r : ℝ} (l : r ≤ s) (k : s ≤ t) : (box (Sum.elim (fun _ => r) (Sum.elim (fun _ => s) fun _ => t)) : K.Mod (β ⊕ (ι ⊕ κ))) =
    ball r ⊓ (ball s).comap .snd ⊓ ((ball t).comap .snd).comap .snd := by
  ext x
  have a := @ball_le_ball K _ _ Unit _ _ _ l
  have b := @ball_le_ball K _ _ Unit _ _ _ k
  simp [mem_box, mem_ball_iff (ι := _ ⊕ _), mem_ball_iff (ι := κ)]
  aesop

abbrev subspace (x : Circle K 𝒦) (u : ℚ_[ℓ]) : x.P.V.K.Sub (ι ⊕ κ) := (toMap (h.value x u)).ker.map .snd

variable (m) in
theorem exists_depth (e : 0 < ε) : ∃ D > 0, ∀ᶠ x in shrink K 𝒦, ∃ u : Near m,
    rk ((h.subspace x u).map .snd) ≤ test (D * x.M) .snd (h.subspace x u) + 5 * ε := by
  have k : Shape (α := β ⊕ (ι ⊕ κ)) (Sum.elim 2 (Sum.elim 2 1)) (GaussianFoundations.Mat.snd.comp .snd) := ⟨by simp, fun {K _ _ D} p => by
    convert box_eq (K := K) (β := β) (ι := ι) (κ := κ) le_rfl (neg_nonpos.2 p.le) using 2
    · ext (i | i | i) <;> simp <;> ring
    · simp
    · simp [Lin.Sub.comap_comap]⟩
  obtain ⟨D, p, l⟩ := ((eventually_gt_atTop 0).and (h.loss_le (𝒦 := 𝒦) (m := m) k e)).exists
  refine ⟨D, p, l.mono fun x l => (exists_lt_of_ciInf_lt (lt_add_of_pos_right (h.least m (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 2) fun _ => 1) · * D) x) (mul_pos e p))).imp fun u near => ?_⟩
  have q := mul_pos p x.pos
  have := (loss_le_excess _ (ker_le ..) (ball_le_preact (h.norm_value x u) _) q).trans (l u near.le)
  rw [← Lin.Sub.map_map, test, ← Lin.Sub.map_map] at this
  rw [test]; grw [← lat_map_le]; linarith

theorem exists_near (p : 0 < θ) (e : 0 < ε) :
    ∃ r, ∀ᶠ x in shrink K 𝒦, ∀ t, (∀ u : Near m, |test (θ * x.M) .snd (h.subspace x u) - t| ≤ ε) → |t - r| ≤ 13 * ε := by
  obtain ⟨a, ea⟩ : ∃ a : β ⊕ (ι ⊕ κ) → ℝ, a = Sum.elim (fun _ => 2) fun _ => 1 := ⟨_, rfl⟩
  have k : Shape a .snd := ⟨by simp [ea], fun {K _ _ D} p => by
    convert box_eq (K := K) (β := β) (ι := ι) (κ := κ) (neg_nonpos.2 p.le) le_rfl using 1
    · congr 1; ext (i | i | i) <;> simp [ea]; ring
    · exact (inf_of_le_left (inf_le_right.trans (by gcongr; simp))).symm⟩
  obtain ⟨D, θD, big, small⟩ := ((eventually_gt_atTop θ).and (((tendsto_id.const_mul_atTop e).eventually_ge_atTop (ε * θ + card (β ⊕ (ι ⊕ κ)) * θ)).and
    (h.loss_le (𝒦 := 𝒦) (m := m) k e))).exists
  have D0 := p.trans θD
  obtain ⟨b, eb⟩ : ∃ b : β ⊕ (ι ⊕ κ) → ℝ, b = Sum.elim (fun _ => 2 * D) (Sum.elim (fun _ => D) fun _ => D - θ) := ⟨_, rfl⟩
  obtain ⟨r, lim⟩ := h.tendsto_least 𝒦 m (a := (a · * D)) fun i => mul_pos (k.mem i).1 D0
  obtain ⟨r', lim'⟩ := h.tendsto_least 𝒦 m (a := b) (by simp [eb, D0, θD])
  refine ⟨(r - r') / θ, ?_⟩
  filter_upwards [small, Metric.tendsto_nhds.1 ((lim.sub lim').div_const θ) ε e] with x small close t near
  have px := x.pos
  have lo (u) : h.length b x u ≤ h.length (a · * D) x u := by
    grw [length, cokernelSize_le_add_card_mul _ le_rfl (b := (a · * D * x.M)) (by simp [ea, eb, px, p.le])]; simp [length]
  have hi (u) : h.length (a · * D) x u ≤ h.length b x u + card (β ⊕ (ι ⊕ κ)) * θ := by
    grw [length, cokernelSize_le_add_card_mul _ (mul_pos p px).le (b := (b · * x.M)) (by simp [ea, eb, px, p.le, ← add_mul]), length, add_div, ← mul_assoc, mul_div_cancel_right₀ _ px.ne']
  have key (u : Near m) (l : h.length (a · * D) x u ≤ h.least m (a · * D) x + ε * D) : |(h.length (a · * D) x u - h.length b x u) / θ - t| ≤ 11 * ε := by
    have := test_rough .snd .snd (ker_le ..) (ball_le_preact (h.norm_value x u) _) (mul_pos D0 px) (mul_pos p px) (by gcongr)
    refine (abs_sub_le _ _ _).trans ((add_le_add (le_of_eq_of_le ?_ this) (near u)).trans (by have := small u l; unfold loss at this; linarith))
    rw [h.length_eq k D0, length, solutionLength_eq_len_box_inf_preact _ _ (D * x.M), ← sub_div, div_div, mul_comm x.M]
    congr 5
    rw [rough, inf_right_comm (ball _), inf_right_comm (_ ⊓ _), ← box_eq (by nlinarith) (by positivity)]
    congr 2; ext (i | i | i) <;> simp [eb] <;> ring
  obtain ⟨u, lu⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (h.least m (a · * D) x) (mul_pos e p))
  obtain ⟨v, lv⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (h.least m b x) (mul_pos e p))
  have least : h.least m b x ≤ h.least m (a · * D) x := le_ciInf fun u => (h.least_le _ x u).trans (lo u)
  have ku := (abs_sub_le_iff.1 (key u (by nlinarith))).2
  have kv := (abs_sub_le_iff.1 (key v (by simp only [id] at big; linarith [hi v]))).1
  grw [lu, ← h.least_le b x u] at ku
  grw [lv, ← h.least_le _ x v] at kv
  rw [Real.dist_eq, abs_lt] at close
  simp only [sub_div, add_div, mul_div_cancel_right₀ _ p.ne'] at *
  exact abs_le.2 ⟨by linarith, by linarith⟩

end IsPsh
end SteinbergForms.Canonical.Types
