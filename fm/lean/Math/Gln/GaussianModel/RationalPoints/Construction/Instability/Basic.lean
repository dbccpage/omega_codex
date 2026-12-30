import Gln.GaussianModel.RationalPoints.Construction.Instability.Chains

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open Set Filter Topology Mixture
open GaussianFoundations.Flag hiding Chain
open scoped NNReal ENNReal
variable {α D E ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {l : Filter ι}

namespace Directions
variable (X : Directions D E) (P P' : Mixture D) (g : E)

theorem mix_apply : X.mix P g = P.eval (X.ev · g) := rfl
@[simp] theorem mix_zero : X.mix 0 = 0 := by ext; simp [mix_apply]
@[simp] theorem mix_add : X.mix (P + P') = X.mix P + X.mix P' := by ext; simp [mix_apply]
@[simp] theorem mix_smul (t : ℝ≥0) : X.mix (t • P) = (t : ℝ) • X.mix P := by ext; simp [mix_apply]
@[simp] theorem mix_dirac (x) : X.mix (dirac x) = X.ev x := by ext; simp [mix_apply]
@[simp] theorem mix_sum (s : Finset ι) (P : ι → Mixture D) : X.mix (∑ i ∈ s, P i) = ∑ i ∈ s, X.mix (P i) := by ext; simp [mix_apply]

variable {X P P'} in
theorem agree_iff : Agree X.forms P P' ↔ X.mix P = X.mix P' :=
  ⟨fun h => LinearMap.ext fun g => h _ ⟨g, rfl⟩, by rintro h _ ⟨g, rfl⟩; exact LinearMap.congr_fun h g⟩

theorem span_ev [FiniteDimensional ℝ E] : Submodule.span ℝ (Set.range X.ev) = ⊤ :=
  Submodule.span_eq_top_of_ne_zero fun _ n => let ⟨x, h⟩ := not_forall.1 (mt X.ext n); ⟨_, ⟨x, rfl⟩, h⟩

end Directions

theorem tendsto_bilin [FiniteDimensional ℝ E] {g : ι → E} {g' : E} (h : ∀ p : Module.Dual ℝ E, Tendsto (fun i => p (g i)) l (𝓝 (p g')))
    (B : LinearMap.BilinForm ℝ E) : Tendsto (fun i => B (g i) (g i)) l (𝓝 (B g' g')) := by
  let b := Module.finBasis ℝ E
  have e g : B g g = ∑ k, b.coord k g * B (b k) g := by
    conv_lhs => arg 1; rw [← b.sum_repr g]
    simp [-Module.Basis.sum_repr]
  simp only [e]
  exact tendsto_finsetSum _ fun k _ => (h _).mul (h _)

namespace DegreeData
variable {X : Directions D E}

@[simps] def ofEReal (d : D → α → EReal) (deg : α → E) (bot : ∀ x, d x ⊥ = 0) (top : ∀ x, d x ⊤ ≠ ⊥)
    (super : ∀ x a b, d x a + d x b ≤ d x (a ⊔ b) + d x (a ⊓ b)) (bdd : ∀ x, ∃ K : ℝ, ∀ a, d x a ≤ K) (usc : ∀ x, UpperSemicontinuous (d x))
    (eq : ∀ a, (∀ x, d x a ≠ ⊥) → ∀ x, d x a = X.ev x (deg a)) : DegreeData α X where
  Fin a := ∀ x, d x a ≠ ⊥
  deg := deg
  isDegree x := by
    have H {a b} (p : ∀ x, d x a ≠ ⊥) (q : ∀ x, d x b ≠ ⊥) x : d x (a ⊔ b) ≠ ⊥ ∧ d x (a ⊓ b) ≠ ⊥ :=
      EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨p x, q x⟩) (super x a b))
    have z x : d x ⊥ ≠ ⊥ := by simp [bot]
    refine ⟨⟨z, top, fun p q x => (H p q x).2, fun p q x => (H p q x).1⟩, by simpa [eq _ z] using bot x, fun {a b} p q => ?_,
      (bdd x).imp fun K h a p => by simpa [eq _ p] using h a⟩
    have := super x a b
    rw [eq _ p, eq _ q, eq _ fun x => (H p q x).1, eq _ fun x => (H p q x).2] at this
    exact_mod_cast this
  closed c := by
    convert isClosed_iInter fun x => (usc x).isClosed_preimage (c x)
    ext a; simp only [mem_iInter, mem_preimage, mem_Ici]
    refine ⟨fun h x => by simpa [eq _ h.1] using h.2 x, fun h => ?_⟩
    have p x : d x a ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) (h x)
    exact ⟨p, by simpa [eq _ p] using h⟩

variable (V : DegreeData α X) (c : Chain V.Fin) (p p' : Module.Dual ℝ E) {P : Mixture D} {a b : α} {y : ι → α} {f f' : E → ℝ}

theorem along_apply : V.along p a = p (V.deg a) := rfl
@[simp] theorem along_add : V.along (p + p') a = V.along p a + V.along p' a := rfl
@[simp] theorem along_smul (t : ℝ) : V.along (t • p) a = t * V.along p a := rfl
@[simp] theorem along_zero : V.along 0 a = 0 := rfl
theorem along_mix : V.along (X.mix P) a = P.eval fun x => V.along (X.ev x) a := rfl
@[simp] theorem deg_bot : V.deg ⊥ = 0 := X.ext fun x => (V.isDegree x).bot
@[simp] theorem along_bot : V.along p ⊥ = 0 := by simp [along]

theorem isLat [Nonempty D] : IsLat V.Fin := (V.isDegree (Classical.arbitrary D)).isLat

theorem isDegree_mix [Nonempty D] (P) : IsDegree V.Fin (V.along (X.mix P)) where
  isLat := V.isLat
  bot := by simp
  super p q := by simp only [along_mix, ← eval_fun_add]; exact P.eval_mono fun x => (V.isDegree x).super p q
  bdd := by choose K h using fun x => (V.isDegree x).bdd; exact ⟨P.eval K, fun a p => P.eval_mono fun x => h x a p⟩

theorem _root_.GaussianFoundations.Points.Construction.Mixture.Positive.exists_mix (h : P.Positive X.forms) (R) :
    ∃ t > (0 : ℝ), ∃ R', X.mix P = t • X.mix R + X.mix R' :=
  let ⟨t, p, R', e⟩ := h.exists_smul_le R; ⟨t, p, R', by simpa using Directions.agree_iff.1 e⟩

theorem exists_lower (h : P.Positive X.forms) (K : ℝ) (x) : ∃ K', ∀ a, V.Fin a → K ≤ V.along (X.mix P) a → K' ≤ V.along (X.ev x) a := by
  have : Nonempty D := ⟨x⟩
  obtain ⟨t, p, R, e⟩ := h.exists_mix (dirac x)
  obtain ⟨B, k⟩ := (V.isDegree_mix R).bdd
  refine ⟨(K - B) / t, fun a m l => (div_le_iff₀' p).2 ?_⟩
  simp only [e, along_add, along_smul, X.mix_dirac] at l; linarith [k a m]

theorem eventually_lt (h : P.Positive X.forms) {K : ℝ} (t : Tendsto y l (𝓝 a)) (k : ∀ᶠ i in l, V.Fin (y i) ∧ K ≤ V.along (X.mix P) (y i)) (R) {r : ℝ}
    (lt : V.along (X.mix R) a < r) : ∀ᶠ i in l, V.along (X.mix R) (y i) < r := by
  classical
  choose B hB using V.exists_lower h K
  obtain ⟨ε, pos, e⟩ := exists_pos_mul_lt (sub_pos.2 lt) (R.eval fun _ => 1)
  have H x : ∀ᶠ i in l, V.along (X.ev x) (y i) < V.along (X.ev x) a + ε := by
    by_contra! n
    have := ((V.closed (Function.update B x (V.along (X.ev x) a + ε))).mem_of_frequently_of_tendsto ((n.and_eventually k).mono fun i m =>
      ⟨m.2.1, fun v => by rw [Function.update_apply]; split_ifs with e; exacts [e ▸ m.1, hB v _ m.2.1 m.2.2]⟩) t).2 x
    simp [along, pos.not_ge] at this
  filter_upwards [R.support.eventually_all.2 fun x _ => H x] with i m
  have : V.along (X.mix R) (y i) ≤ R.eval fun x => V.along (X.ev x) a + 1 * ε := by
    simp only [along_mix, eval_eq, one_mul]; gcongr with x n; exact (m x n).le
  rw [eval_fun_add, eval_mul_const, ← along_mix] at this; linarith

theorem isClosedDegree [Nonempty D] (h : P.Positive X.forms) : IsClosedDegree V.Fin (V.along (X.mix P)) := by
  refine ⟨V.isDegree_mix P, fun K => IsSeqClosed.isClosed fun y a m t => ⟨?_, le_of_not_gt fun lt => ?_⟩⟩
  · choose B hB using V.exists_lower h K
    exact ((V.closed B).mem_of_tendsto t (.of_forall fun i => ⟨(m i).1, fun x => hB x _ (m i).1 (m i).2⟩)).1
  · obtain ⟨i, k⟩ := (V.eventually_lt h t (.of_forall m) P lt).exists
    exact k.not_ge (m i).2

theorem tendsto_along [FiniteDimensional ℝ E] (h : P.Positive X.forms) (t : Tendsto y l (𝓝 a)) (fin : ∀ᶠ i in l, V.Fin (y i))
    (k : ∀ r < V.along (X.mix P) a, ∀ᶠ i in l, r ≤ V.along (X.mix P) (y i)) : Tendsto (fun i => V.along p (y i)) l (𝓝 (V.along p a)) := by
  have up R {r} := V.eventually_lt (r := r) h t (fin.and (k _ (sub_one_lt _))) R
  induction X.span_ev.ge (Submodule.mem_top (x := p)) using Submodule.span_induction with
  | zero => exact tendsto_const_nhds
  | add _ _ _ _ a b => exact a.add b
  | smul r _ _ a => exact a.const_mul r
  | mem _ m =>
    obtain ⟨x, rfl⟩ := m
    refine tendsto_order.2 ⟨fun r lt => ?_, fun r lt => by simpa using up (dirac x) (r := r) (by simpa)⟩
    obtain ⟨s, pos, R, e⟩ := h.exists_mix (dirac x)
    have q := half_pos (mul_pos pos (sub_pos.2 lt))
    filter_upwards [up R (lt_add_of_pos_right _ q), k _ (sub_lt_self _ q)] with i A B
    simp only [e, along_add, along_smul, X.mix_dirac] at B; nlinarith

def slope (a b : α) : E := (rk b - rk a)⁻¹ • (V.deg b - V.deg a)

theorem chern_eq (j) : V.chern c j = V.slope (c j) (c (j + 1)) := rfl

theorem smul_slope (l : a ≤ b) : (rk b - rk a) • V.slope a b = V.deg b - V.deg a := by
  obtain rfl | l := l.eq_or_lt
  exacts [by simp, smul_inv_smul₀ (sub_pos.2 (rk_strictMono l)).ne' _]

theorem mul_slope (l : a ≤ b) : (rk b - rk a) * p (V.slope a b) = V.along p b - V.along p a := by
  simpa [along] using congrArg p (V.smul_slope l)

theorem smul_chern (j) : c.rank j • V.chern c j = V.deg (c (j + 1)) - V.deg (c j) := V.smul_slope (c.le_succ j)
theorem mul_chern (j) : c.rank j * p (V.chern c j) = V.along p (c (j + 1)) - V.along p (c j) := V.mul_slope p (c.le_succ j)

theorem mean_add : (V.mean c fun g => f g + f' g) = V.mean c f + V.mean c f' := by simp [mean, mul_add, Finset.sum_add_distrib]
theorem mean_sub : (V.mean c fun g => f g - f' g) = V.mean c f - V.mean c f' := by simp [mean, mul_sub]
theorem mean_const_mul (t : ℝ) : (V.mean c fun g => t * f g) = t * V.mean c f := by simp [mean, Finset.mul_sum, mul_left_comm]
@[simp] theorem mean_const (t : ℝ) : (V.mean c fun _ => t) = rk (⊤ : α) * t := by simp [mean, ← Finset.sum_mul]

theorem mean_sum (s : Finset ι) (f : ι → E → ℝ) : (V.mean c fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, V.mean c (f i) := by
  simp only [mean, Finset.mul_sum]; exact Finset.sum_comm

theorem mean_eval (P : Mixture ι) (f : ι → E → ℝ) : (V.mean c fun g => P.eval (f · g)) = P.eval fun i => V.mean c (f i) := by
  simp only [mean, eval_fun_sum, eval_const_mul]

@[gcongr] theorem mean_mono (h : ∀ g, f g ≤ f' g) : V.mean c f ≤ V.mean c f' :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (c.rank_nonneg j)

theorem mean_nonneg (h : ∀ g, 0 ≤ f g) : 0 ≤ V.mean c f := by simpa using V.mean_mono c h

theorem mean_linear : V.mean c p = V.along p ⊤ := by
  simp only [mean, mul_chern]; rw [Finset.sum_range_sub fun j => V.along p (c j)]; simp

theorem mean_le_of_convex {c c' : Chain V.Fin} (le : c ≤ c') (h : ConvexOn ℝ univ f) : V.mean c f ≤ V.mean c' f := by
  refine Chain.sum_le_sum le (fun a b => (rk b - rk a) * f (V.slope a b)) (by simp) fun a b e _ l k => ?_
  obtain rfl | lt := l.eq_or_lt
  · simp
  have pos := sub_pos.2 (rk_strictMono (lt.trans_le k))
  have := h.2 (mem_univ (V.slope a b)) (mem_univ (V.slope b e)) (mul_nonneg (inv_pos.2 pos).le (sub_nonneg.2 (rk_mono l)))
    (mul_nonneg (inv_pos.2 pos).le (sub_nonneg.2 (rk_mono k))) (by field_simp; ring)
  simp only [mul_smul, V.smul_slope l, V.smul_slope k, ← smul_add, sub_add_sub_cancel'] at this
  exact (le_inv_mul_iff₀ pos).1 this

theorem mean_bilin_le {c c' : Chain V.Fin} (le : c ≤ c') {B : LinearMap.BilinForm ℝ E} (h : ∀ g, 0 ≤ B g g) :
    (V.mean c fun g => B g g) ≤ V.mean c' fun g => B g g := by
  refine V.mean_le_of_convex le ⟨convex_univ, fun g _ g' _ s t p q e => ?_⟩
  have := mul_nonneg (mul_nonneg p q) (h (g - g'))
  obtain rfl := eq_sub_of_add_eq e
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this ⊢
  linarith

theorem mean_sq_le {c c' : Chain V.Fin} (le : c ≤ c') : (V.mean c fun g => p g ^ 2) ≤ V.mean c' fun g => p g ^ 2 :=
  V.mean_le_of_convex le ((Even.convexOn_pow (𝕜 := ℝ) even_two).comp_linearMap p)

end DegreeData
end GaussianFoundations.Points.Construction.SlopeInstability
