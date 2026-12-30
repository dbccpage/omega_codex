import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WallValuations
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.DivisorWeights
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Main
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GenericPointHeights

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Matrix
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Shtuka Rim Side pw_add negPower_le_negPower negPower_rpow)
open Divisor (deg Ample)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {D E : Divisor (m + 1)} {W W' : Finset (Wall (m + 1))} {z : Pt (m + 1)}
  {q Q Q' : ℕ} {C t : ℝ} {φ ψ : L.Fun} {e x : Bop K}

theorem coe_power₂ (t) : (Leaf.pw t : ℝ) = (ℓ : ℝ) ^ (-t) := by simp [Leaf.pw, Real.rpow_neg, Real.inv_rpow]
theorem deep_iff_nnnorm_le_power : Deep t x ↔ ‖x‖₊ ≤ Leaf.pw t := by rw [← NNReal.coe_le_coe, coe_power₂]; rfl
theorem pw_neg_logb_of_pos {c : ℝ≥0} (p : 0 < c) : Leaf.pw (-Real.logb ℓ c) = c := NNReal.eq (by rw [coe_power₂, neg_neg, Real.rpow_logb pos one_lt.ne' (NNReal.coe_pos.2 p)])

theorem power_comm (t) (x : Bop K) : (power K t).1 * x = x * (power K t).1 := congr($(power_comm₂ t fun _ : Unit => x) ())
@[simp] theorem perm_power (g : Equiv.Perm Site) (t) : g • (power K t).1 = (power K t).1 := (Bop.on_power ∅ t).fixed (by simp)

theorem le_smul {Z Y} {f g : Pt (m + 1) → ℝ} (h : φ.IsBoundedByPow Z Y (Leaf.pw <| f ·)) (d : Deep t x) (l : ∀ z ∈ Y, g z ≤ t + f z) : (op x • φ).IsBoundedByPow Z Y (Leaf.pw <| g ·) :=
  (h.smul x).mono inter_subset_left le_rfl fun z m => by grw [deep_iff_nnnorm_le_power.1 d, ← pw_add, ← l z m]

abbrev Norm (m : ℕ) := SL(m + 1, ℚ_[ℓ]) × (Fin 2 → Fin (m + 1) → ℝ)

def ordAt (z : Pt (m + 1)) : Divisor (m + 1) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (Wall.ord · z)

open Classical in
def fence (W : Finset (Wall (m + 1))) : Stokes.Walls m := W.image (fun l => (l.side, l.form)) ∪ Stokes.coords m

theorem hasPoles (h : D.support ⊆ W) : Leaf.HasPoles (fence W) D := by
  classical exact ⟨fun k => ⟨Pi.single 0 1, by simp [fence, Stokes.coord_mem]⟩, fun l k => by simpa [fence] using .inl ⟨l, h k, rfl, rfl⟩⟩

structure Outline where
  area : Leaf.Annulus
  holes : area.holes = ∅
  slack : ℝ
  slack_pos : 0 < slack
  margin_lt_one : slack < 1
  round : ℝ → ℚ
  round_zero : round 0 = 0
  round_near (r) : |round r - r| ≤ slack
  round_rat (q : ℚ) : round q = q

namespace Outline
variable (P : Outline) (v : Norm m)

def vertex : Leaf.Vertex m :=
  ⟨fun k => ((isUnit_transpose _).2 ((Group.isUnit v.1).map (Wall.mat k))).unit, fun k j => P.round (v.2 k j), 0, 1, one_pos⟩

theorem vecMul_basis (l : Wall (m + 1)) : l.form ᵥ* (P.vertex v).basis l.side = (v.1 • l).form := vecMul_transpose ..

theorem wall_basis (k j) : z.wall k ((P.vertex v).basis k j) = (v.1 • Wall.coord k j).abs z :=
  congrArg (z.wall k) ((single_one_vecMul ..).symm.trans (P.vecMul_basis v (.coord k j)))

def weight (z : Pt (m + 1)) (D : Divisor (m + 1)) : ℝ := ordAt z D + ∑ k, deg D k * Real.logb ℓ ((P.vertex v).metric k z)

def frameCircle (q : ℕ) : Rim := ⟨P.area.centre, P.area.depth + 2 + q, by have := P.area.pos; positivity⟩
def disc (q : ℕ) : Set (Roots ℂ_[ℓ]) := P.area.set (2 + q)
def rise (q : ℕ) (z : Pt (m + 1)) : ℝ := Real.logb ℓ ((P.frameCircle q).size z.base) + (P.frameCircle q).depth
def zone (W : Finset (Wall (m + 1))) (Q : ℕ) : Set (Pt (m + 1)) := {z ∈ P.area.zone 1 (fence W) (1 / (Q + 1)) | ‖z.entry‖ ≤ 1 - 1 / (Q + 1)}
def thick (D : Divisor (m + 1)) : Side → ℝ := (1 + P.slack) • Sum.elim (deg D) 1

theorem mem_set {y μ} : y ∈ P.area.set μ ↔ ‖y - P.area.centre‖₊ ≤ Leaf.pw (P.area.depth + μ) := by simp [Leaf.Annulus.set, P.holes]
theorem depth_circle_eq_add (q) : ((P.frameCircle q).depth : ℝ) = P.area.depth + (2 + q) := by simp [frameCircle, add_assoc]
theorem size_eq (q) (z : Pt (m + 1)) : (P.frameCircle q).size z.base = Leaf.pw ((P.frameCircle q).depth - P.rise q z) := by
  rw [rise, sub_add_cancel_right, pw_neg_logb_of_pos (c := (P.frameCircle q).size z.base) (lt_max_of_lt_right (by simp))]

theorem rise_nonneg (q) (z : Pt (m + 1)) : 0 ≤ P.rise q z := by simpa using (le_max_right _ _).trans (P.size_eq q z).le
theorem rise_eq (h : z.base ∈ P.disc q) : P.rise q z = 0 :=
  (P.rise_nonneg q z).antisymm' (by simpa using (P.size_eq q z).ge.trans (max_le (P.depth_circle_eq_add q ▸ P.mem_set.1 h) le_rfl))

theorem holds (q) : P.area.Holds 2 (P.frameCircle q) := ⟨by simp [Rim.size, frameCircle], by simp [P.holes]⟩

theorem norm_eq {y} (h : y ∈ P.area.set 0) : ‖y‖ = ‖P.area.centre‖ := by
  have : ¬‖P.area.centre‖₊ ≤ _ := fun l => Stokes.log_ne_of_mem (P.mem_set (y := 0) (μ := 0) |>.2 (by rwa [zero_sub, nnnorm_neg])) le_rfl (by simp)
  have : ‖y - P.area.centre‖ < ‖P.area.centre‖ := (P.mem_set.1 h).trans_lt (not_le.1 this)
  simpa [this.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne

theorem inner (W : Finset (Wall (m + 1))) (Q) : P.area.Inner 1 (fence W) (P.zone W Q) :=
  ⟨((Stokes.interior_region (A := P.area) (W := fence W) Q).subset fun _ h => ⟨⟨Stokes.set_anti _ (div_le_one_of_le₀ (by simp) (by positivity)) h.1.1, h.1.2⟩,
    h.2⟩).bounded, _, by positivity, fun _ => And.left⟩

variable {P}

theorem eventually_zone {Y} (h : P.area.Inner 1 (fence W) Y) : ∀ᶠ Q in atTop, Y ⊆ P.zone W Q :=
  (Stokes.Interior.eventually ⟨1, one_pos, h⟩).mono fun _ l _ m => ⟨⟨(h.2.choose_spec.2 m).1, (l m).1.2⟩, (l m).2⟩

theorem mem_zone : z ∈ P.zone W Q ↔
    z.base ∈ P.area.set 1 ∧ (∀ l ∈ (W ∪ range (Function.uncurry Wall.coord) : Set _), 1 / (Q + 1) ≤ Wall.abs l z) ∧ ‖z.entry‖ ≤ 1 - 1 / (Q + 1) := by
  classical
  simp only [zone, Leaf.Annulus.zone, mem_ofPred, fence, Stokes.coords, Finset.forall_mem_union, Finset.forall_mem_image, mem_union, or_imp, forall_and,
    forall_mem_range, and_assoc, Finset.mem_univ, forall_const]
  rfl

theorem zone_anti (l : W ⊆ W') : P.zone W' Q ⊆ P.zone W Q := fun _ h =>
  let ⟨a, b, c⟩ := mem_zone.1 h; mem_zone.2 ⟨a, fun u m => b u (m.imp_left (l ·)), c⟩

theorem base_mem (h : z ∈ P.zone W Q) : z.base ∈ P.area.set 0 := Stokes.set_anti _ zero_le_one h.1.1
theorem abs_pos (h : z ∈ P.zone W Q) {l} (k : l ∈ W) : 0 < l.abs z := ((mem_zone.1 h).2.1 l (.inl k)).trans_lt' (by positivity)

theorem bound_eq (o : Roots.log z.base ≠ 0) (p : ∀ l ∈ D.support, 0 < l.abs z) (q) (w : ℝ) :
    (P.vertex v).bound D (.single (P.frameCircle q) w) z = Leaf.pw (((P.frameCircle q).depth - P.rise q z) * w - P.weight v z D) := by
  have : P.weight v z D = D.sum fun l c => c * (l.ord z + Real.logb ℓ ((P.vertex v).metric l.side z)) := by
    simp only [weight, ordAt, deg, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; simp [-Fin.sum_univ_two, Pi.single_apply, mul_add, Finset.sum_add_distrib]
  rw [Leaf.Vertex.bound, Finsupp.prod_single_index (by simp), size_eq, negPower_rpow, sub_eq_neg_add _ (P.weight ..), pw_add, this, Finsupp.sum,
    ← Finset.sum_neg_distrib, Stokes.power_sum₂]
  refine congrArg (· * _) (Finset.prod_congr rfl fun l k => ?_)
  rw [mul_comm, ← neg_mul, ← negPower_rpow, neg_add_rev, pw_add, pw_neg_logb_of_pos (Leaf.Grids.metric_pos _ o _), Leaf.negPower_neg, Wall.ord, pw_neg_logb_of_pos (p l k)]; rfl

theorem bound_zone (h : z ∈ P.zone W Q) (l : D.support ⊆ W) (q) (w : ℝ) :
    (P.vertex v).bound D (.single (P.frameCircle q) w) z = Leaf.pw (((P.frameCircle q).depth - P.rise q z) * w - P.weight v z D) :=
  bound_eq v (Stokes.log_ne_of_mem (base_mem h) le_rfl) (fun _ k => abs_pos h (l k)) q w

variable (P)

theorem exists_abs_le (l : Wall (m + 1)) : ∀ᶠ C in atTop, ∀ z : Pt (m + 1), z.base ∈ P.area.set 0 → l.abs z ≤ C :=
  (eventually_ge_atTop (‖l.form‖₊ ^ sideSize P.area.centre.size l.side)).mono fun _ k z h => le_trans (by
    simpa only [Roots.size, P.norm_eq h] using! Wall.abs_le (Stokes.log_ne_of_mem h le_rfl) l) k

theorem exists_metric (k) : ∃ C, ∀ z : Pt (m + 1), z.base ∈ P.area.set 0 → |Real.logb ℓ ((P.vertex v).metric k z)| ≤ C := by
  obtain ⟨C, p, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j : Fin (m + 1) => ((P.exists_abs_le (v.1 • Wall.coord k j)).and
    (P.exists_abs_le (v.1⁻¹ • Wall.coord k j))).and ((eventually_ge_atTop (Leaf.pw ((P.vertex v).height k j))).and
      (eventually_ge_atTop (Leaf.pw ((P.vertex v).height k j))⁻¹)))).exists
  refine ⟨Real.logb ℓ (C * C : ℝ≥0), fun z b => ?_⟩
  have o := Stokes.log_ne_of_mem b le_rfl
  have q := Leaf.Grids.metric_pos (P.vertex v) o k
  rw [abs_le', ← Real.logb_inv, ← NNReal.coe_inv]
  refine ⟨Real.logb_le_logb_of_le one_lt q (NNReal.coe_le_coe.2 (Finset.sup_le fun j _ => ?_)),
    Real.logb_le_logb_of_le one_lt (inv_pos.2 q) (NNReal.coe_le_coe.2 ((inv_le_iff_one_le_mul₀ q).2 ?_))⟩
  · rw [wall_basis]; exact mul_le_mul' ((h j).1.1 z b) (h j).2.2
  obtain ⟨c, -, e⟩ := Wall.abs_translate o v.1 k
  obtain ⟨⟨i, x⟩, j, y⟩ := And.intro (Wall.isGreatest_abs o k).1 (Wall.isGreatest_abs (z := z.translate v.1.1) (by simpa [Shtuka.base_translate]) k).1
  have a := (h i).1.2 (z.translate v.1.1) (by simpa [Shtuka.base_translate])
  have l : _ ≤ (P.vertex v).metric k z := Finset.le_sup (Finset.mem_univ j)
  simp only [e (v.1⁻¹ • Wall.coord k i) rfl, e (.coord k j) rfl, smul_inv_smul, x, mul_one] at a y
  rw [wall_basis, div_le_iff₀' (by simp)] at l
  grw [← y, a, l, (h j).2.1, mul_assoc]

theorem exists_weight (D) : ∃ C, ∀ z : Pt (m + 1), z.base ∈ P.area.set 0 → |P.weight v z D - ordAt z D| ≤ C := by
  choose C h using P.exists_metric v
  refine ⟨∑ k, |deg D k| * C k, fun z b => ?_⟩
  grw [weight, add_sub_cancel_left, Finset.abs_sum_le_sum_abs]
  exact Finset.sum_le_sum fun k _ => by grw [abs_mul, h k z b]

theorem exists_ordAt (l : D ≤ E) : ∃ C, ∀ z : Pt (m + 1), z.base ∈ P.area.set 0 → ordAt z D ≤ ordAt z E + C := by
  choose C p h using fun l : Wall (m + 1) => ((eventually_ge_atTop 1).and (P.exists_abs_le l)).exists
  refine ⟨-(E - D).sum fun l c => c * -Real.logb ℓ (C l), fun z b => ?_⟩
  rw [← sub_eq_add_neg, le_sub_comm, ← map_sub]
  refine Finsupp.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (neg_le_neg ?_) (sub_nonneg.2 (l u))
  obtain e | e := eq_zero_or_pos (u.abs z)
  exacts [by simpa [e] using Real.logb_nonneg one_lt (p u), Real.logb_le_logb_of_le one_lt e (h u z b)]

theorem exists_weight_le (w : D.support ⊆ W) (Q) : ∃ C, ∀ z ∈ P.zone W Q, P.weight v z D ≤ C := by
  obtain ⟨B, b⟩ := P.exists_weight v D
  choose C h using fun l : Wall (m + 1) => (P.exists_abs_le l).exists
  refine ⟨B + D.sum fun l c => |c| * max |Real.logb ℓ (1 / (Q + 1) : ℝ≥0)| |Real.logb ℓ (C l)|, fun z k =>
    (sub_le_iff_le_add.1 (le_of_abs_le (b z (base_mem k)))).trans (add_le_add_right (Finsupp.sum_le_sum fun l i => (le_abs_self _).trans ?_) _)⟩
  refine (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left ((abs_neg _).trans_le (abs_le_max_abs_abs ?_ ?_)) (abs_nonneg _))
  exacts [Real.logb_le_logb_of_le one_lt (by positivity) ((mem_zone.1 k).2.1 l (.inl (w i))), Real.logb_le_logb_of_le one_lt (abs_pos k (w i)) (h l z (base_mem k))]

structure Nice (q Q : ℕ) (W : Finset (Wall (m + 1))) (D : Divisor (m + 1)) (C : ℝ) (e : Bop K) (φ : L.Fun) : Prop where
  cut : L.left e φ = φ
  isSection : φ.IsSection (P.zone W Q) (Q - C)
  le : φ.IsBoundedByPow univ (P.zone W Q) fun z => Leaf.pw (-C - ordAt z D - P.rise q z)

namespace Nice
variable {P}

protected theorem zero : P.Nice (L := L) q Q W D C e 0 := ⟨map_zero _, .zero, .zero⟩

protected theorem sub (h : P.Nice q Q W D C e φ) (k : P.Nice q Q W D C e ψ) : P.Nice q Q W D C e (φ - ψ) := ⟨by rw [map_sub, h.1, k.1], h.2.sub k.2, h.3.sub k.3⟩

protected theorem smul (h : P.Nice q Q W D C e φ) (d : Deep t x) : P.Nice q Q W D (C - t) e (op x • φ) :=
  ⟨by rw [map_smul, h.1], h.2.smul (deep_iff_nnnorm_le_power.1 d.mono), le_smul h.3 d fun _ _ => by linarith⟩

theorem mono {C'} (h : P.Nice q Q W D C e φ) (w : W ⊆ W') (c : C ≤ C') (l : ∀ z : Pt (m + 1), z.base ∈ P.area.set 0 → ordAt z D + C ≤ ordAt z E + C') :
    P.Nice q Q W' E C' e φ :=
  ⟨h.1, h.2.mono (zone_anti w) (by linarith), h.3.mono (by simp) (zone_anti w) fun z m => negPower_le_negPower.2 (by linarith [l z (base_mem m)])⟩

end Nice

theorem thick_pos (a : Ample D) (k) : 0 < Sum.elim (deg D) (1 : Rim → ℝ) k := k.rec a fun _ => one_pos

theorem eventually_pos (q) (W : Finset (Wall (m + 1))) :
    ∀ᶠ X in L.long (P.vertex v) {P.frameCircle q}, ∀ j, ∀ z ∈ X.piece j, z.base ∈ P.disc q ∧ Roots.log z.base ≠ 0 ∧ ∀ l ∈ W, 0 < l.abs z := by
  refine Setting.eventually_generic (p := fun _ z => z.base ∈ P.disc q ∧ Roots.log z.base ≠ 0 ∧ ∀ l ∈ W, 0 < l.abs z) ?_
  simp only [Finset.mem_singleton, forall_eq]
  filter_upwards [(Leaf.Grids.same_base _ P.area.centre).2.2, W.eventually_all.2 fun l _ => Leaf.Vertex.generic_wall _ l.side (v.1⁻¹ • l).form] with z b w
  replace b : z.base ∈ P.disc q := P.mem_set.2 (by simp [b, Rim.size, frameCircle, add_assoc])
  have o := Stokes.log_ne_of_mem b (by positivity)
  refine ⟨b, o, fun l k => ?_⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 (v.1⁻¹ • l).ne_zero
  refine lt_of_lt_of_eq ?_ ((w l k).symm.trans (congrArg _ ((P.vecMul_basis v (v.1⁻¹ • l)).trans (by simp))))
  exact mul_pos (Leaf.Grids.metric_pos _ o _) (Finset.lt_sup_iff.2 ⟨j, by simp, mul_pos (NNReal.rpow_pos (nnnorm_pos.2 n)) (by simp)⟩)

theorem schwarz (two : 2 ≤ m) (a : Ample D) (w : D.support ⊆ W) (C t : ℝ) {η : ℝ} (p : 0 < η) :
    ∀ᶠ q in atTop, ∀ᶠ X in L.long (P.vertex v) {P.frameCircle q}, ∀ Q', ∀ᶠ Q in atTop, ∀ {T e π} (R : X.Jets (P.thick D) T e π) (φ), P.Nice q Q W D C e φ →
      (∀ j, Deep (t - P.weight v (X.point j).2 D) ((R j).read φ)) → φ.IsBoundedByPow univ {z ∈ P.zone W Q' | z.base ∈ P.disc q} fun z => Leaf.pw (t - η - P.weight v z D) := by
  obtain ⟨B, b⟩ := P.exists_weight v D
  have s := P.slack_pos
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos s)).eventually_ge_atTop (t + C + B)] with q big
  filter_upwards [P.eventually_pos v q W, Setting.eventually_into (A := Stokes.shrink P.area 1) (β := .single (P.frameCircle q) (1 + P.slack / 2)) (d := P.thick D) two one_pos
    (by simp [Leaf.Annulus.Holds, Stokes.shrink, P.holes, Rim.size, frameCircle]; linarith) (hasPoles w) a.nonneg (fun c k => .inl (Finsupp.support_single_subset k))
    (fun k => mul_pos (by positivity) (thick_pos a k)) (by simpa [Leaf.sides, thick, s, -Fin.forall_fin_two] using fun k => by nlinarith [a k]) p] with X pos h Q'
  obtain ⟨Y, θ, i, h⟩ := h _ (by simpa using P.inner W Q') (Leaf.pw (-(t + C + B)))
  obtain ⟨r, er⟩ : ∃ r : ℝ, r = (P.frameCircle q).depth * (1 + P.slack / 2) - t := ⟨_, rfl⟩
  filter_upwards [eventually_zone (by simpa using i), tendsto_natCast_atTop_atTop.eventually_ge_atTop (θ + C - r)] with Q y l T e π R φ n d
  have k := le_smul n.le (.power r) fun _ _ => le_rfl
  replace h := h R _ (n.smul (.power r)).cut ((n.smul (.power r)).isSection.mono y (by linarith)) (k.mono (by simp) y fun z m => by
      rw [bound_zone v (y m) w, ← pw_add, negPower_le_negPower]; nlinarith [(abs_le.1 (b z (base_mem (y m)))).1, P.rise_nonneg q z])
    (k.mono (by simp) (fun _ m => y m.1) fun z m => by
      have : ¬Leaf.pw ((P.frameCircle q).depth - P.rise q z) ≤ Leaf.pw (P.area.depth + (1 + 1)) := fun l =>
        m.2 (by simpa using P.mem_set.2 ((le_max_left _ _).trans ((P.size_eq q z).trans_le l)))
      rw [negPower_le_negPower, depth_circle_eq_add] at this
      rw [bound_zone v (y m.1) w, negPower_le_negPower]; nlinarith [(abs_le.1 (b z (base_mem (y m.1)))).1])
    fun j => by
      obtain ⟨x, y, z⟩ := pos j _ (X.point_mem j).2
      rw [bound_eq v y fun l k => z l (w k), P.rise_eq x, map_smul, ← deep_iff_nnnorm_le_power]; exact (d j).mul (.power r)
  simpa [smul_smul, ← op_mul] using le_smul (g := fun z => t - η - P.weight v z D) (f := fun z => r + t - η - P.weight v z D)
    (h.mono (V := {z ∈ P.zone W Q' | z.base ∈ P.disc q}) (Z' := univ) (by simp) (fun _ => And.left) fun z m => by
      rw [bound_zone v m.1 w, P.rise_eq m.2, ← pw_add, negPower_le_negPower]; linarith) (.power_inv r) fun _ _ => by linarith

theorem rank_orth {α : Type} [Fintype α] {p : α → Bop K} (o : Bop.Orth p) : (∑ j, p j).rank = ∑ j, (p j).rank := by
  simpa [o.proj_sum.len, (o.proj _).len] using o.len_sum (fun j => (o.proj j).idem) (fun j => (o.proj j).idem) 1

theorem orth_sub {α : Type} [Fintype α] {π p : α → Bop K} (o : Bop.Orth π) (h : ∀ j, IsProj (p j)) (a : ∀ j, π j * p j = p j) (b : ∀ j, p j * π j = p j) :
    Bop.Orth p ∧ (∑ j, π j) * ∑ j, p j = ∑ j, p j ∧ (∑ j, p j) * ∑ j, π j = ∑ j, p j ∧
      ∀ {f : α → Bop K}, (∀ j, π j * f j = f j) → (∑ j, p j) * ∑ j, f j = ∑ j, p j * f j := by
  have u (i j) (n : i ≠ j) : p i * π j = 0 := by rw [← b, mul_assoc, o.mul n, mul_zero]
  have S {f : α → Bop K} (h : ∀ j, π j * f j = f j) : (∑ j, p j) * ∑ j, f j = ∑ j, p j * f j := by
    rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ => Fintype.sum_eq_single i fun j n => by rw [← h j, ← mul_assoc, u i j n.symm, zero_mul]
  exact ⟨⟨h, fun i j n => by dsimp only; rw [← a j, ← mul_assoc, u i j n, zero_mul]⟩, by simpa [a] using o.sum_mul_sum 1 p, by simp [S fun j => (o.proj j).idem, b], S⟩

theorem thin_mem (a : Ample D) (b : Ample E) (k) : ((1 - P.slack) • Sum.elim (deg D ⊓ deg E) 1 : Side → ℝ) k ∈ Ioo 0 (P.thick E k) ∧
    ((1 - P.slack) • Sum.elim (deg D ⊓ deg E) 1 : Side → ℝ) k < Sum.elim (deg D) 1 k := by
  have s := P.slack_pos
  have l := sub_pos.2 P.margin_lt_one
  have h {x y : ℝ} (p : 0 < min x y) : (1 - P.slack) * min x y ∈ Ioo 0 ((1 + P.slack) * y) ∧ (1 - P.slack) * min x y < x :=
    ⟨⟨mul_pos l p, by nlinarith [min_le_right x y]⟩, by nlinarith [min_le_left x y]⟩
  obtain k | k := k
  exacts [h (lt_min (a k) (b k)), by simpa [thick] using h (x := 1) (y := 1)]

theorem onto (two : 2 ≤ m) (a : Ample D) (b : Ample E) (q) : ∀ᶠ X in L.long (P.vertex v) {P.frameCircle q}, ∀ {T e π} (R : X.Jets (P.thick E) T e π), Bop.Orth π →
    ∀ Q : ℕ, ∀ δ > 0, ∃ (φ : L.Fun) (p : Bop K), IsProj p ∧ (∑ j, π j) * p = p ∧ p * ∑ j, π j = p ∧
      p.rank * (P.frameCircle q).volume m (P.thick E) = (∑ j, π j).rank * (P.frameCircle q).volume m ((1 - P.slack) • Sum.elim (deg D ⊓ deg E) 1) ∧
      L.left e φ = φ ∧ φ.IsSection (P.zone D.support Q) Q ∧ φ.IsBoundedByPow univ (P.zone D.support Q) (fun z => Leaf.pw (-P.slack - P.weight v z D - P.rise q z)) ∧
      ∀ i, (p * ∑ j, (R j).read φ - p * (power K (-P.weight v (X.point i).2 D)).1).rank ≤ δ := by
  have s := P.slack_pos
  obtain ⟨H, c⟩ := L.eventually_bound (v := P.vertex v) (V := {P.frameCircle q}) D (.single (P.frameCircle q) 1)
  filter_upwards [c, P.eventually_pos v q D.support, L.eventually_onto (v := P.vertex v) (V := {P.frameCircle q}) (D := D) (A := P.area)
    (β := .single (P.frameCircle q) 1) (d := P.thick E)
    (d' := (1 - P.slack) • Sum.elim (deg D ⊓ deg E) 1) two one_pos (by simp [Leaf.Annulus.Holds, P.holes, Rim.size, frameCircle]; linarith) (hasPoles le_rfl)
    (fun c n => (n.not_ge (Finsupp.single_nonneg.2 zero_le_one c)).elim)
    (fun k => (P.thin_mem a b k).1) (fun k i => (P.thin_mem a b k).2.trans_eq (by cases k; exacts [rfl, by simp [show ‹Rim› = P.frameCircle q by simpa [Leaf.sides] using i]]))
    s] with X c pos h T e π R o Q δ d
  obtain ⟨p, k, h⟩ := h R o
  obtain ⟨ε, d, small⟩ := exists_pos_mul_lt d (Fintype.card X.J)
  obtain ⟨φ, x, y, z, h⟩ := h _ (P.inner _ Q) (Q + (P.frameCircle q).depth) ε d
  obtain ⟨O, A, B, S⟩ := orth_sub o (k · |>.1) (k · |>.2.1) (k · |>.2.2.1)
  have rim (j) : X.rim j = P.frameCircle q := Finset.mem_singleton.1 (X.node j).1.2
  simp only [rim] at c k
  replace c (j) := c j _ (X.point_mem j).2
  have w (j) : -P.weight v (X.point j).2 D = H (P.frameCircle q) - (P.frameCircle q).depth := by
    obtain ⟨x, y, z⟩ := pos j _ (X.point_mem j).2
    linarith [Leaf.pw_strictAnti.injective ((bound_eq v y z q 1).symm.trans (c j)), P.rise_eq x]
  obtain ⟨f, ef⟩ : ∃ f, f = (power K (H (P.frameCircle q)))⁻¹.1 * (power K (H (P.frameCircle q) - (P.frameCircle q).depth)).1 := ⟨_, rfl⟩
  have F : Deep (-(P.frameCircle q).depth) f := ef ▸ (Deep.power_inv _).mul (.power _)
  refine ⟨op f • φ, _, O.proj_sum, A, B, ?_, by rw [map_smul, x],
    y.smul (deep_iff_nnnorm_le_power.1 F.mono), le_smul (f := fun z => (P.frameCircle q).depth - P.slack - P.weight v z D - P.rise q z)
      (z.mono (by simp) le_rfl fun z m => by rw [bound_zone v m le_rfl, ← pw_add, negPower_le_negPower]; linarith) F fun _ _ => by linarith, fun i => ?_⟩
  · rw [rank_orth O, rank_orth o, Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => (k j).2.2.2
  rw [w, S fun j => (R j).mul_read _, Finset.sum_mul, ← Finset.sum_sub_distrib]
  grw [Bop.rank_sum_le, Finset.sum_le_card_nsmul _ _ ε fun j _ => ?_]
  · simpa using small.le
  have := (Bop.rank_mul_le_left _ f).trans (h j _ (c j))
  rw [power_comm _ (p j)] at this
  simpa only [sub_mul, mul_assoc, ef, map_smul, op_smul_eq_mul, Units.mul_inv_cancel_left] using this

end Outline
end SteinbergForms.Filling.Limit
