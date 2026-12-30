import Gln.GaussianModel.RankTwo.Congruence.Fibre.Orders
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Main
import Gln.GaussianModel.RankTwo.Leaf.Heights.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points ValuedField Filter Topology Leaf Leaf.Column

theorem exists_slow {β : Type*} [Nonempty β] {p : ℕ → ℝ → β → Prop} (mono : ∀ k b, Monotone (p k · b)) (h : ∀ η > 0, ∀ᶠ k in atTop, ∃ b, p k η b) :
    ∃ f : ℕ → β, ∀ η > 0, ∀ᶠ k in atTop, p k η (f k) := by
  classical
  let N (k) := Nat.findGreatest (fun n => ∃ b, p k (1 / (n + 1)) b) k
  refine ⟨fun k => Classical.epsilon (p k (1 / (N k + 1))), fun η e => ?_⟩
  obtain ⟨n, l⟩ := exists_nat_one_div_lt e
  filter_upwards [h (1 / (n + 1)) (by positivity), eventually_ge_atTop n] with k h i
  exact mono _ _ ((Nat.one_div_le_one_div (Nat.le_findGreatest i h)).trans l.le)
    (Classical.epsilon_spec (Nat.findGreatest_spec (P := fun n : ℕ => ∃ b, p k (1 / (n + 1)) b) i h))

theorem exists_lift_len {K : Lin} [Tensor K] [ValuedField K] {M N : K.Mod Unit} {Z Z' : K.Res.Sub Unit} (φ : K.Map Unit Unit) (m : M ≤ ball 0)
    (i : Z' ≤ fib M) (l : Z' ≤ Z) : ∃ X : K.Sub Unit, red X = Z ∧ len (φ.act (lat X)) (N ⊔ φ.act (ball 1)) ≤ len (φ.act M) (N ⊔ φ.act (ball 1)) + exc Z Z' := by
  obtain ⟨X', j, rfl⟩ := ValuedField.exists_lift i
  obtain ⟨X, le, -, rfl⟩ := exists_lift_ge (lat_le_ball X') l (by simp)
  have a : φ.act (ball 0) ≲ φ.act (ball 1) := Within.act (by within) φ
  have b : φ.act M ≲ φ.act (ball 1) := Within.act (by within) φ
  have c : len (lat X) (M ⊔ ball 1) ≤ exc (red X) (red X') := by
    simpa [excess_of_ge₂ l, excess_of_ge₂ le, inf_comm (ball 0), ← lat.eq_1, len_of_le (le_sup_of_le_left j)] using
      Tube.len_inf_sub_le (M := ball 0) (Z := M ⊔ ball 1) X X' zero_le_one (by simp) (by within)
  have d := len_triangle (φ.act (lat X)) (φ.act (M ⊔ ball 1)) (N ⊔ φ.act (ball 1)) (Within.act (by within) φ) (by rw [ValuedField.act_sup]; within)
  grw [ValuedField.len_act_le (a := φ) (lat X) (M ⊔ ball 1), ValuedField.act_sup, len_sup_of_le le_sup_right] at d
  exact ⟨X, rfl, by linarith⟩

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ : Far W} {𝓜 : Integers.Model S Y Φ} {φ} {𝒦 : Kinds φ} {y} {c η : ℝ}

namespace Leads
variable (B : Leads 𝓜 𝒦 y)

abbrev share (k : ℕ) (Z : 𝓜.E.Sub Unit) : ℝ := Φ.gauss.share (red <| B.A k ·) (𝓜.up Z)

def Flat (k : ℕ) (η : ℝ) (Z : 𝓜.E.Sub Unit) : Prop :=
  letI κ := 𝒦.n k ^ 2 * (𝒦.r k ^ 2 * (y k).1.κ); (1 - η) * (κ * (y k).1.rank) ≤ Φ.gauss.hull κ (𝓜.up Z) (red <| B.A k ·)

include B in
theorem pos (k) : 0 < 𝒦.n k ∧ 0 < 𝒦.r k ∧ 0 < (y k).1.κ ∧ 0 < (y k).1.rank :=
  ⟨by linarith [(𝒦.n_mem k).1], by linarith [𝒦.one_le k], (B.valid k).κ_pos, (B.valid k).rank_pos⟩

variable {B} in
theorem Flat.le_share {k Z} (h : B.Flat k η Z) : (1 - η) * (y k).1.rank ≤ B.share k Z := by
  have ⟨_, _, _, _⟩ := B.pos k
  exact le_of_mul_le_mul_left (a := 𝒦.n k ^ 2 * (𝒦.r k ^ 2 * (y k).1.κ)) (by linarith [h.trans (Weight.hull_le_mul ..)]) (by positivity)

theorem flat_reference (e : 0 < η) : ∀ᶠ k in atTop, B.Flat k η (B.leads k 1) := (B.le_hull 1 (η / 4) (by positivity)).mono fun k h => by
  have ⟨_, _, _, _⟩ := B.pos k
  have : 1 / 4 ≤ 𝒦.n k ^ 2 := by nlinarith [(𝒦.n_mem k).1]
  exact le_trans (by simp; linear_combination η * (𝒦.r k ^ 2 * (y k).1.κ * (y k).1.rank) * this) h

include B in
theorem eventually_unit (e : 0 < η) : ∀ᶠ k in atTop, 2 ≤ η * (𝒦.r k ^ 2 * (y k).1.κ) :=
  ((((tendsto_pow_atTop two_ne_zero).comp 𝒦.tendsto_r).atTop_mul_atTop₀ B.tendsto_κ).const_mul_atTop e).eventually_ge_atTop 2

structure IsCore (c : ℝ) (k : ℕ) (Z : 𝓜.E.Sub Unit) : Prop where
  le : Z ≤ B.leads k 0
  off : On 𝓜.line.sitesᶜ Z
  rk_le : rk Z + 2 * (y k).1.rank ≤ (1 - 3 * c ^ 2) * (𝒦.r k ^ 2 * (y k).1.κ * (y k).1.rank)

theorem exists_cores (sq : ∫ Λ, φ Λ ^ 2 = c ^ 2) (small : 4 * c ^ 2 ≤ 1) :
    ∃ Z : ℕ → _, ∀ η > 0, ∀ᶠ k in atTop, B.IsCore c k (Z k) ∧ B.Flat k (4 * c ^ 2 + η) (Z k) := by
  refine exists_slow (p := fun k η Z => B.IsCore c k Z ∧ B.Flat k (4 * c ^ 2 + η) Z)
    (fun k Z a b l h => ⟨h.1, le_trans (by have ⟨_, _, _, _⟩ := B.pos k; gcongr) h.2⟩) fun η e => ?_
  obtain ⟨ζ, z0, z1, z2⟩ : ∃ ζ > 0, ζ ≤ 1 / 4 ∧ ζ ≤ η / 32 := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  filter_upwards [B.has, B.le_hull 0 ζ z0, B.dim_le ζ⁻¹ (by positivity) ζ z0, B.eventually_unit z0] with k has low dim big
  have ⟨_, _, _, r0⟩ := B.pos k
  have ⟨n0, n1⟩ : 1 / 4 ≤ 𝒦.n k ^ 2 ∧ 𝒦.n k ^ 2 ≤ 1 := by constructor <;> nlinarith [(𝒦.n_mem k).1, (𝒦.n_mem k).2]
  obtain ⟨u, eq⟩ : ∃ u, 𝒦.r k ^ 2 * (y k).1.κ * (y k).1.rank = u := ⟨_, rfl⟩
  have u0 : 0 < u := eq ▸ by positivity
  simp only [eq, sq, Matrix.cons_val_zero] at low dim
  obtain ⟨Z, i, o, rank, hull⟩ := exists_core has.1 (v := (1 - 3 * c ^ 2 - ζ) * u) (κ := 𝒦.n k ^ 2 * (𝒦.r k ^ 2 * (y k).1.κ)) (D := (𝒦.n k ^ 2 + 2 * ζ) * u)
    (B.off k 0) (mul_nonneg (by linarith) u0.le) (by positivity) z0 (mul_pos z0 u0)
    (by grw [mul_le_of_le_one_left (by positivity) n1, dim]; linarith)
  refine ⟨Z, ⟨i, o, by subst eq; linear_combination rank + (y k).1.rank * big⟩, ?_⟩
  have a : max ((𝒦.n k ^ 2 + 2 * ζ) * u - (1 - 3 * c ^ 2 - ζ) * u) 0 ≤ ((4 * 𝒦.n k ^ 2 - 1) * c ^ 2 + 3 * ζ) * u :=
    max_le (by rw [← sub_mul]; gcongr ?_ * u; nlinarith) (mul_nonneg (by nlinarith [sq_nonneg c]) u0.le)
  have b : ζ * (𝒦.n k ^ 2 + 2 * ζ) + 5 * ζ ≤ η * 𝒦.n k ^ 2 := by nlinarith
  rw [Flat, mul_assoc _ _ (y k).1.rank, eq]; linear_combination low + hull + a + u * b

variable (c) in
def Made (Z : ℕ → 𝓜.E.Sub Unit) (sys : ℕ → Bool → 𝓜.E.Sub Unit) (t : ℕ → ℝ) : Prop := ∀ᶠ k in atTop, B.IsCore c k (Z k) ∧
  ∃ p : Pair 𝓜.line.sites (B.share k) (y k).1.rank ((y k).1.rank / 𝒦.r k ^ 2) (B.leads k) (Z k), p.sys = sys k ∧ p.factor = t k

theorem hasLim : ∀ᶠ k in atTop, HasLim (red <| B.A k ·) := B.has.mono fun k h => .of_on (B.X k).countable fun z => red.on (𝓜.on_kernel h.1 z)

namespace Made
variable {B} {Z sys t} (h : B.Made c Z sys t)
include h

theorem absorb : B.AbsorbsRowProducts sys := fun t {η Λ} e l => by
  obtain ⟨γ, g, all⟩ := B.hull_le t (half_pos e) l
  refine ⟨γ, g, fun a ha b hb => (all a ha b hb).mono fun q all s s0 s1 => ?_⟩
  have a0 := (inv_pos.2 g).trans_le ha
  have b0 := (inv_pos.2 g).trans_le hb
  replace all := all s s0 s1
  generalize Descent.blocksOf q 0 a + s = s at *
  filter_upwards [all, h.prod_inl _, B.hasLim.prod_inl _, (B.eventually_unit (η := η / 2 * (a * b) / 2 ^ s.card) (by positivity)).prod_inl _]
  rintro ⟨k, x⟩ all ⟨core, p, eq, -⟩ _ big j
  have ⟨_, _, _, _⟩ := B.pos k
  have size (v) : (Descent.plain (K := Φ.K.Res) (P := Φ.Pt) v s).size ≤ 1 := rk_le_one _
  dsimp only at *
  grw [← eq, ((Samp.isSub_sampled_of_le (𝓜.up.mono (p.le_sys j))).mul_right _).hull_le_add,
    ((Samp.isSub_sampled_of_le (𝓜.up.mono (show cond j (Z k) (B.leads k 1) ≤ B.leads k (cond j 0 1) by cases j <;> simp [core.le]))).mul_right _).hull_le, all]
  simp only [Samp.size_mul, Samp.size_sampled, Emb.rk_eq, ← sub_mul]
  grw [p.rk_sys j, size]
  · linear_combination (y k).1.rank * big
  · exact rk_nonneg _

theorem typed (type : Descent.IsType φ) (slow : Tendsto (fun k => 𝒦.C k / 𝒦.r k) atTop (𝓝 0)) (A : ℝ) (e : 0 < η) :
    ∀ᶠ k in atTop, ∀ (x : 𝓜.good) (T : Setting (𝓜.reduction x).K 𝓜.leaf), T.V = (𝓜.reduction x).place → T.O.Linked → 0 ≤ T.ρ →
      𝒦.r k ^ 2 ≤ A * T.V.p → ∃ ν o, Tame ν ∧ T.Sized (B.X k) (y k).1.rank ν ∧
        T.Typed (B.X k) (y k).1.rank (fun g => o g - t k * 𝒦.r k * φ g) η (lat (T.V.emb (𝓜.down (sys k true)))) ∧
        T.Typed (B.X k) (y k).1.rank o η (lat (T.V.emb (𝓜.down (sys k false)))) ∧ Rows.mean T.𝒰 ν - Rows.mean T.𝒰 o ≤ 𝒦.n k + η := by
  filter_upwards [h, B.has, B.degree, B.orders (η / 2) (by positivity), B.generates (η / 8) (by positivity),
    (slow.const_mul (1 + 2 * A)).eventually_le_const (u := η / 8) (by simpa), 𝒦.tendsto_r.inv_tendsto_atTop.eventually_le_const (half_pos e)]
  rintro k ⟨-, p, eq, eq'⟩ ⟨has, rank⟩ deg ⟨m, ⟨m0, m1⟩, orders⟩ gen small (inv : (𝒦.r k)⁻¹ ≤ _) x T place link ρ0 large
  have ⟨_, _, _, r0⟩ := B.pos k
  have c4 := 𝒦.le_C k
  have b1 : 1 ≤ 𝒦.C k * 𝒦.r k := by nlinarith [𝒦.one_le k]
  have p0 := T.V.prime.pos
  have alg := (𝓜.reduction x).algebraic has (rank ▸ r0) deg.1 deg.2.1 1 one_pos
  rw [← place, rank] at alg
  rw [← eq, ← eq', ← sub_sub_cancel (𝒦.C k * 𝒦.r k) (𝒦.n k)]
  refine p.types has orders type (fun Λ => ?_) link rank r0 (by linarith) (by linarith) (by linarith)
    (fun r => Place.eventually_loss_le T.S link T.le ρ0 r0 r alg T.inside) ?_
  · grw [abs_mul, 𝒦.near, abs_of_pos ‹_›, ← inv]; field_simp; rfl
  have : 2 * (y k).1.rank / T.V.p ≤ 2 * A * (y k).1.rank / 𝒦.r k ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have a0 : 0 ≤ A := nonneg_of_mul_nonneg_left (large.trans' (by positivity)) (by positivity)
  calc _ ≤ (m + 1) * ((η / 8 / (𝒦.C k * 𝒦.r k) + (1 + 2 * A) / 𝒦.r k ^ 2) * (y k).1.rank) :=
        mul_le_mul_of_nonneg_left (by linear_combination gen + this) (by linarith)
    _ ≤ 4 * (𝒦.C k * 𝒦.r k) * ((η / 8 / (𝒦.C k * 𝒦.r k) + (1 + 2 * A) / 𝒦.r k ^ 2) * (y k).1.rank) := by gcongr; linarith
    _ = (η / 2 + 4 * ((1 + 2 * A) * (𝒦.C k / 𝒦.r k))) * (y k).1.rank := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

end Made

include B in
theorem pairs (type : Descent.IsType φ) (sq : ∫ Λ, φ Λ ^ 2 = c ^ 2) (c0 : 0 < c) (small : 4 * c ^ 2 ≤ 1)
    (slow : Tendsto (fun k => 𝒦.C k / 𝒦.r k) atTop (𝓝 0)) : Nonempty (Pairs 𝓜 𝒦 y c) := by
  obtain ⟨Z, core⟩ := B.exists_cores sq small
  obtain ⟨x, made⟩ : ∃ x : ℕ → _ × ℝ, B.Made c Z (fun k => (x k).1) fun k => (x k).2 := by
    refine Eventually.choice (r := fun k (x : _ × ℝ) => _ ∧ ∃ p : Pair _ (B.share k) _ _ _ (Z k), p.sys = x.1 ∧ p.factor = x.2) ?_
    filter_upwards [core 1 one_pos, B.has, B.hasLim] with k ⟨z, _⟩ ⟨h, r⟩ _
    have ⟨_, _, _, _⟩ := B.pos k
    have ⟨p⟩ := (Integers.Leaves.uniform h).exists_pair (ε := (y k).1.rank / 𝒦.r k ^ 2) (B.off k) z.off z.le ((𝓜.rank h).trans r) (by positivity)
    exact ⟨(_, _), z, p, rfl, rfl⟩
  have near : ∀ᶠ k in atTop, ∃ X : {X : Φ.K.Sub Unit // red X = 𝓜.up ((x k).1 true)},
      len ((B.basis k).act (lat X.1)) ((y k).2 ⊔ (B.basis k).act (ball 1)) ≤ (y k).1.κ * (y k).1.rank := by
    filter_upwards [made, B.near, B.tendsto_κ.eventually_ge_atTop 4] with k ⟨z, p, eq, _⟩ ⟨M, i, e, l⟩ big
    obtain ⟨X, r, h⟩ := exists_lift_len (N := (y k).2) (B.basis k) i (e ▸ 𝓜.up.mono z.le) (𝓜.up.mono (p.le_sys true))
    exact ⟨⟨X, by rw [r, eq]⟩, by grw [h, Emb.excess_hom_eq, Pair.sys, p.excessPartLe true]; nlinarith [(B.pos k).2.2.2]⟩
  have (k : ℕ) : Nonempty {X // ValuedField.red X = 𝓜.up ((x k).1 true)} :=
    let ⟨X, _, e⟩ := ValuedField.exists_lift (Y := ball 0) (by simp); ⟨X, e⟩
  obtain ⟨X, near⟩ := Filter.skolem.1 near
  refine ⟨{
    toBases := B.toBases, Z k := (x k).1, lift k := (X k).1, factor k := (x k).2, red_lift k := (X k).2, near
    rk_le := made.mono fun k ⟨z, p, eq, _⟩ => by have := p.rk_sys true; simp only [eq, Bool.cond_true] at this; linarith [z.rk_le]
    le_hull b η e := ?_, factor_mem := ?_, typed A _ := made.typed type slow A, hull_le := made.absorb }⟩
  · filter_upwards [made, core η e, B.flat_reference e] with k ⟨_, p, eq, _⟩ ⟨_, flat⟩ ref
    refine le_trans ?_ (Weight.hull_mono_left _ _ le_rfl (𝓜.up.mono ((p.le_sys b).trans (congrFun eq b).le)))
    cases b; exacts [by simpa [Flat] using ref, flat]
  · filter_upwards [made, core (c ^ 2 / 2) (by positivity), B.flat_reference (η := c ^ 2 / 2) (by positivity)] with k ⟨_, p, _, eq⟩ ⟨_, flat⟩ ref
    have r0 := (B.pos k).2.2.2
    have := p.factor_mem r0 (fun _ _ l => Weight.share_le_share _ _ (𝓜.up.mono l)) fun _ => Weight.share_nonneg ..
    refine Set.Icc_subset_Icc_left ?_ ((show p.factor = (x k).2 from eq) ▸ this)
    rw [le_sub_iff_add_le, le_div_iff₀ r0]; linarith [flat.le_share, ref.le_share]

end Leads

theorem HasLeads.hasPairs {𝓢 : Component.Surface Φ.K Φ.Pt} {𝓕 : Heights.Complete.Frames 𝓢} (h : HasLeads S Y 𝓕) (f : Lattices.Form) : HasPairs S Y 𝓕 f := by
  obtain ⟨g, t, h⟩ := h
  obtain ⟨C, lip⟩ := f.lipschitz
  refine ⟨fun r => min (g r) √r, tendsto_inf_atTop _ t Real.tendsto_sqrt_atTop, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_half_pos, nhdsWithin_le_nhds ((continuous_mul_const C).tendsto 0 |>.eventually_le_const (u := 1 / 4) (by simp))]
  rintro c ⟨c0, c1⟩ small 𝒦 𝒴 slow mem
  have bound (Λ) : |-c * f.f Λ| ≤ 1 / 4 := by grw [abs_mul, abs_neg, abs_of_pos c0, lip.abs_le]; exact small
  have type : Descent.IsType fun Λ => -c * f.f Λ := ⟨by fun_prop, ⟨_, bound⟩, by rw [MeasureTheory.integral_const_mul, f.mean, mul_zero]⟩
  obtain ⟨y, m, 𝓜, ⟨B⟩⟩ := h _ type bound 𝒦 𝒴 (slow.C_le.mono fun _ l => (le_min_iff.1 l).1) mem
  refine ⟨y, m, 𝓜, B.pairs type (by simp [mul_pow, MeasureTheory.integral_const_mul, f.mean_sq]) c0 (by nlinarith) ?_⟩
  refine squeeze_zero' (.of_forall fun k => by positivity [𝒦.le_C k, 𝒦.one_le k]) (slow.C_le.mono fun k l => ?_)
    (Real.tendsto_sqrt_atTop.comp 𝒦.tendsto_r).inv_tendsto_atTop
  have := 𝒦.one_le k
  grw [l, min_le_right, Real.sqrt_div_self]; rfl

end RankTwoForms.Congruence.Fibre
