import Gln.GaussianModel.FormsAsCovers.Period.Divisors.AlmostFlatDivisor
import Gln.GaussianModel.FormsAsCovers.Period.PeriodFunction
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

namespace FormsAsCovers.Period

open GaussianFoundations FormsAsCovers.Tests Filter Topology MeasureTheory Space Tests.Sheaves
open GaussianFoundations.Ideles (Place)

variable {F P ι : Type} [Field F] [NumberField F] {Z : Flow} {B : Boxes F Z ι} {Y : Space P} {𝒯 : AddSubmonoid (Z → ℝ)} {φ ψ : Z → ℝ}
  {S : Finset (Place F)} {A : Set ι} {r : ℝ}

variable (B Y 𝒯) in
structure Base where
  fast : P → ℝ
  fibre : ι → P → ℝ
  fibre_nonneg (J) : 0 ≤ fibre J
  fibre_class (J) (n : ℕ) : Y.Dominates fast (n • (fibre J - fast))
  (z z' : Place F → P → ℝ)
  legs_div (𝔭) : z 𝔭 ∈ Y.Div ∧ z' 𝔭 ∈ Y.Div
  legs_nonneg (𝔭) : 0 ≤ z 𝔭 ∧ 0 ≤ z' 𝔭
  fibre_le (J) : Below (fibre J) (z (B.prime J))
  flat_fibre (𝔭 J) : Y.FlatOn {p | 0 < (z 𝔭 ⊓ z' 𝔭) p} (fibre J)
  thetas : Submodule ℝ (Z → ℝ)
  order : P → (Z → ℝ) →ₗ[ℝ] ℝ
  order_nonneg {θ : Z → ℝ} : θ ∈ thetas → 0 ≤ θ → ∀ p, 0 ≤ order p θ
  theta : (Z → ℝ) → P → ℝ
  theta_div {θ : Z → ℝ} : θ ∈ thetas → 0 ≤ θ → theta θ ∈ Y.Div ∧ 0 ≤ theta θ ∧ ∀ 𝔭 p, 0 < z 𝔭 p → theta θ p = order p θ
  order_meet (𝔭) {θ : Z → ℝ} : θ ∈ thetas → 0 ≤ θ → Below (z 𝔭 ⊓ (order · θ)) (z 𝔭 ⊓ z' 𝔭)
  flat (𝔭) {θ : Z → ℝ} : θ ∈ thetas → Y.FlatOn {p | 0 < (z 𝔭 ⊓ z' 𝔭) p} (order · θ)
  slack : ℕ → Z → ℝ
  slack_mem (n) : slack n ∈ thetas ∧ 0 ≤ slack n
  near {ψ : Z → ℝ} : ψ ∈ 𝒯 → ∀ᶠ n in atTop, ∃ θ ∈ thetas, ψ ≤ θ ∧ θ ≤ ψ + slack n
  band : (Z → ℝ) → P → ℝ
  band_mem_div {ψ : Z → ℝ} : ψ ∈ 𝒯 → band ψ ∈ Y.Div
  bandFunctionNonneg {ψ : Z → ℝ} : ψ ∈ 𝒯 → 0 ≤ band ψ
  band_le {ψ θ : Z → ℝ} : ψ ∈ 𝒯 → θ ∈ thetas → ψ ≤ θ → ∀ 𝔭 p, 0 < z 𝔭 p → band ψ p ≤ order p θ
  leBandFunction (J) {ψ : Z → ℝ} : ψ ∈ 𝒯 → ∀ᶠ n in atTop, ∀ ⦃θ⦄, θ ∈ thetas → θ + slack n ≤ ψ →
    ∃ k ≥ (0 : ℝ), ∀ p, 0 < fibre J p → order p θ ≤ band ψ p + k * (z (B.prime J) ⊓ z' (B.prime J)) p
  divides {J} {φ ψ θ θ' : Z → ℝ} : φ ∈ 𝒯 → ψ ∈ 𝒯 → B.Divides J φ ψ → θ ∈ thetas → θ' ∈ thetas → θ ≤ φ → ψ ≤ θ' →
    ∃ c > (0 : ℝ), ∀ p, min (c * fibre J p) (order p θ) ≤ order p θ'

theorem Boxes.exists_enough (B : Boxes F Z ι) (S) (𝒯 : AddSubmonoid (Z → ℝ)) [Countable 𝒯] :
    ∃ A : Set ι, A.Countable ∧ (∀ J ∈ A, B.prime J ∉ S) ∧ B.Enough S A 𝒯 := by
  choose J e d using fun x : {x : Place F × Finset (𝒯 × 𝒯) // x.1 ∉ S ∧ ∃ J, B.prime J = x.1 ∧ ∀ y ∈ x.2, B.Divides J y.1 y.2} => x.2.2
  exact ⟨_, Set.countable_range J, Set.forall_mem_range.2 fun x => e x ▸ x.2.1, fun J I n h => ⟨_, ⟨⟨(_, I), n, J, rfl, h⟩, rfl⟩, e _, d ⟨(_, I), _⟩⟩⟩

theorem IsDenseProfileMonoid.exists_wide (h : IsDenseProfileMonoid 𝒯) {K : Set Z} (k : IsCompact K) : ∃ ψ ∈ 𝒯, ∀ σ ∈ K, 1 ≤ ψ σ := by
  obtain ⟨f, o, -, c, m⟩ := exists_continuous_one_zero_of_isCompact k isClosed_empty (Set.disjoint_empty _)
  obtain ⟨ψ, n, u⟩ := h.exists_under (Profile.smul ⟨fun σ => (m σ).1, f.continuous, c⟩ zero_le_two) one_pos
  exact ⟨ψ, n, fun σ k => by have := (u σ).2; simp [o k] at this; linarith⟩

namespace Base

variable (D : Base B Y 𝒯)

def special (𝔭 : Place F) : P → ℝ := D.z 𝔭 ⊓ D.z' 𝔭

theorem special_div (𝔭) : D.special 𝔭 ∈ Y.Div := inf_div (D.legs_div 𝔭).1 (D.legs_div 𝔭).2

theorem below_inf (J) {U : P → ℝ} (u : 0 ≤ U) : Below (D.fibre J ⊓ U) (D.z (B.prime J) ⊓ U) := by
  obtain ⟨c, _, l⟩ := D.fibre_le J
  refine ⟨c + 1, by positivity, fun p => (abs_of_nonneg (le_min (D.fibre_nonneg J p) (u p))).trans_le ?_⟩
  have : 0 ≤ D.z (B.prime J) p ∧ 0 ≤ U p := ⟨(D.legs_nonneg _).1 p, u p⟩
  rw [Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min (by linarith [le_of_abs_le (l p)]) (by nlinarith)

abbrev box (T : Tests.Sheaves P) (M : T.Ob) (J : ι) (ψ : Z → ℝ) : T.Ob := T.cone (D.band ψ) (T.cone (D.fibre J) M)

theorem dominates (J) : Y.Dominates (2 • D.fast) (D.fibre J) := by
  have h := D.fibre_class J 1
  constructor
  · convert add_mem h.1 (nsmul_mem h.convex 2) using 1; abel
  · convert h.2 using 1; abel

theorem fibre_div (J) : D.fibre J ∈ Y.Div := (D.dominates J).div

theorem same_degree (J) : ∀ᶠ T in Y.rich, ∀ ⦃Q a χ M⦄, T.IsThick Q → T.IsTest Q a χ → Q M → χ (T.cone (D.fibre J) M) = χ M - χ (T.twist (-D.fast) M) := by
  filter_upwards [eventually_nef (D.fibre_class J 0).convex, eventually_div (D.fibre_div J),
    eventually_countable_forall.2 fun n => (D.fibre_class J n).eventually] with T x j dom Q a χ M q t m
  have d := sub_mem j (T.mem_div x)
  have e : T.Eff _ := ⟨j, D.fibre_nonneg J⟩
  obtain ⟨R, l, k⟩ := T.exists_dom (T.mem_div x)
  have := test_twist q d (fun M _ => ⟨_, fun n => smul_neg n (D.fibre J - D.fast) ▸ (dom n R k.2).neg.mass_le l M⟩) t (q.twist (-D.fast) m)
  rw [← T.twist_add (neg_mem d) (neg_mem (T.mem_div x)), ← neg_add, sub_add_cancel] at this
  linarith [t.1 (T.ext_cone e M) (q.twist _ m) m (q.cone e m)]

def IsThick (T : Tests.Sheaves P) (M : T.Ob) (J : ι) : Prop := Tendsto (fun n => T.mass (T.cone (D.theta (D.slack n)) (T.cone (D.fibre J) M))) atTop (𝓝 0)

theorem isThick_of_zero (z : ∀ n, D.theta (D.slack n) = 0) (T M J) : D.IsThick T M J := by
  simp [IsThick, z, (liesOn_cone ⟨zero_mem _, le_rfl⟩ (T.cone (D.fibre J) M)).mass_eq le_rfl]

structure Cuts (𝔭 : Place F) (θ : Z → ℝ) (V : P → ℝ) : Prop where
  mem : θ ∈ D.thetas
  pos : 0 ≤ θ
  div : V ∈ Y.Div
  nonneg : 0 ≤ V
  eq {p} : 0 < D.z 𝔭 p → V p = D.order p θ

variable {θ θ' : Z → ℝ} {V W : P → ℝ} {𝔭 : Place F} {J : ι}

theorem cuts (𝔭) (m : θ ∈ D.thetas ∧ 0 ≤ θ) : D.Cuts 𝔭 θ (D.theta θ) := let ⟨a, b, c⟩ := D.theta_div m.1 m.2; ⟨m.1, m.2, a, b, c 𝔭 _⟩

theorem order_mono (a : θ ∈ D.thetas) (b : θ' ∈ D.thetas) (l : θ ≤ θ') (p) : D.order p θ ≤ D.order p θ' := by
  simpa using D.order_nonneg (sub_mem b a) (sub_nonneg.2 l) p

theorem z_pos {p} (q : 0 < D.fibre J p) : 0 < D.z (B.prime J) p := let ⟨_, c, l⟩ := D.fibre_le J; pos_of_mul_pos_right (q.trans_le (le_of_abs_le (l p))) c

theorem below_of_le (m : θ ∈ D.thetas) (o : 0 ≤ θ) (n : 0 ≤ V) (l : ∀ p, 0 < D.z 𝔭 p → V p ≤ D.order p θ) : Below (D.z 𝔭 ⊓ V) (D.special 𝔭) :=
  (D.order_meet 𝔭 m o).mono fun p => abs_le_abs_of_nonneg (le_min ((D.legs_nonneg 𝔭).1 p) (n p)) <| le_min (min_le_left ..) <|
    (lt_or_ge 0 (D.z 𝔭 p)).elim (min_le_of_right_le <| l p ·) fun z => min_le_of_left_le (z.trans (D.order_nonneg m o p))

namespace Cuts

variable {D} (k : D.Cuts 𝔭 θ V)
include k

theorem isFlat : IsFlat Y (D.special 𝔭) V :=
  have e : Set.EqOn V (D.order · θ) {p | 0 < D.special 𝔭 p} := fun _ q => k.eq (lt_min_iff.1 q).1
  ⟨k.div, k.nonneg, (D.flat 𝔭 k.1).1.imp fun _ h => ⟨h.1, e.trans h.2⟩, (D.flat 𝔭 k.1).2.imp fun _ h => ⟨h.1, (e.comp_left (g := Neg.neg)).trans h.2⟩⟩

theorem add (l : D.Cuts 𝔭 θ' W) : D.Cuts 𝔭 (θ + θ') (V + W) :=
  ⟨add_mem k.1 l.1, add_nonneg k.2 l.2, add_mem k.3 l.3, add_nonneg k.4 l.4, fun q => by simp [k.eq q, l.eq q]⟩

theorem nsmul (n : ℕ) : D.Cuts 𝔭 (n • θ) (n • V) :=
  ⟨nsmul_mem k.1 n, nsmul_nonneg k.2 n, nsmul_mem k.3 n, nsmul_nonneg k.4 n, fun q => by rw [map_nsmul, ← k.eq q]; rfl⟩

omit k in
theorem meet (k : D.Cuts (B.prime J) θ V) : Below (D.fibre J ⊓ V) (D.special (B.prime J)) :=
  (D.below_inf J k.4).trans (D.below_of_le k.1 k.2 k.4 fun _ q => (k.eq q).le)

theorem exists_part (l : D.Cuts 𝔭 θ' W) {c : ℝ} (p : 0 ≤ c) (le : θ ≤ c • θ') : ∃ U, D.Cuts 𝔭 θ U ∧ IsPart Y U W :=
  have d := inf_div k.3 (Submodule.smul_mem _ c l.3)
  have n := le_inf k.4 (smul_nonneg p l.4)
  ⟨_, ⟨k.1, k.2, d, n, fun q => by simpa [k.eq q, l.eq q] using D.order_mono k.1 (Submodule.smul_mem _ c l.1) le _⟩,
    d, n, c, p, fun q => (abs_of_nonneg (n q)).trans_le (min_le_right ..)⟩

end Cuts

theorem isFlat_fibre (𝔭 J) : IsFlat Y (D.special 𝔭) (D.fibre J) := ⟨D.fibre_div J, D.fibre_nonneg J, D.flat_fibre 𝔭 J⟩

theorem tendsto_mass (J) (c : ℕ) : ∀ᶠ T in Y.rich, ∀ ⦃M⦄, D.IsThick T M J →
    Tendsto (fun n => T.mass (T.cone (c • D.theta (D.slack n)) (T.cone (D.fibre J) M))) atTop (𝓝 0) := by
  have k (n) := D.cuts (B.prime J) (D.slack_mem n)
  filter_upwards [eventually_countable_forall.2 fun n => ((k n).isFlat.eventually (D.special_div _)).and
    (liesOn_box (D.fibre_div J) (D.fibre_nonneg J) (k n).3 (.self (k n).3 (k n).4))] with T f M t
  exact squeeze_zero (fun _ => T.mass_nonneg _) (fun n => ((f n).1.multiples (t := 0) (a := 0) ⟨fun _ => by simp, le_rfl, by simp⟩
    (((f n).2.2 M).of_isBelow (k n).meet) c).2.2) (by simpa using (t.const_mul (T.cost 1)).const_mul (c : ℝ))

def Near (𝔭 : Place F) (ψ : Z → ℝ) (c n : ℕ) (V : P → ℝ) : Prop := ∃ θ, D.Cuts 𝔭 θ V ∧ ψ ≤ θ ∧ θ ≤ ψ + c • D.slack n

theorem tendsto_box (m : ψ ∈ 𝒯) {c} {V : ℕ → P → ℝ} (near : ∀ᶠ n in atTop, D.Near (B.prime J) ψ c n (V n)) : ∀ᶠ T in Y.rich, ∀ ⦃ρ a t M⦄,
    HasSummands T ρ → T.IsTest (T.LiesOn (D.special (B.prime J))) a t → D.IsThick T M J →
      Tendsto (fun n => t (T.cone (V n) (T.cone (D.fibre J) M))) atTop (𝓝 (t (D.box T M J ψ))) := by
  suffices ∀ᶠ n in atTop, ∀ᶠ T in Y.rich, ∀ ⦃ρ a t R⦄, HasSummands T ρ → T.IsTest (T.LiesOn (D.special (B.prime J))) a t → 1 ≤ R → T.Dom R (D.band ψ) → ∀ M,
      |t (T.cone (V n) (T.cone (D.fibre J) M)) - t (D.box T M J ψ)| ≤
        a * (ρ * ((T.cost R + T.cost 1) * (T.cost 1 * T.mass (T.cone ((4 * (c + 1)) • D.theta (D.slack n)) (T.cone (D.fibre J) M))))) by
    filter_upwards [eventually_swap this, D.tendsto_mass J (4 * (c + 1)), eventually_div (D.band_mem_div m)] with T le zero d ρ a t M sum test thick
    obtain ⟨R, one, dom⟩ := T.exists_dom d
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (le.mono fun _ l => l sum test one dom M)
      (by simpa only [mul_zero] using ((((zero thick).const_mul (T.cost 1)).const_mul (T.cost R + T.cost 1)).const_mul ρ).const_mul a))
  refine (near.and (D.leBandFunction J m)).mono fun n ⟨⟨θ, v, lo, hi⟩, le⟩ => ?_
  have s := D.cuts (B.prime J) (D.slack_mem n)
  have v' : D.Cuts (B.prime J) θ (V n ⊔ D.band ψ) :=
    ⟨v.1, v.2, sup_div v.3 (D.band_mem_div m), le_sup_of_le_left v.4, fun q => by simpa [v.eq q] using D.band_le m v.1 lo _ _ q⟩
  have pos : 0 ≤ D.special (B.prime J) := le_inf (D.legs_nonneg _).1 (D.legs_nonneg _).2
  obtain ⟨k, o, l⟩ := le (sub_mem v.1 (nsmul_mem s.1 (c + 1))) (by rwa [succ_nsmul, ← sub_sub, sub_add_cancel, sub_le_iff_le_add])
  filter_upwards [box_close (D.special_div _) pos (D.isFlat_fibre _ J) v'.isFlat (s.nsmul (4 * (c + 1))).isFlat (D.band_mem_div m) (D.bandFunctionNonneg m) le_sup_right
    v'.meet (s.nsmul _).meet o fun p q => by
      have := l p q
      rw [v'.eq (D.z_pos q), (s.nsmul _).eq (D.z_pos q), special]
      simp only [map_sub, map_nsmul] at this ⊢; simp only [nsmul_eq_mul] at this ⊢; push_cast at this ⊢; linarith,
    box_congr (D.special_div _) pos (D.isFlat_fibre _ J) v'.isFlat v.3 v.4 le_sup_left v'.meet fun p q => (v'.eq (D.z_pos q)).trans (v.eq (D.z_pos q)).symm]
    with T close same ρ a t R sum test one dom M using same sum test M ▸ close sum test one dom M

variable (h : IsDenseProfileMonoid 𝒯)
include h

theorem band_nonneg (m : ψ ∈ 𝒯) : 0 ≤ D.band ψ := have _ := h; D.bandFunctionNonneg m

theorem exists_near (𝔭) (m : ψ ∈ 𝒯) : ∃ V : ℕ → P → ℝ, ∀ᶠ n in atTop, D.Near 𝔭 ψ 1 n (V n) :=
  Eventually.choice <| (D.near m).mono fun _ ⟨θ, a, l, u⟩ => ⟨_, θ, D.cuts 𝔭 ⟨a, le_trans (h.profile m).1 l⟩, l, by rwa [one_nsmul]⟩

theorem legs_meet (𝔭) (m : ψ ∈ 𝒯) : Below (D.z 𝔭 ⊓ D.band ψ) (D.special 𝔭) :=
  let ⟨_, _, a, l, _⟩ := (D.near m).exists; D.below_of_le a (le_trans (h.profile m).1 l) (D.bandFunctionNonneg m) (D.band_le m a l 𝔭)

theorem meet (J) (m : ψ ∈ 𝒯) : Below (D.fibre J ⊓ D.band ψ) (D.special (B.prime J)) := (D.below_inf J (D.bandFunctionNonneg m)).trans (D.legs_meet h _ m)

theorem box_add (J) (a : φ ∈ 𝒯) (b : ψ ∈ 𝒯) : ∀ᶠ T in Y.rich, ∀ ⦃ρ a t M⦄, HasSummands T ρ → T.IsTest (T.LiesOn (D.special (B.prime J))) a t → D.IsThick T M J →
    t (D.box T M J (φ + ψ)) = t (D.box T M J φ) + t (D.box T M J ψ) := by
  obtain ⟨⟨U, u⟩, V, v⟩ := And.intro (D.exists_near h (B.prime J) a) (D.exists_near h (B.prime J) b)
  have add : ∀ᶠ n in atTop, ∀ᶠ T in Y.rich, ∀ ⦃a t⦄, T.IsTest (T.LiesOn (D.special (B.prime J))) a t → ∀ M,
      t (T.cone (U n + V n) (T.cone (D.fibre J) M)) = t (T.cone (U n) (T.cone (D.fibre J) M)) + t (T.cone (V n) (T.cone (D.fibre J) M)) := by
    filter_upwards [u, v] with n ⟨_, u, _⟩ ⟨_, v, _⟩
    have w := u.add v
    have s := IsPart.self w.3 w.4
    obtain ⟨_, c, l⟩ := w.meet
    exact (Period.box_add (D.fibre_div J) (D.fibre_nonneg J) w.3 (s.mono u.3 u.4 (le_add_of_nonneg_right v.4)) (s.mono v.3 v.4 (le_add_of_nonneg_left u.4))
      (v.isFlat.3.mono fun p q => pos_of_mul_pos_right (lt_of_lt_of_le q (le_of_abs_le (l p))) c)).mono fun _ e _ _ t => e (t.mono fun _ o => o.of_isBelow w.meet)
  filter_upwards [D.tendsto_box a u, D.tendsto_box b v, eventually_swap add, D.tendsto_box (J := J) (c := 1 + 1) (V := fun n => U n + V n) (add_mem a b) <|
    (u.and v).mono fun n ⟨⟨_, u, x, y⟩, _, v, x', y'⟩ => ⟨_, u.add v, add_le_add x x', (add_le_add y y').trans_eq (by rw [add_nsmul]; abel)⟩]
    with T u v add w ρ a t M sum test thick
  exact tendsto_nhds_unique_of_eventuallyEq (w sum test thick) ((u sum test thick).add (v sum test thick)) (add.mono fun _ e => e test M)

theorem box_sub_le {χ ω : Z → ℝ} {b δ : ℝ} (x : φ ∈ 𝒯) (y : ψ ∈ 𝒯) (z : χ ∈ 𝒯) (d : B.Divides J φ ψ) (d' : B.Divides J ψ χ) (wide : ω ∈ D.thetas ∧ 0 ≤ ω)
    (hb : 0 ≤ b) (bound : φ ≤ b • ω ∧ ψ ≤ b • ω) (pos : 0 < δ) (le : χ ≤ φ + δ • ω) :
    ∀ᶠ T in Y.rich, ∀ ⦃ρ a t M⦄, HasSummands T ρ → T.IsTest (T.LiesOn (D.special (B.prime J))) a t → D.IsThick T M J →
      |t (D.box T M J ψ) - t (D.box T M J φ)| ≤ a * ρ * (T.cost 1 + 1) * (2 * δ * (T.cost 1 * T.mass (T.cone (D.theta ω) (T.cone (D.fibre J) M)))) := by
  obtain ⟨m, big⟩ := exists_lt_nsmul pos 2
  rw [nsmul_eq_mul] at big
  have s (n) := D.cuts (B.prime J) (D.slack_mem n)
  have o := D.cuts (B.prime J) wide
  have key : ∀ᶠ n in atTop, ∃ U : (P → ℝ) × (P → ℝ), D.Near (B.prime J) φ 1 n U.1 ∧ D.Near (B.prime J) ψ 2 n U.2 ∧ ∀ᶠ T in Y.rich, ∀ ⦃ρ a t⦄, HasSummands T ρ →
      T.IsTest (T.LiesOn (D.special (B.prime J))) a t → ∀ M, |t (T.cone U.2 (T.cone (D.fibre J) M)) - t (T.cone U.1 (T.cone (D.fibre J) M))| ≤
        a * ρ * (T.cost 1 + 1) * (2 * δ * (T.cost 1 * T.mass (T.cone (m • D.theta (D.slack n) + D.theta ω) (T.cone (D.fibre J) M)))) := by
    filter_upwards [D.near x, D.near y] with n ⟨θ, a, lo, hi⟩ ⟨θ', a', lo', hi'⟩
    have w := ((s n).nsmul m).add o
    have part {θ} (a : θ ∈ D.thetas ∧ 0 ≤ θ) (l : ∀ σ, θ σ ≤ b * ω σ + 2 * D.slack n σ) := (D.cuts _ a).exists_part w (add_nonneg hb pos.le) fun σ => by
      have e : 0 ≤ D.slack n σ := (s n).2 σ; have : 0 ≤ ω σ := wide.2 σ
      change _ ≤ (b + δ) * (m • D.slack n σ + ω σ)
      have : 0 ≤ b * (m * D.slack n σ) + δ * ω σ := by positivity
      rw [nsmul_eq_mul]; linarith [l σ, mul_le_mul_of_nonneg_right big.le e]
    obtain ⟨U, u, pu⟩ := part ⟨a, le_trans (h.profile x).1 lo⟩ fun σ => by
      linarith [show θ σ ≤ φ σ + D.slack n σ from hi σ, show φ σ ≤ b * ω σ from bound.1 σ, show 0 ≤ D.slack n σ from (s n).2 σ]
    obtain ⟨V, v, pv⟩ := part ⟨add_mem a' (s n).1, add_nonneg (le_trans (h.profile y).1 lo') (s n).2⟩ fun σ => by
      rw [Pi.add_apply]; linarith [show θ' σ ≤ ψ σ + D.slack n σ from hi' σ, show ψ σ ≤ b * ω σ from bound.2 σ]
    refine ⟨(U, V), ⟨_, u, lo, by rwa [one_nsmul]⟩, ⟨_, v, le_add_of_le_of_nonneg lo' (s n).2, by rwa [two_nsmul, ← add_assoc, add_le_add_iff_right]⟩, ?_⟩
    generalize m • D.theta (D.slack n) + D.theta ω = W at *
    have strict {U} {f g : P → ℝ} (u : IsPart Y U W) (d : ∃ c > (0 : ℝ), ∀ p, min (c * D.fibre J p) (f p) ≤ g p) :
        ∀ᶠ k in atTop, ∀ p, k * W p < D.fibre J p → f p ≤ U p → f p ≤ g p := by
      obtain ⟨⟨c, p, l⟩, b, -, u⟩ := And.intro d u.3
      filter_upwards [eventually_ge_atTop (b / c)] with k k v lt f
      have : 0 ≤ W v := w.4 v
      exact (min_le_iff.1 (l v)).elim (fun o => by nlinarith [le_of_abs_le (u v), mul_lt_mul_of_pos_left lt p, (div_le_iff₀ p).1 k]) id
    obtain ⟨k, p, k₁, k₂⟩ := ((eventually_ge_atTop 0).and ((strict pu (D.divides x y d (sub_mem a (s n).1) a' (sub_le_iff_le_add.2 hi) lo')).and
      (strict pv (D.divides y z d' (sub_mem a' (s n).1) (add_mem a (Submodule.smul_mem _ δ wide.1)) (sub_le_iff_le_add.2 hi') (by grw [le, lo]))))).exists
    obtain ⟨_, c, l⟩ := w.meet
    have flat {θ U} (u : D.Cuts (B.prime J) θ U) : Y.FlatOn {p | 0 < (D.fibre J ⊓ W) p} U :=
      u.isFlat.3.mono fun p q => pos_of_mul_pos_right (lt_of_lt_of_le q (le_of_abs_le (l p))) c
    refine (box_near (D.fibre_div J) (D.fibre_nonneg J) w.3 w.4 pu pv (flat u) (flat v) (flat w) pos.le p fun q lt => ?_).mono
      fun _ e _ _ _ sum t => e sum (t.mono fun _ o => o.of_isBelow w.meet)
    have z := D.z_pos ((mul_nonneg p (w.4 q)).trans_lt lt)
    have e := D.order_nonneg (s n).1 (s n).2 q
    specialize k₁ q lt; specialize k₂ q lt
    simp only [u.eq z, v.eq z, w.eq z, map_add, map_sub, map_nsmul, map_smul] at k₁ k₂ ⊢
    simp only [nsmul_eq_mul, smul_eq_mul] at k₂ ⊢
    constructor <;> linarith [k₁ (by linarith), k₂ (by linarith), mul_le_mul_of_nonneg_right big.le e]
  obtain ⟨U, key⟩ := key.choice
  filter_upwards [D.tendsto_box x (key.mono fun _ k => k.1), D.tendsto_box y (key.mono fun _ k => k.2.1), eventually_swap (key.mono fun _ k => k.2.2),
    D.tendsto_mass J m, eventually_div o.3, eventually_countable_forall.2 fun n => eventually_div ((s n).nsmul m).3] with T u v l zero d e ρ a t M sum test thick
  obtain ⟨R, one, dom⟩ := T.exists_dom d
  have lim := (((((zero thick).const_mul (T.cost R)).add_const (T.mass (T.cone (D.theta ω) (T.cone (D.fibre J) M)))).const_mul (T.cost 1)).const_mul
    (2 * δ)).const_mul (a * ρ * (T.cost 1 + 1))
  rw [mul_zero, zero_add] at lim
  refine le_of_tendsto_of_tendsto ((v sum test thick).sub (u sum test thick)).abs lim (l.mono fun n l => (l sum test M).trans ?_)
  have := T.cost_cut_constant_pos le_rfl; have := sum.1; have := test.2
  dsimp only
  grw [T.mass_ext (T.cone_add ⟨e n, ((s n).nsmul m).4⟩ ⟨d, o.4⟩ _), dom.neg.mass_le one]

variable [Countable 𝒯] (count : A.Countable)
include count

theorem isLipschitz : ∀ᶠ T in Y.rich, ∀ ⦃ρ 𝔭 a t⦄, HasSummands T ρ → T.IsTest (T.LiesOn (D.special 𝔭)) a t →
    ∀ M, (∀ J ∈ A, D.IsThick T M J) → B.IsLipschitz A 𝒯 𝔭 fun J ψ => t (D.box T M J ψ) := by
  have := count.to_subtype
  have (w : 𝒯) : ∃ ω, (ω ∈ D.thetas ∧ 0 ≤ ω) ∧ w.1 ≤ ω := let ⟨_, θ, a, l, _⟩ := (D.near w.2).exists; ⟨θ, ⟨a, le_trans (h.profile w.2).1 l⟩, l⟩
  choose ω mem above using this
  have key (J : A) (φ ψ χ w : 𝒯) (b : ℕ) (δ : ℚ) := eventually_imp_distrib_left.2 fun k : B.Divides J φ ψ ∧ B.Divides J ψ χ ∧
      (φ.1 ≤ (b : ℝ) • ω w ∧ ψ.1 ≤ (b : ℝ) • ω w) ∧ 0 < (δ : ℝ) ∧ χ.1 ≤ φ + (δ : ℝ) • ω w =>
    D.box_sub_le h φ.2 ψ.2 χ.2 k.1 k.2.1 (mem w) b.cast_nonneg k.2.2.1 k.2.2.2.1 k.2.2.2.2
  simp only [← eventually_countable_forall] at key
  filter_upwards [key, eventually_countable_forall.2 fun J : A => (D.dominates J).eventually.and (eventually_nef (D.dominates J).convex),
    eventually_countable_forall.2 fun w => eventually_div (D.theta_div (mem w).1 (mem w).2).1] with T key dom div ρ 𝔭 a t sum test M thick K k
  obtain rfl | ⟨J, j⟩ := A.eq_empty_or_nonempty
  · simp
  obtain ⟨R, one, big⟩ := T.exists_dom (T.mem_div (dom ⟨J, j⟩).2)
  obtain ⟨w, m, wide⟩ := h.exists_wide k
  lift w to 𝒯 using m
  have le {χ φ : Z → ℝ} {δ} (p : 0 ≤ δ) (n : 0 ≤ φ) (s : χ.support ⊆ K) (l : ∀ σ, χ σ ≤ φ σ + δ) (σ) : χ σ ≤ φ σ + δ * ω w σ :=
    if z : χ σ = 0 then z.trans_le (add_nonneg (n σ) (mul_nonneg p ((mem w).2 σ))) else by grw [← above w σ, ← wide σ (s z), mul_one, l]
  have part {φ} (a : φ ∈ 𝒯) (s : φ.support ⊆ K) : ∀ᶠ b : ℕ in atTop, φ ≤ (b : ℝ) • ω w := by
    obtain ⟨b, l⟩ := (h.profile a).2.bounded_above_of_compact_support (h.profile a).3
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n k σ
    simpa using le n.cast_nonneg le_rfl s (fun σ => by simpa using (le_of_abs_le (l σ)).trans k) σ
  obtain ⟨R', one', big'⟩ := T.exists_dom (div w)
  refine ⟨a * ρ * (T.cost 1 + 1) * (4 * (T.cost 1 * (T.price R' * (T.price R * T.mass M)))), ?_⟩
  rintro J j rfl φ x ψ y χ z d d' sx sy sz δ pos l
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (lt_two_mul_self pos)
  obtain ⟨b, bound⟩ := ((part x sx).and (part y sy)).exists
  have q0 := (pos.trans lo).le
  refine (key ⟨J, j⟩ ⟨φ, x⟩ ⟨ψ, y⟩ ⟨χ, z⟩ w b q ⟨d, d', bound, pos.trans lo, le q0 (h.profile x).1 sz fun σ => (l σ).trans (by grw [lo])⟩ sum test (thick J j)).trans ?_
  have := T.cost_cut_constant_pos le_rfl; have := sum.1; have := test.2; have := T.price_degreeNormBound_pos one'; have := T.price_degreeNormBound_pos one; have := T.mass_nonneg M
  dsimp only
  grw [mass_cone_le ⟨big'.div, (D.theta_div (mem w).1 (mem w).2).2.1⟩ one' big',
    mass_cone_le ⟨((dom ⟨J, j⟩).1 R big.2).div, D.fibre_nonneg J⟩ one ((dom ⟨J, j⟩).1 R big.2), hi]
  exact le_of_eq (by ring)

omit h count in
variable (A r) in
structure ArePrimeTests (T : Tests.Sheaves P) (t : Place F → ℝ → T.Ob → ℝ) : Prop where
  isTest : ∀ J ∈ A, ∀ s, ∃ a, T.IsTest (T.LiesOn (D.special (B.prime J))) a (t (B.prime J) s)
  same : ∀ J ∈ A, ∀ J' ∈ A, ∀ ψ ∈ 𝒯, ∀ s s', Window r s ψ → Window r s' ψ → ∀ M, t (B.prime J) s (D.box T M J ψ) = t (B.prime J') s' (D.box T M J' ψ)

theorem isLocal (e : B.Enough S A 𝒯) (p : 0 < r) : ∀ᶠ T in Y.rich, ∀ ⦃ρ t⦄, HasSummands T ρ → D.ArePrimeTests A r T t →
    ∀ M, (∀ J ∈ A, D.IsThick T M J) → B.IsLocal S A 𝒯 r fun s J ψ => t (B.prime J) s (D.box T M J ψ) := by
  have := count.to_subtype
  have add (J : A) (φ ψ : 𝒯) := D.box_add h J φ.2 ψ.2
  simp only [← eventually_countable_forall] at add
  filter_upwards [D.isLipschitz h count, add] with T lip add ρ t sum k M thick
  refine ⟨p, h, e, fun 𝔭 s K c => ?_, fun {s J φ ψ} j a b => add ⟨J, j⟩ ⟨φ, a⟩ ⟨ψ, b⟩ sum (k.isTest J j s).choose_spec (thick J j),
    fun j j' m w w' => k.same _ j _ j' _ m _ _ w w' M⟩
  by_cases n : ∃ J ∈ A, B.prime J = 𝔭
  swap; exact ⟨0, fun J j e => (n ⟨J, j, e⟩).elim⟩
  obtain ⟨J, j, rfl⟩ := n
  exact (lip sum (k.isTest J j s).choose_spec M thick c).imp fun C l J' j' e => by simpa only [e] using l J' j' e

end Base

end FormsAsCovers.Period
