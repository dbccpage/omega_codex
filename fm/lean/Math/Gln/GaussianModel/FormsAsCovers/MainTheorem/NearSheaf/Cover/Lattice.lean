import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.FlatDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Main

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Filter Fibres
open Grand.Limit (Divisors units)
open FormsAsCovers.Near.Copy (whole)

variable {P : Type}

def HasParts (T : Sheaves P) (Z : P → ℝ) (χ : T.Ob → ℝ) : Prop := ∃ a, ∀ ⦃h⦄, T.Eff h →
  (∀ (n : ℕ) X, T.LiesOn Z X → T.mass (T.twist (n • h) X) ≤ T.cost 1 * T.mass X) →
    ∃ t, T.IsTest (T.LiesOn Z) a t ∧ (∀ X, T.LiesOn Z X → T.LiesOn h X → t X = χ X) ∧ ∀ X, T.LiesOn Z X → T.mass (T.cone h X) = 0 → t X = 0

variable [Divisors P] {d : ℕ} [NeZero d] {fast Z z V U D u : P → ℝ} {𝓛 : Submodule ℚ ((P → ℝ) × ℝ)} {J J' : (P → ℝ) × ℝ} {ℓ : ℝ} {Φ Ψ : Operator P}

theorem dominates_unit (m : u ∈ units P) : (whole P).Dominates 0 (u : P → ℝ) :=
  ⟨unit_convex (add_mem (zero_mem _) m), unit_convex (sub_mem (zero_mem _) m)⟩

theorem isLocal_sub (h : IsLocal Z d Φ) (k : IsLocal Z d Ψ) : IsLocal Z d fun T χ => Φ T χ - Ψ T χ := by
  refine ⟨?_, ?_, ?_, fun m => ?_⟩
  · filter_upwards [h.bound, k.bound] with T ⟨E, h⟩ ⟨F, k⟩
    exact ⟨E + F, fun a χ t => by simpa [add_mul, sub_eq_add_neg] using (h t).add ((k t).smul (-1))⟩
  · filter_upwards [h.linear, k.linear] with T h k _ _ _ _ t t' r s M m
    simp only [Pi.sub_apply, h t t' r s M m, k t t' r s M m]; ring
  · filter_upwards [h.act, k.act] with T h k _ _ t x M m
    simp only [map_sub, Pi.sub_apply, h t x M m, k t x M m]
  · filter_upwards [h.congr m, k.congr m] with T h k _ _ _ _ t t' e M x y
    simp only [Pi.sub_apply, h t t' e M x y, k t t' e M x y]

structure IsLeg (fast Z z V : P → ℝ) (𝓛 : Submodule ℚ ((P → ℝ) × ℝ)) (ℓ : ℝ) : Prop where
  pencil : fast ∈ (whole P).Div
  special : Z ∈ (whole P).Div
  band : V ∈ (whole P).Div
  zero {p} : 0 < Z p → fast p = 0
  meet : ∃ c ≥ 0, ∀ p, 0 < V p → 0 < z p → min (V p) (z p) ≤ c * Z p
  nonneg : 0 ≤ z
  countable : Countable 𝓛
  mem : (z, ℓ) ∈ 𝓛
  unit {J : (P → ℝ) × ℝ} : J ∈ 𝓛 → J.1 - J.2 • fast ∈ units P
  below {J : (P → ℝ) × ℝ} : J ∈ 𝓛 → Below J.1 z
  inf {J J' : (P → ℝ) × ℝ} : J ∈ 𝓛 → J' ∈ 𝓛 → ∃ a ≤ min J.2 J'.2, (J.1 ⊓ J'.1, a) ∈ 𝓛

namespace IsLeg

variable (h : IsLeg fast Z z V 𝓛 ℓ)
include h

theorem div (m : J ∈ 𝓛) : J.1 ∈ (whole P).Div :=
  sub_add_cancel J.1 (J.2 • fast) ▸ add_mem (Space.mem_div (unit_convex (h.unit m))) (Submodule.smul_mem _ _ h.pencil)

theorem flat (m : J ∈ 𝓛) : (whole P).FlatOn {p | 0 < Z p} J.1 :=
  ⟨⟨_, unit_convex (h.unit m), fun p q => by simp [h.zero q]⟩, _, unit_convex (neg_mem (h.unit m)), fun p q => by simp [h.zero q]⟩

theorem meetOn : ∀ᶠ T in (whole P).rich, MeetOn T V z Z := have ⟨c, p, l⟩ := h.meet; FormsAsCovers.Near.eventually_liesOn h.band (h.div h.mem) c p l

theorem all {X : Type*} {l : Filter X} [CountableInterFilter l] {Q : _ → X → Prop} (k : ∀ J ∈ 𝓛, ∀ᶠ T in l, Q J T) : ∀ᶠ T in l, ∀ J ∈ 𝓛, Q J T :=
  (eventually_countable_ball (S := (𝓛 : Set ((P → ℝ) × ℝ))) h.countable).2 k

theorem exists_degree : ∃ κ : ℝ, ∀ J ∈ 𝓛, J.1 - (κ * J.2) • fast ∈ units P ∧ (0 ≤ J.1 → 0 ≤ κ * J.2) := by
  by_cases! k : ∀ J ∈ 𝓛, 0 ≤ J.1 → 0 ≤ J.2
  · exact ⟨1, fun J m => by simpa only [one_mul] using ⟨h.unit m, k J m⟩⟩
  obtain ⟨J, m, pos, neg⟩ := k
  obtain ⟨a, le, m⟩ := h.inf m (zero_mem _)
  have : fast ∈ units P := ((units P).smul_mem_iff ((le_min_iff.1 le).1.trans_lt neg).ne).1 (by simpa [inf_of_le_right pos] using h.unit m)
  exact ⟨0, fun J m => by simpa using add_mem (h.unit m) ((units P).smul_mem J.2 this)⟩

theorem exists_small : ∃ κ : ℝ, (∀ J ∈ 𝓛, 0 ≤ J.1 → 0 ≤ κ * J.2) ∧ ∀ᶠ T in theories P d, ∃ C ≥ 0, ∀ J ∈ 𝓛, 0 ≤ J.1 → J.1 ≤ z →
    ∀ ⦃a t M⦄, T.IsTest (T.LiesOn Z) a t → T.LiesOn V M → |T.res J.1 t M| ≤ C * a * T.mass M * (κ * J.2) := by
  obtain ⟨κ, k⟩ := h.exists_degree
  refine ⟨κ, fun J m => (k J m).2, ?_⟩
  have le {J} (m : J ∈ 𝓛) (l : 0 ≤ J.1 ∧ J.1 ≤ z) : |κ * J.2| ≤ κ * ℓ := by
    rw [abs_of_nonneg ((k J m).2 l.1)]; simpa [mul_sub] using (k _ (sub_mem h.mem m)).2 (sub_nonneg.2 l.2)
  filter_upwards [eventually_summands, eventually_theories_of_rich (eventually_div h.pencil), eventually_theories_of_rich h.meetOn, eventually_theories_of_rich <| h.all fun J m => eventually_imp_distrib_left.2
    fun l : 0 ≤ J.1 ∧ J.1 ≤ z => eventually_res_le h.band h.special (h.div m) l.1 (h.flat m) (h.div m) le_sup_left (fun p _ => l.1 p) (h.below m)
      (dominates_unit (k J m).1) (le m l)] with T sum div meet le
  obtain ⟨C, c⟩ := exists_isFlatDivisorConstantCost sum div (κ * ℓ)
  exact ⟨C, c.nonneg, fun J m x y a t M test on => (le J m ⟨x, y⟩ meet c test on).trans_eq (by rw [abs_of_nonneg ((k J m).2 x)])⟩

theorem twist (m : J ∈ 𝓛) : ∀ᶠ T in (whole P).rich, ∀ (n : ℕ) X, T.LiesOn Z X → T.mass (T.twist (n • J.1) X) ≤ T.cost 1 * T.mass X :=
  eventually_countable_forall.2 fun n => by
    have u := dominates_unit (nsmul_mem (h.unit m) n)
    filter_upwards [u.eventually, eventually_twist h.special (nsmul_mem (h.div m) n) u.div fun p q => by simp [h.zero q]] with T dom eq X on
    exact eq X on ▸ (dom 1 (by simpa using T.nef)).mass_le le_rfl X

theorem vanishes (loc : IsLocal Z d Φ)
    (cross : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ ⦃M⦄, T.LiesOn V M → T.res z (Φ T χ) M = 0) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ M⦄, T.IsTest (T.LiesOn Z) a χ → HasParts T Z χ → T.LiesOn V M → ∀ J ∈ 𝓛, 0 ≤ J.1 → T.res J.1 (Φ T χ) M = 0 := by
  obtain ⟨κ, pos, small⟩ := h.exists_small (d := d)
  filter_upwards [cross, small, eventually_theories_of_rich (h.all fun _ => h.twist), loc.bound, loc.linear, eventually_theories_of_rich h.meetOn, h.all fun J m => loc.congr (h.div m), eventually_theories_of_rich (h.all fun J m => eventually_div (h.div m)),
    eventually_theories_of_rich (h.all fun J m => h.all fun J' m' => eventually_inf (h.div m) (h.div m'))]
    with T cross ⟨C, hC, small⟩ twist ⟨E, bound⟩ linear meet congr div inf a χ M test ⟨b, parts⟩ on J mem nonneg
  have add {a t} (k : T.IsTest (T.LiesOn Z) a t) {I K} (i : I ∈ 𝓛) (m : K ∈ 𝓛) (p : 0 ≤ I.1) (l : I.1 ≤ K.1) :
      T.res K.1 t M = T.res I.1 t M + T.res (K - I).1 t M := by
    rw [← meet.res_add k.1 on ⟨⟨div _ i, p⟩, h.below i⟩ ⟨⟨div _ (sub_mem m i), sub_nonneg.2 l⟩, h.below (sub_mem m i)⟩, Prod.fst_sub, add_sub_cancel]
  obtain ⟨A, hA, first, second⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (C * (E * a) * T.mass M)).and (eventually_ge_atTop (C * (E * b) * T.mass M)))).exists
  have step {I K} (i : I ∈ 𝓛) (m : K ∈ 𝓛) (p : 0 ≤ I.1) (l : I.1 ≤ K.1) (le : K.1 ≤ z) (apart : I.1 ⊓ (z - K.1) ≤ 0) :
      |T.res I.1 (Φ T χ) M| ≤ A * (κ * (K - I).2) := by
    obtain ⟨t, k, same, off⟩ := parts ⟨div _ i, p⟩ (twist _ i)
    have r := sub_mem h.mem m
    have x : T.res I.1 (Φ T t) M = T.res I.1 (Φ T χ) M :=
      (thick_liesOn V).res_congr ⟨div _ i, p⟩ (fun N v l => congr _ i k test same N (meet N v (l.of_isBelow (h.below i))) l) on
    have y : T.res ((z, ℓ) - K).1 (Φ T t) M = T.res ((z, ℓ) - K).1 0 M := (thick_liesOn V).res_congr ⟨div _ r, sub_nonneg.2 le⟩ (fun N v l => by
      have n := meet N v (l.of_isBelow (h.below r))
      rw [congr _ r k ((k.smul 0).add (k.smul 0)) (fun X x y => ?_) N n l, linear k k 0 0 N n]
      · simp
      · simpa using off X x ((inf _ i _ r _ (liesOn_cone ⟨div _ i, p⟩ X) ((thick_liesOn _).cone ⟨div _ i, p⟩ y)).mass_eq apart)) on
    have e := (add (bound k) m h.mem (p.trans l) le).symm.trans (cross k on)
    rw [add (bound k) i m p l, x, y, map_zero, Pi.zero_apply, add_zero] at e
    have := pos _ (sub_mem m i) (sub_nonneg.2 l)
    grw [eq_neg_of_add_eq_zero_left e, abs_neg, small _ (sub_mem m i) (sub_nonneg.2 l) ((sub_le_self _ p).trans le) (bound k) on, second]
  obtain ⟨c, -, le⟩ := h.below mem
  refine eq_zero_of_bounded (b := 2 * A * (κ * ℓ)) fun n => ?_
  have (i : ℕ) : ∃ H ∈ 𝓛, ∀ p, H.1 p = min (n * J.1 p) (i * z p) :=
    have ⟨_, _, m⟩ := h.inf (nsmul_mem mem n) (nsmul_mem h.mem i); ⟨_, m, by simp⟩
  choose H m eq using this
  have facts (i : ℕ) (p) : 0 ≤ (H i).1 p ∧ 0 ≤ (H (i + 1) - H i).1 p ∧ (H (i + 1) - H i).1 p ≤ z p ∧ (H (i + 1 + 1) - H (i + 1)).1 p ≤ (H (i + 1) - H i).1 p ∧
      min ((H (i + 1 + 1) - H (i + 1)).1 p) (z p - (H (i + 1) - H i).1 p) ≤ 0 := by
    have x : 0 ≤ z p := h.nonneg p
    have y : 0 ≤ i * z p := by positivity
    have w : 0 ≤ n * J.1 p := mul_nonneg n.cast_nonneg (nonneg p)
    simp only [Prod.fst_sub, Pi.sub_apply, eq, Nat.cast_succ, add_one_mul]
    generalize i * z p = u, n * J.1 p = v, z p = s at x y w ⊢
    clear * - x y w
    grind
  have sum (i : ℕ) : |T.res (H (i + 1)).1 (Φ T χ) M| ≤ 2 * A * (κ * ℓ) - A * (κ * (H (i + 1) - H i).2) := by
    have split i := add (bound test) (m i) (m (i + 1)) (facts i · |>.1) (sub_nonneg.1 (facts i · |>.2.1))
    induction i with
    | zero =>
      have z : (H 0).1 = 0 := funext fun p => by simpa [eq] using mul_nonneg n.cast_nonneg (nonneg p)
      have o := add (bound test) (zero_mem _) (zero_mem _) le_rfl le_rfl
      have k := sub_mem (m (0 + 1)) (m 0)
      have p := pos _ k (facts 0 · |>.2.1)
      have q := mul_nonneg hA (pos _ (sub_mem h.mem k) (sub_nonneg.2 (facts 0 · |>.2.2.1)))
      rw [sub_self, Prod.fst_zero, left_eq_add] at o
      grw [split, z, o, zero_add (T.res _ _ _), small _ k (facts 0 · |>.2.1) (facts 0 · |>.2.2.1) (bound test) on, first]
      rw [Prod.snd_sub] at q; linarith
    | succ i ih =>
      grw [split, abs_add_le, ih, step (sub_mem (m _) (m _)) (sub_mem (m _) (m i)) (facts _ · |>.2.1) (facts i · |>.2.2.2.1) (facts i · |>.2.2.1) (facts i · |>.2.2.2.2)]
      simp only [Prod.snd_sub]; linarith
  have mul (n : ℕ) : T.res (n • J).1 (Φ T χ) M = n * T.res J.1 (Φ T χ) M := by
    induction n with
    | zero => simpa using add (bound test) (zero_mem _) (zero_mem _) le_rfl le_rfl
    | succ n ih =>
      rw [succ_nsmul, add (bound test) (nsmul_mem mem n) (add_mem (nsmul_mem mem n) mem) (nsmul_nonneg nonneg n) (le_add_of_nonneg_right nonneg), ih,
        add_sub_cancel_left, Nat.cast_succ, add_one_mul]
  have top : (H (⌈n * c⌉₊ + 1)).1 = (n • J).1 := funext fun p => (eq _ p).trans <| (min_eq_left <| by
    have : 0 ≤ z p := h.nonneg p
    grw [le_of_abs_le (le p), ← mul_assoc, ← Nat.le_add_right, ← Nat.le_ceil]).trans (by simp)
  grw [← mul, ← top, sum]
  exact sub_le_self _ (mul_nonneg hA (pos _ (sub_mem (m _) (m _)) (facts _ · |>.2.1)))

end IsLeg

end FormsAsCovers.Summit.Near
