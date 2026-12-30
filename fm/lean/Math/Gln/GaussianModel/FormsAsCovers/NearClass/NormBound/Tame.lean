import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Defs

noncomputable section
namespace FormsAsCovers.Near
open Tests Space Sheaves Filter Topology
open MvPolynomial (X aeval)
variable {P : Type} {T : Sheaves P} {Y : Space P} {C : ℕ} {K R a a' b b' c δ η : ℝ} {A B M : T.Ob} {z W F D D' H u v : P → ℝ} {χ : T.Ob → ℝ} {S S' : Set P}

theorem mass_ext₃ (t : T.Ext A B M) : T.mass M ≤ T.mass B + T.mass A := by
  obtain ⟨_, t, e, -⟩ := T.rotate t; exact e ▸ T.mass_ext t

theorem mass_ext₁ (t : T.Ext A B M) : T.mass A ≤ T.mass M + T.mass B := by
  obtain ⟨_, t, e, -⟩ := T.rotate t; exact e ▸ mass_ext₃ t

theorem eff_smul (e : T.Eff z) (p : 0 ≤ c) : T.Eff (c • z) := ⟨T.Div.smul_mem _ e.1, smul_nonneg p e.2⟩

theorem dom_smul (d : T.Dom 1 z) (p : 0 ≤ c) (l : c ≤ 1) : T.Dom 1 (c • z) := by simpa using d.smul ((abs_of_nonneg p).trans_le l)

theorem dom_nef (h : H ∈ T.Nef) (l : T.H - H ∈ T.Nef) : T.Dom 1 H := by simpa [Objects.Dom] using ⟨add_mem T.nef h, l⟩

theorem Rules.pos (r : Rules T C K) : 0 < K := one_pos.trans_le r.one_le

theorem Rules.mass_cone (r : Rules T C K) (e : T.Eff D) (e' : T.Eff D') (l : ∀ p, 2 * D p ≤ D' p) (M) :
    T.mass (T.cone D M) ≤ T.mass (T.cone D' M) + T.mass (T.twist (-D) (T.cone D' M)) :=
  (r.summand e' (T.kills_mono (T.kills_cone e M) fun p _ => l p)).trans (T.cone_comm e e' M ▸ mass_ext₃ (T.ext_cone e _))

variable (T z δ M) in
def slope : ℝ := T.mass (T.cone (δ • z) M) / |δ|

theorem slope_nonneg : 0 ≤ slope T δ M z := div_nonneg (T.mass_nonneg _) (abs_nonneg _)

theorem mass_cone_eq (p : 0 < δ) : T.mass (T.cone (δ • z) M) = δ * slope T δ M z := by rw [slope, abs_of_pos p]; field_simp

section
variable (r : Rules T C K) (n : 0 ≤ z) (d : T.Dom 1 z)
include n d

theorem mass_cone_nsmul (p : 0 ≤ δ) (k : ℕ) (l : k * δ ≤ 1) : T.mass (T.cone ((k * δ) • z) M) ≤ k * (T.cost 1 * T.mass (T.cone (δ • z) M)) := by
  induction k with
  | zero => simpa using (T.kills_zero.1 (by simpa using T.kills_cone (D := 0) ⟨zero_mem _, le_rfl⟩ M)).le
  | succ k i =>
    push_cast at l ⊢
    have q : 0 ≤ k * δ := by positivity
    have := T.mass_ext (T.cone_add (eff_smul ⟨d.div, n⟩ p) (eff_smul ⟨d.div, n⟩ q) M)
    rw [← add_smul, show δ + k * δ = (k + 1) * δ by ring] at this
    linarith [i (by linarith), (dom_smul d q (by linarith)).neg.mass_le le_rfl (T.cone (δ • z) M)]

include r

theorem Rules.mass_cone_le (p : 0 < δ) (l : δ ≤ η) (s : 3 * η ≤ 1) (M) :
    T.mass (T.cone (η • z) M) ≤ 3 * (1 + T.cost 1) * T.cost 1 * η * slope T δ M z := by
  obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, 2 * η ≤ k * δ ∧ k * δ ≤ 3 * η := ⟨⌈2 * η / δ⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), by
    grw [(Nat.ceil_lt_add_one (div_nonneg (by linarith) p.le)).le]; field_simp; linarith⟩
  have := T.cost_cut_constant_pos le_rfl; have := slope_nonneg (δ := δ) (M := M) (z := z)
  grw [r.mass_cone (eff_smul ⟨d.div, n⟩ (p.le.trans l)) (eff_smul (c := k * δ) ⟨d.div, n⟩ (by positivity))
    (fun x => by simpa [← mul_assoc] using mul_le_mul_of_nonneg_right lo (n x)), (dom_smul d (p.le.trans l) (by linarith)).neg.mass_le le_rfl,
    mass_cone_nsmul n d p.le k (by linarith), mass_cone_eq p]
  calc _ = (1 + T.cost 1) * T.cost 1 * (k * δ) * slope T δ M z := by ring
    _ ≤ _ := by grw [hi]; apply le_of_eq; ring

theorem Rules.abs_op_le (h : u ∈ T.Div) (p : 0 < a) (l : ∀ x, |u x| ≤ a * z x) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ c χ M, T.IsTest (fun _ => True) c χ → |T.op (X u) χ M| ≤ c * (8 * T.price 1 * (1 + T.cost 1) * a * slope T δ M z) := by
  have key {D} (e : T.Eff D) (l : ∀ x, D x ≤ 2 * a * z x) : ∀ᶠ δ in 𝓝[>] 0, ∀ c χ M, T.IsTest (fun _ => True) c χ →
      |T.op (X D) χ M| ≤ c * (4 * T.price 1 * (1 + T.cost 1) * a * slope T δ M z) := by
    obtain ⟨R, one, dom⟩ := exists_dom e.1
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 4 * a / R by positivity)] with δ ⟨q, s⟩ c χ M t
    have pos : 0 < δ / (4 * a) := by positivity
    replace dom : T.Dom 1 ((δ / (4 * a)) • D) := (dom.smul (abs_of_pos pos).le).mono (by grw [s]; apply le_of_eq; field_simp)
    have x := ((normLE_todd_log le_rfl dom).1 thick_top t)
    have y : δ / (4 * a) * T.op (X D) χ M = T.act (T.todd ((δ / (4 * a)) • D)) χ (T.cone ((δ / (4 * a)) • D) M) := by
      rw [← thick_top.op_X_smul t trivial e.1, op_X, log, map_mul]; exact thick_top.act_cone x.additive (eff_smul e pos.le) trivial
    have := T.price_degreeNormBound_pos le_rfl; have := t.nonneg; have := T.cost_cut_constant_pos le_rfl
    refine le_of_mul_le_mul_left ?_ pos
    nth_rw 1 [← abs_of_pos pos]
    grw [← abs_mul, y, x.le trivial, r.mass_cone (eff_smul e pos.le) (eff_smul ⟨d.div, n⟩ q.le)
      (fun x => by simp only [Pi.smul_apply, smul_eq_mul]; grw [l]; apply le_of_eq; field_simp; ring), dom.neg.mass_le le_rfl, mass_cone_eq q]
    apply le_of_eq; field_simp
  have e := eff_smul ⟨d.div, n⟩ p.le
  filter_upwards [key e fun x => by have := e.2 x; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linarith,
    key (D := u + a • z) ⟨add_mem h e.1, fun x => by simp; linarith [abs_le.1 (l x)]⟩ fun x => by simp; linarith [abs_le.1 (l x)]] with δ x y c χ M t
  replace x := x c χ M t; replace y := y c χ M t
  rw [thick_top.op_X_add t.additive trivial h e.1] at y
  rw [abs_le] at *; constructor <;> linarith

theorem Rules.mass_twist_le (h : v ∈ T.Div) : ∃ L, ∀ η δ u Q, 0 < δ → δ ≤ η → 12 * η ≤ 1 → u ∈ T.Div → (∀ x, |u x| ≤ η * z x) → T.IsThick Q →
    (∀ M, Q M → T.twist u M = T.twist v M) → ∀ M, Q M → T.mass (T.twist v M) ≤ T.mass M + L * η * slope T δ M z := by
  obtain ⟨R, one, dom⟩ := exists_dom h
  refine ⟨(4 * (1 + T.cost 1 * T.cost R) + T.cost R) * (3 * (1 + T.cost 1) * T.cost 1), fun η δ u Q p l s du b q same M m => ?_⟩
  have pos := p.le.trans l
  have e := eff_smul ⟨d.div, n⟩ pos
  have e₄ := eff_smul (c := 4 * η) ⟨d.div, n⟩ (by positivity)
  have e' : T.Eff (η • z - u) := ⟨sub_mem e.1 du, fun x => by simpa using (abs_le.1 (b x)).2⟩
  have tw (M) (m : Q M) : T.twist (-(η • z - u)) M = T.twist (-(η • z)) (T.twist v M) := by rw [← same M m, ← T.twist_add (neg_mem e.1) du]; congr 1; abel
  have := T.cost_cut_constant_pos one; have := T.cost_cut_constant_pos le_rfl
  grw [T.mass_ext (T.ext_cone e (T.twist v M)), ← tw M m, T.cone_twist e h, mass_ext₁ (T.ext_cone e' M),
    r.mass_cone e' e₄ (fun x => by simp; linarith [abs_le.1 (b x)]), tw _ (q.cone e₄ m), (dom_smul d pos (by linarith)).neg.mass_le le_rfl,
    dom.mass_le one, dom.mass_le one, r.mass_cone_le n d p l (by linarith), r.mass_cone_le n d p (η := 4 * η) (by linarith) (by linarith)]
  apply le_of_eq; ring

end

namespace Within

theorem mono (h : Within z W S c u) (l : S' ⊆ S) : Within z W S' c u := Eventually.mono h fun _ h p m => h p (l m)

theorem add (h : Within z W S a u) (k : Within z W S b v) : Within z W S (a + b) (u + v) := by
  filter_upwards [h, k] with l h k p m q
  grw [Pi.add_apply, abs_add_le, h p m q, k p m q, add_mul]

theorem smul (h : Within z W S a u) (c : ℝ) : Within z W S (|c| * a) (c • u) :=
  Eventually.mono h fun l h p m q => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, h p m q, mul_assoc]

theorem of_le (h : Within z W S a u) (n : 0 ≤ z) (l : a ≤ b) : Within z W S b u :=
  Eventually.mono h fun _ h p m q => (h p m q).trans (mul_le_mul_of_nonneg_right l (n p))

theorem little (h : ∀ ε > 0, Within z W S ε u) (n : 0 ≤ z) (c : ℝ) : ∀ ε > 0, Within z W S ε (c • u) := fun ε p =>
  ((h (ε / (|c| + 1)) (by positivity)).smul c).of_le n (by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)

end Within

theorem NearConvex.congr (h : NearConvex Y z W S u) (l : ∀ p ∈ S', p ∈ S ∧ v p = u p) : NearConvex Y z W S' v :=
  h.imp fun _ ⟨c, h⟩ => ⟨c, fun ε p => Eventually.mono (h ε p) fun _ h p m q => by simpa [(l p m).2] using h p (l p m).1 q⟩

theorem NearConvex.smul (h : NearConvex Y z W S u) (n : 0 ≤ z) (p : 0 ≤ c) : NearConvex Y z W S (c • u) :=
  let ⟨v, k, h⟩ := h; ⟨c • v, Y.Convex.smul_mem p k, smul_sub c v u ▸ Within.little h n c⟩

namespace IsBand
variable (h : IsBand Y z W)
include h

theorem dz : z ∈ Y.Div := Space.mem_div h.convex
theorem dW : W ∈ Y.Div := by simpa using Space.mem_div h.concave
theorem deep (l : ℝ) : W - l • z ∈ Y.Div := sub_mem h.dW (Y.Div.smul_mem _ h.dz)

theorem exists_bounded_divisor_eventually_eq (d : u ∈ Y.Div) (p : 0 ≤ c) (w : Within z W {p | 0 < F p} c u) :
    ∃ v ∈ Y.Div, (∀ p, |v p| ≤ c * z p) ∧ ∀ᶠ l : ℕ in atTop, ∀ p, 0 < (F ⊓ (W - (l : ℝ) • z)) p → v p = u p := by
  have := h.dz
  refine ⟨(u ⊓ c • z) ⊔ -(c • z), by divisor, fun x => ?_, Eventually.mono w fun l w x q => ?_⟩
  · have := mul_nonneg p (h.nonneg x); simp only [Pi.sup_apply, Pi.inf_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; clear * - this; grind
  · have := w x (lt_min_iff.1 q).1 (sub_pos.1 (lt_min_iff.1 q).2)
    simp only [Pi.sup_apply, Pi.inf_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; clear * - this; grind

end IsBand

theorem eventually_rich_atTop_swap {Q : ℕ → Sheaves P → Prop} (h : ∀ᶠ l in atTop, ∀ᶠ T in Y.rich, Q l T) : ∀ᶠ T in Y.rich, ∀ᶠ l in atTop, Q l T := by
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  exact (eventually_countable_forall.2 fun l => eventually_imp_distrib_left.2 (h l)).mono fun T h => eventually_atTop.2 ⟨n, h⟩

variable (T z W F) in
def Tame (x : T.Ring) (a b : ℝ) : Prop := ∀ᶠ l : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ c χ M, T.IsTest (fun _ => True) c χ →
  T.LiesOn (F ⊓ (W - (l : ℝ) • z)) M → |T.act x χ M| ≤ c * (a * T.mass M + b * slope T δ M z)

namespace Tame
variable {x y : T.Ring}

theorem of_le (h : Tame T z W F x a b) (l : ∀ c χ M, T.IsTest (fun _ => True) c χ → |T.act y χ M| ≤ |T.act x χ M|) : Tame T z W F y a b :=
  Eventually.mono h fun _ h => h.mono fun _ h c χ M t m => (l c χ M t).trans (h c χ M t m)

theorem mono (h : Tame T z W F x a b) (l : a ≤ a') (k : b ≤ b') : Tame T z W F x a' b' :=
  Eventually.mono h fun _ h => h.mono fun δ h c χ M t m => (h c χ M t m).trans (by
    have := t.nonneg; have := T.mass_nonneg M; have := slope_nonneg (δ := δ) (M := M) (z := z); gcongr)

theorem add (h : Tame T z W F x a b) (k : Tame T z W F y a' b') : Tame T z W F (x + y) (a + a') (b + b') := by
  filter_upwards [h, k] with l h k
  filter_upwards [h, k] with δ h k c χ M t m
  grw [map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, h c χ M t m, k c χ M t m]; apply le_of_eq; ring

theorem mul (h : Tame T z W F x a b) (k : T.NormLE y R) : Tame T z W F (x * y) (R * a) (R * b) :=
  Eventually.mono h fun _ h => h.mono fun δ h c χ M t m => by rw [map_mul]; exact (h _ _ M (k thick_top t) m).trans_eq (by ring)

theorem of_normLE (k : T.NormLE x a) : Tame T z W F x a 0 :=
  .of_forall fun _ => .of_forall fun _ _ _ _ t _ => ((k thick_top t).le trivial).trans_eq (by ring)

theorem log_add (h : Tame T z W F (T.log u) a b) (k : Tame T z W F (T.log v) a' b') (d : u ∈ T.Div) (e : v ∈ T.Div) :
    Tame T z W F (T.log (u + v)) (a + a') (b + b') :=
  (h.add k).of_le fun c χ M t => by rw [← op_X, thick_top.op_X_add t.additive trivial d e]; simp [op_X]

theorem log_smul (h : Tame T z W F (T.log u) a b) (d : u ∈ T.Div) (c : ℝ) : Tame T z W F (T.log (c • u)) (|c| * a) (|c| * b) :=
  (h.mul (normLE_const c)).of_le fun _ χ M t => by rw [← op_X, thick_top.op_X_smul t trivial d, map_mul, AlgHom.commutes]; simp [op_X]

end Tame

theorem eventually_tame_null {ζ : Poly P} (h : IsBand Y z W) (d : F ∈ Y.Div) (n : ∀ᶠ l : ℕ in atTop, ζ ∈ Y.null (F ⊓ (W - (l : ℝ) • z))) :
    ∀ᶠ T in Y.rich, Tame T z W F (aeval T.log ζ) 0 0 :=
  (eventually_rich_atTop_swap (n.mono fun l n => eventually_null n (inf_div d (h.deep l)))).mono fun _ h => h.mono fun _ h => .of_forall fun _ _ _ _ t m => by
    simpa [op_apply] using h (t.mono fun _ _ => trivial) m

theorem exists_bound (C : ℕ) : ∃ B > 0, ∀ {P} (T : Sheaves P), T.C = C → T.price 1 = B := by
  obtain ⟨n, h⟩ := price_exists_degreeNormBound_eq_pow C
  exact ⟨_, by positivity, fun T e => h T e 1⟩

theorem exists_tame_within (C : ℕ) : ∃ B > 0, ∀ {P} {Y : Space P} {z W F u : P → ℝ} {c : ℝ}, IsBand Y z W → F ∈ Y.Div → u ∈ Y.Div → 0 < c →
    Within z W {p | 0 < F p} c u → ∀ᶠ T in Y.rich, ∀ K, Rules T C K → T.Dom 1 z → Tame T z W F (T.log u) 0 (B * c) := by
  obtain ⟨B, pos, e⟩ := exists_bound C
  refine ⟨8 * B * (1 + 2 ^ C), by positivity, fun {P Y z W F u c} h f d p w => ?_⟩
  obtain ⟨v, dv, l, same⟩ := h.exists_bounded_divisor_eventually_eq d p.le w
  filter_upwards [eventually_div dv, eventually_tame_null (ζ := X u - X v) h f (same.mono fun l e => by
    rw [mem_null, map_sub, mk_X, mk_X, cls_congr e, sub_self])] with T dv n K r dz
  have : Tame T z W F (T.log v) 0 (8 * B * (1 + 2 ^ C) * c) := .of_forall fun _ => (r.abs_op_le h.nonneg dz dv p l).mono fun δ x c χ M t _ => by
    simpa [op_X, e T r.const, Objects.cost, r.const] using x c χ M t
  simpa using n.add this

theorem eventually_mass_twist (h : IsBand Y z W) (f : F ∈ Y.Div) (d : u ∈ Y.Div) (w : ∀ ε > 0, Within z W {p | 0 < F p} ε u) :
    ∀ᶠ T in Y.rich, Rules T C K → T.Dom 1 z → ∀ b > 0, ∀ᶠ l : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ M, T.LiesOn (F ⊓ (W - (l : ℝ) • z)) M →
      T.mass (T.twist u M) ≤ T.mass M + b * slope T δ M z := by
  choose v dv le same using fun n : ℕ => h.exists_bounded_divisor_eventually_eq d (c := 1 / (n + 1)) (by positivity) (w _ (by positivity))
  filter_upwards [eventually_div d, eventually_countable_forall.2 fun n => (eventually_div (dv n)).and
    (eventually_rich_atTop_swap ((same n).mono fun l => eventually_twist (inf_div f (h.deep l)) (dv n) d))] with T d k r dz b pos
  obtain ⟨L, x⟩ := r.mass_twist_le h.nonneg dz d
  have lim (L : ℝ) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
  obtain ⟨n, s, s'⟩ := (((lim L).eventually_le_const (u := b) (by simpa)).and ((lim 12).eventually_le_const (u := 1) (by simp))).exists
  filter_upwards [(k n).2] with l e
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (n + 1) by positivity)] with δ q M m
  have := slope_nonneg (δ := δ) (M := M) (z := z)
  grw [x _ δ _ _ q.1 q.2.le s' (k n).1 (le n) (thick_liesOn _) e M m, s]

theorem exists_tame_convex (C : ℕ) (K : ℝ) (L : Polynomial ℝ) : ∃ A, ∀ {P} {Y : Space P} {z W F H u v : P → ℝ}, IsBand Y z W → F ∈ Y.Div → H ∈ Y.Div →
    u ∈ Y.Convex → v ∈ Y.Convex → (∀ ε > 0, Within z W {p | 0 < F p} ε (u + v - (2 : ℝ) • H)) →
    ∀ᶠ T in Y.rich, Rules T C K → T.Dom 1 z → T.Dom 1 H → ∀ b > 0, Tame T z W F (Polynomial.aeval (T.shift u) L) A b := by
  induction L using Polynomial.induction_on' with
  | add _ _ x y =>
    obtain ⟨⟨A, x⟩, B, y⟩ := And.intro x y
    exact ⟨A + B, fun h f d u v w => ((x h f d u v w).and (y h f d u v w)).mono fun T ⟨x, y⟩ r dz dH b p => by
      simpa using (x r dz dH _ (half_pos p)).add (y r dz dH _ (half_pos p))⟩
  | monomial j s =>
    obtain ⟨E, hE⟩ : ∃ E, E = (2 * (2 * K * j + 1)) ^ C := ⟨_, rfl⟩
    refine ⟨(|s| + 1) * (K * E), fun {P Y z W F H u v} h f d cu cv w => ?_⟩
    have de (n : ℕ) : (n * j : ℝ) • (u + v - (2 : ℝ) • H) ∈ Y.Div := by have := Space.mem_div cu; have := Space.mem_div cv; divisor
    filter_upwards [eventually_nef cu, eventually_nef cv, eventually_countable_forall.2 fun n => (eventually_div (de n)).and
      (eventually_mass_twist (C := C) (K := K) h f (de n) (Within.little w h.nonneg _))] with T cu cv k r dz dH b p
    have pK := r.pos
    have pE : 0 < E := by rw [hE]; positivity
    have pow : T.shift u ^ j = T.shift ((j : ℝ) • u) := by
      clear * - cu
      induction j with
      | zero => simp [shift_zero]
      | succ j i => rw [pow_succ, i, ← shift_add (T.Div.smul_mem _ (T.mem_div cu)) (T.mem_div cu)]; simp [add_smul]
    suffices Tame T z W F (T.shift ((j : ℝ) • u)) (K * E) (b / (|s| + 1)) by
      rw [Polynomial.aeval_monomial, pow, mul_comm (algebraMap _ _ _)]
      exact (this.mul ((normLE_const s).mono (b := |s| + 1) (by simp))).mono le_rfl (le_of_eq (by field_simp))
    filter_upwards [(Set.finite_Iic ⌊K⌋₊).eventually_all.2 fun n _ => (k n).2 r dz (b / (|s| + 1) / (K * E)) (by positivity)] with l x
    filter_upwards [(Set.finite_Iic ⌊K⌋₊).eventually_all.2 x] with δ x c χ M t m
    rw [act_shift (T.Div.smul_mem _ (T.mem_div cu))]
    refine (t.le trivial).trans (mul_le_mul_of_nonneg_left ((r.segre (T.Nef.smul_mem j.cast_nonneg cu) (T.Nef.smul_mem j.cast_nonneg cv)
      (c := E * (T.mass M + b / (|s| + 1) / (K * E) * slope T δ M z)) fun n le => ?_).trans_eq (by field_simp)) t.nonneg)
    rw [show (n : ℝ) • ((j : ℝ) • u + (j : ℝ) • v) = (2 * n * j : ℝ) • H + (n * j : ℝ) • (u + v - (2 : ℝ) • H) by module,
      T.twist_add (T.Div.smul_mem _ dH.div) (k n).1]
    have : T.Dom (2 * K * j + 1) ((2 * n * j : ℝ) • H) := (dH.smul (abs_of_nonneg (by positivity)).le).mono (by grw [le]; linarith)
    grw [this.mass_le (le_add_of_nonneg_left (by positivity)), Objects.cost, r.const, ← hE, x n (Nat.le_floor le) M m]

theorem exists_tame (C : ℕ) (K : ℝ) : ∃ A > 0, ∀ {P} {Y : Space P} {z W F H u : P → ℝ}, IsBand Y z W → F ∈ Y.Div → H ∈ Y.Div → u ∈ Y.Div →
    NearConvex Y z W {p | 0 < F p} (H + u) → NearConvex Y z W {p | 0 < F p} (H - u) →
    ∀ᶠ T in Y.rich, Rules T C K → T.Dom 1 z → T.Dom 1 H → ∀ b > 0, Tame T z W F (T.log u) A b := by
  obtain ⟨A, x⟩ := exists_tame_convex C K ((.X * (exists_logPoly (2 * C)).choose).comp (1 - .X))
  obtain ⟨B, pB, y⟩ := exists_tame_within C
  obtain ⟨E, pE, price⟩ := exists_bound C
  refine ⟨|A| + E, by positivity, fun {P Y z W F H u} h f d du ⟨v', c', w'⟩ ⟨v, c, w⟩ => ?_⟩
  have de : v - (H - u) ∈ Y.Div := sub_mem (Space.mem_div c) (sub_mem d du)
  filter_upwards [x h f d c c' fun ε p => by convert (w _ (half_pos p)).add (w' _ (half_pos p)) using 1; exacts [by ring, by module], eventually_div de,
    eventually_div (Space.mem_div c), eventually_countable_forall.2 fun n : ℕ => y (c := 1 / (n + 1)) h f de (by positivity) (w _ (by positivity))]
    with T x de dv y r dz dH b p
  obtain ⟨n, s⟩ := exists_nat_one_div_lt (show 0 < b / 2 / B by positivity)
  replace x : Tame T z W F (T.log (-v)) A (b / 2) := by simpa [log, todd, Polynomial.aeval_comp, r.const] using x r dz dH _ (half_pos p)
  have := (x.log_add (.of_normLE (normLE_todd_log le_rfl dH).2) (neg_mem dv) dH.div).log_add (y n K r dz) (add_mem (neg_mem dv) dH.div) de
  rw [show -v + H + (v - (H - u)) = u by abel, price T r.const] at this
  exact this.mono (by simp [le_abs_self]) (by grw [s]; apply le_of_eq; field_simp; ring)

end FormsAsCovers.Near
