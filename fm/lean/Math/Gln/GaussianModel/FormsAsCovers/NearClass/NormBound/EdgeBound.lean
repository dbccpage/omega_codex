import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Tame
import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.FormalIdentity
import Gln.GaussianModel.FormsAsCovers.SheafTests.GluingLabels
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace FormsAsCovers.Near
open Tests Space Sheaves Filter Topology Finset
open MvPolynomial (X aeval)
variable {P : Type} {T : Sheaves P} {Y : Space P} {C k : ℕ} {K R s c : ℝ} {M N : T.Ob} {z W F F' G D u v ξ η : P → ℝ} {a b : Fin k → P → ℝ}

theorem ample_le : ample Y C K ≤ Y.rich := fun _ h => ⟨0, zero_mem _, Eventually.mono h fun _ h _ _ => h⟩

theorem ample_rules : ∀ᶠ T in ample Y C K, Rules T C K := ⟨0, zero_mem _, .of_forall fun _ r _ => r⟩

theorem ample_dom (d : u ∈ Y.Div) (p : 0 < R) : ∀ᶠ T in ample Y C K, T.Dom R u := by
  obtain ⟨H, h⟩ := exists_dominates d
  exact ⟨R⁻¹ • H, Y.Convex.smul_mem (by positivity) h.convex, h.eventually.mono fun T h _ n => h R (by simpa [smul_sub, p.ne'] using T.Nef.smul_mem p.le n)⟩

theorem ample_normLE (C K) (ζ : MvPolynomial Y.Div ℝ) : ∃ R > 0, ∀ᶠ T in ample Y C K, T.NormLE (aeval (fun u : Y.Div => T.log u) ζ) R := by
  induction ζ using MvPolynomial.induction_on with
  | C a => exact ⟨|a| + 1, by positivity, .of_forall fun T => by rw [MvPolynomial.aeval_C]; exact (normLE_const a).mono (by simp)⟩
  | add _ _ x y =>
    obtain ⟨⟨a, p, x⟩, b, q, y⟩ := And.intro x y
    exact ⟨_, add_pos p q, (x.and y).mono fun T h => by simpa using h.1.add h.2⟩
  | mul_X _ u x =>
    obtain ⟨⟨a, p, x⟩, b, q, y⟩ := And.intro x (exists_bound C)
    refine ⟨_, mul_pos p q, ?_⟩
    filter_upwards [x, ample_rules, ample_dom u.2 one_pos] with T x r d
    simpa [y T r.const] using x.mul (normLE_todd_log le_rfl d).2

theorem aeval_theta (h : ξ ∈ Y.Div) (h' : η ∈ Y.Div) :
    aeval (fun u : Y.Div => T.log u) (geom k (X ⟨ξ, h⟩) (-X ⟨η, h'⟩) : MvPolynomial Y.Div ℝ) = aeval T.log (theta k ξ η) := by simp [theta, geom]

variable (Y C K z W F) in
def tame : Ideal (MvPolynomial Y.Div ℝ) where
  carrier := {ζ | ∃ b, ∀ᶠ T in ample Y C K, ∀ a > 0, Tame T z W F (aeval (fun u : Y.Div => T.log u) ζ) a b}
  zero_mem' := ⟨0, .of_forall fun T a p => by simpa using (Tame.of_normLE (T := T) (normLE_const 0)).mono (a' := a) (by simpa using p.le) le_rfl⟩
  add_mem' := fun ⟨b, x⟩ ⟨b', y⟩ => ⟨b + b', (x.and y).mono fun T h a p => by simpa using (h.1 _ (half_pos p)).add (h.2 _ (half_pos p))⟩
  smul_mem' ζ _ := fun ⟨b, x⟩ => let ⟨R, q, y⟩ := ample_normLE C K ζ; ⟨R * b, (x.and y).mono fun T h a p => by
    rw [smul_eq_mul, mul_comm ζ, map_mul]; exact ((h.1 _ (div_pos p q)).mul h.2).mono (mul_div_cancel₀ _ q.ne').le le_rfl⟩

theorem prod_null (l : List (P → ℝ)) (d : ∀ u ∈ l, u ∈ Y.Div) (e : ∀ p, 0 < D p → ∃ u ∈ l, u p = 0) : (l.map X).prod ∈ Y.null D := by
  induction l generalizing D with
  | nil => exact null_empty fun p q => by simpa using e p q
  | cons u l i =>
    rw [List.forall_mem_cons] at d
    exact X_mul_mem (i d.2 fun p q => by simpa [abs_pos.1 (lt_min_iff.1 q).2] using e p (lt_min_iff.1 q).1) d.1

section
variable (h : IsBand Y z W) (f : F ∈ Y.Div)
include h f

theorem Within.mem_tame (w : Within z W {p | 0 < F p} c u) (d : u ∈ Y.Div) : X ⟨u, d⟩ ∈ tame Y C K z W F := by
  obtain ⟨B, -, x⟩ := exists_tame_within C
  refine ⟨B * max c 1, ?_⟩
  filter_upwards [ample_le (x h f d (by positivity) (w.of_le h.nonneg (le_max_left c 1))), ample_rules, ample_dom h.dz one_pos] with T x r dz a p
  simpa using (x K r dz).mono p.le le_rfl

theorem NearFlat.mem_tame {S} (w : NearFlat Y z W S u) (l : {p | 0 < F p} ⊆ S) (d : u ∈ Y.Div) : X ⟨u, d⟩ ∈ tame Y C K z W F := by
  obtain ⟨v₀, c, w, ⟨v, cv, wv⟩, v', cv', wv'⟩ := w
  have dv := Space.mem_div cv
  obtain ⟨b, x⟩ := Within.mem_tame (C := C) (K := K) h f (c := c + |(-1 : ℝ)| * 1) (u := u - v)
    (by convert (w.add ((wv 1 one_pos).smul (-1))).mono l using 1; module) (sub_mem d dv)
  obtain ⟨A, pA, y⟩ := exists_tame C K
  have up : NearConvex Y z W S v := ⟨v, cv, fun ε p => .of_forall fun _ x _ _ => by simpa using mul_nonneg p.le (h.nonneg x)⟩
  have down : NearConvex Y z W S (-v) := ⟨v', cv', fun ε p => by convert (wv _ (half_pos p)).add (wv' _ (half_pos p)) using 1; exacts [by ring, by module]⟩
  refine ⟨b + 1, ?_⟩
  filter_upwards [x, ample_rules, ample_dom h.dz one_pos, ample_dom Y.Div.zero_mem one_pos, ample_le (eventually_div dv), ample_le (eventually_div d),
    ample_le (eventually_countable_forall.2 fun n : ℕ => y h f (zero_mem _) (Y.Div.smul_mem (n + 1 : ℝ) dv)
      ((up.smul (c := n + 1) h.nonneg (by positivity)).congr fun p m => ⟨l m, by simp⟩)
      ((down.smul (c := n + 1) h.nonneg (by positivity)).congr fun p m => ⟨l m, by simp⟩))] with T x r dz d₀ dv du y a p
  obtain ⟨n, s⟩ := exists_nat_one_div_lt (div_pos p pA)
  have := (y n r dz d₀ (n + 1) (by positivity)).log_smul (T.Div.smul_mem _ dv) (n + 1 : ℝ)⁻¹
  rw [inv_smul_smul₀ (by positivity), abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)] at this
  rw [MvPolynomial.aeval_X] at x
  simpa using (x (a - (n + 1 : ℝ)⁻¹ * A) (by rwa [gt_iff_lt, sub_pos, ← lt_div_iff₀ pA, ← one_div])).log_add this (sub_mem du dv) dv

theorem IsEdge.tame (E : IsEdge Y z W G ξ η a b) (l : ∀ p, 0 < F p → 0 < G p) (pos : 0 < s) (half : s ≤ 2⁻¹) (I J : Finset (Fin k))
    (x : ∀ p, 0 < F p → ∀ i, if i ∈ I then a i p < s * W p else 3 * (s * W p) < a i p)
    (y : ∀ p, 0 < F p → ∀ i, if i ∈ J then b i p < s * W p else 3 * (s * W p) < b i p) :
    ∃ B, ∀ᶠ T in ample Y C K, ∀ A > 0, Tame T z W F (aeval T.log (theta k ξ η)) A B := by
  simp only [← aeval_theta E.left.div E.right.div]
  obtain ⟨c, twice⟩ := E.twice
  obtain ⟨π, e⟩ := Y.Div.subtype.exists_leftInverse_of_injective Y.Div.ker_subtype
  replace e {u} (d : u ∈ Y.Div) : π u = ⟨u, d⟩ := congr($e ⟨u, d⟩)
  obtain ⟨m, m₁, m₂⟩ := exists_ge_ge c (|c| / s)
  let A := {p | 0 < F p ∧ m * z p < W p}
  have null (ζ : MvPolynomial Y.Div ℝ) (n : ∀ D : P → ℝ, (∀ p, 0 < D p → p ∈ A) → MvPolynomial.rename Subtype.val ζ ∈ Y.null D) :
      Ideal.Quotient.mk (Near.tame Y C K z W F) ζ = 0 := by
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨0, ample_le ((eventually_tame_null h f ((tendsto_natCast_atTop_atTop.eventually_ge_atTop m).mono
      fun l le => n _ fun p q => ⟨(lt_min_iff.1 q).1, ?_⟩)).mono fun T t a p => ?_)⟩
    · exact (mul_le_mul_of_nonneg_right le (h.nonneg p)).trans_lt (sub_pos.1 (lt_min_iff.1 q).2)
    · rw [MvPolynomial.aeval_rename] at t; exact t.mono p.le le_rfl
  let cl : (P → ℝ) →+ _ := .mk' (fun u => Ideal.Quotient.mk (Near.tame Y C K z W F) (X (π u))) fun u v => by
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    exact null _ fun D _ => by simp [Space.mem_null, cls_add (π u).2 (π v).2]
  have val {u} (d : u ∈ Y.Div) : cl u = Ideal.Quotient.mk _ (X ⟨u, d⟩) := by rw [← e d]; rfl
  have o : Obeys Y A cl := fun L d n => by
    refine Eq.trans ?_ (null (L.map fun u => X (π u)).prod fun D q => ?_)
    · rw [map_list_prod, List.map_map]; rfl
    · rw [map_list_prod, List.map_map, List.map_congr_left (g := X) fun u m => by simp [e (d u m)]]
      exact prod_null L d fun p m => n p (q p m)
  have pW (p) (q : 0 < F p) : 0 < s * W p ∧ 2 * (s * W p) ≤ W p := by
    obtain ⟨c, -, n⟩ := E.below
    have : 0 < W p := not_le.1 fun w => (l p q).ne' (by simpa [w] using n p)
    exact ⟨by positivity, by nlinarith⟩
  have least {ξ} {a : Fin k → P → ℝ} {I : Finset (Fin k)} (fr : IsNearFrame Y z W G ξ a)
      (x : ∀ p, 0 < F p → ∀ i, if i ∈ I then a i p < s * W p else 3 * (s * W p) < a i p) : Least Y A cl I (fun i => a i - ξ) (-ξ) := by
    refine ⟨neg_mem fr.div, fun i => sub_mem (fr.memDivisors i) fr.div, fun i m => ?_, fun p _ i _ => by simpa using fr.nonneg i p, fun p q => ?_⟩
    · rw [val (sub_mem (fr.memDivisors i) fr.div), Ideal.Quotient.eq_zero_iff_mem]
      exact (fr.flat i).mem_tame h f (fun p q => ⟨l p q, by have := x p q i; rw [ite_eq_left m] at this; linarith [pW p q]⟩) _
    · obtain ⟨i, n⟩ := fr.zero p (l p q.1)
      exact ⟨i, by_contra fun m => by have := x p q.1 i; rw [ite_eq_right m] at this; linarith [pW p q.1], by simp [n]⟩
  have := o.theta (least E.left x) (least E.right y) (Y.Div.smul_mem |c| h.dz) (smul_nonneg (abs_nonneg c) h.nonneg) (fun u d n => ?_) fun p q j m => ?_
  · rw [val E.left.div, val E.right.div, ← map_neg, ← map_geom, Ideal.Quotient.eq_zero_iff_mem, Fintype.card_fin] at this
    exact this
  · rw [val d, Ideal.Quotient.eq_zero_iff_mem]
    exact Within.mem_tame h f (c := |c|) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop m).mono fun l le p q w =>
      n p ⟨q, (mul_le_mul_of_nonneg_right le (h.nonneg p)).trans_lt w⟩) d
  · have small : |c| * z p < s * W p := by
      have : 0 ≤ z p := h.nonneg p
      grw [(div_le_iff₀' pos).1 m₂, mul_assoc]; exact mul_lt_mul_of_pos_left q.2 pos
    have le := mul_le_mul_of_nonneg_right (le_abs_self c) (show 0 ≤ z p from h.nonneg p)
    have xj := x p q.1 j; have yj := y p q.1 j
    simp only [mem_inter.1 m, ite_true] at xj yj
    obtain ⟨i, ne, w⟩ := twice p j (l p q.1) ((mul_le_mul_of_nonneg_right m₁ (h.nonneg p)).trans_lt q.2) (by linarith [pW p q.1])
    refine ⟨i, ?_, ne, by simp; linarith⟩
    have xi := x p q.1 i; have yi := y p q.1 i; have pa := E.left.nonneg i p; have pb := E.right.nonneg i p
    clear * - xi yi pa pb w xj yj le small; grind

end

theorem exists_scales {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → P → ℝ) (du : ∀ i, u i ∈ Y.Div) (dW : W ∈ Y.Div) (d : G ∈ Y.Div) (n : 0 ≤ G)
    (b : Below G (W ⊔ 0)) : ∃ (κ : Type) (_ : Fintype κ) (F : κ → P → ℝ), ∑ x, F x = G ∧ ∀ x, F x ∈ Y.Div ∧ 0 ≤ F x ∧ F x ≤ G ∧
      ∃ s > 0, s ≤ 2⁻¹ ∧ ∃ S : Finset ι, ∀ p, 0 < F x p → ∀ i, if i ∈ S then u i p < s * W p else 3 * (s * W p) < u i p := by
  obtain ⟨c, pc, b⟩ := b
  let s (n : Fin (Fintype.card ι + 1)) : ℝ := 2⁻¹ / 8 ^ n.1
  have ps n : 0 < s n := by positivity
  choose F dF hF using fun x : _ × Finset ι => exists_min (Y := Y)
    (a := fun i : Option ι => i.elim (s x.1 • W) fun i => if i ∈ x.2 then s x.1 • W - u i else u i - (3 : ℝ) • s x.1 • W)
    (by rintro (_ | i) <;> dsimp only [Option.elim] <;> (try split) <;> divisor) univ_nonempty
  have pos x : 0 ≤ (2 * c / s x.1) • F x ⊔ 0 := le_sup_right
  obtain ⟨D, h, e⟩ := exists_parts univ (fun x => by divisor) pos d n fun p => by
    rw [Finset.sum_apply]
    obtain w | w := le_or_gt (W p) 0
    · rw [show G p = 0 by simpa [w] using b p]; exact sum_nonneg fun x _ => pos x p
    obtain ⟨m, gap⟩ : ∃ m, ∀ i, u i p ≤ s m * W p / 2 ∨ 4 * (s m * W p) ≤ u i p := by
      by_contra! x
      choose i x using x
      obtain ⟨m, m', ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
      have lt {m m'} (l : m < m') : 8 * (s m' * W p) ≤ s m * W p := by
        have : (8 : ℝ) ^ (m.1 + 1) ≤ 8 ^ m'.1 := pow_le_pow_right₀ (by simp) l
        simp only [s]; grw [← this]; apply le_of_eq; field_simp; ring
      obtain l | l := ne.lt_or_gt <;> linarith [lt l, x m', e ▸ x m]
    refine le_trans ?_ (single_le_sum (f := fun x => ((2 * c / s x.1) • F x ⊔ 0) p) (fun x _ => pos x p) (mem_univ (m, ({i | u i p ≤ s m * W p / 2} : Finset ι))))
    have : s m * W p / 2 ≤ F (m, univ.filter (u · p ≤ s m * W p / 2)) p := by
      have := mul_pos (ps m) w
      obtain ⟨_ | i, -, e⟩ := (hF (m, univ.filter (u · p ≤ s m * W p / 2)) p).2 <;> rw [← e]
      · simp; linarith
      · by_cases q : u i p ≤ s m * W p / 2
        · simp [q]; linarith
        · simp [q]; linarith [(gap i).resolve_left q]
    refine le_max_of_le_left (((le_abs_self _).trans (b p)).trans ?_)
    have q := ps m
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sup_apply, Pi.zero_apply, max_eq_left w.le]
    grw [← this]; apply le_of_eq; field_simp
  refine ⟨_, inferInstance, D, e, fun x => ⟨(h x).1, (h x).2.1, (h x).2.2.trans inf_le_left, s x.1, ps _, div_le_self (by simp) (one_le_pow₀ (by simp)), x.2, fun p q i => ?_⟩⟩
  have q : 0 < 2 * c / s x.1 * F x p := by simpa using q.trans_le (((h x).2.2.trans inf_le_right) p)
  have := (pos_of_mul_pos_right q (by have := ps x.1; positivity)).trans_le ((hF x p).1 (some i) (mem_univ _))
  by_cases m : i ∈ x.2 <;> simpa [m] using this

variable (T) in
def KilledByDominatedDivisor (c : ℝ) (F : P → ℝ) (M : T.Ob) : Prop := ∃ G, 0 ≤ G ∧ T.Dom c G ∧ T.Kills G M ∧ ∀ N, T.LiesOn G N → T.LiesOn F N

namespace KilledByDominatedDivisor
variable (h : KilledByDominatedDivisor T c F M)
include h

theorem liesOn : T.LiesOn F M := let ⟨_, _, _, k, l⟩ := h; l _ k.liesOn
theorem mono (l : F ≤ F') : KilledByDominatedDivisor T c F' M := let ⟨G, p, d, k, m⟩ := h; ⟨G, p, d, k, fun N n => (m N n).mono fun p _ => l p⟩
theorem inherits (i : Inherits T M N) (l : c ≤ 1 := by norm_num) : KilledByDominatedDivisor T c F N := let ⟨G, p, d, k, m⟩ := h; ⟨G, p, d, i p (d.mono l) k, m⟩

theorem cone (e : T.Eff D) : KilledByDominatedDivisor T (c + c) F (T.cone D M) := by
  obtain ⟨G, p, d, k, m⟩ := h
  obtain ⟨A, t, -, x⟩ := T.rotate (T.ext_cone e M)
  exact ⟨_, add_nonneg p p, d.add d, T.kills_ext t p p k ((x _).2 (T.kills_twist _ k)), fun N n => m N (n.of_le 2 (by simp [two_mul]))⟩

end KilledByDominatedDivisor

theorem Rules.abs_le (r : Rules T C K) (n : 0 ≤ z) (d : T.Dom s z) (p : 0 < s) {t} (add : T.Additive (fun _ => True) t) {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (x : ∀ N, Inherits T M N → T.LiesOn z N → |t N| ≤ a * T.mass N) (y : ∀ᶠ δ in 𝓝[>] 0, ∀ N, Inherits T M N → |t N| ≤ a * T.mass N + b * slope T δ N z) :
    |t M| ≤ K * (a + b * s) * T.mass M := by
  obtain ⟨m, pm, y⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_inv_atTop_nhdsGT_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const p)).eventually y)).exists
  refine r.even (Z := s⁻¹ • z) (smul_nonneg (by positivity) n) ((d.smul (abs_of_pos (by positivity)).le).mono (inv_mul_cancel₀ p.ne').le) pm (by positivity) add
    (fun N i l => (x N i l.of_smul).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (T.mass_nonneg N))) fun N i => (y N i).trans ?_
  rw [smul_smul, ← mul_inv, mass_cone_eq (by positivity), Function.comp_apply, ← sub_nonneg]
  have := T.mass_nonneg N; have q := slope_nonneg (δ := (m * s)⁻¹) (M := N) (z := z)
  generalize slope T _ N z = x at q
  exact le_of_le_of_eq (b := b * s * T.mass N + a / s * x) (by positivity) (by field_simp; ring)

variable (Y k z ξ η) in
def IsThom (Θ : Poly P) : Prop := ∃ γ : MvPolynomial Y.Div ℝ, γ ∈ Ideal.span (X '' {v : Y.Div | ∃ c, ∀ p, |v.1 p| ≤ c * z p}) ∧
  γ.IsHomogeneous (k - 1) ∧ Θ = theta k ξ η + γ.rename Subtype.val

theorem IsThom.tame {Θ} (thom : IsThom Y k z ξ η Θ) (h : IsBand Y z W) (f : F ∈ Y.Div)
    (x : ∃ B, ∀ᶠ T in ample Y C K, ∀ A > 0, Tame T z W F (aeval T.log (theta k ξ η)) A B) :
    ∃ B, ∀ᶠ T in ample Y C K, ∀ A > 0, Tame T z W F (aeval T.log Θ) A B := by
  obtain ⟨⟨B, x⟩, γ, m, -, rfl⟩ := And.intro x thom
  obtain ⟨B', y⟩ : γ ∈ Near.tame Y C K z W F := Ideal.span_le.2 (by
    rintro _ ⟨v, ⟨c, l⟩, rfl⟩
    exact Within.mem_tame (c := c) h f (Eventually.of_forall fun _ p _ _ => l p) v.2) m
  exact ⟨B + B', (x.and y).mono fun T h a p => by simpa [MvPolynomial.aeval_rename, Function.comp_def] using (h.1 _ (half_pos p)).add (h.2 _ (half_pos p))⟩

theorem IsThom.exists_eq {Θ} (thom : IsThom Y k z ξ η Θ) (d : ξ ∈ Y.Div) (e : η ∈ Y.Div) : ∃ γ : MvPolynomial Y.Div ℝ, γ.rename Subtype.val = Θ := by
  obtain ⟨γ, -, -, rfl⟩ := thom
  exact ⟨geom k (X ⟨ξ, d⟩) (-X ⟨η, e⟩) + γ, by simp [theta, geom]⟩

theorem IsEdge.small (E : IsEdge Y z W G ξ η a b) {Θ} (thom : IsThom Y k z ξ η Θ) (h : IsBand Y z W) (C K) (pc : 0 < c) : ∃ B > 0, ∀ᶠ T in ample Y C K, ∀ s > 0, T.Dom s z →
    DeepNorm T z W (fun M => T.LiesOn z M ∧ KilledByDominatedDivisor T 1 G M) Θ s →
    ∀ᶠ l : ℕ in atTop, NormOn T (fun M => T.Kills (c • G) M ∧ KilledByDominatedDivisor T 1 (W - (l : ℝ) • z) M) Θ (B * s) := by
  obtain ⟨κ, _, F, e, x⟩ := exists_scales (Sum.elim a b) (by simp [E.left.memDivisors, E.right.memDivisors]) h.dW (Y.Div.smul_mem c E.div) (smul_nonneg pc.le E.nonneg)
    (let ⟨m, p, l⟩ := E.below; ⟨|c| * m, by positivity, fun x => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, l x, mul_assoc]⟩)
  choose dF pF le r pr half S x using x
  choose B hB using fun i => thom.tame h (dF i) <| E.tame (C := C) (K := K) h (dF i) (fun p q => pos_of_mul_pos_right (q.trans_le (le i p)) pc.le) (pr i) (half i) (S i).toLeft (S i).toRight
    (fun p q j => by simpa using x i p q (.inl j)) fun p q j => by simpa using x i p q (.inr j)
  obtain ⟨A, pA, lA⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (B i))).exists
  refine ⟨K ^ 2 * (1 + A) + 1, by positivity, ?_⟩
  filter_upwards [eventually_all.2 hB, ample_rules, eventually_all.2 fun t : Finset κ => ample_dom (R := 2⁻¹) (sum_mem (t := t) fun i _ => dF i) (by simp),
    ample_le (eventually_all.2 fun i => eventually_countable_forall.2 fun l : ℕ => eventually_inf (dF i) (h.deep l))] with T tame r dom inf s ps dz deep
  filter_upwards [deep, eventually_all.2 fun i => (tame i s ps).mono le_rfl (lA i)] with l deep tame n χ t M m
  have add := thick_top.additive_op t.additive Θ
  have := t.nonneg; have := r.pos; have := T.mass_nonneg M
  refine ((r.cut pF dom (e ▸ m.1)).abs_le (a := K * (s * n + n * A * s)) thick_top (by simp) add (by positivity) ?_).trans
    (le_of_sub_nonneg (le_of_le_of_eq (b := s * n * T.mass M) (by positivity) (by ring)))
  rintro N ⟨j, i, kill⟩
  have dF : T.Dom 1 (F i) := by simpa using (dom {i}).mono (R' := 1) (by norm_num)
  have on {N'} (j' : Inherits T N N') := And.intro (j' (pF i) dF kill).liesOn ((m.2.inherits j).inherits j').liesOn
  exact r.abs_le h.nonneg dz ps add (by positivity) (by positivity) 
    (fun N' j q => deep t ⟨⟨q, _, pF i, dF, j (pF i) dF kill, fun _ x => x.of_le c fun p _ => le i p⟩, (on j).2⟩)
    ((tame i).mono fun δ x N' j => (x n χ N' t (inf i l _ (on j).1 (on j).2)).trans_eq (by ring))

theorem NormOn.abs_mul_le {ζ χ} (h : NormOn T (fun M => T.Kills ((4 : ℝ) • G) M ∧ KilledByDominatedDivisor T 1 F M) ζ s) (ps : 0 ≤ s) (dG : T.Dom 1 G) (du : T.Dom 1 u) (dv : v ∈ T.Div)
    (l : ∀ p, |v p| ≤ G p) (m : KilledByDominatedDivisor T 2⁻¹ F M) (e : T.twist (-u) M = T.twist (-v) M) (t : T.IsTest (fun _ => True) c χ) :
    |T.op (X u * ζ) χ M| ≤ 2 * T.price 2 * (1 + T.cost 2) * s * c * T.mass M := by
  have key {u v} (d : T.Dom 2 u) (f : T.Eff v) (l : ∀ p, v p ≤ 2 * G p) (e : T.twist (-u) M = T.twist (-v) M) :
      |T.op (X u) (T.op ζ χ) M| ≤ T.price 2 * (1 + T.cost 2) * s * c * T.mass M := by
    have t' := (normLE_todd_log one_le_two d).1 thick_top t
    have x : T.op (X u) (T.op ζ χ) = T.act (1 - T.shift (-u)) (T.op ζ (T.act (T.todd u) χ)) := by
      rw [op_X, op_apply]; simp only [← Module.End.mul_apply, ← map_mul, log]; congr 2; ring
    have y := thick_top.additive_op t'.additive ζ (T.ext_cone f M) trivial trivial trivial
    have := t'.nonneg
    grw [x, map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, act_shift (neg_mem d.div), Module.End.one_apply, y, e, add_sub_cancel_left,
      h t' ⟨T.kills_mono (T.kills_cone f M) fun p _ => by simp; linarith [l p], by convert m.cone f; norm_num⟩, mass_ext₃ (T.ext_cone f M), ← e, d.neg.mass_le one_le_two]
    apply le_of_eq; ring
  have pos p : 0 ≤ G p := (abs_nonneg _).trans (l p)
  have x := key (dG.mono one_le_two) ⟨dG.div, pos⟩ (fun p => by linarith [pos p]) rfl
  have y := key ((dG.add du).mono (by norm_num)) ⟨add_mem dG.div dv, fun p => by simp; linarith [abs_le.1 (l p)]⟩ (fun p => by simp; linarith [abs_le.1 (l p)])
    (by rw [neg_add, neg_add, T.twist_add (neg_mem dG.div) (neg_mem du.div), T.twist_add (neg_mem dG.div) (neg_mem dv), e])
  rw [thick_top.op_X_add (thick_top.additive_op t.additive ζ) trivial dG.div du.div] at y
  rw [op_mul]; rw [abs_le] at *; constructor <;> linarith

end FormsAsCovers.Near
