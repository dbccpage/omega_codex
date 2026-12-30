import Gln.GaussianModel.Foundations.Lines.Frobenius.InfiniteFields
import Gln.GaussianModel.Foundations.Lines.Frobenius.Exponent
import Gln.GaussianModel.Foundations.Lines.Product.Main

namespace GaussianFoundations.Lines
open Set Polynomial
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} {A : Line L r} {Y : L} {η : ℝ} {n : ℕ}

namespace Frobenius

structure IsCurve (f : A.Point → A.Point) (n : ℕ) (η : ℝ) (Y : L) : Prop where
  lies : Lies {(r, 0), (r, 1)} Y
  order (b) : Y ≤ total ((f b).step 0) (b.step 1) (1 - η)
  deg : Y ≤ (A.tripod 0).deg (1 + η)
  terms : ∀ p ∈ (pl A).terms Y, n * p.1 + p.2 ≤ n + η
  corner : ∃ p ∈ (pl A).terms Y, p.1 ≤ η ∧ n - η ≤ p.2

theorem IsCurve.succ [Infinite A.Point] {f : A.Point → A.Point} (h : IsCurve f n η Y) (hη : 0 < η) (β : A.Point) :
    ∃ Z, IsCurve (fun b => f b * b + β) (n + 1) (6 * η) Z := by
  obtain ⟨Z, lies, z⟩ := exists_translate 0 1 β (shear A (1 + η) η Y)
  have key (u v) := (z ((A.tripod 1).deg v) (by legs)).1 u
  have pos : (0 : ℝ) ≤ n := n.cast_nonneg
  have terms (p) (m : p ∈ (pl A).terms Z) : (n + 1) * p.1 + p.2 ≤ n + 1 + 3 * η := by
    by_contra! l
    obtain ⟨γ, hγ, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (n + 1 : ℝ)
    have := key (p.1 - γ) (n + 1 + 3 * η - (n + 1) * (p.1 - γ))
    simp only [le_deg_sup_deg] at this
    refine (this.2 (fun q m => ?_) p m).elim (fun _ => by linarith) fun _ => by linarith
    obtain ⟨u, m, e⟩ := of_terms_shear A m
    have := h.terms _ m
    exact (le_total _ _).imp id fun _ => by nlinarith [(abs_le.1 e).1]
  refine ⟨Z, lies, fun b => (le_total_iff (by decide)).2 fun u => ?_, ?_, fun p m => by push_cast; linarith [terms p m], ?_⟩
  · exact ((z _ (by legs)).2 ..).2 (le_sup_of_total (order_shear A hη.le (h.order b)) _ _)
  · have := (z ⊥ lies_bot).1 (1 + 6 * η)
    rw [sup_bot_eq] at this
    refine this.2 (((A.tripod 0).terms_deg (A.tripod 1).1 mk_zero_ne_mk_one).2 fun p m => ?_)
    obtain ⟨u, m, -⟩ := of_terms_shear A m
    linarith [(Graded.terms_deg _ _ _).1 h.deg _ m]
  · obtain ⟨q, m, a, b⟩ := h.corner
    obtain ⟨u, m, e⟩ := terms_shear A hη h.deg h.lies m
    have := key 0 (n + 1 - 3 * η)
    simp only [(A.tripod 0).deg_eq_bot le_rfl, bot_sup_eq, (A.tripod 0).terms_deg' (A.tripod 1).1 mk_zero_ne_mk_one] at this
    replace := this.not.2 fun l => by linarith [l _ m, (abs_le.1 e).1]
    push Not at this
    obtain ⟨p, m, l⟩ := this
    exact ⟨p, m, by nlinarith [terms p m], by push_cast; linarith⟩

theorem exists_isCurve [Infinite A.Point] {f : A.Point[X]} (hf : f.Monic) (hn : f.natDegree = n) (hη : 0 < η) : ∃ Y, IsCurve f.eval n η Y := by
  induction n generalizing f η with
  | zero =>
    obtain rfl := hf.natDegree_eq_zero.1 hn
    obtain ⟨Y, l, y⟩ := exists_const (1 : A.Point) zero_le_one hη
    refine ⟨Y, y.lies, fun b => by simpa using y.order b trivial, y.deg, fun p m => by simpa using (abs_le.1 (y.terms p m).2).2, ?_⟩
    have : ¬Y ≤ (A.tripod 0).x η := fun x => y.ne (le_bot_iff.1 (disjoint_steps (A := A) zero_ne_one (by simp) (le_inf y.deg x) l))
    rw [(A.tripod 0).terms_x (A.tripod 1).1 mk_zero_ne_mk_one] at this
    push Not at this
    obtain ⟨p, m, l⟩ := this
    exact ⟨p, m, l.le, by push_cast; linarith [(Graded.terms_nonneg _ _ _ m).2]⟩
  | succ n ih =>
    have e : f.divX.natDegree = n := by simp [natDegree_divX_eq_natDegree_tsub_one, hn]
    obtain ⟨Y, y⟩ := ih (η := η / 6) (by rwa [Monic, leadingCoeff, e, coeff_divX, ← hn]) e (by positivity)
    convert y.succ (by positivity) (f.coeff 0) using 3
    · conv_lhs => rw [← f.divX_mul_X_add]
      simp only [eval_add, eval_mul, eval_X, eval_C]
    · ring

variable {f : A.Point → A.Point}

theorem IsCurve.eq_zero [Infinite A.Point] (h : IsCurve f n η Y) (hn : 1 ≤ n) (hη : n * η = 1 / 100) {b : A.Point}
    (zero : Y ≤ (0 : A.Point).step 0 (1 / 20) ⊔ b.step 1 (1 / 20)) : f b = 0 := by
  replace hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < η := by nlinarith
  by_contra ne
  have l : Y ≤ b.step 1 (1 / 40) := by
    refine le_of_disjoint {(r, 0)} (disjoint_steps (k := 0) (w := 1 + η) (u := 1 - η - 1 / 40) (v := 1 / 20) ne (by nlinarith)) ?_
      (zero.trans (sup_le_sup_left ((b.flag 1).anti (by norm_num)) _))
    rw [Exact.inf_sup {(r, 0)}]
    exact le_inf (le_sup_of_le_left h.deg) (le_sup_of_total (h.order b) _ _)
  replace l : Y ≤ (A.tripod 0).deg (1 - 3 * η / 2) := by
    refine le_of_disjoint {(r, 1)} (C := (A.tripod 1).deg (1 / 40)) (X := b.step 1 (1 / 40)) ((b.graded 1).isCompl _).disjoint ?_ (le_sup_of_le_left l)
    rw [sup_comm, le_deg_sup_deg]
    exact fun p m => (le_total _ _).imp id fun _ => by nlinarith [h.terms p m]
  exact (pl A).terms_nonempty.1 (h.corner.imp fun _ => And.left) <|
    Product.eq_bot_of_orders (A' := A) (l := 1) (c := 1 - η) (by decide) l (by linarith) (infinite_univ.mono fun b _ => ⟨_, h.order b⟩)

theorem IsCurve.exists_zero [A.Closed] (h : IsCurve f n η Y) (hn : 1 ≤ n) (hη : n * η = 1 / 100) (inf : (range f).Infinite) : ∃ b, f b = 0 := by
  by_contra! none
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < η := by nlinarith
  have small : η ≤ 1 / 100 := by nlinarith
  have hw : Y ≤ (A.tripod 1).deg (n + η) := ((A.tripod 0).terms_deg' _ mk_zero_ne_mk_one).2 fun p m => by
    nlinarith [h.terms p m, (Graded.terms_nonneg _ _ _ m).1]
  obtain ⟨w₀, _, powers⟩ := Product.exists_powers (ε := 1 / 20) (by decide) (0 : A.Point) (by norm_num) h.lies h.deg hw
    (fun b l => none b (h.eq_zero hn hη l)) fun l => by
      obtain ⟨p, m, a, b⟩ := h.corner
      obtain _ | _ := (le_x_sup_deg A).1 l p m <;> linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * w₀)
  have : (0 : ℝ) < k := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (400 * (k * (1 + η) * (n + η - 1 / 10)))
  obtain ⟨Z, lies, l₀, l₁, big, order⟩ := powers k m
  have miss : Z ⊓ (A.tripod 1).deg (w₀ + 7 * k / 20) = ⊥ :=
    Product.eq_bot_of_orders' (A := A) (k := 0) (c := k * (1 - η - 6 * (1 / 20))) (by decide) inf_le_right (by nlinarith)
      (inf.mono (range_subset_iff.2 fun b => ⟨b, inf_le_left.trans (order _ _ _ (h.order b))⟩))
  have le := realExcess_mono {(r, 0), (r, 1)} (le_inf l₀ l₁) (bot_sup_eq ((A.tripod 1).deg (w₀ + 7 * k / 20))).le
  have unit := A.unit_pos
  have : FinRank {(r, 0), (r, 1)} Z := .mono (by legs) (le_inf l₀ l₁)
  have deg (k) {t} (_ : 0 ≤ t) : rk {(r, k)} ((A.tripod k).deg t) = A.unit * t := by
    rw [rk_of_rank ((A.tripod k).rank_deg t), A.unit_eq, max_eq_left (by positivity)]
  rw [excess_mul_of_disjoint {(r, 0)} {(r, 1)}, realExcess_eq _ Z _, miss, rk_bot, realExcess_bot, realExcess_of_ge _ ((A.tripod 1).mono (by nlinarith)),
    deg _ (by positivity), deg _ (by positivity), deg _ (by positivity)] at le
  linarith [mul_lt_mul_of_pos_left hm (by positivity : 0 < A.unit * A.unit * k)]

end Frobenius

instance Line.isAlgClosed (A : Line L r) [A.Closed] : IsAlgClosed A.Point := .of_exists_root _ fun f monic irr => by
  have pos := irr.natDegree_pos
  obtain ⟨Y, y⟩ := Frobenius.exists_isCurve (η := 1 / (100 * f.natDegree)) monic rfl (by positivity)
  exact y.exists_zero pos (by field_simp) (Frobenius.infinite_range_eval pos)

end GaussianFoundations.Lines
