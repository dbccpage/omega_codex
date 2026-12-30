import Gln.GaussianModel.MaassForms.Curve.Ideals
import Gln.GaussianModel.MaassForms.Curve.Measure
import Gln.GaussianModel.Foundations.Places.Values

noncomputable section

namespace Maass.Curve.Actual

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology MeasureTheory Places ENNReal

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  (W : v.IsFunctionFieldOf) {A B E : Divisor G P} {p : Ω.Place} {y : P} {ι : Type} [Finite ι] {c : ℝ}

theorem ae_add (A B) : ∀ᵐ p, order (W.div (A + B)) p = order (W.div A) p + order (W.div B) p :=
  map_add W.div A B ▸ order_add (W.div_nonneg A) (W.div_nonneg B)

theorem ae_inf (A B) : ∀ᵐ p, order (W.div (A ⊓ B)) p = min (order (W.div A) p) (order (W.div B) p) :=
  W.div_inf A B ▸ order_inf (W.div_nonneg A) (W.div_nonneg B)

theorem ae_smul (h : 0 ≤ c) (A) : ∀ᵐ p, order (W.div (c • A)) p = c * order (W.div A) p := W.div_smul A h ▸ order_smul (W.div_nonneg A) h

theorem ae_zero : ∀ᵐ p, order (W.div 0) p = 0 := (ae_add W 0 0).mono fun p h => by rwa [add_zero, left_eq_add] at h

theorem ae_sum {I : Type*} (s : Finset I) (A : I → Divisor G P) : ∀ᵐ p, order (W.div (∑ i ∈ s, A i)) p = ∑ i ∈ s, order (W.div (A i)) p := by
  induction s using Finset.cons_induction with
  | empty => exact ae_zero W
  | cons i s h ih => filter_upwards [ih, ae_add W (A i) (∑ i ∈ s, A i)] with p a b; rw [Finset.sum_cons, Finset.sum_cons, b, a]

theorem ae_mono (h : A ≤ B) : ∀ᵐ p, order (W.div A) p ≤ order (W.div B) p :=
  (ae_inf W A B).mono fun p e => by rwa [inf_of_le_left h, left_eq_inf] at e

theorem integral_div (d : v.Div A) : ∫ p, order (W.div A) p = A.mass := (integral_order (W.div_nonneg A)).trans (W.divisorDegree_div d)

def ord (A : Divisor G P) : Ω.Place → ℝ≥0∞ := (Orders.exists_continuous (measurable_order (W.div A)).ennreal_ofReal).choose

@[fun_prop] theorem continuous_ord (A) : Continuous (ord W A) := (Orders.exists_continuous (measurable_order (W.div A)).ennreal_ofReal).choose_spec.1

theorem ae_ord (A) : ∀ᵐ p, .ofReal (order (W.div A) p) = ord W A p :=
  (Orders.exists_continuous (measurable_order (W.div A)).ennreal_ofReal).choose_spec.2

theorem ord_add (A B) : ord W (A + B) = fun p => ord W A p + ord W B p := by
  refine volume.eq_of_ae_eq ?_ (by fun_prop) (by fun_prop)
  filter_upwards [ae_add W A B, ae_ord W A, ae_ord W B, ae_ord W (A + B)] with p h a b c
  rw [← a, ← b, ← c, h, ofReal_add (order_nonneg ..) (order_nonneg ..)]

theorem ord_inf (A B) : ord W (A ⊓ B) = fun p => min (ord W A p) (ord W B p) := by
  refine volume.eq_of_ae_eq ?_ (by fun_prop) (by fun_prop)
  filter_upwards [ae_inf W A B, ae_ord W A, ae_ord W B, ae_ord W (A ⊓ B)] with p h a b c
  rw [← a, ← b, ← c, h, ofReal_min]

theorem ord_smul (h : 0 ≤ c) (A) : ord W (c • A) = fun p => .ofReal c * ord W A p := by
  refine volume.eq_of_ae_eq ?_ (by fun_prop) ((ENNReal.continuous_const_mul ofReal_ne_top).comp (continuous_ord W A))
  filter_upwards [ae_smul W h A, ae_ord W A, ae_ord W (c • A)] with p e a b
  rw [← a, ← b, e, ofReal_mul h]

theorem ord_zero : ord W 0 p = 0 := by
  simpa [show (0 : ℝ) • (0 : Divisor G P) = 0 from Divisor.ext (by simp)] using congrFun (ord_smul W le_rfl 0) p

theorem ord_mono (h : A ≤ B) : ord W A p ≤ ord W B p := by simpa [inf_of_le_left h] using congrFun (ord_inf W A B) p

def Over (p : Ω.Place) (y : P) : Prop := ∀ A : Divisor G P, 0 < A y → ord W A p ≠ 0

variable {W}

theorem exists_over (h : ord W E p ≠ 0) (one : ∀ x, 0 < E x → B x = 1) : ∃ y, Over W p y ∧ B y = 1 := by
  let := pointTopology G P
  by_contra! n
  have : ∃ A, ord W A p = 0 ∧ ∀ x ∈ tsupport E, E x ≤ A x := by
    refine E.hasCompactSupport_points.isCompact.induction_on (p := fun s => ∃ A, ord W A p = 0 ∧ ∀ x ∈ s, E x ≤ A x) ⟨0, ord_zero W, by simp⟩
      (fun s t l ⟨A, a, b⟩ => ⟨A, a, fun x m => b x (l m)⟩) (fun s t ⟨A, a, l⟩ ⟨A', a', l'⟩ => ⟨A + A', by simp [ord_add, a, a'], ?_⟩) fun y m => ?_
    · rintro x (m | m)
      exacts [le_add_of_le_of_nonneg (l x m) (A'.nonneg x), le_add_of_nonneg_of_le (A.nonneg x) (l' x m)]
    have : B y = 1 := closure_minimal (fun x m => one x (Divisor.apply_pos.2 m)) (isClosed_eq B.continuous_points continuous_const) m
    obtain ⟨A, a, z⟩ : ∃ A : Divisor G P, 0 < A y ∧ ord W A p = 0 := by simpa [Over, this] using n y
    have q : 0 ≤ (E y + 1) / A y := by have := E.nonneg y; positivity
    refine ⟨{x | E x < (((E y + 1) / A y) • A) x}, nhdsWithin_le_nhds ((isOpen_lt E.continuous_points (Divisor.continuous_points _)).mem_nhds ?_), _,
      by simp [ord_smul W q, z], fun x (m : _ < _) => m.le⟩
    simp [q, a.ne']
  obtain ⟨A, z, l⟩ := this
  refine h (le_bot_iff.1 ((ord_mono W fun x => ?_).trans z.le))
  by_cases e : E x = 0
  exacts [e.le.trans (A.nonneg x), l x (subset_tsupport E e)]

theorem Over.ord_le (o : Over W p y) (h : A y < B y) : ord W A p ≤ ord W B p := by
  have : ord W ((A - B) ⊓ (B - A)) p = 0 := by
    rw [show (A - B) ⊓ (B - A) = 0 from Divisor.ext fun x => by simp only [Divisor.inf_apply, Divisor.sub_apply, Divisor.zero_apply]; grind, ord_zero]
  have z : ord W (A - B) p = 0 := by simpa [ord_inf, o (B - A) (by simpa)] using this
  simpa [ord_add, z] using ord_mono W (p := p) (le_add_tsub (a := A) (b := B))

variable (W)

theorem ae_mul (A B : Divisor G P) : ∀ᵐ p, ∀ y, Over W p y → order (W.div A) p * B y = order (W.div B) p * A y := by
  have k (A B : Divisor G P) : ∀ᵐ p, ∀ y, Over W p y → order (W.div A) p * B y ≤ order (W.div B) p * A y := by
    filter_upwards [ae_ord W A, ae_ord W B] with p a b y o
    obtain z | z := (B.nonneg y).eq_or_lt
    · rw [← z, mul_zero]; exact mul_nonneg (order_nonneg ..) (A.nonneg y)
    refine ge_of_tendsto (((continuous_const_mul _).tendsto (A y)).mono_left (nhdsWithin_le_nhds (s := .Ioi (A y))))
      (eventually_nhdsWithin_of_forall fun c (l : _ < c) => ?_)
    have q := (A.nonneg y).trans l.le
    have := o.ord_le (A := B y • A) (B := c • B) (by simpa [q, mul_comm c, z])
    simp only [ord_smul W q, ord_smul W z.le, ← a, ← b, ← ofReal_mul q, ← ofReal_mul z.le] at this
    linarith [(ofReal_le_ofReal_iff (mul_nonneg q (order_nonneg ..))).1 this]
  filter_upwards [k A B, k B A] with p a b y o using (a y o).antisymm (b y o)

theorem ae_over (E : Divisor G P) : ∀ᵐ p, 0 < order (W.div E) p → ∃ y, Over W p y ∧ 0 < E y := by
  obtain ⟨B, one⟩ := E.exists_cutoff
  filter_upwards [ae_ord W E, ae_mul W E B] with p a m z
  obtain ⟨y, o, e⟩ := exists_over (a ▸ (ofReal_pos.2 z).ne') one
  exact ⟨y, o, Divisor.apply_pos.2 fun n => z.ne' (by simpa [e, n] using m y o)⟩

theorem ae_dist_le (d : v.Div A) {X Y : Ω.Sub ι} (h : ∀ x, 0 < A x → dist (v.val x X) Y ≤ c) :
    ∀ᵐ p, order (W.div A) p = 0 ∨ dist (val p X) (val p Y) ≤ c := by
  have := W.isRich
  let f (p : Ω.Place) := max (dist (val p X) (val p Y) - c) 0
  have int (V) (Y : Ω.Sub ι) : Integrable fun p : Ω.Place => order V p * dist (val p X) (val p Y) :=
    (integrable_order V).mul_bdd (continuous_dist_val X Y).aestronglyMeasurable (c := dist X Y) (.of_forall fun p => by simpa using (val p).dist_le X Y)
  have i (V) : Integrable fun p => order V p * f p := by
    simpa [f, mul_max_of_nonneg _ _ (order_nonneg V _), mul_sub] using ((int V Y).sub ((integrable_order V).mul_const c)).pos_part
  have pos (p) : 0 ≤ order (W.div A) p * f p := mul_nonneg (order_nonneg ..) (le_max_right ..)
  suffices ∫ p, order (W.div A) p * f p ≤ 0 from
    ((integral_eq_zero_iff_of_nonneg pos (i _)).1 (this.antisymm (integral_nonneg pos))).mono fun p e => by simpa [f] using e
  refine le_of_forall_gt fun ε e => ?_
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt e A.mass
  refine lt_of_le_of_lt ?_ l
  obtain ⟨n, α, x, t, rfl⟩ := A.exists_cells (W.distAt_val X q)
  rw [integral_congr_ae ((ae_sum W _ _).mono fun p e => (congrArg (· * f p) e).trans (Finset.sum_mul ..)), integral_finsetSum _ fun _ _ => i _,
    Divisor.mass_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have r := d _ (t k).2.ne'
  refine (integral_mono (i _) (int _ (v.val (x k) X)) fun p => mul_le_mul_of_nonneg_left (max_le ?_ dist_nonneg) (order_nonneg ..)).trans
    ((integral_dist_le (W.div_nonneg _) ..).trans ?_)
  · linarith [dist_triangle (val p X) (val p (v.val (x k) X)) (val p Y), (val p).dist_le (v.val (x k) X) Y, h _ (t k).2]
  · rw [W.divisorDegree_div (r.div _)]; exact mul_le_mul_of_nonneg_left ((t k).1 _ r) (Divisor.mass_nonneg _)

variable {W}

theorem Over.val_eq (o : Over W p y) (r : v.Rational y) (X : Ω.Sub ι) : val p X = val p (v.val y X) := by
  have := W.isRich
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨ψ, one, s, -⟩ := exists_profile_nhds ((v.continuous_val (W.field X) y).tendsto 1 (Metric.closedBall_mem_nhds _ e))
  have h := ae_dist_le W (r.div ψ) (X := X) (Y := v.val y X) (c := ε) fun x q => by
    obtain ⟨u, z, rfl⟩ := Divisor.about_pos.1 q
    simpa using s z.ne'
  have d : ∀ᵐ p, ord W (ψ.about y) p = 0 ∨ dist (val p X) (val p (v.val y X)) ≤ ε := by
    filter_upwards [h, ae_ord W (ψ.about y)] with p h a using h.imp_left fun z => by rw [← a, z, ofReal_zero]
  refine (((isClosed_eq (continuous_ord W _) continuous_const).union (isClosed_le (continuous_dist_val ..) continuous_const)).closure_subset
    (Measure.dense_of_ae d p)).resolve_left (o _ (Divisor.about_pos.2 ⟨1, by simp [one.self_of_nhds]⟩))

end Maass.Curve.Actual
