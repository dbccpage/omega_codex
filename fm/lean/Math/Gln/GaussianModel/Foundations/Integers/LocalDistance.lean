import Gln.GaussianModel.Foundations.Statement.Codes

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology MeasureTheory Places Sheaf
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

theorem isBundle_induction {p : L.Sub ι → Prop} (X) (c : IsClosed {X | p X}) (h : ∀ X, Bdl X → p X) : p X := Degrees.dense.induction h c X

variable [Sheaves L] [Places L] (v : L.Place) (a : ℝ) (X Y B : L.Sub ι)

def sumRk : ℝ := Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v a

theorem sumRk_eq {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : sumRk v a X Y = Nat.card ι - tail (sheaf X ⊔ sheaf Y) v a := by
  rw [sumRk, tailOf_eq _ (Bdl.prod h h'), sheaf_prod h h', ← Lin.Sub.sup_eq_map]

theorem monotone_sumRk : Monotone (sumRk v · X Y) := fun _ _ l => sub_le_sub_left (antitone_tailOf _ _ _ l) _
theorem sumRk_le : sumRk v a X Y ≤ rk (X ⊔ Y) := by rw [sumRk, Lin.Sub.sup_eq_map]; exact sub_le_comm.1 (le_tailOf ..)

theorem le_sumRk : rk (val v X ⊔ val v Y) ≤ sumRk v a X Y := by
  rw [sumRk, Lin.Sub.sup_eq_map, ← Lax.map_prod]; exact le_sub_comm.1 (tailOf_le_val ..)

theorem sumRk_le_add (X' Y' : L.Sub ι) : sumRk v a X Y ≤ sumRk v a X' Y' + (exc X X' + exc Y Y') := by
  have := tailOf_le (.fst + .snd) (X'.prod Y') (X.prod Y) v a
  rw [excess_prod₂] at this; unfold sumRk; linarith

@[fun_prop] theorem continuous_sumRk {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) :
    Continuous fun t => sumRk v a (X t) (Y t) := by unfold sumRk; fun_prop

theorem sumRk_comm : sumRk v a X Y = sumRk v a Y X := by
  induction X using isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  induction Y using isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  rw [sumRk_eq v a x y, sumRk_eq v a y x, sup_comm]

@[simp] theorem sumRk_perm (g) : sumRk v a (perm g X) (perm g Y) = sumRk v a X Y := by
  induction X using isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  induction Y using isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  rw [sumRk_eq v a x y, sumRk_eq v a (Invariant.bdl_perm g x) (Invariant.bdl_perm g y), ← move_sheaf, ← move_sheaf, ← Hom.map_sup, tail, law_move, tail]

theorem sumRk_prod (X' Y' : L.Sub κ) : sumRk v a (X.prod X') (Y.prod Y') = sumRk v a X Y + sumRk v a X' Y' := by
  induction X using isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  induction Y using isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  induction X' using isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X' x'
  induction Y' using isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y' y'
  rw [sumRk_eq v a x y, sumRk_eq v a x' y', sumRk_eq v a (Bdl.prod x x') (Bdl.prod y y'), sheaf_prod x x', sheaf_prod y y', ← Lin.Sub.prod_sup, tail_prod,
    Nat.card_sum]
  push_cast; ring

theorem integrable_sumRk (s t) : IntervalIntegrable (fun t => sumRk v (t * a) X Y) volume s t := by
  obtain h | h := le_total 0 a
  exacts [((monotone_sumRk v X Y).comp (monotone_id.mul_const h)).intervalIntegrable,
    ((monotone_sumRk v X Y).comp_antitone (antitone_mul_right h)).intervalIntegrable]

def locRk : ℝ := ∫ t in (0 : ℝ)..1, sumRk v (t * a) X Y

theorem locDist_eq : locDist v a X Y = 2 * locRk v a X Y - rk X - rk Y := by
  have := (integrable_sumRk v a X Y 0 1).const_mul 2
  change ∫ t in (0 : ℝ)..1, (2 * sumRk v (t * a) X Y - _ - _) = _
  simp [sub_sub, intervalIntegral.integral_sub this, locRk]

theorem locRk_le_of {v a} {X Y : L.Sub ι} {X' Y' : L.Sub κ} {b c : ℝ} (h : ∀ t ≥ 0, sumRk v (t * a) X Y ≤ sumRk v (t * b) X' Y' + c) :
    locRk v a X Y ≤ locRk v b X' Y' + c :=
  (intervalIntegral.integral_mono_on zero_le_one (integrable_sumRk ..) ((integrable_sumRk ..).add intervalIntegrable_const)
    fun t m => h t m.1).trans_eq (by simp [intervalIntegral.integral_add (integrable_sumRk ..), locRk])

theorem locRk_le_add (X' Y' : L.Sub ι) : locRk v a X Y ≤ locRk v a X' Y' + (exc X X' + exc Y Y') := locRk_le_of fun _ _ => sumRk_le_add ..
theorem locRk_comm : locRk v a X Y = locRk v a Y X := by simp only [locRk, sumRk_comm _ _ X]

theorem locRk_le : locRk v a X Y ≤ rk (X ⊔ Y) :=
  (intervalIntegral.integral_mono_on zero_le_one (integrable_sumRk ..) intervalIntegrable_const fun _ _ => sumRk_le ..).trans_eq (by simp)

theorem le_locRk : rk (val v X ⊔ val v Y) ≤ locRk v a X Y :=
  (intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (integrable_sumRk ..) fun _ _ => le_sumRk ..).trans_eq' (by simp)

theorem mul_locRk {a} (p : 0 ≤ a) {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : a * locRk v a X Y = lenTo (sheaf X ⊔ sheaf Y) v a := by
  rw [locRk, intervalIntegral.mul_integral_comp_mul_right (f := (sumRk v · X Y)), zero_mul, one_mul, intervalIntegral.integral_of_le p]
  simp only [sumRk_eq _ _ h h', lenTo]

@[fun_prop] theorem continuous_locRk {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) :
    Continuous fun t => locRk v a (X t) (Y t) := by
  suffices c : Continuous fun p : L.Sub ι × L.Sub ι => locRk v a p.1 p.2 from (c.comp₂ h h' :)
  refine (LipschitzWith.of_le_add_mul 2 fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [locRk_le_add v a p.1 p.2 q.1 q.2, excess_le_dist₂ p.1 q.1, excess_le_dist₂ p.2 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

@[fun_prop] theorem continuous_locDist {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) :
    Continuous fun t => locDist v a (X t) (Y t) := by simp only [locDist_eq]; fun_prop

theorem locDist_comm : locDist v a X Y = locDist v a Y X := by simp only [locDist_eq, locRk_comm _ _ X]; ring
theorem locDist_le : locDist v a X Y ≤ dist X Y := by rw [locDist_eq, dist_eq_two_mul_excess, exc]; linarith [locRk_le v a X Y]

theorem le_locDist : dist (val v X) (val v Y) ≤ locDist v a X Y := by
  rw [locDist_eq, dist_eq_two_mul_excess, exc, Spec.rk_eq, Spec.rk_eq]; linarith [le_locRk v a X Y]

theorem locDist_nonneg : 0 ≤ locDist v a X Y := dist_nonneg.trans (le_locDist ..)

theorem monotone_locDist : Monotone (locDist v · X Y) := fun a b l => by
  have : locRk v a X Y ≤ locRk v b X Y + 0 := locRk_le_of fun t p => by simpa using monotone_sumRk v X Y (mul_le_mul_of_nonneg_left l p)
  simp only [locDist_eq]; linarith

@[simp] theorem locDist_perm (g) : locDist v a (perm g X) (perm g Y) = locDist v a X Y := by simp [locDist_eq, locRk]

theorem locDist_prod (X' Y' : L.Sub κ) : locDist v a (X.prod X') (Y.prod Y') = locDist v a X Y + locDist v a X' Y' := by
  simp only [locDist_eq, locRk, sumRk_prod, rk_prod]
  rw [intervalIntegral.integral_add (integrable_sumRk ..) (integrable_sumRk ..)]; ring

theorem locDist_le_add (X' Y' : L.Sub ι) : locDist v a X Y ≤ locDist v a X' Y' + (dist X X' + dist Y Y') := by
  simp only [locDist_eq, dist_eq_two_mul_excess]; linarith [locRk_le_add v a X Y X' Y']

theorem locDist_triangle {a} (p : 0 < a) : locDist v a X B ≤ locDist v a X Y + locDist v a Y B := by
  induction X using isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  induction Y using isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Y y
  induction B using isBundle_induction with | c => apply isClosed_le <;> fun_prop | h B b
  have := lenTo_sup_sub_le (le_sup_right : sheaf Y ≤ sheaf X ⊔ sheaf Y) (sheaf B) v a
  have := lenTo_mono (show sheaf X ⊔ sheaf B ≤ sheaf X ⊔ sheaf Y ⊔ sheaf B by order) v (le_refl a)
  refine le_of_mul_le_mul_left ?_ p
  simp only [locDist_eq]
  linarith [mul_locRk v p.le x y, mul_locRk v p.le x b, mul_locRk v p.le y b, lenTo_sheaf y v p.le]

variable {α : Type*} [MeasurableSpace α]

@[fun_prop] theorem measurable_locDist {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => locDist (v x) (a x) X Y := by
  simp only [locDist, intervalIntegral.integral_of_le zero_le_one]
  exact (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable (by fun_prop))).measurable

theorem measurable_locDist' {Z : Flow} {X Y : Z → L.Sub ι} (c : Continuous X) (c' : Continuous Y) {v : α → L.Place} {a : α → ℝ} {z : α → Z}
    (hv : Measurable v) (ha : Measurable a) (hz : Measurable z) : Measurable fun x => locDist (v x) (a x) (X (z x)) (Y (z x)) := by
  have := measurable_uncurry_of_continuous_of_measurable (u := fun z x => locDist (v x) (a x) (X z) (Y z))
    (fun x => continuous_locDist (v x) (a x) c c') fun z => measurable_locDist (X z) (Y z) hv ha
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using this.comp (hz.prodMk measurable_id)

theorem integrable_locDist {J a : L.Place → ℝ} (h : Integrable J) (m : Measurable a) : Integrable fun v => J v * locDist v (a v) X Y :=
  h.mul_bdd (measurable_locDist X Y measurable_id m).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))

theorem locDist_le_card : locDist v a X Y ≤ Nat.card ι :=
  (locDist_le ..).trans ((dist_eq_rk X Y).trans_le ((sub_le_self _ (rk_nonneg _)).trans (rk_le_card _)))

theorem continuous_integral_locDist (V : L.Div) : Continuous fun p : L.Sub ι × L.Sub ι => ∫ v, order V v * locDist v (order V v) p.1 p.2 := by
  refine continuous_of_dominated (bound := fun v => order V v * Nat.card ι) (fun p => ?_) (fun p => .of_forall fun v => ?_)
    ((integrable_order V).mul_const _) (.of_forall fun v => continuous_const.mul (continuous_locDist v _ continuous_fst continuous_snd))
  · exact (integrable_locDist p.1 p.2 (integrable_order V) (measurable_order V)).1
  · rw [Real.norm_of_nonneg (mul_nonneg (order_nonneg ..) (locDist_nonneg ..))]
    exact mul_le_mul_of_nonneg_left (locDist_le_card ..) (order_nonneg ..)

theorem integral_locDist {V : L.Div} (h : 0 ≤ V) : ∫ v, order V v * locDist v (order V v) X Y = ddeg V * distAt V X Y := by
  have c := continuous_integral_locDist (ι := ι) V
  have l : Continuous (lenAt (ι := ι ⊕ ι) V (.fst + .snd)) :=
    (LipschitzWith.of_dist_le' (K := ddeg V) fun X X' => by rw [Real.dist_eq]; exact abs_lenAt_sub_le _ X X' h).continuous
  have d : Continuous fun p : L.Sub ι × L.Sub ι => ddeg V * distAt V p.1 p.2 := by unfold distAt; fun_prop
  refine (congrFun (c.ext_on (Degrees.dense.prod Degrees.dense) d ?_) (X, Y) :)
  rintro ⟨X, Y⟩ ⟨x : Bdl X, y : Bdl Y⟩
  have e v : order V v * locDist v (order V v) X Y = 2 * lenTo (sheaf X ⊔ sheaf Y) v (order V v) - order V v * (rk X + rk Y) := by
    rw [← mul_locRk v (order_nonneg ..) x y, locDist_eq]; ring
  simp only [e]
  rw [integral_sub ((integrable_lenTo _ (integrable_order V)).const_mul 2) ((integrable_order V).mul_const _), integral_const_mul, integral_mul_const,
    integral_order h, mul_distAt_eq h x y, lenMod]

theorem integral_locDist_mul {V : L.Div} (h : 0 ≤ V) {t : ℝ} (p : 0 < t) :
    ∫ v, order V v * locDist v (t * order V v) X Y = ddeg V * distAt (t • V) X Y := by
  have := integral_locDist X Y (smul_div_nonneg p.le h)
  refine mul_left_cancel₀ p.ne' ?_
  rw [map_smul, smul_eq_mul, mul_assoc] at this
  rw [← this, ← integral_const_mul]
  exact integral_congr_ae ((order_smul h p.le).mono fun v e => by simp only [e, mul_assoc])

end GaussianFoundations.Integers
