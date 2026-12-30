import Gln.GaussianModel.Foundations.Motives.Reductions.Order
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation
import Gln.GaussianModel.Foundations.Integers.LocalDistance

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (locDist placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {v : L.Place} {a s t : ℝ}
  {S : Set Site} {X X' : L.Sub ι} {Y : L.Sub κ} {Q R : L.Sub Unit} {F G : L.Sheaf ι}

@[gcongr] theorem twistAt_anti (h : s ≤ t) : twistAt v a t ≤ twistAt v a s := antitone_twistAt v a h

theorem twistAt_eq_top (p : 0 < a) (h : t ≤ 0) : twistAt v a t = ⊤ :=
  top_le_iff.1 ((rk_eq_card.1 (by simp [rk_twistAt v le_rfl p.le])).ge.trans (twistAt_anti h))

theorem twistAt_eq_bot (p : 0 < a) (h : a ≤ t) : twistAt v a t = ⊥ :=
  le_bot_iff.1 ((twistAt_anti h).trans (rk_eq_zero.1 (by simp [rk_twistAt v p.le le_rfl, p.ne'])).le)

theorem twistAt_inf (s t) : twistAt v a s ⊓ twistAt v a t = twistAt v a (max s t) := ((antitone_twistAt v a).map_sup s t).symm
theorem twistAt_sup (s t) : twistAt v a s ⊔ twistAt v a t = twistAt v a (min s t) := ((antitone_twistAt v a).map_inf s t).symm

theorem twistAt_clamp (p : 0 < a) (t) : twistAt v a (min a (max 0 t)) = twistAt v a t := by
  rw [← twistAt_sup, ← twistAt_inf, twistAt_eq_top p le_rfl, twistAt_eq_bot p le_rfl, bot_sup_eq, top_inf_eq]

theorem rk_twistAt_eq (p : 0 < a) (t) : rk (twistAt v a t) = 1 - min a (max 0 t) / a := by
  rw [← twistAt_clamp p, rk_twistAt v (by positivity) (min_le_left ..)]

theorem dist_twistAt_le (p : 0 < a) (s t) : dist (twistAt v a s) (twistAt v a t) ≤ |s - t| / a := by
  wlog l : t ≤ s
  · rw [dist_comm, abs_sub_comm]; exact this p t s (by linarith)
  rw [dist_of_le (twistAt_anti l), rk_twistAt_eq p, rk_twistAt_eq p, sub_sub_sub_cancel_left, ← sub_div]; gcongr ?_ / _; grind

theorem continuous_twistAt (p : 0 < a) : Continuous (twistAt v a) :=
  (LipschitzWith.of_dist_le' (K := a⁻¹) fun s t => (dist_twistAt_le p s t).trans_eq (div_eq_inv_mul ..)).continuous

theorem on_redAt (h : On S X) : On S (redAt v a X) := let ⟨T, s, c, e⟩ := h; ⟨T, s, c, fun g f => by simp [e g f]⟩
theorem on_imAt (h : Lies S F) : On S (imAt v a F) := let ⟨T, s, c, e⟩ := h; ⟨T, s, c, fun g f => by simp [e g f]⟩
@[simp] theorem on_twistAt : On S (twistAt v a t) := ⟨∅, by simp⟩

theorem rk_inf_pow_redAt {Z : (Loc v a).Sub ι} (z : On S Z) (q : On Sᶜ Q) : rk (Z ⊓ (redAt v a Q).pow ι) = rk Z * rk Q := by
  rw [← rk_tens_redAt z q, ← rk_reindex (.prodPUnit ι)]; congr 1; ext; simp

theorem rk_redAt_inf_pow {Z : (Loc v a).Sub Unit} (z : On S Z) (y : On Sᶜ Y) : rk (redAt v a Y ⊓ Z.pow κ) = rk Z * rk Y := by
  rw [← rk_tens_redAt z y, ← rk_reindex (.punitProd κ)]; congr 1; ext; simp [and_comm]

theorem rk_inf_redAt {Z : (Loc v a).Sub Unit} (z : On S Z) (q : On Sᶜ Q) : rk (Z ⊓ redAt v a Q) = rk Z * rk Q := by
  simpa using rk_inf_pow_redAt z q

theorem rk_redAt_inf_twistAt (X : L.Sub ι) (t) : rk (redAt v a X ⊓ (twistAt v a t).pow ι) = rk (twistAt v a t) * rk X :=
  rk_redAt_inf_pow (S := ∅) on_twistAt (by simp)

theorem rk_twistAt_inf_redAt (t) (Q : L.Sub Unit) : rk (twistAt v a t ⊓ redAt v a Q) = rk (twistAt v a t) * rk Q :=
  rk_inf_redAt (S := ∅) on_twistAt (by simp)

theorem redAt_sup_iff : redAt v a (X ⊔ X') = redAt v a X ⊔ redAt v a X' ↔ redAt v a (X ⊓ X') = redAt v a X ⊓ redAt v a X' := by
  have := rk_sup_add_inf X X'; have k := rk_sup_add_inf (redAt v a X) (redAt v a X')
  refine ⟨fun e => eq_of_le_of_rk_le (Lax.inf_le ..) ?_, fun e => (eq_of_le_of_rk_le (Lax.sup_le ..) ?_).symm⟩ <;>
    rw [← e] at k <;> simp only [Spec.rk_eq] at k ⊢ <;> linarith

theorem redAt_tens (h : Indep X Y) : redAt v a (X.tens Y) = (redAt v a X).tens (redAt v a Y) := by
  obtain ⟨S, x, y⟩ := id h
  exact eq_of_le_of_rk_le ((Lax.inf_le ..).trans_eq (by simp [tens])) (by simp [rk_tens_redAt (on_redAt x) y, rk_tens h])

theorem redAt_inf_pow (h : Indep X Q) : redAt v a (X ⊓ Q.pow ι) = redAt v a X ⊓ (redAt v a Q).pow ι := by
  obtain ⟨S, x, y⟩ := id h
  exact eq_of_le_of_rk_le ((Lax.inf_le ..).trans_eq (by simp)) (by simp [rk_inf_pow_redAt (on_redAt x) y, rk_inf_pow h])

theorem redAt_inf_indep (h : Indep R Q) : redAt v a (R ⊓ Q) = redAt v a R ⊓ redAt v a Q := by simpa using redAt_inf_pow (v := v) (a := a) h
theorem redAt_sup_indep (h : Indep R Q) : redAt v a (R ⊔ Q) = redAt v a R ⊔ redAt v a Q := redAt_sup_iff.2 (redAt_inf_indep h)

theorem sup_inf_redAt {Z Z' : (Loc v a).Sub Unit} (z : On S Z) (z' : On S Z') (q : On Sᶜ Q) :
    (Z ⊔ Z') ⊓ redAt v a Q = Z ⊓ redAt v a Q ⊔ Z' ⊓ redAt v a Q := by
  refine (eq_of_le_of_rk_le (by order) ?_).symm
  have := rk_sup_add_inf (Z ⊓ redAt v a Q) (Z' ⊓ redAt v a Q)
  rw [← inf_inf_distrib_right, rk_inf_redAt ((On S).inf z z') q, rk_inf_redAt z q, rk_inf_redAt z' q] at this
  rw [rk_inf_redAt ((On S).sup z z') q]; linear_combination rk Q * rk_sup_add_inf Z Z' - this

theorem inf_sup_redAt {Z Z' : (Loc v a).Sub Unit} (z : On S Z) (z' : On S Z') (q : On Sᶜ Q) :
    Z ⊓ Z' ⊔ redAt v a Q = (Z ⊔ redAt v a Q) ⊓ (Z' ⊔ redAt v a Q) := by
  have e {Z : (Loc v a).Sub Unit} (z : On S Z) : rk (Z ⊔ redAt v a Q) = rk Q + (1 - rk Q) * rk Z := by
    linear_combination rk_sup_add_inf Z (redAt v a Q) - rk_inf_redAt z q + (redAt v a).rk_eq Q
  refine eq_of_le_of_rk_le (by order) ?_
  have := rk_sup_add_inf (Z ⊔ redAt v a Q) (Z' ⊔ redAt v a Q)
  rw [← sup_sup_distrib_right, e ((On S).sup z z'), e z, e z'] at this
  rw [e ((On S).inf z z')]; linear_combination this - (1 - rk Q) * rk_sup_add_inf Z Z'

theorem redAt_map (f : Mat ι κ) (h : Neutral X) : redAt v a (X.map f) = (redAt v a X).map f := by
  rw [← imAt_sheaf v a (Neutral.bdl (Neutral.map h)), sheaf_map f h, imAt_map, imAt_sheaf v a (Neutral.bdl h)]

theorem keeps_redAt (f : Mat ι κ) (h : Neutral X) : Reduction.Keeps (redAt v a) f X := by rw [Reduction.Keeps, ← redAt_map f h, Spec.rk_eq]

theorem redAt_sup (h : Neutral X) (h' : Neutral X') : redAt v a (X ⊔ X') = redAt v a X ⊔ redAt v a X' := by
  rw [Lin.Sub.sup_eq_map, redAt_map _ (Neutral.prod h h'), Lax.map_prod, ← Lin.Sub.sup_eq_map]

theorem redAt_inf (h : Neutral X) (h' : Neutral X') : redAt v a (X ⊓ X') = redAt v a X ⊓ redAt v a X' := redAt_sup_iff.1 (redAt_sup h h')

theorem redAt_comap (f : Mat ι κ) (h : Neutral Y) : redAt v a (Y.comap f) = (redAt v a Y).comap f := by
  refine eq_of_le_of_rk_le (Lax.comap_le ..) ?_
  have := redAt_sup (v := v) (a := a) (Neutral.map (f := f) Neutral.top) h
  rw [redAt_map f Neutral.top, Lax.map_top] at this
  simp only [Spec.rk_eq, rk_comap, exc, ← this, le_refl]

variable (v a) in
def redConst : PHom (Neutral : Class L) (Loc v a) := ⟨fun X => redAt v a X, redAt_inf, fun f _ => redAt_map f, fun f _ => redAt_comap f⟩

@[simp] theorem imAt_sup (F G : L.Sheaf ι) : imAt v a (F ⊔ G) = imAt v a F ⊔ imAt v a G := by simp [Lin.Sub.sup_eq_map]

@[simp] theorem imAt_finsetSup {α : Type*} (s : Finset α) (F : α → L.Sheaf ι) : imAt v a (s.sup F) = s.sup fun i => imAt v a (F i) := by
  induction s using Finset.cons_induction <;> simp [*]

theorem imAt_le_redAt (h : sat F ≤ X) : imAt v a F ≤ redAt v a X :=
  ((imAt v a).mono (le_sheaf_sat F)).trans (by simpa using (redAt v a).mono h)

@[simp] theorem _root_.GaussianFoundations.Lax.map_box {L L' : Lin} (φ : Lax L L') (Q : ι → L.Sub Unit) : φ (box Q) = box fun i => φ (Q i) := by simp [box_eq_pi]

namespace RegularPlace
variable (r : RegularPlace v) (p : 0 < a)
include r p

theorem imAt_inf (o : HasOrder v V t) (l : t ≤ a) (F) (k : (ideal V).pow ι ≤ G) : imAt v a (F ⊓ G) = imAt v a F ⊓ imAt v a G := by
  obtain ⟨U, u⟩ := r.exists_order (sub_nonneg.2 l)
  have := ((o.add u).congr (add_sub_cancel ..)).lenTo_sup_add_inf (F := F) (le_trans (by gcongr; exact le_add_of_nonneg_right u.1) k)
  simp only [← r.rk_imAt p, ← mul_add, mul_right_inj' p.ne', imAt_sup] at this
  exact eq_of_le_of_rk_le (Lax.inf_le ..) (by linarith [rk_sup_add_inf (imAt v a F) (imAt v a G)])

theorem imAt_comap (o : HasOrder v V t) (l : t ≤ a) (f : Mat κ ι) (k : (ideal V).pow ι ≤ G) : imAt v a (G.comap f) = (imAt v a G).comap f := by
  have e : (imAt v a (G.comap f)).map f = map f ⊤ ⊓ imAt v a G := by
    rw [← imAt_map, ← top_inf_eq (G.comap f), map_inf_comap, r.imAt_inf p o l _ k]; simp
  have n : ker f ≤ imAt v a (G.comap f) := le_trans
    (by rw [← sheaf_bot, ← sheaf_comap f Bdl.bot, imAt_sheaf v a (by in_class), redAt_comap f Neutral.bot, Lax.map_bot]) ((imAt v a).mono (comap_mono f bot_le))
  rw [← sup_eq_left.2 n, ← Lin.Sub.comap_map, e, Lin.Sub.comap_inf, Lin.Sub.comap_map]; simp

theorem imAt_finsetInf {α : Type*} {s : Finset α} {G : α → L.Sheaf ι} (h : ∀ i ∈ s, ∃ V, ∃ t ≤ a, HasOrder v V t ∧ (ideal V).pow ι ≤ G i) (F) :
    imAt v a (F ⊓ s.inf G) = imAt v a F ⊓ s.inf fun i => imAt v a (G i) := by
  induction s using Finset.cons_induction generalizing F with
  | empty => simp
  | cons i s _ ih =>
    obtain ⟨V, t, l, o, k⟩ := h i (by simp)
    rw [Finset.inf_cons, Finset.inf_cons, ← inf_assoc, ih fun j m => h j (by simp [m]), r.imAt_inf p o l _ k, inf_assoc]

theorem imAt_inf_ideals {V : ι → L.Div} {t : ι → ℝ} (o : ∀ i, HasOrder v (V i) (t i)) (l : ∀ i, t i ≤ a) (F) :
    imAt v a (F ⊓ ideals V) = imAt v a F ⊓ box fun i => twistAt v a (t i) := by
  rw [ideals, box, Lin.Sub.inter, r.imAt_finsetInf p fun i _ => ⟨_, _, l i, o i, fun x m => by simpa using mem_pow.1 m i⟩]
  simp only [fun i => r.imAt_comap (G := ideal (V i)) p (o i) (l i) (.pull fun _ => i) (pow_unit _).le, fun i => r.imAt_ideal p (o i)]; rfl

theorem imAt_inf_ideal (o : HasOrder v V t) (F : L.Sheaf ι) : imAt v a (F ⊓ (ideal V).pow ι) = imAt v a F ⊓ (twistAt v a t).pow ι := by
  obtain l | l := le_total t a
  · simpa using r.imAt_inf_ideals p (fun _ => o) (fun _ => l) F
  · exact le_antisymm ((Lax.inf_le ..).trans (by rw [Lax.map_pow, r.imAt_ideal p o])) (by simp [twistAt_eq_bot p l])

theorem locDist_eq (X Y : L.Sub ι) : locDist v a X Y = dist (redAt v a X) (redAt v a Y) := by
  revert X; refine eq_of_eq_on_bundle₂ fun X x => ?_
  revert Y; refine eq_of_eq_on_bundle₂ fun Y y => ?_
  have := mul_left_cancel₀ p.ne' ((Integers.mul_locRk v p.le x y).trans (r.rk_imAt p _).symm)
  rw [Integers.locDist_eq, this]; simp [x, y, rk_sup_eq_dist]; ring

theorem reductionLE_iff_redAt_le : ReductionLE v a R Q ↔ redAt v a R ≤ redAt v a Q := by
  rw [ReductionLE, r.locDist_eq p, dist_eq_two_mul_excess]; simp

end RegularPlace

theorem _root_.GaussianFoundations.Motives.ReductionLE.le (h : ReductionLE v a R Q) (r : RegularPlace v) (p : 0 < a) : redAt v a R ≤ redAt v a Q := (r.reductionLE_iff_redAt_le p).1 h

omit [Locals L] in
theorem reductionLE_iff_locDist_le : ReductionLE v a R Q ↔ locDist v a R Q ≤ rk Q - rk R := ⟨le_of_eq, fun h => h.antisymm <| by
  simpa using (le_abs_self _).trans ((abs_rk_sub_le (val v Q) (val v R)).trans (dist_comm (val v R) _ ▸ Integers.le_locDist v a R Q))⟩

namespace ReductionLE
omit [Locals L]

theorem of_le (h : R ≤ Q) : ReductionLE v a R Q := reductionLE_iff_locDist_le.2 (dist_of_le h ▸ Integers.locDist_le v a R Q)

theorem mono (h : ReductionLE v a R Q) (l : s ≤ a) : ReductionLE v s R Q := reductionLE_iff_locDist_le.2 ((Integers.monotone_locDist v R Q l).trans_eq h)

theorem trans {P} (h : ReductionLE v a P Q) (k : ReductionLE v a Q R) (p : 0 < a) : ReductionLE v a P R :=
  reductionLE_iff_locDist_le.2 (by unfold ReductionLE at *; linarith [Integers.locDist_triangle v P Q R p])

end ReductionLE

theorem RegularPlace.rk_val_sup_le (r : RegularPlace v) (p : 0 < a) (X Y : L.Sub ι) : rk (val v X ⊔ val v Y) ≤ rk (redAt v a X ⊔ redAt v a Y) := by
  simp only [rk_sup_eq_dist, Spec.rk_eq, ← r.locDist_eq p]; linarith [Integers.le_locDist v a X Y]

theorem RegularPlace.sup_eq_top (r : RegularPlace v) (p : 0 < a) (h : val v X ⊔ val v X' = ⊤) : redAt v a X ⊔ redAt v a X' = ⊤ :=
  eq_of_le_of_rk_le le_top (by simpa [h] using r.rk_val_sup_le p X X')

variable (v a) in
def redMap : Flag.Map (L.Sub Unit) ((Loc v a).Sub Unit) :=
  .ofRk (fun X => redAt v a X) (fun _ _ => (redAt v a).mono) (by simp) (redAt v a).rk_eq

@[simp] theorem redMap_apply : redMap v a Q = redAt v a Q := rfl

variable (v a) in
theorem isSpec_redMap : (redMap v a).IsSpec := ⟨(redAt v a).rk_eq⟩

theorem RegularPlace.flagDist_eq (r : RegularPlace v) (p : 0 < a) (y z : L.SubspaceFlag) :
    flagDist v a y z = dist (y.map (redMap v a)) (z.map (redMap v a)) := by
  simp only [flagDist, r.locDist_eq p, ← (Flag.integrates_dist _ _).eq, Flag.map_apply, redMap_apply]

end GaussianFoundations.Motives
