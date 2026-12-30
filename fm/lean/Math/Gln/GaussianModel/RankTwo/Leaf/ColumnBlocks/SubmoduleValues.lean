import Gln.GaussianModel.RankTwo.Leaf.Columns.PointLengths
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} {w : Weight P} {A E : P → K.Sub Unit} {X Y Z Y' Z' : K.Mod Unit} {S : Set Site} {s t x y : ℝ}

theorem exists_move_off {ι : Type} [Finite ι] [Countable α] [h : HasLim A] (c : S.Countable) (a : ∀ z, On Sᶜ (A z)) (Y : α → K.Mod ι) :
    ∃ g, (∀ z, perm g (A z) = A z) ∧ ∀ i, Lies Sᶜ (move g (Y i)) := by
  obtain ⟨⟨T, t, o⟩, U, u, y⟩ := And.intro h.out (exists_lies_family Y)
  obtain ⟨g, e, d⟩ := exists_perm_disjoint (t.mono (Set.inter_subset_left (t := Sᶜ))) u c (by sites)
  exact ⟨g, fun z => On.fixed (On.inter (o z) (a z)) e, fun i => Lies.compl (Lies.image (y i) g) d⟩

omit [ValuedField K] in
theorem exists_perm_of_eq [HasLim A] [HasLim E] (e : sampledSystem₂ ⊤ A = sampledSystem₂ ⊤ E) : ∃ g, E = fun z => perm g (A z) :=
  (sample_eq_iff.1 e).imp fun _ h => funext fun z => by simpa using (h.2 z).symm

omit [ValuedField K] in
theorem exists_copy_off (A : P → K.Sub Unit) [h : HasLim A] (c : S.Countable) :
    ∃ g, ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ ∀ z, On T (perm g (A z)) := by
  obtain ⟨T, t, o⟩ := h.out
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨g, _, t.image g, d, fun z => On.image (o z) g⟩

omit [ValuedField K] in
@[simp] theorem sample_top_perm (g) (A : P → K.Sub Unit) [HasLim A] : sampledSystem₂ ⊤ (fun z => perm g (A z)) = sampledSystem₂ ⊤ A := by simpa using sampled_perm g ⊤ A

theorem exists_apart {ι : Type} [Finite ι] [Countable α] (A E : P → K.Sub Unit) [a : HasLim A] [e : HasLim E] (Y Z : α → K.Mod ι) :
    ∃ g, ∃ S : Set Site, S.Countable ∧ (∀ z, On S (A z)) ∧ (∀ i, Lies S (Y i)) ∧ (∀ z, On Sᶜ (perm g (E z))) ∧ (∀ i, Lies Sᶜ (move g (Z i))) ∧
      sampledSystem₂ ⊤ (fun z => A z ⊔ perm g (E z)) = sampledSystem₂ ⊤ A * sampledSystem₂ ⊤ E := by
  obtain ⟨⟨S, s, o⟩, U, u, y⟩ := And.intro a.out (exists_lies_family Y)
  obtain ⟨⟨T, t, o'⟩, V, v, z⟩ := And.intro e.out (exists_lies_family Z)
  obtain ⟨g, d⟩ := Site.exists_disjoint (t.union v) (s.union u)
  have b (z) := On.compl (On.image (On.inl (o' z)) g) d
  refine ⟨g, _, s.union u, fun z => On.inl (o z), fun i => Lies.inr (y i), b, fun i => Lies.compl (Lies.image (Lies.inr (z i)) g) d, ?_⟩
  rw [← sample_top_perm g E, sampledSystem_mul (Class.top _) (fun z => On.inl (o z)) (Class.top _) b, inf_idem]

section
variable {a : K.Sub Unit}

abbrev val (t : ℝ) (Y : K.Mod Unit) (a : K.Sub Unit) : ℝ := exc (lead t (Y ⊔ sub a)) (red a)

theorem red_le_lead (t Y) (a : K.Sub Unit) : red a ≤ lead t (Y ⊔ sub a) := by simpa using lead_mono (le_refl t) (le_sup_right (a := Y) (b := sub a))

theorem val_eq (t Y) (a : K.Sub Unit) : val t Y a = rk (lead t (Y ⊔ sub a)) - rk a := by simp [val, exc, sup_of_le_left (red_le_lead ..)]

theorem val_le (t Y) (a : K.Sub Unit) : val t Y a ≤ exc ⊤ a := by simpa [val_eq, exc] using rk_mono (le_top (a := lead t (Y ⊔ sub a)))

theorem val_mono (l : s ≤ t) (y : Y ≤ Z) (a) : val s Y a ≤ val t Z a := by unfold val; gcongr

theorem val_move {g} (e : perm g a = a) : val t (move g Y) a = val t Y a := by
  rw [val_eq, val_eq, ← (perm g).rk_eq (lead t (Y ⊔ _)), ← lead_move, Hom.map_sup, move_sub, e]

theorem len_eq_integral (y : Y ≤ ball 0) (p : 0 ≤ t) (a) : len Y (ball t ⊔ sub a) = ∫ u in 0..t, val u Y a := by
  have e {Z : K.Mod Unit} (l : Z ≤ ball 0) : (Z ⊔ sub a) ⊓ ball 0 = Z ⊔ lat a := sup_inf_assoc_of_le _ l
  rw [← len_inf_of_le y, e (ball_le_ball p), sup_comm, ← len_sup_of_le (le_sup_left (a := lat a)), len_sup_ball_eq_integral le_sup_right (by simpa) p]
  refine intervalIntegral.integral_congr fun u m => ?_
  have q := (Set.uIcc_of_le p ▸ m).1
  simp [val_eq, ← e y, lead_lat _ q, q]

theorem len_sub_len (y : Y ≤ ball 0) (p : 0 ≤ s) (l : s ≤ t) (a) :
    len Y (ball t ⊔ sub a) - len Y (ball s ⊔ sub a) ∈ Set.Icc ((t - s) * val s Y a) ((t - s) * val t Y a) := by
  have m : Monotone (val · Y a) := fun _ _ l => val_mono l le_rfl a
  rw [len_eq_integral y p, len_eq_integral y (p.trans l), intervalIntegral.integral_interval_sub_left m.intervalIntegrable m.intervalIntegrable]
  constructor
  · simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l intervalIntegrable_const m.intervalIntegrable fun _ h => m h.1
  · simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l m.intervalIntegrable intervalIntegrable_const fun _ h => m h.2

theorem len_le_val (y : Y ≤ ball 0) (p : 0 ≤ t) (a) : len Y (ball t ⊔ sub a) ≤ t * val t Y a := by
  simpa [len_of_le (y.trans le_sup_left)] using (len_sub_len y le_rfl p a).2

theorem val_le_len (y : Y ≤ ball 0) (p : 0 ≤ s) (l : s ≤ t) (a) : (t - s) * val s Y a ≤ len Y (ball t ⊔ sub a) :=
  (len_sub_len y p l a).1.trans (sub_le_self _ (len_nonneg _ _))

theorem len_factor {e : K.Sub Unit} (y : Lies S Y) (z : Lies S Z) (o : On S a) (o' : On Sᶜ e) (v : Y ≲ Z := by within) :
    len Y (Z ⊔ sub (a ⊔ e)) = exc ⊤ e * len Y (Z ⊔ sub a) := by
  simpa [sup_comm] using Congruence.len_mul_values (lies_ball _ 0) o' y z o .rfl (by within)

theorem sup_mul_sup_le (l : Lies S Y) (l' : Lies Sᶜ Z) (y : Y ≤ ball 0) (z : Z ≤ ball 0) (p : 0 ≤ s) : (Y ⊔ ball s) * (Z ⊔ ball s) ≤ Y * Z ⊔ ball s := by
  rw [sup_mul_eq (I := Y), mul_sup_eq (I := Y), mul_ball_eq, ball_mul_eq, sup_assoc, ← Hom.map_sup]
  exact sup_le_sup_left (((twist _).mono (sup_le y (sup_le z (ball_le_ball p)))).trans (by simp)) _

end

def gap (w : Weight P) (A : P → K.Sub Unit) (Y Z : K.Mod Unit) : ℝ := w fun z => len Y (Z ⊔ sub (A z))

theorem bdd_len (A : P → K.Sub Unit) (Y Z : K.Mod Unit) (v : Y ≲ Z := by within) : Bdd fun z => len Y (Z ⊔ sub (A z)) :=
  .of_mem fun _ => ⟨len_nonneg _ _, len_mono_right Y le_sup_left v⟩

theorem gap_nonneg (w) (A : P → K.Sub Unit) (Y Z : K.Mod Unit) (v : Y ≲ Z := by within) : 0 ≤ gap w A Y Z :=
  w.nonneg (fun _ => len_nonneg _ _) (bdd_len A Y Z)

@[gcongr] theorem gap_mono (y : Y ≤ Y') (z : Z' ≤ Z) (v : Y' ≲ Z' := by within) : gap w A Y Z ≤ gap w A Y' Z' :=
  w.mono (fun _ => by gcongr) (bdd_len A Y Z) (bdd_len A Y' Z')

theorem gap_of_le (l : Y ≤ Z) : gap w A Y Z = 0 := by simp [gap, len_of_le (l.trans le_sup_left)]

@[simp] theorem gap_self : gap w A Y Y = 0 := gap_of_le le_rfl
@[simp] theorem gap_bot : gap w A ⊥ Y = 0 := gap_of_le bot_le

theorem gap_sup_of_le (l : X ≤ Z) : gap w A (Y ⊔ X) Z = gap w A Y Z := w.congr fun _ => len_sup_of_le (l.trans le_sup_left)

theorem gap_triangle (w) (A : P → K.Sub Unit) (X Y Z : K.Mod Unit) (u : X ≲ Y := by within) (v : Y ≲ Z := by within) :
    gap w A X Z ≤ gap w A X Y + gap w A Y Z := by
  refine (w.mono (fun z => ?_) (bdd_len A X Z) ((bdd_len A X Y).add (bdd_len A Y Z))).trans_eq (w.map_add ..)
  simpa only [len_sup_of_le (le_sup_right (a := Z))] using len_triangle X (Y ⊔ sub (A z)) (Z ⊔ sub (A z))

theorem gap_split (w) (A : P → K.Sub Unit) (l : Y ≤ X) (Z : K.Mod Unit) (v : X ≲ Z := by within) : gap w A X Z = gap w A X (Y ⊔ Z) + gap w A Y Z :=
  (w.congr fun z => by rw [len_eq_of_le_left l (Z ⊔ sub (A z)), sup_assoc]).trans (w.map_add ..)

theorem gap_spans (Y : K.Mod Unit) (p : 0 < s) (l : s ≤ t) : gap w A (ball 0) (Y ⊔ ball t) ≤ t / s * gap w A (ball 0) (Y ⊔ ball s) :=
  (w.mono (fun z => by simpa [sup_right_comm] using Column.spans_mono (ball 0) (Y ⊔ sub (A z)) p l) (bdd_len ..)
    ((Bdd.const _).mul (bdd_len ..))).trans_eq (w.const_mul ..)

theorem gap_vanishes (y : Y ≤ ball 0) (p : 0 < s) (l : s ≤ t) : gap w A Y (ball s) ≤ s / t * gap w A Y (ball t) :=
  (w.mono (fun z => by simpa using Column.vanishes_mono y (A z) p l) (bdd_len ..) ((Bdd.const _).mul (bdd_len ..))).trans_eq (w.const_mul ..)

theorem gap_sup_le (X Y Z : K.Mod Unit) (v : X ⊔ Y ≲ Z := by within) : gap w A (X ⊔ Y) Z ≤ gap w A X Z + gap w A Y Z :=
  (w.mono (fun z => len_sup_le X Y (Z ⊔ sub (A z))) (bdd_len A _ Z v) ((bdd_len A X Z).add (bdd_len A Y Z))).trans_eq (w.map_add ..)

theorem gap_finsetSup_le {F : Finset α} {Y : α → K.Mod Unit} (y : ∀ i, Y i ≤ ball 0) (h : ∀ i ∈ F, gap w A (Y i) (ball t) ≤ x) :
    gap w A (F.sup Y) (ball t) ≤ #F * x := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons i F n ih =>
    rw [forall_mem_cons] at h
    have := y i; have : F.sup Y ≤ ball 0 := Finset.sup_le fun i _ => y i
    grw [sup_cons, gap_sup_le (Y i) (F.sup Y) (ball t), h.1, ih h.2]; simp; linarith

theorem gap_twist (t) (Y Z : K.Mod Unit) (v : Y ≲ Z := by within) : gap w A (twist t Y) (twist t Z) = gap w A Y Z :=
  w.congr fun z => by simpa using len_twist t Y (Z ⊔ sub (A z))

theorem gap_move (g) (Y Z : K.Mod Unit) : gap w (fun z => perm g (A z)) (move g Y) (move g Z) = gap w A Y Z :=
  w.congr fun z => by simpa using len_move g Y (Z ⊔ sub (A z))

@[simp] theorem gap_move_ball (g) : gap w (fun z => perm g (A z)) (move g Y) (ball t) = gap w A Y (ball t) := by simpa using gap_move g Y (ball t)

theorem gap_fixed {g} (e : ∀ z, perm g (A z) = A z) : gap w A (move g Y) (ball t) = gap w A Y (ball t) := by
  simpa only [e] using gap_move_ball (A := A) g

theorem gap_le_len (m : w.mass ≤ 1) (A : P → K.Sub Unit) (Y Z : K.Mod Unit) (v : Y ≲ Z := by within) : gap w A Y Z ≤ len Y Z :=
  (w.le_mass_mul (fun _ => len_mono_right Y le_sup_left v) (bdd_len A Y Z)).trans (mul_le_of_le_one_left (len_nonneg _ _) m)

theorem gap_le_val (y : Y ≤ ball 0) (p : 0 ≤ t) : gap w A Y (ball t) ≤ t * w fun z => val t Y (A z) :=
  (w.mono (fun z => len_le_val y p (A z)) (bdd_len A Y (ball t))).trans_eq (w.const_mul ..)

structure Target (w : Weight P) (A : P → K.Sub Unit) (x : ℝ) : Prop where
  pos : 0 < x
  mass : w.mass ≤ 1
  mul {f} : Bdd f → (w fun z => exc ⊤ (A z) * f z) = x * w f

namespace Target
variable (h : Target w A x)
include h

theorem mean : (w fun z => exc ⊤ (A z)) = x * w.mass := by simpa only [mul_one, w.const] using h.mul (.const 1)

theorem abs : (w fun z => |exc ⊤ (A z) - x|) = 0 := by
  rw [← sub_eq_zero.2 (h.mul (f := fun z => if x ≤ exc ⊤ (A z) then 1 else -1) (by fun_prop)), ← w.const_mul, ← w.map_sub]
  exact w.congr fun z => by grind

theorem copy (g) : Target w (fun z => perm g (A z)) x := ⟨h.pos, h.mass, fun b => by simpa [exc] using h.mul b⟩

theorem val_le (t Y) : (w fun z => val t Y (A z)) ≤ x :=
  (w.mono fun z => Near.val_le t Y (A z)).trans (h.mean.trans_le (mul_le_of_le_one_right h.pos.le h.mass))

theorem ball (l : s ≤ t) : gap w A (ball s) (ball t) = (t - s) * (x * w.mass) := by
  rw [← h.mean, ← w.const_mul]
  refine w.congr fun z => ?_
  have := len_twist_eq_fibreRank (ValuedField.ball s ⊔ sub (A z)) (sub_nonneg.2 l)
  rwa [fibreRank_sup_sub (ValuedField.ball s), Hom.map_sup, twist_sub, twist_ball, sub_add_cancel, len_sup_of_le le_sup_right, span_ball] at this

theorem ball_le (l : s ≤ t) : gap w A (ValuedField.ball s) (ValuedField.ball t) ≤ (t - s) * x := by
  have := h.pos; have := sub_nonneg.2 l
  grw [h.ball l, h.mass, mul_one]

variable (a : ∀ z, On Sᶜ (A z)) (e : ∀ z, On S (E z))
include a e

theorem sup (k : Target w E y) : Target w (fun z => E z ⊔ A z) (y * x) := by
  refine ⟨mul_pos k.pos h.pos, h.mass, fun {f} b => ?_⟩
  rw [mul_assoc, ← h.mul b, ← k.mul (by fun_prop)]
  exact w.congr fun z => by rw [← mul_assoc, ← excess_inf_sup_of_on_compl₂ (Class.top _) (e z) (Class.top _) (a z), inf_idem]

theorem gap_sup (y : Lies S Y) (z : Lies S Z) (v : Y ≲ Z := by within) : gap w (fun z => E z ⊔ A z) Y Z = x * gap w E Y Z :=
  (w.congr fun u => len_factor y z (e u) (a u)).trans (h.mul (bdd_len E Y Z))

theorem gap_mul (k : Target w E y) (Y Z Y' Z' : K.Mod Unit) (l : Lies S (Y.prod Z) := by sites) (l' : Lies Sᶜ (Y'.prod Z') := by sites)
    (u : Y ≲ Z := by within) (v : Y' ≲ Z' := by within) (b : Z ⊔ Z' ≲ ValuedField.ball 0 := by within) :
    gap w (fun z => E z ⊔ A z) (Y * Y') (Z * Z') ≤ y * gap w A Y' Z' + x * gap w E Y Z := by
  have p : Y * Y' ≲ Y * Z' := Within.mul .rfl v
  have q : Y * Z' ≲ Z * Z' := Within.mul u .rfl
  have b₁ := bdd_len A Y' Z'; have b₂ := bdd_len E Y Z
  refine (gap_triangle _ _ _ _ _ p q).trans (add_le_add ((w.mono (fun z => ?_) (bdd_len _ _ _ p)).trans_eq (k.mul b₁))
    ((w.mono (fun z => ?_) (bdd_len _ _ _ q)).trans_eq (h.mul b₂))) <;> have := a z <;> have := e z
  · rw [Congruence.len_mul_values (T := Sᶜ) (by sites) (by sites) (by sites) (by sites) (a z) (by within) (by within)]
    exact mul_le_mul_of_nonneg_right (excess_mono₃ le_top le_rfl) (len_nonneg _ _)
  · rw [mul_comm Y, mul_comm Z, sup_comm (E z), Congruence.len_mul_values (by sites) (a z) (by sites) (by sites) (e z) (by within) (by within)]
    exact mul_le_mul_of_nonneg_right (excess_mono₃ le_top le_rfl) (len_nonneg _ _)

end Target
end RankTwoForms.Leaf.Near
