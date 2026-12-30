import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Basic

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {β : Type*} {A B : K.Sub ι} {W X Y Z : K.Mod ι}
  {Y' Z' : K.Mod κ} {P Q : K.Mod Unit} {s t : ℝ} {g : Equiv.Perm Site}

theorem Within.of_le (h : Y ≤ Z) : Y ≲ Z := ⟨0, by simpa⟩
theorem _root_.LE.le.within (h : Y ≤ Z) : Y ≲ Z := .of_le h
@[refl, simp] protected theorem Within.refl (Y : K.Mod ι) : Y ≲ Y := .of_le le_rfl
protected theorem Within.rfl : Y ≲ Y := .refl Y

@[trans] protected theorem Within.trans : X ≲ Y → Y ≲ Z → X ≲ Z := fun ⟨s, h⟩ ⟨t, h'⟩ => ⟨t + s, by simpa using ((twist t).mono h).trans h'⟩

instance : IsPreorder (K.Mod ι) Within where
  refl := .refl
  trans _ _ _ := .trans

theorem Within.trans_le (h : X ≲ Y) (l : Y ≤ Z) : X ≲ Z := h.trans l.within
theorem _root_.LE.le.trans_within (l : X ≤ Y) (h : Y ≲ Z) : X ≲ Z := l.within.trans h
instance : @Trans (K.Mod ι) (K.Mod ι) (K.Mod ι) Within (· ≤ ·) Within := ⟨Within.trans_le⟩
instance : @Trans (K.Mod ι) (K.Mod ι) (K.Mod ι) (· ≤ ·) Within Within := ⟨LE.le.trans_within⟩
protected theorem Within.mono (h : X ≲ Y) (l : W ≤ X) (l' : Y ≤ Z) : W ≲ Z := (l.trans_within h).trans_le l'

protected theorem Within.eventually : Y ≲ Z → ∀ᶠ t in atTop, twist t Y ≤ Z := fun ⟨s, h⟩ =>
  (eventually_ge_atTop s).mono fun _ l => (antitone_twist Y l).trans h

theorem Within.exists_pos (h : Y ≲ Z) : ∃ t, 0 < t ∧ twist t Y ≤ Z := ((eventually_gt_atTop 0).and h.eventually).exists
theorem Within.span_le : Y ≲ Z → span Y ≤ span Z := fun ⟨_, h⟩ => by simpa using span.mono h

@[simp] theorem bot_within (Y : K.Mod ι) : ⊥ ≲ Y := .of_le bot_le
@[simp] theorem within_top (Y : K.Mod ι) : Y ≲ ⊤ := .of_le le_top
theorem twist_within (t : ℝ) (Y : K.Mod ι) : twist t Y ≲ Y := ⟨-t, by simp⟩
theorem within_twist (t : ℝ) (Y : K.Mod ι) : Y ≲ twist t Y := ⟨t, le_rfl⟩
@[simp] theorem twist_within_iff : twist t Y ≲ Z ↔ Y ≲ Z := ⟨(within_twist t Y).trans, (twist_within t Y).trans⟩
@[simp] theorem within_twist_iff : Y ≲ twist t Z ↔ Y ≲ Z := ⟨(·.trans (twist_within t Z)), (·.trans (within_twist t Z))⟩
@[simp] theorem ball_within_ball (s t : ℝ) : (ball s : K.Mod ι) ≲ ball t := ⟨t - s, by simp⟩
theorem within_ball (h : Y ≤ ball s) (t : ℝ) : Y ≲ ball t := h.trans_within (by simp)
theorem ball_within (h : ball s ≤ Y) (t : ℝ) : ball t ≲ Y := .trans_le (by simp) h
@[simp] theorem lat_within_ball (A : K.Sub ι) (t : ℝ) : lat A ≲ ball t := within_ball (lat_le_ball A) t

theorem within_ball_iff : Y ≲ ball t ↔ ∃ s, Y ≤ ball s :=
  ⟨fun ⟨s, h⟩ => ⟨-s + t, by simpa using twist_le_iff.1 h⟩, fun ⟨_, h⟩ => within_ball h t⟩

theorem ball_within_iff : ball t ≲ Y ↔ ∃ s, ball s ≤ Y := ⟨fun ⟨s, h⟩ => ⟨s + t, by simpa using h⟩, fun ⟨_, h⟩ => ball_within h t⟩
@[simp] theorem within_sub_iff : Y ≲ sub A ↔ Y ≤ sub A := by simp [Within]
@[simp] theorem sub_within_iff : sub A ≲ Y ↔ sub A ≤ Y := by simp [Within]
@[simp] theorem within_bot_iff : Y ≲ ⊥ ↔ Y = ⊥ := by simpa using within_sub_iff (Y := Y) (A := ⊥)
@[simp] theorem move_within_iff : move g Y ≲ move g Z ↔ Y ≲ Z := by simp only [Within, ← move_twist, move_le_move_iff]

@[simp] theorem sup_within_iff : X ⊔ Y ≲ Z ↔ X ≲ Z ∧ Y ≲ Z :=
  ⟨fun h => ⟨le_sup_left.trans_within h, le_sup_right.trans_within h⟩, fun h => by simpa [Within] using (h.1.eventually.and h.2.eventually).exists⟩

@[simp] theorem within_inf_iff : X ≲ Y ⊓ Z ↔ X ≲ Y ∧ X ≲ Z :=
  ⟨fun h => ⟨h.trans_le inf_le_left, h.trans_le inf_le_right⟩, fun h => by simpa [Within] using (h.1.eventually.and h.2.eventually).exists⟩

@[simp] theorem finsetSup_within_iff {F : Finset β} {Y : β → K.Mod ι} : F.sup Y ≲ Z ↔ ∀ a ∈ F, Y a ≲ Z := by
  induction F using Finset.cons_induction <;> simp [*]

@[simp] theorem within_finsetInf_iff {F : Finset β} {Z : β → K.Mod ι} : Y ≲ F.inf Z ↔ ∀ a ∈ F, Y ≲ Z a := by
  induction F using Finset.cons_induction <;> simp [*]

@[simp] theorem within_inter_iff {Z : α → K.Mod ι} : Y ≲ inter Z ↔ ∀ a, Y ≲ Z a := by simp [inter]

namespace Within

protected theorem sup (h : X ≲ Z) (h' : Y ≲ Z) : X ⊔ Y ≲ Z := sup_within_iff.2 ⟨h, h'⟩
protected theorem inf (h : X ≲ Y) (h' : X ≲ Z) : X ≲ Y ⊓ Z := within_inf_iff.2 ⟨h, h'⟩
@[gcongr] theorem sup_sup (h : W ≲ X) (h' : Y ≲ Z) : W ⊔ Y ≲ X ⊔ Z := (h.trans_le le_sup_left).sup (h'.trans_le le_sup_right)
@[gcongr] theorem inf_inf (h : W ≲ X) (h' : Y ≲ Z) : W ⊓ Y ≲ X ⊓ Z := (inf_le_left.trans_within h).inf (inf_le_right.trans_within h')
@[gcongr] protected theorem map (h : Y ≲ Z) (f : Mat ι κ) : Y.map f ≲ Z.map f := h.imp fun t l => by rw [Hom.map_map]; gcongr
@[gcongr] protected theorem comap (h : Y ≲ Z) (f : Mat κ ι) : Y.comap f ≲ Z.comap f := h.imp fun t l => by rw [Hom.map_comap]; gcongr
@[gcongr] protected theorem reindex (h : Y ≲ Z) (e : ι ≃ κ) : Y.reindex e ≲ Z.reindex e := h.comap _
@[gcongr] protected theorem prod (h : Y ≲ Z) (h' : Y' ≲ Z') : Y.prod Y' ≲ Z.prod Z' := (h.comap _).inf_inf (h'.comap _)

@[gcongr] protected theorem inter {Y Z : α → K.Mod ι} (h : ∀ a, Y a ≲ Z a) : inter Y ≲ inter Z :=
  within_inter_iff.2 fun a => LE.le.trans_within (fun _ m => mem_inter.1 m a) (h a)

@[gcongr] protected theorem pi {Y Z : α → K.Mod ι} (h : ∀ a, Y a ≲ Z a) : Lin.Sub.pi Y ≲ .pi Z := .inter fun a => (h a).comap _

@[gcongr] protected theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {Y Z : ∀ a, K.Mod (ι a)} (h : ∀ a, Y a ≲ Z a) : Lin.Sub.sigma Y ≲ .sigma Z :=
  .inter fun a => (h a).comap _

@[gcongr] protected theorem left (h : Y ≲ Z) : Y.left κ ≲ Z.left κ := .inter fun _ => h.comap _
@[gcongr] protected theorem right (h : Y ≲ Z) : Y.right κ ≲ Z.right κ := .pi fun _ => h
@[gcongr] protected theorem pow (h : P ≲ Q) : P.pow κ ≲ Q.pow κ := .inter fun _ => h.comap _
@[gcongr] protected theorem relImage {R S : K.Mod (ι ⊕ κ)} (r : R ≲ S) (h : Y ≲ Z) : R.relImage Y ≲ S.relImage Z := ((h.comap _).inf_inf r).map _

@[gcongr] protected theorem relPreimage {R S : K.Mod (κ ⊕ ι)} (r : R ≲ S) (h : Y ≲ Z) : R.relPreimage Y ≲ S.relPreimage Z :=
  ((h.comap _).inf_inf r).map _

protected theorem move (h : Y ≲ Z) (g) : move g Y ≲ move g Z := by simpa

def Reach (X Y : K.Mod ι) : Prop := X ≲ Y

namespace Reach
variable {f : Mat ι κ} {f' : Mat κ ι} {V : K.Mod κ}

theorem start (h : Reach Y Y → Reach Y Z) : Y ≲ Z := h Within.rfl
private theorem ask {U U' : K.Mod κ} (h : Y ≲ Z → U ≲ U') (r : Reach V U) : Reach Y Y ∧ (Reach Y Z → Reach V U') :=
  ⟨Within.rfl, fun w => Within.trans r (h w)⟩

theorem step : Reach X Y → Y ≲ Z → Reach X Z := Within.trans
grind_pattern step => Reach X Y, Y ≲ Z
theorem step_le : Reach X Y → Y ≤ Z → Reach X Z := Within.trans_le
grind_pattern step_le => Reach X Y, Y ≤ Z
theorem step_sub (r : Reach X (sub A)) (h : A ≤ B) : Reach X (sub B) := r.step_le (by simpa)
grind_pattern step_sub => Reach X (sub A), A ≤ B
theorem top : Reach X ⊤ := within_top X
grind_pattern top => Reach X X
theorem bot (r : Reach X ⊥) : Reach X Y := r.step_le bot_le
grind_pattern bot => Reach X ⊥, Reach X Y
theorem of_inf : Reach X (Y ⊓ Z) → Reach X Y ∧ Reach X Z := within_inf_iff.1
grind_pattern of_inf => Reach X (Y ⊓ Z)
theorem to_inf : Reach X Y → Reach X Z → Reach X (Y ⊓ Z) := Within.inf
grind_pattern to_inf => Reach X Y, Y ⊓ Z, Reach X Z
theorem to_sup_left (r : Reach X Y) : Reach X (Y ⊔ Z) := r.step_le le_sup_left
grind_pattern to_sup_left => Reach X Y, Y ⊔ Z
theorem to_sup_right (r : Reach X Z) : Reach X (Y ⊔ Z) := r.step_le le_sup_right
grind_pattern to_sup_right => Reach X Z, Y ⊔ Z
theorem reach_self_of_reach_sup (_ : Reach X (Y ⊔ Z)) : Reach Y Y ∧ Reach Z Z := ⟨Within.rfl, Within.rfl⟩
grind_pattern reach_self_of_reach_sup => Reach X (Y ⊔ Z)
theorem of_sup : Reach Y W → Reach Z W → Y ⊔ Z ≲ W := Within.sup
grind_pattern of_sup => Y ⊔ Z, Reach Y W, Reach Z W
theorem twists : twist t Y ≲ Y ∧ Y ≲ twist t Y := by simp
grind_pattern twists => twist t Y
theorem balls : (ball t : K.Mod ι) ≲ ball 0 ∧ (ball 0 : K.Mod ι) ≲ ball t := by simp
grind_pattern balls => (ball t : K.Mod ι)
theorem lats : lat A = sub A ⊓ ball 0 := rfl
grind_pattern lats => lat A
theorem maps : Reach V (Y.map f) → Reach Y Y ∧ (Reach Y Z → Reach V (Z.map f)) := ask fun w => w.map f
grind_pattern maps => Reach V (Y.map f), Z.map f
theorem of_map : Reach V (Y.map f) → Reach Y Y ∧ (Reach Y (ball 0) → Reach V (ball 0)) :=
  ask fun w => (w.map f).trans_le (by simp)
grind_pattern of_map => Reach V (Y.map f)
theorem comaps : Reach V (Y.comap f') → Reach Y Y ∧ (Reach Y Z → Reach V (Z.comap f')) := ask fun w => w.comap f'
grind_pattern comaps => Reach V (Y.comap f'), Z.comap f'
theorem to_comap : Reach V (ball t) → Reach (ball 0 : K.Mod ι) (ball 0) ∧ (Reach (ball 0) Z → Reach V (Z.comap f')) :=
  ask fun w => (ball_within (s := 0) (by simp) t).trans (w.comap f')
grind_pattern to_comap => Reach V (ball t), Z.comap f'
theorem reach_reindex {e : ι ≃ κ} : Reach V (Y.reindex e) → Reach Y Y ∧ (Reach Y Z → Reach V (Z.reindex e)) := ask fun w => w.reindex e
grind_pattern reach_reindex => Reach V (Y.reindex e), Z.reindex e
theorem of_reindex {e : ι ≃ κ} : Reach V (Y.reindex e) → Reach Y Y ∧ (Reach Y (ball 0) → Reach V (ball 0)) :=
  ask fun w => (w.reindex e).trans_le (by simp)
grind_pattern of_reindex => Reach V (Y.reindex e)
theorem to_reindex {e : ι ≃ κ} : Reach V (ball t) → Reach (ball 0 : K.Mod ι) (ball 0) ∧ (Reach (ball 0) Z → Reach V (Z.reindex e)) :=
  ask fun w => (ball_within (s := 0) (by simp) t).trans (w.reindex e)
grind_pattern to_reindex => Reach V (ball t), Z.reindex e
theorem moves {V : K.Mod ι} : Reach V (move g Y) → Reach Y Y ∧ (Reach Y Z → Reach V (move g Z)) := ask fun w => w.move g
grind_pattern moves => Reach V (move g Y), move g Z
theorem of_move {V : K.Mod ι} : Reach V (move g Y) → Reach Y Y ∧ (Reach Y (ball 0) → Reach V (ball 0)) :=
  ask fun w => (w.move g).trans_le (by simp)
grind_pattern of_move => Reach V (move g Y)
theorem to_move {V : K.Mod ι} : Reach V (ball t) → Reach (ball 0 : K.Mod ι) (ball 0) ∧ (Reach (ball 0) Z → Reach V (move g Z)) :=
  ask fun w => (ball_within (s := 0) (by simp) t).trans (w.move g)
grind_pattern to_move => Reach V (ball t), move g Z
theorem lefts {V : K.Mod (ι × κ)} : Reach V (Y.left κ) → Reach Y Y ∧ (Reach Y Z → Reach V (Z.left κ)) := ask fun w => w.left (κ := κ)
grind_pattern lefts => Reach V (Y.left κ), Z.left κ
theorem of_left {V : K.Mod (ι × κ)} : Reach V (Y.left κ) → Reach Y Y ∧ (Reach Y (ball 0) → Reach V (ball 0)) :=
  ask fun w => (w.left (κ := κ)).trans_le (by simp)
grind_pattern of_left => Reach V (Y.left κ)
theorem to_left {V : K.Mod (ι × κ)} : Reach V (ball t) → Reach (ball 0 : K.Mod ι) (ball 0) ∧ (Reach (ball 0) Z → Reach V (Z.left κ)) :=
  ask fun w => (ball_within (s := 0) (by simp) t).trans (w.left (κ := κ))
grind_pattern to_left => Reach V (ball t), Z.left κ
theorem rights {V : K.Mod (κ × ι)} : Reach V (Y.right κ) → Reach Y Y ∧ (Reach Y Z → Reach V (Z.right κ)) := ask fun w => w.right (κ := κ)
grind_pattern rights => Reach V (Y.right κ), Z.right κ
theorem of_right {V : K.Mod (κ × ι)} : Reach V (Y.right κ) → Reach Y Y ∧ (Reach Y (ball 0) → Reach V (ball 0)) :=
  ask fun w => (w.right (κ := κ)).trans_le (by simp)
grind_pattern of_right => Reach V (Y.right κ)
theorem to_right {V : K.Mod (κ × ι)} : Reach V (ball t) → Reach (ball 0 : K.Mod ι) (ball 0) ∧ (Reach (ball 0) Z → Reach V (Z.right κ)) :=
  ask fun w => (ball_within (s := 0) (by simp) t).trans (w.right (κ := κ))
grind_pattern to_right => Reach V (ball t), Z.right κ
theorem pows : Reach V (P.pow κ) → Reach P P ∧ (Reach P Q → Reach V (Q.pow κ)) := ask fun w => w.pow (κ := κ)
grind_pattern pows => Reach V (P.pow κ), Q.pow κ
theorem of_pow : Reach V (P.pow κ) → Reach P P ∧ (Reach P (ball 0) → Reach V (ball 0)) :=
  ask fun w => (w.pow (κ := κ)).trans_le (by simp)
grind_pattern of_pow => Reach V (P.pow κ)
theorem to_pow : Reach V (ball t) → Reach (ball 0 : K.Mod Unit) (ball 0) ∧ (Reach (ball 0) Q → Reach V (Q.pow κ)) :=
  ask fun w => (ball_within (s := 0) (by simp) t).trans (w.pow (κ := κ))
grind_pattern to_pow => Reach V (ball t), Q.pow κ
theorem relImages {R : K.Mod (ι ⊕ κ)} : Reach V (R.relImage Y) → Reach Y Y ∧ (Reach Y Z → Reach V (R.relImage Z)) := ask fun w => Within.rfl.relImage w
grind_pattern relImages => Reach V (R.relImage Y), R.relImage Z
theorem relPreimages {R : K.Mod (κ ⊕ ι)} : Reach V (R.relPreimage Y) → Reach Y Y ∧ (Reach Y Z → Reach V (R.relPreimage Z)) := ask fun w => Within.rfl.relPreimage w
grind_pattern relPreimages => Reach V (R.relPreimage Y), R.relPreimage Z
theorem prods {V} (r : Reach V (Y.prod Y')) : Reach Y Z → Reach Y' Z' → Reach V (Z.prod Z') := fun h h' => r.step (Within.prod h h')
grind_pattern prods => Reach V (Y.prod Y'), Z.prod Z'
theorem of_prod {V} (_ : Reach V (Y.prod Y')) : Reach Y Y ∧ Reach Y' Y' := ⟨Within.rfl, Within.rfl⟩
grind_pattern of_prod => Reach V (Y.prod Y')
theorem ball_prods (_Y : K.Mod ι) (_Z : K.Mod κ) : (ball 0 : K.Mod ι).prod (ball 0 : K.Mod κ) = ball 0 := ball_prod 0
grind_pattern ball_prods => _Y.prod _Z

end Reach
end Within

syntax (name := withinTactic) &"within" (" [" term,* "]")? : tactic

open Within in
macro_rules
  | `(tactic| within [$ts,*]) => `(tactic| (($[have := $ts:term];*); within))
  | `(tactic| within) => `(tactic| (
    try with_reducible intros
    first
    | with_reducible first | assumption | exact Within.rfl | exact ball_within_ball _ _ | exact lat_within_ball _ _ | exact within_twist _ _
    | apply Reach.start
      grind -ring -linarith -ac -order -ext -funext -mbtc -verbose (ematch := 40) (gen := 40) (splits := 0) (instances := 5000) only [= Set.mem_Icc,
        usr Reach.step, usr Reach.step_le, usr Reach.step_sub, usr Reach.top, usr Reach.bot, usr Reach.of_inf, usr Reach.to_inf,
        usr Reach.to_sup_left, usr Reach.to_sup_right, usr Reach.reach_self_of_reach_sup, usr Reach.of_sup, usr Reach.twists, usr Reach.balls,
        usr Reach.lats, usr Reach.prods, usr Reach.of_prod, usr Reach.ball_prods, usr Reach.maps, usr Reach.of_map, usr Reach.comaps,
        usr Reach.to_comap, usr Reach.reach_reindex, usr Reach.of_reindex, usr Reach.to_reindex, usr Reach.moves, usr Reach.of_move,
        usr Reach.to_move, usr Reach.lefts, usr Reach.of_left, usr Reach.to_left, usr Reach.rights, usr Reach.of_right,
        usr Reach.to_right, usr Reach.pows, usr Reach.of_pow, usr Reach.to_pow, usr Reach.relImages, usr Reach.relPreimages]
    | fail "within could not prove this goal"))

example (h : Y ≤ ball 0) (h' : ball 3 ≲ Z) : twist t (Y ⊔ lat A) ≲ Z ⊓ ball s ⊔ X := by within
example (f : Mat ι κ) (B : K.Sub κ) : (lat A).map f ≲ sub B ⊔ ball t := by within
example {Y : ℕ → K.Mod ι} (h : ∀ n, Y n ∈ Set.Icc Z X) (w : X ≲ Z) (m n) : Y m ⊔ Y n ≲ Y m ⊓ Y n := by within
example {Y : ℕ → K.Mod ι} (h : ∀ n, Y n ≤ ball 0) (m n) : Y m ⊔ move g (Y n) ≲ ball t := by within
example {Y : ℕ → K.Mod ι} (h : ∀ n, Y n ≲ ball 0) (h' : ∀ n, ball 0 ≲ Y n) (m n) : Y m ≲ Y n := by within
example (h : Y ≲ ball 0) (h' : Y' ≲ ball 1) (f : Mat (ι ⊕ κ) κ) : (Y.prod Y').map f ≲ ball t := by within
example (h : Y ≲ Z) (f : Mat ι κ) : (Y ⊓ X).map f ≲ (Z ⊓ X).map f := by within

end RankTwoForms.ValuedField
