import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Variables
import Gln.GaussianModel.Foundations.Motives.Boxes.Registers

noncomputable section
namespace GaussianFoundations.SlidingFunctions
export GaussianFoundations.Motives.Boxes (Register)
end GaussianFoundations.SlidingFunctions

namespace GaussianFoundations.Motives.Boxes.Register
open GaussianFoundations.SlidingFunctions Set Function MeasureTheory
variable {I A V W α : Type} {K : Register I A V} {K' : Register I A W} {f : (I → A) → α} {i : I} {S : Set I} {ℓ : ℕ}

theorem finitary (K : Register I A V) : Finitary K.read := ⟨_, K.dependsOn⟩
theorem Off.finitary (h : K.Off f) : Finitary f := h.imp fun _ => And.right

theorem off_of_dependsOn (h : Finitary f) (s : DependsOn f S) (d : Disjoint S K.digits) : K.Off f :=
  (h.exists_subset s).imp fun _ => .imp_left fun u _ m => disjoint_left.1 d (u m)

theorem off_read (d : Disjoint K.digits K'.digits) : K.Off K'.read := ⟨_, Finset.disjoint_right.1 d, K'.dependsOn⟩

theorem Off.pair {g : (I → A) → W} (h : K.Off f) (k : K.Off g) : K.Off fun x => (f x, g x) := by
  classical
  obtain ⟨S, s, h⟩ := h; obtain ⟨T, t, k⟩ := k
  exact ⟨S ∪ T, by grind, by simpa using dependsOn_union h k⟩

@[simps] def map (K : Register I A V) (e : V ≃ W) : Register I A W :=
  ⟨K.digits, fun x => e (K.read x), by simp [K.read_eq], e.surjective.comp K.surjective⟩

@[simps] def prod [DecidableEq I] (K : Register I A V) (K' : Register I A W) (d : Disjoint K.digits K'.digits) : Register I A (V × W) where
  digits := K.digits ∪ K'.digits
  read x := (K.read x, K'.read x)
  read_eq := by simp [read_eq]
  surjective v := let ⟨x, e⟩ := K'.surjective v.2; ⟨K.write v.1 x, by simp [(off_read d).write, e]⟩

def perm (K : Register I A V) : Equiv.Perm V →* Gate I A := K.act _

@[simp] theorem read_perm (σ x) : K.read (pull (K.perm σ) x) = σ.symm (K.read x) := by rw [pull, ← map_inv]; exact K.read_act ..
theorem perm_on (σ) : GateOn K.digits (K.perm σ).1 := K.act_on σ
theorem perm_apply (σ x) (m : i ∉ K.digits) : pull (K.perm σ) x i = x i := (K.perm_on σ).inv.writes x i m

theorem exists_swap {K' : Register I A V} (d : Disjoint K.digits K'.digits) : ∃ γ : Gate I A, GateOn (K.digits ∪ K'.digits) γ.1 ∧
    ∀ x, K.read (pull γ x) = K'.read x ∧ K'.read (pull γ x) = K.read x := by
  classical
  exact ⟨(K.prod K' d).perm (.prodComm ..), by simpa using (K.prod K' d).perm_on _, fun x => Prod.ext_iff.1 ((K.prod K' d).read_perm _ x)⟩

section
variable [AddCommGroup V] {e e' : (I → A) → V}

open Classical in
def move (K : Register I A V) (e : (I → A) → V) : Gate I A := if h : K.Off e then (K.add e h)⁻¹ else 1

theorem read_move (h : K.Off e) (x) : K.read (pull (K.move e) x) = K.read x + e x := by simp [move, h, pull_inv]

theorem move_apply (e x) (m : i ∉ K.digits) : pull (K.move e) x i = x i := by unfold move; split; exacts [K.add_apply _ ‹_› x m, rfl]

theorem Off.move (h : K.Off f) (e x) : f (pull (K.move e) x) = f x := h.eq fun _ => move_apply e x

theorem move_add (h : K.Off e) (h' : K.Off e') : K.move (e + e') = K.move e * K.move e' := gate_ext fun x =>
  K.ext (by simp [read_move (e := e + e') ((h.pair h').comp fun v => v.1 + v.2), read_move, h, h', h'.move, add_assoc])
    (by simp +contextual [move_apply])

@[simp] theorem move_zero : K.move 0 = 1 := by simpa using K.move_add (e := 0) (e' := 0) (.const _) (.const _)

theorem move_neg (h : K.Off e) : K.move (-e) = (K.move e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← move_add (e := -e) (h.comp _) h]; simp)

theorem move_on (s : DependsOn e S) (l : ↑K.digits ⊆ S) : GateOn S (K.move e).1 := by
  by_cases h : K.Off e
  · refine GateOn.inv (γ := (K.move e)⁻¹.1) ⟨fun x i m => move_apply e x (mt (@l i) m), fun {x y} q i m => show pull _ x i = pull _ y i from ?_⟩
    by_cases k : i ∈ K.digits
    · exact (K.read_eq ..).1 (by rw [read_move h, read_move h, s q, K.dependsOn (q.mono l)]) k
    · rw [move_apply _ _ k, move_apply _ _ k, q m]
  · simpa [move, h] using GateOn.one

end

variable [Fact (1 < ℓ)] (K : Register I (Fin ℓ) V)

theorem reads : Reads K.read K.digits.card := .of_digits K.read_eq

theorem card_eq : Nat.card V = ℓ ^ K.digits.card := by simpa [K.surjective.range_eq] using K.reads.card_range

theorem unif_eq (v) : unif.real {x | K.read x = v} = (Nat.card V : ℝ)⁻¹ := by
  obtain ⟨x, rfl⟩ := K.surjective v; simp [K.reads.fibre, K.card_eq]

theorem integral_eq [Fintype V] (f : V → ℝ) : ∫ x, f (K.read x) ∂unif = (∑ v, f v) / Fintype.card V := by
  simp [K.finitary.integral_eq (s := .univ), K.unif_eq, Finset.sum_div, inv_mul_eq_div]

theorem unif_mem (E : Set V) : unif.real {x | K.read x ∈ E} = E.ncard / Nat.card V := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (K.card_eq ▸ NeZero.ne _)
  have := Fintype.ofFinite V
  rw [← integral_indicator_one (K.finitary.map (· ∈ E)).measurableSet]
  exact (K.integral_eq (E.indicator 1)).trans (by simp [indicator, ncard_eq_toFinset_card'])

theorem reads_hom [AddCommGroup V] [AddCommGroup W] (f : V →+ W) {m} (h : Nat.card f.range = ℓ ^ m) : Reads (fun x => f (K.read x)) m := by
  have : Finite f.range := Nat.finite_of_card_ne_zero (h ▸ NeZero.ne _)
  have := Fintype.ofFinite f.range
  rw [← zero_add m]
  refine (reads_of_gates (reads_const ()) (K.finitary.map f.rangeRestrict) (Fintype.card_eq_nat_card.trans h)
    (f.rangeRestrict_surjective.forall.2 fun v => ⟨K.add _ (.const v), by simp⟩)).congr (by simp [Subtype.ext_iff])

end GaussianFoundations.Motives.Boxes.Register

namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Set Function MeasureTheory
variable {ℓ n m : ℕ} {I V α : Type} {u : Controls ℓ → α} {S : Set ℕ}

theorem exists_register_on [Finite V] (T : Finset I) (h : Nat.card V = ℓ ^ T.card) [NeZero ℓ] : ∃ K : Register I (Fin ℓ) V, K.digits = T := by
  classical
  obtain ⟨e⟩ : Nonempty ((T → Fin ℓ) ≃ V) := Finite.card_eq.1 (by simp [h])
  exact ⟨.map ⟨T, T.restrict, fun _ _ => restrict_eq_iff_eqOn, fun z => ⟨updateFinset 0 T z, by simp⟩⟩ e, rfl⟩

theorem exists_register [Infinite I] [NeZero ℓ] (V : Type) [Finite V] (h : Nat.card V = ℓ ^ m) (S : Finset I) :
    ∃ K : Register I (Fin ℓ) V, Disjoint K.digits S := by
  obtain ⟨T, d, rfl⟩ := S.finite_toSet.infinite_compl.exists_subset_card_eq m
  obtain ⟨K, rfl⟩ := exists_register_on T h
  exact ⟨K, Finset.disjoint_left.2 d⟩

theorem exists_controls [NeZero ℓ] (V : Type) [Finite V] (h : Nat.card V = ℓ ^ m) (S : Finset ℕ) :
    ∃ K : ℕ → Register ℕ (Fin ℓ) V, (∀ i, Disjoint (K i).digits S) ∧ Pairwise fun i j => Disjoint (K i).digits (K j).digits := by
  obtain ⟨a, b⟩ := S.exists_nat_subset_range
  choose K e using fun i => exists_register_on (ℓ := ℓ) (V := V) (Finset.Ico (a + m * i) (a + m * i + m)) (by simpa)
  refine ⟨K, fun i => ?_, fun i j n => ?_⟩ <;> simp only [e, Finset.disjoint_left]
  · grind
  · simp only [Finset.mem_Ico]; intro x p q; rcases n.lt_or_gt with n | n <;> nlinarith

theorem dependsOn_controls (h : DependsOn u S) : DependsOn (fun x : State ℓ => u (x ∘ .inr)) (.inr '' S) := fun _ _ e => h (forall_mem_image.1 e)

theorem dependsOn_inr (u : Controls ℓ → α) : DependsOn (fun x : State ℓ => u (x ∘ .inr)) (range .inr) :=
  image_univ ▸ dependsOn_controls (dependsOn_univ u)

theorem _root_.GaussianFoundations.Motives.Finitary.controls (h : Finitary u) : Finitary fun x : State ℓ => u (x ∘ .inr) :=
  let ⟨T, d⟩ := h; ⟨T.image .inr, by simpa using dependsOn_controls d⟩

@[simps] def _root_.GaussianFoundations.Motives.Boxes.Register.lift (K : Register ℕ (Fin ℓ) V) : Register Digit (Fin ℓ) V where
  digits := K.digits.map .inr
  read x := K.read (x ∘ .inr)
  read_eq := by simp [K.read_eq, EqOn]
  surjective v := let ⟨x, e⟩ := K.surjective v; ⟨Sum.elim (fun _ => x 0) x, e⟩

private def onControls : Equiv.Perm (Controls ℓ) →* Equiv.Perm (State ℓ) := MonoidHom.toHomPerm
  ⟨⟨fun γ x => Sum.elim (x ∘ .inl) (γ (x ∘ .inr)), funext fun x => Sum.elim_comp_inl_inr x⟩, fun _ _ => rfl⟩

private theorem onControls_on {γ : Equiv.Perm (Controls ℓ)} (h : GateOn S γ) : GateOn (.inr '' S) (onControls γ) :=
  ⟨fun | _, .inl _, _ => rfl | _, .inr i, m => h.writes _ i (by simpa using m), fun e => forall_mem_image.2 (h.reads (forall_mem_image.1 e))⟩

def control : Gate ℕ (Fin ℓ) →* Gate Digit (Fin ℓ) :=
  (onControls.comp (Subgroup.subtype _)).codRestrict _ fun ⟨_, _, f, h⟩ => ⟨_, f.image _, onControls_on h⟩

theorem control_on {γ : Gate ℕ (Fin ℓ)} (h : GateOn S γ.1) : GateOn (.inr '' S) (control γ).1 := onControls_on h
@[simp] theorem control_inl (γ : Gate ℕ (Fin ℓ)) (x i) : pull (control γ) x (.inl i) = x (.inl i) := rfl
@[simp] theorem control_inr (γ : Gate ℕ (Fin ℓ)) (x) : pull (control γ) x ∘ .inr = pull γ (x ∘ .inr) := rfl

variable [Fact (1 < ℓ)]

theorem measurePreserving_controls : MeasurePreserving (fun x : State ℓ => x ∘ .inr) unif unif :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective⟩

theorem unif_controls {p : Controls ℓ → Prop} (h : Finitary p) : unif.real {x : State ℓ | p (x ∘ .inr)} = unif.real {u | p u} :=
  measurePreserving_controls.measureReal_preimage h.measurableSet.nullMeasurableSet

theorem _root_.GaussianFoundations.Motives.Reads.controls (h : Reads u n) : Reads (fun x : State ℓ => u (x ∘ .inr)) n :=
  ⟨h.1.controls, fun x => (unif_controls (h.1.map (· = u (x ∘ .inr)))).trans (h.fibre _)⟩

end GaussianFoundations.SlidingFunctions
