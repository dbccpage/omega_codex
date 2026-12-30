import Gln.GaussianModel.SteinbergForms.FilledFibre.Defs

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

namespace Divisor
variable {D E : Divisor n} {t : ℝ}

@[simp] theorem deg_single (l : Wall n) (r : ℝ) : deg (.single l r) = Pi.single l.side r := by
  ext k; simp [deg, Pi.single_apply]
theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D :=
  Finset.sum_nonneg fun l _ => smul_nonneg (h l) (Pi.single_nonneg.2 zero_le_one)
theorem deg_le (h : D ≤ E) : deg D ≤ deg E := by simpa using deg_nonneg (sub_nonneg.2 h)

variable (n) in
def std [NeZero n] : (Fin 2 → ℝ) →ₗ[ℝ] Divisor n := ∑ k, Finsupp.lsingle (Wall.coord k 0) ∘ₗ .proj k

theorem std_apply [NeZero n] (w) : std n w = ∑ k, .single (.coord k 0) (w k) := by simp [std]
@[simp] theorem deg_std [NeZero n] (w) : deg (std n w) = w := by
  ext k; fin_cases k <;> simp [std_apply]
theorem std_nonneg [NeZero n] {w} (h : 0 ≤ w) : 0 ≤ std n w :=
  std_apply (n := n) w ▸ Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.2 (h k)
theorem ample_std [NeZero n] : Ample (std n 1) := by simp [Ample]

theorem Ample.nonneg (h : Ample D) : 0 ≤ deg D := fun k => (h k).le
theorem Ample.smul (h : Ample D) (p : 0 < t) : Ample (t • D) := fun k => by simpa using mul_pos p (h k)
theorem Ample.add_left (h : Ample E) (p : 0 ≤ deg D) : Ample (D + E) := fun k => by simpa using add_pos_of_nonneg_of_pos (p k) (h k)

theorem volume_nonneg (D : Divisor n) : 0 ≤ volume D := by unfold volume; positivity
theorem Ample.volume_pos (h : Ample D) : 0 < volume D := pow_pos (Finset.prod_pos fun k _ => lt_max_of_lt_left (h k)) _
theorem volume_le (h : deg D ≤ deg E) : volume D ≤ volume E := by unfold volume; gcongr; exact h _
theorem volume_congr (h : deg D = deg E) : volume D = volume E := by rw [volume, h, volume]
theorem volume_smul (p : 0 ≤ t) (D : Divisor n) : volume (t • D) = t ^ (2 * (n - 1)) * volume D := by
  have (x : ℝ) : max (t * x) 0 = t * max x 0 := by rw [mul_max_of_nonneg _ _ p, mul_zero]
  simp only [volume, map_smul, Pi.smul_apply, smul_eq_mul, this, Fin.prod_univ_two, pow_mul, ← mul_pow]; ring
theorem volume_eq_zero [n.AtLeastTwo] (h : ¬Ample D) : volume D = 0 := by
  obtain ⟨k, h⟩ := not_forall.1 h
  rw [volume, Finset.prod_eq_zero (Finset.mem_univ k) (max_eq_right (not_lt.1 h)), zero_pow (Nat.sub_ne_zero_of_lt Nat.AtLeastTwo.one_lt)]
theorem continuous_volume (D E : Divisor n) : Continuous fun t : ℝ => volume (t • D + E) := by
  simp only [volume, _root_.map_add, map_smul, Pi.add_apply, Pi.smul_apply]; fun_prop

theorem Ample.tendsto_volume (h : Ample E) (D) : Tendsto (fun t : ℝ => volume (D + t • E) / volume (t • E)) atTop (𝓝 1) := by
  have := (((continuous_volume D E).tendsto 0).comp tendsto_inv_atTop_zero).div_const (volume E)
  rw [zero_smul, zero_add, div_self h.volume_pos.ne'] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun t p => ?_)
  have e : D + t • E = t • (t⁻¹ • D + E) := by rw [smul_add, smul_inv_smul₀ p.ne']
  simp only [e, volume_smul p.le, Function.comp]; rw [mul_div_mul_left _ _ (by positivity)]
end Divisor

abbrev pw {P : Type} (t : ℝ) : P → Bop K := fun _ => (Bop.power K t).1

omit [SteinbergRankThree.Datum] in
theorem power_comm₂ {P : Type} (t) (a : P → Bop K) : pw t * a = a * pw t := funext fun _ => (Bop.on_power ∅ t).central _

namespace Off
omit [SteinbergRankThree.Datum]
variable {P : Type} {α : Type*} {S T : Set Site} {a b : P → Bop K}
@[simp] theorem zero : Off S (0 : P → Bop K) := fun _ => .zero
@[simp] theorem one : Off S (1 : P → Bop K) := fun _ => .one
@[simp] protected theorem pw {t} : Off S (pw t : P → Bop K) := fun _ => Bop.on_power ..
theorem add (h : Off S a) (k : Off S b) : Off S (a + b) := fun y => (h y).add (k y)
theorem sub (h : Off S a) (k : Off S b) : Off S (a - b) := fun y => (h y).sub (k y)
theorem mul (h : Off S a) (k : Off S b) : Off S (a * b) := fun y => (h y).mul (k y)
theorem neg (h : Off S a) : Off S (-a) := fun y => (h y).neg
theorem sum {s : Finset α} {a : α → P → Bop K} (h : ∀ j ∈ s, Off S (a j)) : Off S (∑ j ∈ s, a j) := Finset.sum_induction _ _ (fun _ _ => add) zero h
theorem mono (h : Off T a) (l : S ⊆ T) : Off S a := fun y => (h y).mono (Set.compl_subset_compl.2 l)
theorem union (h : Off S a) (k : Off T a) : Off (S ∪ T) a := fun y => Set.compl_union S T ▸ (h y).inter (k y)
theorem left (h : Off (S ∪ T) a) : Off S a := h.mono Set.subset_union_left
theorem right (h : Off (S ∪ T) a) : Off T a := h.mono Set.subset_union_right
protected theorem perm (h : Off S a) {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) : Off S (g • a) := fun y => by
  have := (h y).perm g
  rwa [Set.image_compl_eq g.bijective, Site.image_of_fix f] at this
theorem commute (h : Off S a) (k : ∀ y, (b y).On S) : Commute a b := funext fun y => (h y).commute (k y) disjoint_compl_left
end Off

namespace Forms
variable (Y : Forms n K) {D E F : Divisor n} {a b : Y.Pt → Bop K} {S : Set Site}

theorem mul_mem' (h : a ∈ Y.forms D) (k : b ∈ Y.forms E) (e : D + E = F := by abel1) : a * b ∈ Y.forms F := e ▸ Y.mul_mem h k
theorem one_mem (h : 0 ≤ D) : 1 ∈ Y.forms D := Y.forms_mono h (Y.const_mem 1)

def ring : Subring (Y.Pt → Bop K) where
  carrier := {a | ∃ D, a ∈ Y.forms D}
  zero_mem' := ⟨0, zero_mem _⟩
  one_mem' := ⟨0, Y.const_mem 1⟩
  neg_mem' h := h.imp fun _ => neg_mem
  add_mem' := fun ⟨D, h⟩ ⟨E, k⟩ => ⟨D ⊔ E, add_mem (Y.forms_mono le_sup_left h) (Y.forms_mono le_sup_right k)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, Y.mul_mem h k⟩

theorem exists_divisor {α : Type*} [Finite α] {a : α → Y.Pt → Bop K} (h : ∀ j, a j ∈ Y.ring) : ∃ D ≥ 0, ∀ j, a j ∈ Y.forms D :=
  ((eventually_ge_atTop 0).and (eventually_all.2 fun j => let ⟨D, h⟩ := h j; (eventually_ge_atTop D).mono fun _ l => Y.forms_mono l h)).exists

theorem exists_sites {α : Type*} [Countable α] {a : α → Y.Pt → Bop K} (h : ∀ j, a j ∈ Y.ring) : ∃ S : Set Site, S.Countable ∧ ∀ j y, (a j y).On S := by
  choose S c o using fun j => Y.exists_on (h j).choose_spec
  exact ⟨_, Set.countable_iUnion c, fun j y => (o j y).mono (Set.subset_iUnion S j)⟩

theorem exists_perm_off {α β : Type*} [Countable α] [Countable β] (c : S.Countable) {a : α → Y.Pt → Bop K} {b : β → Y.Pt → Bop K}
    (h : ∀ j, a j ∈ Y.ring) (o : ∀ j, Off S (a j)) (k : ∀ j, b j ∈ Y.ring) :
    ∃ g : Equiv.Perm Site, (∀ j, g • a j = a j) ∧ ∀ j, Off S (g • b j) := by
  obtain ⟨A, cA, h⟩ := Y.exists_sites h
  obtain ⟨B, cB, k⟩ := Y.exists_sites k
  obtain ⟨g, f, d⟩ := exists_copy (cA.mono (Set.sdiff_subset (t := S))) (cB.mono (Set.sdiff_subset (t := A \ S))) c Set.disjoint_sdiff_right
  refine ⟨g, fun j => funext fun y => ((h j y).inter (o j y)).fixed f, fun j y => ((k j y).perm g).mono ?_⟩
  rintro _ ⟨s, m, rfl⟩
  by_cases x : s ∈ A \ S
  exacts [(f s x).symm ▸ x.2, Set.disjoint_right.1 d ⟨s, ⟨m, x⟩, rfl⟩]

theorem exists_off_family {β : Type*} [Countable β] (c : S.Countable) {b : β → Y.Pt → Bop K} (k : ∀ j, b j ∈ Y.ring) :
    ∃ g : Equiv.Perm Site, ∀ j, Off S (g • b j) :=
  (Y.exists_perm_off c (a := fun _ : Unit => 0) (by simp) (by simp) k).imp fun _ => And.right
theorem exists_off (c : S.Countable) (h : a ∈ Y.forms D) : ∃ g : Equiv.Perm Site, Off S (g • a) :=
  (Y.exists_off_family c fun _ : Unit => ⟨D, h⟩).imp fun _ h => h ()
end Forms

namespace Frames
variable (Y : Frames n K) {D E F : Divisor n} {a b : Y.Pt → Bop K} {α : Type*}

structure Acts (D E : Divisor n) (a : Y.Pt → Bop K) : Prop where
  mem : a ∈ Y.forms (E - D)
  off : Off Y.sites a

abbrev app (D E : Divisor n) (a : Y.Pt → Bop K) := sub.onMap (Y.act D E a)

namespace Acts
variable {Y}
theorem of_mem (h : a ∈ Y.forms F) (o : Off Y.sites a) (e : F = E - D := by abel1) : Y.Acts D E a := ⟨e ▸ h, o⟩
theorem zero : Y.Acts D E 0 := ⟨zero_mem _, .zero⟩
theorem one (h : D ≤ E) : Y.Acts D E 1 := ⟨Y.one_mem (sub_nonneg.2 h), .one⟩
theorem const {c : Bop K} (h : c.On Y.sitesᶜ) : Y.Acts D D fun _ => c := of_mem (Y.const_mem c) fun _ => h
theorem add (h : Y.Acts D E a) (k : Y.Acts D E b) : Y.Acts D E (a + b) := ⟨add_mem h.1 k.1, h.2.add k.2⟩
theorem sub (h : Y.Acts D E a) (k : Y.Acts D E b) : Y.Acts D E (a - b) := ⟨sub_mem h.1 k.1, h.2.sub k.2⟩
theorem neg (h : Y.Acts D E a) : Y.Acts D E (-a) := ⟨neg_mem h.1, h.2.neg⟩
theorem mul (h : Y.Acts E F a) (k : Y.Acts D E b) : Y.Acts D F (a * b) := ⟨Y.mul_mem' h.1 k.1, h.2.mul k.2⟩
theorem sum {s : Finset α} {a : α → Y.Pt → Bop K} (h : ∀ j ∈ s, Y.Acts D E (a j)) : Y.Acts D E (∑ j ∈ s, a j) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem act_add (h : Y.Acts D E a) (k : Y.Acts D E b) : Y.act D E (a + b) = Y.act D E a + Y.act D E b := Y.act_add h.1 k.1 h.2 k.2
theorem act_mul (h : Y.Acts E F a) (k : Y.Acts D E b) : Y.act D F (a * b) = (Y.act E F a).comp (Y.act D E b) := Y.act_mul h.1 k.1 h.2 k.2
theorem act_sub (h : Y.Acts D E a) (k : Y.Acts D E b) : Y.act D E (a - b) = Y.act D E a - Y.act D E b := by
  rw [eq_sub_iff_add_eq, ← (h.sub k).act_add k, sub_add_cancel]
@[simp] theorem _root_.SteinbergForms.Filling.Frames.act_zero : Y.act D E 0 = 0 := by simpa using (zero (Y := Y) (D := D) (E := E)).act_sub zero
theorem act_neg (h : Y.Acts D E a) : Y.act D E (-a) = -Y.act D E a := by simpa using zero.act_sub h
theorem act_sum {s : Finset α} {a : α → Y.Pt → Bop K} (h : ∀ j ∈ s, Y.Acts D E (a j)) : Y.act D E (∑ j ∈ s, a j) = ∑ j ∈ s, Y.act D E (a j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ i => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.sum_cons, h.1.act_add (sum h.2), i h.2]

theorem one_comp (h : Y.Acts D E a) : (Y.act E E 1).comp (Y.act D E a) = Y.act D E a := by rw [← (one le_rfl).act_mul h, one_mul]
theorem comp_one (h : Y.Acts D E a) : (Y.act D E a).comp (Y.act D D 1) = Y.act D E a := by rw [← h.act_mul (one le_rfl), mul_one]
theorem image_frame (h : Y.Acts D E a) : (Y.act D E a).image (Y.frame D) = (Y.act D E a).range := by rw [← Lin.Map.image_comp, h.comp_one]
theorem image_le (h : Y.Acts D E a) (X) : (Y.act D E a).image X ≤ Y.frame E := by
  rw [← h.one_comp, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
theorem act_le_sub (h : Y.Acts D E a) (M) : (Y.act D E a).act M ≤ Data.sub (Y.frame E) := span_le_iff.1 (by simpa using h.image_le _)

theorem on (h : Y.Acts D E a) {S} (o : ∀ y, (a y).On S) : On (Y.sites ∪ S) (Y.act D E a).graph := by
  obtain ⟨T, c, t⟩ := Y.exists_on h.1
  refine ⟨Y.sites ∪ T ∩ S, by gcongr; simp, Y.countable.union (c.mono (by simp)), fun g f => ?_⟩
  have e : g • a = a := funext fun y => ((t y).inter (o y)).fixed fun s m => f s (.inr m)
  rw [Hom.map_graph, ← Y.act_perm h.1 h.2 fun s m => f s (.inl m), e]
end Acts

theorem on_frame (D) : On Y.sites (Y.frame D) :=
  Class.HasMap.image (by simpa [Class.HasMap] using (Acts.one (Y := Y) (le_refl D)).on (S := ∅) fun _ => .one) (Class.top _)
theorem app_self {x} (m : x ∈ sub (Y.frame D)) : Y.app D D 1 x = x := by
  obtain ⟨z, -, rfl⟩ := (mem_act _).1 ((act_sub (Y.act D D 1) ⊤).ge m)
  simpa using congr(sub.onMap $((Acts.one (Y := Y) (le_refl D)).one_comp) z)
theorem act_self {M} (l : M ≤ sub (Y.frame D)) : (Y.act D D 1).act M = M := by
  ext x; rw [mem_act]
  exact ⟨fun ⟨z, m, e⟩ => (Y.app_self (l m)).symm.trans e ▸ m, fun m => ⟨x, m, Y.app_self (l m)⟩⟩
theorem part_le (D) (h : 0 ≤ E) : Y.part D E ≤ Y.frame D := (Acts.one (sub_le_self D h)).image_le _
theorem rk_frame_pos (h : Ample D) : 0 < rk (Y.frame D) := (mul_pos Y.unit_pos h.volume_pos).trans_eq (Y.rk_frame D).symm
theorem frame_eq_bot [n.AtLeastTwo] (h : ¬Ample D) : Y.frame D = ⊥ := by simpa [Divisor.volume_eq_zero h] using Y.rk_frame D

namespace List
variable {Y} (v : Y.List)

structure Vanishes (D : Divisor n) (t : ℝ) (a : Y.Pt → Bop K) : Prop where
  mem : a ∈ Y.forms D
  le : ∀ᶠ y in Y.large, ‖a y‖ ≤ (ℓ : ℝ) ^ (v.weight y D - t)

def rank (a : Y.Pt → Bop K) : ℝ := v.mean fun y => (a y).rank
abbrev jets (E : Divisor n) : K.Sub (Fin (Y.dim E)) := (v.jet E E).range
abbrev onJets (E : Divisor n) (a : Y.Pt → Bop K) := diag (Fin (Y.dim E)) (Bop.val (v.value a))
end List
end Frames

end SteinbergForms.Filling
