import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] {α : Type} {ι : α → Type} [∀ a, Finite (ι a)]

inductive IsBlock : ∀ {κ : Type} [Finite κ], ((∀ a, K.Sub (ι a)) → K.Sub κ) → Prop
  | var (a : α) : IsBlock fun B => B a
  | const {κ : Type} [Finite κ] (Y : K.Sub κ) : IsBlock fun _ => Y
  | protected perm {κ : Type} [Finite κ] {E : _ → K.Sub κ} (g) : IsBlock E → IsBlock fun B => perm g (E B)
  | protected prod {κ μ : Type} [Finite κ] [Finite μ] {E : _ → K.Sub κ} {G : _ → K.Sub μ} : IsBlock E → IsBlock G → IsBlock fun B => (E B).prod (G B)
  | protected reindex {κ μ : Type} [Finite κ] [Finite μ] {E : _ → K.Sub κ} (e : κ ≃ μ) : IsBlock E → IsBlock fun B => (E B).reindex e
  | protected pi {β κ : Type} [Finite β] [Finite κ] {E : _ → β → K.Sub κ} : (∀ b, IsBlock (E · b)) → IsBlock fun B => Lin.Sub.pi (E B)
  | protected sigma {β : Type} [Finite β] {κ : β → Type} [∀ b, Finite (κ b)] {E : _ → ∀ b, K.Sub (κ b)} :
    (∀ b, IsBlock (E · b)) → IsBlock fun B => Lin.Sub.sigma (E B)
  | protected left {κ μ : Type} [Finite κ] [Finite μ] {E : _ → K.Sub κ} : IsBlock E → IsBlock fun B => (E B).left μ
  | protected right {κ μ : Type} [Finite κ] [Finite μ] {E : _ → K.Sub κ} : IsBlock E → IsBlock fun B => (E B).right μ
  | protected pow {μ : Type} [Finite μ] {E : _ → K.Sub Unit} : IsBlock E → IsBlock fun B => (E B).pow μ
  | comap_fst {κ μ : Type} [Finite κ] [Finite μ] {E : _ → K.Sub κ} : IsBlock E → IsBlock fun B => (E B).comap (.fst : Mat (κ ⊕ μ) κ)
  | comap_snd {κ μ : Type} [Finite κ] [Finite μ] {E : _ → K.Sub κ} : IsBlock E → IsBlock fun B => (E B).comap (.snd : Mat (μ ⊕ κ) κ)

variable [ValuedField K]

inductive IsTest : ((∀ a, K.Sub (ι a)) → ℝ) → Prop
  | const (c : ℝ) : IsTest fun _ => c
  | protected rk {κ : Type} [Finite κ] {E : _ → K.Sub κ} : IsBlock E → IsTest fun B => rk (E B)
  | protected test {κ μ : Type} [Finite κ] [Finite μ] {E : _ → K.Sub κ} {θ : ℝ} (f : Mat κ μ) : 0 < θ → IsBlock E → IsTest fun B => test θ f (E B)
  | comp₂ {φ : ℝ × ℝ → ℝ} {f g} : Continuous φ → IsTest f → IsTest g → IsTest fun B => φ (f B, g B)

def IsClosedTest (p : (∀ a, K.Sub (ι a)) → Prop) : Prop :=
  ∃ (C : Type) (_ : Countable C) (f : C → (∀ a, K.Sub (ι a)) → ℝ), (∀ c, IsTest (f c)) ∧ ∀ B, p B ↔ ∀ c, f c B ≤ 0

variable {κ μ : Type} [Finite κ] [Finite μ] {E G : (∀ a, K.Sub (ι a)) → K.Sub κ} {H : (∀ a, K.Sub (ι a)) → K.Sub μ}
  {f g : (∀ a, K.Sub (ι a)) → ℝ} {p q : (∀ a, K.Sub (ι a)) → Prop} {θ : ℝ}

namespace IsTest

protected theorem comp {φ : ℝ → ℝ} (c : Continuous φ) (h : IsTest f) : IsTest fun B => φ (f B) := comp₂ c.fst' h h
protected theorem add : IsTest f → IsTest g → IsTest fun B => f B + g B := comp₂ continuous_add
protected theorem sub : IsTest f → IsTest g → IsTest fun B => f B - g B := comp₂ continuous_sub
protected theorem mul : IsTest f → IsTest g → IsTest fun B => f B * g B := comp₂ continuous_mul
protected theorem max : IsTest f → IsTest g → IsTest fun B => max (f B) (g B) := comp₂ continuous_max
protected theorem min : IsTest f → IsTest g → IsTest fun B => min (f B) (g B) := comp₂ continuous_min
protected theorem abs (h : IsTest f) : IsTest fun B => |f B| := h.comp continuous_abs
protected theorem neg (h : IsTest f) : IsTest fun B => -f B := h.comp continuous_neg
protected theorem div (c : ℝ) (h : IsTest f) : IsTest fun B => f B / c := h.comp (continuous_id.div_const c)

protected theorem sum {β : Type*} {s : Finset β} {f : β → (∀ a, K.Sub (ι a)) → ℝ} (h : ∀ b ∈ s, IsTest (f b)) : IsTest fun B => ∑ b ∈ s, f b B := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ IsTest (fun _ _ => .add) (const 0) h

protected theorem excMod (p : 0 < θ) (e : IsBlock E) (g : IsBlock G) : IsTest fun B => excMod θ (E B) (G B) := by
  simp only [excMod_eq_test _ _ p]; exact (IsTest.test _ p (e.prod g)).sub (.rk g)

protected theorem distMod (p : 0 < θ) (e : IsBlock E) (g : IsBlock G) : IsTest fun B => distMod θ (E B) (G B) :=
  (IsTest.excMod p e g).add (.excMod p g e)

end IsTest

theorem IsTest.bounded (h : IsTest f) : ∃ s, IsCompact s ∧ ∀ B, f B ∈ s := by
  induction h with
  | const c => exact ⟨{c}, isCompact_singleton, fun _ => rfl⟩
  | rk => exact ⟨_, isCompact_Icc, fun _ => ⟨rk_nonneg _, rk_le_card _⟩⟩
  | test m p => exact ⟨_, isCompact_Icc, fun _ => ⟨(rk_nonneg _).trans (rk_map_red_le_test m _ p), (test_le_rk_map m _ p).trans (rk_le_card _)⟩⟩
  | comp₂ c _ _ a b => exact let ⟨_, s, a⟩ := a; let ⟨_, t, b⟩ := b; ⟨_, (s.prod t).image c, fun B => ⟨_, ⟨a B, b B⟩, rfl⟩⟩

namespace IsClosedTest

protected theorem congr (h : IsClosedTest p) (e : ∀ B, q B ↔ p B) : IsClosedTest q := by simpa only [IsClosedTest, e] using h

protected theorem le (a : IsTest f) (b : IsTest g) : IsClosedTest fun B => f B ≤ g B := ⟨Unit, inferInstance, _, fun _ => a.sub b, by simp⟩

protected theorem eq (a : IsTest f) (b : IsTest g) : IsClosedTest fun B => f B = g B :=
  (IsClosedTest.le (a.sub b).abs (.const 0)).congr (by simp [sub_eq_zero])

theorem all {β : Type} [Countable β] {p : β → (∀ a, K.Sub (ι a)) → Prop} (h : ∀ b, IsClosedTest (p b)) : IsClosedTest fun B => ∀ b, p b B := by
  choose C _ f t e using h
  exact ⟨Σ b, C b, inferInstance, fun c => f c.1 c.2, fun _ => t .., by simp [e, Sigma.forall]⟩

protected theorem and (a : IsClosedTest p) (b : IsClosedTest q) : IsClosedTest fun B => p B ∧ q B :=
  (all (p := fun c : Bool => cond c q p) (by simp [a, b])).congr (by simp)

protected theorem imp {r : Prop} (h : r → IsClosedTest p) : IsClosedTest fun B => r → p B :=
  (all fun c : PLift r => h c.down).congr fun _ => ⟨fun h c => h c.down, fun h c => h ⟨c⟩⟩

theorem const (r : Prop) : IsClosedTest fun _ : ∀ a, K.Sub (ι a) => r :=
  (IsClosedTest.imp (r := ¬r) fun _ => .le (.const 1) (.const 0)).congr (by simp [zero_lt_one.not_ge])

theorem rk_map_le (m : Mat κ μ) (e : IsBlock E) (h : IsTest f) : IsClosedTest fun B => rk ((E B).map m) ≤ f B :=
  (all fun n : ℕ => .le (.test m n.cast_add_one_pos e) h).congr fun _ => ⟨fun l n => (test_le_rk_map m _ n.cast_add_one_pos).trans l,
    le_of_tendsto' ((tendsto_test_atTop m _).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))⟩

theorem le_rk_map_red (m : Mat κ μ) (e : IsBlock E) (h : IsTest f) : IsClosedTest fun B => f B ≤ rk ((red (E B)).map m) :=
  (all fun n : ℕ => .le h (.test m (n.one_div_pos_of_nat) e)).congr fun _ => ⟨fun l n => l.trans (rk_map_red_le_test m _ n.one_div_pos_of_nat),
    ge_of_tendsto' ((tendsto_test_zero m _).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => n.one_div_pos_of_nat (α := ℝ)⟩))⟩

theorem exc_map_le (m : Mat κ μ) (e : IsBlock E) (g : IsBlock H) (h : IsTest f) : IsClosedTest fun B => exc ((E B).map m) (H B) ≤ f B :=
  (rk_map_le (m.comp .fst + .snd) (e.prod g) (h.add (.rk g))).congr (by simp [map_prod_comp_add, exc])

theorem exc_le (e : IsBlock E) (g : IsBlock G) (h : IsTest f) : IsClosedTest fun B => exc (E B) (G B) ≤ f B := by simpa using exc_map_le 1 e g h

theorem dist_le (e : IsBlock E) (g : IsBlock G) (h : IsTest f) : IsClosedTest fun B => dist (E B) (G B) ≤ f B :=
  (exc_le e g (((h.add (.rk e)).sub (.rk g)).div 2)).congr fun B => by rw [dist_eq_two_mul_excess]; constructor <;> intro <;> linarith

theorem le_rk_inf (e : IsBlock E) (g : IsBlock G) (h : IsTest f) : IsClosedTest fun B => f B ≤ rk (E B ⊓ G B) :=
  (exc_le e g ((IsTest.rk e).sub h)).congr fun B => by rw [excess_eq_rank_sub_rank_inf₂, sub_le_sub_iff_left]

theorem isClosedTest_le_excess_red (e : IsBlock E) (g : IsBlock G) (h : IsTest f) : IsClosedTest fun B => f B ≤ exc (red (E B)) (red (G B)) :=
  (le_rk_map_red (.fst + .snd) (e.prod g) (h.add (.rk g))).congr (by simp [← Lin.Sub.sup_eq_map, exc, le_sub_iff_add_le, red.rk_eq])

theorem map_le (m : Mat κ μ) (e : IsBlock E) (g : IsBlock H) : IsClosedTest fun B => (E B).map m ≤ H B :=
  (exc_map_le m e g (.const 0)).congr fun B => by rw [(exc_nonneg ..).ge_iff_eq', excess_eq_zero₂]

theorem le_comap (m : Mat κ μ) (e : IsBlock E) (g : IsBlock H) : IsClosedTest fun B => E B ≤ (H B).comap m :=
  (map_le m e g).congr fun _ => map_le_iff.symm

theorem sub_le (e : IsBlock E) (g : IsBlock G) : IsClosedTest fun B => E B ≤ G B := by simpa using map_le 1 e g

theorem sub_eq (e : IsBlock E) (g : IsBlock G) : IsClosedTest fun B => E B = G B := ((sub_le e g).and (sub_le g e)).congr fun _ => le_antisymm_iff

end IsClosedTest

macro "is_test" : tactic => `(tactic| repeat' first
  | with_reducible first
    | assumption | exact IsBlock.const _ | exact IsBlock.var _ | exact IsTest.const _ | exact IsClosedTest.const _
    | apply IsBlock.perm | apply IsBlock.prod | apply IsBlock.reindex | apply IsBlock.left | apply IsBlock.right | apply IsBlock.pow
    | apply IsBlock.comap_fst | apply IsBlock.comap_snd | (apply IsBlock.pi; intro) | (apply IsBlock.sigma; intro)
    | apply IsTest.rk | apply IsTest.test | apply IsTest.excMod | apply IsTest.distMod | apply IsTest.add | apply IsTest.sub | apply IsTest.mul
    | apply IsTest.max | apply IsTest.min | apply IsTest.abs | apply IsTest.neg | apply IsTest.div | (apply IsTest.sum; intro _ _)
    | apply IsClosedTest.and | (apply IsClosedTest.imp; intro) | (apply IsClosedTest.all; intro)
    | apply IsClosedTest.rk_map_le | apply IsClosedTest.le_rk_map_red | apply IsClosedTest.exc_map_le | apply IsClosedTest.exc_le
    | apply IsClosedTest.dist_le | apply IsClosedTest.le_rk_inf | apply IsClosedTest.isClosedTest_le_excess_red | apply IsClosedTest.map_le
    | apply IsClosedTest.le_comap | apply IsClosedTest.sub_le | apply IsClosedTest.sub_eq | apply IsClosedTest.le | apply IsClosedTest.eq
  | positivity)

example (Y : K.Sub κ) (m : Mat (κ ⊕ κ) κ) (g) : IsClosedTest fun B : ℕ → K.Sub κ => (∀ n : ℕ, 0 < n → B n ≤ B (n + 1) ∧ distMod n (B n) Y ≤ 1 / n) ∧
    ((B 0).prod (perm g (B 1))).map m ≤ Y ∧ rk (B 2) = 2 * test 1 m ((B 0).prod Y) ∧ 1 ≤ exc (red (B 0)) (red Y) := by is_test

end RankTwoForms.ValuedField
