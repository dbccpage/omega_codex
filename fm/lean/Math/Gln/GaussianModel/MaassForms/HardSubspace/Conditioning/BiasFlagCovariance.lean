import Gln.GaussianModel.Foundations.ChargedBits.TiltedPieces
import Gln.GaussianModel.Foundations.Flag.Main
import Gln.GaussianModel.Foundations.Galois.Roots.FreeSubquotients
import Gln.GaussianModel.MaassForms.HardSubspace.CompatibleFlags

noncomputable section
namespace Maass.HardSubspace₂.Condition
open GaussianFoundations GaussianFoundations.TestsBoundedBy Lin.Sub Filter Topology
open GaussianFoundations.Flag (Integrates)
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

theorem rk_tens_comm (X : L.Sub ι) (Z : L.Sub κ) : rk (X.tens Z) = rk (Z.tens X) := by rw [← tens_comm, rk_reindex]

theorem tens_fibre (X : L.Sub ι) (f : Mat α κ) (Z Z') :
    rk (X.tens Z) + rk (X.tens Z') ≤ rk (X.tens (Z ⊓ Lin.Sub.comap f Z')) + rk (X.tens (Z.map f ⊔ Z')) := by
  have a := tilt_fibre (left_le_comap X f) (Z.right ι) (Z'.right ι)
  simpa only [tens, ← right_comap, ← right_map, ← right_inf, ← right_sup, inf_comm (right ι _) (left _ _)] using a

variable (y : GaussianFoundations.Flag (L.Sub ι)) (Z : L.Sub κ)

def bias : ℝ := (y.map (repeats κ)).meanOn (Z.left ι)

theorem integrates_bias : Integrates (fun t => rk ((y t).tens Z) - (if t ≤ 0 then Nat.card ι else 0 : ℝ) * rk Z) (bias y Z) :=
  (Flag.integrates_meanOn _ _).congr (fun t => by rw [rk_tens_comm, tens, inf_comm]; simp; rfl) rfl

@[simp] theorem bias_top : bias y (⊤ : L.Sub κ) = Nat.card κ * y.mean :=
  (integrates_bias ..).unique (y.integrates_mean.mul _) fun t => by simp only [tens, right_top, inf_top_eq, rk_left, rk_top]; ring

@[simp] theorem bias_bot : bias y (⊥ : L.Sub κ) = 0 := by simp [bias]

theorem bias_fibre (f : Mat α κ) (Z Z') : bias y Z + bias y Z' ≤ bias y (Z ⊓ Lin.Sub.comap f Z') + bias y (Z.map f ⊔ Z') :=
  ((integrates_bias ..).add (integrates_bias ..)).le ((integrates_bias ..).add (integrates_bias ..)) fun t => by
    linear_combination tens_fibre (y t) f Z Z' + (if t ≤ 0 then Nat.card ι else 0 : ℝ) * rank_fibre f Z Z'

variable {y}

theorem bias_emb (φ : Emb L L') {z : GaussianFoundations.Flag (L'.Sub ι)} (e : ∀ t, φ (y t) = z t) : bias z (φ Z) = bias y Z :=
  (integrates_bias ..).unique (integrates_bias ..) fun t => by simp only [← e, tens, ← Lax.map_left, ← Lax.map_right, ← Hom.map_inf, Emb.rk_eq]

theorem bias_graph {G : Graph L} {a} (g : IsGraph G a) (h : ∀ t, Sends G (y t) (y t)) : bias y G = y.mean :=
  (integrates_bias ..).unique y.integrates_mean fun t => by rw [rk_tens_comm, g.rk_tens (h t), g.rk_eq]; simp

variable (y) in
structure Semistable : Prop where
  mean : y.mean = 0
  le {κ : Type} [Finite κ] (Z : L.Sub κ) : bias y Z ≤ 0

theorem Semistable.of_unit (m : y.mean = 0) (H : ∀ Y : L.Sub Unit, y.meanOn (Y.pow ι) ≤ 0) : Semistable y := by
  have H (Y : L.Sub Unit) : bias y Y ≤ 0 := le_of_eq_of_le ((integrates_bias ..).unique (y.integrates_meanOn (Y.pow ι)) fun t => by
    rw [← rk_reindex (.prodPUnit ι)]; congr 1; swap; simp
    congr 1; ext; simp) (H Y)
  refine ⟨m, fun {κ} _ X => ?_⟩
  have := Fintype.ofFinite κ
  obtain ⟨s, z⟩ : ∃ s : Finset κ, ∀ x ∈ X, ∀ i ∉ s, x i = 0 := ⟨.univ, by simp⟩
  induction s using Finset.cons_induction generalizing X with
  | empty => simp [show X = ⊥ from le_bot_iff.1 fun x m => funext fun i => z x m i (by simp)]
  | cons i s _ ih =>
    have a := bias_fibre y (.pull fun _ : Unit => i) X ⊥
    have b := ih (X ⊓ ker (.pull fun _ : Unit => i)) fun x m j hj => by
      obtain rfl | e := eq_or_ne j i
      · simpa [funext_iff] using (mem_inf.1 m).2
      · exact z x m.1 j (by simp [e, hj])
    simp at a; linarith [H (X.map (.pull fun _ : Unit => i))]

namespace Semistable
variable (h : Semistable y)
include h

theorem fibre (f : Mat α κ) {Z Z'} (a : bias y Z = 0) (b : bias y Z' = 0) : bias y (Z ⊓ Lin.Sub.comap f Z') = 0 ∧ bias y (Z.map f ⊔ Z') = 0 := by
  constructor <;> linarith [bias_fibre y f Z Z', h.le (Z ⊓ Lin.Sub.comap f Z'), h.le (Z.map f ⊔ Z')]

def unbiased : Class L where
  Mem Z := bias y Z = 0
  top := by simp [h.mean]
  inf {κ _ _ _} a b := by simpa only [Lin.Sub.comap_one] using (h.fibre (1 : Mat κ κ) a b).1
  map {_ _ _ _ f _} a := by simpa only [sup_bot_eq] using (h.fibre f a (bias_bot y)).2
  comap {_ _ _ _ f _} b := by simpa only [top_inf_eq] using (h.fibre f (Z := ⊤) (by simp [h.mean]) b).1

theorem far [Nonempty ι] : 2 * ‖y‖ ^ 2 ≤ displacement y unimodular_swap ^ 2 * Nat.card ι := by
  have p : (0 : ℝ) < Nat.card ι := by simp
  have r : (repeats ι (L := L) (ι := ι)).Scales (Nat.card ι) := ⟨p, rk_right⟩
  have e (X : L.Sub ι) : (unimodular_swap (ι := ι)).map (repeats ι X) = X.left ι := by
    rw [left_eq_right, reindex_eq_map]; rfl
  have s : ((unimodular_swap (ι := ι)).map (L := L)).IsSpec := ⟨fun X => (congrArg rk (reindex_eq_map (.prodComm ι ι) X)).symm.trans (rk_reindex ..)⟩
  have n := (Flag.integrates_pair (y.map (repeats ι)) ((y.map (repeats ι)).map unimodular_swap.map)).le .zero fun t => by
    simpa [r.mean, h.mean, e, bias] using h.le (y t)
  rw [displacement, div_pow, Real.sq_sqrt (by positivity), Flag.d2_sq, s.norm, r.norm_sq, Nat.card_prod, Nat.cast_mul]
  field_simp; linarith

end Semistable

variable (S : Subquot L α)

def induced : GaussianFoundations.Flag.Map (L.Sub ι) (S.lin.Sub ι) :=
  ⟨fun X => S.lax X, fun _ _ => S.lax.mono, S.lax.map_bot, S.lax.map_top, Nat.card α / S.size, fun X Y l => by
    have := S.dist_induce_le (X.left α) (Y.left α)
    rw [dist_left, dist_of_le l, ← S.lax_apply, ← S.lax_apply, dist_of_le (S.lax.mono l)] at this
    rwa [div_mul_eq_mul_div, le_div_iff₀' S.size_pos]⟩

theorem rk_lax_tens (X : L.Sub ι) (Z : S.lin.Sub κ) : S.size * rk ((S.lax X).tens Z) = rk (X.tens (S.lift Z)) - rk (X.tens (S.bot.right κ)) := by
  have k (Z : S.lin.Sub κ) : rk (X.tens (S.lift Z)) = rk (S.lift (Z.right ι) ⊓ (X.left κ).left α) := by
    rw [← rk_reindex (.prodAssoc ι κ α), reindex_inf, Galois.lift_right, inf_comm, tens]; congr 2; ext; simpa using forall_comm
  rw [← S.lift_bot, k, k, tens, ← Lax.map_left, S.lax_apply, inf_comm]
  conv_lhs => rw [← S.induce_lift (Z.right ι), ← S.induce_inf (S.le_lift _), S.rk_induce]
  rw [inf_right_comm, inf_eq_left.2 (S.lift_le (Z.right ι)), inf_right_comm, inf_eq_right.2 (S.le_lift (Z.right ι)), right_bot, S.lift_bot]

theorem bias_induced {z : GaussianFoundations.Flag (S.lin.Sub ι)} (e : ∀ t, S.lax (y t) = z t) (Z : S.lin.Sub κ) :
    S.size * bias z Z = bias y (S.lift Z) - bias y (S.bot.right κ) :=
  ((integrates_bias ..).mul _).unique ((integrates_bias ..).sub (integrates_bias ..)) fun t => by
    rw [← e, mul_sub, rk_lax_tens, S.rk_lift, rk_right]; ring

end Maass.HardSubspace₂.Condition
