import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.Order

noncomputable section
namespace SteinbergRankThree.Descent.Product
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz.Shadow GaussianFoundations.Motives GaussianFoundations.SlidingFunctions.Projection

variable {L : Lin} [Tensor L] {P Q : L.Sub Unit → Prop} {x x' y y' : GaussianFoundations.Flag (L.Sub Unit)} {A A' Y : L.Sub Unit} {c t : ℝ}

theorem rk_le_one (Y : L.Sub Unit) : rk Y ≤ 1 := by simpa using rk_le_top Y

theorem meanOn_le_add (x y : GaussianFoundations.Flag (L.Sub Unit)) (Y) : x.meanOn Y ≤ y.meanOn Y + d2 x y := by
  have := (le_of_abs_le (abs_pair_sub_le x y (ind Y))).trans (mul_le_of_le_one_right (by simp) (by simpa using rk_le_one Y))
  rw [pair_ind, pair_ind] at this; linarith

variable [Complete L]

def energy (Y : L.Sub Unit) (x x' : GaussianFoundations.Flag (L.Sub Unit)) : ℝ := ‖x‖ ^ 2 + ‖x'‖ ^ 2 - 2 * (x + x').meanOn Y + 2

theorem energy_comm (Y : L.Sub Unit) (x x') : energy Y x x' = energy Y x' x := by unfold energy; rw [add_comm x]; ring

theorem energy_nonneg (Y : L.Sub Unit) (x x') : 0 ≤ energy Y x x' := by
  have : (x + x').meanOn Y ≤ ‖x + x'‖ := by simpa using meanOn_le_add (x + x') 0 Y
  unfold energy; linarith [x.norm_add_le x', sq_nonneg (‖x‖ - 1), sq_nonneg (‖x'‖ - 1)]

theorem continuous_energy (Y : L.Sub Unit) : Continuous fun p : Sq (L.Sub Unit) × Sq (L.Sub Unit) => energy Y p.1.1 p.2.1 := by
  simp only [energy, ← pair_ind]
  exact ((((Sq.continuous_norm.comp continuous_fst).pow 2).add ((Sq.continuous_norm.comp continuous_snd).pow 2)).sub
    (continuous_const.mul (Sq.continuous_pair.comp (Sq.continuous_add.prodMk (continuous_const (y := ⟨ind Y⟩)))))).add continuous_const

structure IsEnergyMinimisingPair (P Q : L.Sub Unit → Prop) (Y : L.Sub Unit) (x x' : GaussianFoundations.Flag (L.Sub Unit)) : Prop where
  factors : Factors P Q
  left : x.In P
  right : x'.In Q
  le {y y' : GaussianFoundations.Flag (L.Sub Unit)} : y.In P → y'.In Q → energy Y x x' + (d2 x y ^ 2 + d2 x' y' ^ 2) ≤ energy Y y y'

theorem exists_shade (h : Factors P Q) (Y) : ∃ x x', IsEnergyMinimisingPair P Q Y x x' := by
  have c := WithLp.prod_continuous_ofLp 2 (Sq (L.Sub Unit)) (Sq (L.Sub Unit))
  let C := {p : WithLp 2 (Sq (L.Sub Unit) × Sq (L.Sub Unit)) | p.fst.1.In P ∧ p.snd.1.In Q}
  have : IsClosed C := ((isClosed_in h.closed_left).preimage (Sq.continuous_val.comp c.fst)).inter
    ((isClosed_in h.closed_right).preimage (Sq.continuous_val.comp c.snd))
  let _ : Curved.Nonpos C := ⟨fun p q => ⟨Curved.Nonpos.mid p.1 q.1, p.2.1.mid q.2.1 h.left h.closed_left, p.2.2.mid q.2.2 h.right h.closed_right⟩,
    fun p q r => Curved.Nonpos.dist_mid p.1 q.1 r.1⟩
  obtain ⟨p, -, m⟩ := Curved.Strong.exists_min (F := fun p : C => energy Y p.1.fst.1 p.1.snd.1) (C := .univ) (fun p q => by
      show energy Y (mid p.1.fst.1 q.1.fst.1) (mid p.1.snd.1 q.1.snd.1) ≤ _
      simp only [energy, ← pair_ind, ← h.mid_add p.2.1 p.2.2 q.2.1 q.2.2, norm_mid_sq, Subtype.dist_eq, Curved.dist_prod_sq, Sq.dist_eq, d2_sq]
      linarith [le_pair_mid (ind Y) (p.1.fst.1 + p.1.snd.1) (q.1.fst.1 + q.1.snd.1)])
    ((continuous_energy Y).comp (c.comp continuous_subtype_val) :) (fun _ => energy_nonneg ..) (fun _ _ _ _ => trivial) isClosed_univ
    ⟨⟨.toLp 2 (⟨0⟩, ⟨0⟩), h.left.zero, h.right.zero⟩, trivial⟩
  exact ⟨_, _, h, p.2.1, p.2.2, fun {y y'} a b => by simpa [Subtype.dist_eq, Curved.dist_prod_sq] using m ⟨.toLp 2 (⟨y⟩, ⟨y'⟩), a, b⟩ trivial⟩

def density (A A' : L.Sub Unit) : GaussianFoundations.Flag (L.Sub Unit) := ((1 - rk A') • ind A).shift (rk A')

omit [Complete L] in
theorem meanOn_sup (h : Factors P Q) (m : x.In P) (a : P A) (a' : Q A') : x.meanOn (A ⊔ A') = pair (density A A') x := by
  rw [pair_comm, density, pair_shift_right, pair_smul_right _ _ (sub_nonneg.2 (rk_le_one _)), pair_ind]
  refine (x.integrates_meanOn _).unique (((x.integrates_meanOn A).mul _).add (x.integrates_mean.mul _)) fun t => ?_
  have r {X} (p : P X) : rk (X ⊔ A') = (1 - rk A') * rk X + rk A' := by linarith [rk_sup_add_inf X A', h.rk_inf p a']
  have e := rk_sup_add_inf (x t) (A ⊔ A')
  rw [← sup_assoc, r (h.left.sup (m t) a), r a] at e
  rw [r a, show rk (⊤ : L.Sub Unit) = 1 by simp]; split_ifs <;> linear_combination e - (1 - rk A') * rk_sup_add_inf (x t) A

theorem meanOn_add_sup (h : Factors P Q) (m : x.In P) (m' : x'.In Q) (a : P A) (a' : Q A') :
    (x + x').meanOn (A ⊔ A') = pair (density A A') x + x'.meanOn (A ⊔ A') := by
  have i : ind A ⊓ ind A' = ind (A ⊓ A') := by ext1; simp only [Flag.inf_apply, ind_apply]; split_ifs <;> simp
  have s : ind A ⊔ ind A' = ind (A ⊔ A') := by ext1; simp only [Flag.sup_apply, ind_apply]; split_ifs <;> simp
  have l := le_pair_add_right (x + x') (ind A ⊓ ind A') (ind A ⊔ ind A')
  rw [Flag.inf_add_sup, h.pair_add m m' (h.left.ind a) (h.right.ind a'), i, s, ← h.pair_eq m (h.right.ind a'), ← h.symm.pair_eq m' (h.left.ind a)] at l
  simp only [pair_ind] at l
  linarith [meanOn_sup h m a a', le_meanOn_add x x' (A ⊔ A'), le_meanOn_add x x' (A ⊓ A'), meanOn_add_le x A A', meanOn_add_le x' A A']

namespace IsEnergyMinimisingPair
variable (h : IsEnergyMinimisingPair P Q Y x x')
include h

theorem symm : IsEnergyMinimisingPair Q P Y x' x := ⟨h.factors.symm, h.right, h.left, fun a b => by
  rw [energy_comm, add_comm (_ ^ 2)]; exact (h.le b a).trans_eq (energy_comm ..)⟩

theorem mean_eq : x.mean = rk Y := by
  have := h.le (h.left.shift (rk Y - x.mean)) h.right
  simp only [energy, ← pair_ind, shift_add, pair_shift_left, norm_shift_sq, mean_ind, d2_self, show rk (⊤ : L.Sub Unit) = 1 by simp] at this
  exact sub_eq_zero.1 (sq_nonpos_iff _ |>.1 (by linarith [sq_nonneg (d2 x (x.shift (rk Y - x.mean)))]))

variable (a : P A) (a' : Q A')
include a a'

theorem eq (m : y.In P) (l : (y + x').meanOn (A ⊔ A') - (x + x').meanOn (A ⊔ A') ≤ (y + x').meanOn Y - (x + x').meanOn Y)
    (d : d2 (density A A') y ^ 2 ≤ d2 (density A A') x ^ 2) : x = y := by
  have := h.le m h.right
  rw [meanOn_add_sup h.factors m h.right a a', meanOn_add_sup h.factors h.left h.right a a'] at l
  rw [d2_sq, d2_sq] at d; rw [energy, energy, d2_self] at this
  exact d2_eq_zero.1 (sq_nonpos_iff _ |>.1 (by linarith))

theorem density_le (l : A ⊔ A' ≤ Y) : density A A' ≤ x :=
  left_eq_sup.1 <| h.eq a a' (h.left.sup (((h.factors.left.ind a).smul h.factors.left _).shift _) h.factors.left)
    (by linarith [meanOn_sub_mono (show x + x' ≤ x ⊔ density A A' + x' by gcongr; exact le_sup_left) l])
    (le_of_add_le_of_nonneg_right (by simpa using d2_sort_le (le_refl (density A A')) x (density A A')) (sq_nonneg (d2 (density A A') (x ⊓ density A A'))))

theorem le_density (l : Y ≤ A ⊔ A') : x ≤ density A A' :=
  left_eq_inf.1 <| h.eq a a' (h.left.inf (((h.factors.left.ind a).smul h.factors.left _).shift _) h.factors.left)
    (by linarith [meanOn_sub_mono (show x ⊓ density A A' + x' ≤ x + x' by gcongr; exact inf_le_left) l])
    (le_of_add_le_of_nonneg_left (by simpa using d2_sort_le (le_refl (density A A')) x (density A A')) (sq_nonneg (d2 (density A A') (x ⊔ density A A'))))

theorem bound {B} (b : P B) (lo : A ⊔ A' ≤ Y) (hi : Y ≤ B ⊔ A') {H : L.Sub Unit → ℝ} (bot : H ⊥ = 0) (top : H ⊤ = 0) {u μ : ℝ}
    (i : Integrates (fun t => H (x t)) u) (s : ∀ᵐ t, A ≤ x t → x t ≤ B → H A - H (x t) ≤ μ * (rk (x t) - rk A)) :
    (1 - rk A') * H A - u ≤ μ * (rk Y - rk (A ⊔ A')) := by
  have j : Integrates ((Set.Ioc (rk A') 1).indicator fun _ => H A) ((1 - rk A') * H A) :=
    ⟨(MeasureTheory.integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc, by simp [rk_le_one]⟩
  have k := (x.integrates_rk_sub (density A A')).mul μ
  have e : (density A A').mean = rk (A ⊔ A') := by simpa using (meanOn_sup h.factors (h.factors.left.const 1) a a').symm
  rw [← e, ← h.mean_eq, ← k.eq, ← (j.sub i).eq]
  refine MeasureTheory.integral_mono_ae (j.sub i).integrable k.integrable (s.mono fun t s => ?_)
  have f (A : L.Sub Unit) : density A A' t = if t ≤ rk A' then ⊤ else if t ≤ 1 then A else ⊥ := by
    obtain e | l := (rk_le_one A').eq_or_lt
    · simp +contextual [density, e, Flag.zero_apply]
    · simp [density, Flag.smul_apply _ (sub_pos.2 l), ind_apply, div_le_iff₀ (sub_pos.2 l)]
  have lo := h.density_le a a' lo t
  have hi := h.le_density b a' hi t
  simp only [f, Set.indicator_apply, Set.mem_Ioc, ← not_le] at lo hi ⊢
  split_ifs at lo hi with p q
  · simp [p, top_unique lo, top]
  · simpa [p, q] using s lo hi
  · simp [p, q, bot_unique hi, bot]

end IsEnergyMinimisingPair
end SteinbergRankThree.Descent.Product
