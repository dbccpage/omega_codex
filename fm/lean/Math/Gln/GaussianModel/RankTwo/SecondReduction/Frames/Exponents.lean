import Gln.GaussianModel.RankTwo.SecondReduction.Frames.DensityForPieces
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.CompleteLatticeLimit
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Exponent
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P P' E I : Type} [MeasurableSpace E] {S : Set Site} {l : Filter I} {v : I → Weight P'} {w : Weight P} {π : P → E}
  {π' : P' → E} {A : P → K.Sub Unit} {B : P' → K.Sub Unit} {C C' : K.Sub Unit} {o : E → ℝ} {b d ε : ℝ}

variable (S l v w π π') in
def Agree (C : K.Sub Unit) (B : P' → K.Sub Unit) (A : P → K.Sub Unit) : Prop := ∀ U, MeasurableSet U → ∀ d > 0, ∀ ε > 0,
  ∀ᶠ i in l, Reads S 1 d ε C ((v i).restrict (π' ⁻¹' U)) B (w.restrict (π ⁻¹' U)) A

theorem pow_unit {L : Lin} (X : L.Sub Unit) : X.pow Unit = X := by ext; rw [Lin.Sub.mem_pow]; exact ⟨(· ()), fun h _ => h⟩

theorem Agree.of_ball (h : ∀ U, MeasurableSet U → ∀ d > 0, ∀ ε > 0, ∀ᶠ i in l, ∀ Y ≤ ball 0, Lies S Y →
    |((v i).restrict (π' ⁻¹' U) fun z => len Y (ball d ⊔ sub (B z))) - w.restrict (π ⁻¹' U) fun z => len Y (ball d ⊔ sub (A z))| ≤ ε) :
    Agree S l v w π π' ⊤ B A := fun U u d p ε e => (h U u d p _ (half_pos e)).mono fun _ h θ q M Y m y a i b _ => by
  simp only [lat_top, twist_ball, add_zero] at a b
  have k (J) : len M (Y ⊔ sub J) = len M (ball d ⊔ sub J) - len Y (ball d ⊔ sub J) := by
    rw [len_eq_of_le_left i (ball d ⊔ sub J), ← sup_assoc, sup_of_le_left a, add_sub_cancel_right]
  simp only [reading, pow_unit, k, Weight.map_sub]
  rw [sub_sub_sub_comm]
  grw [abs_sub, h M b m, h Y (i.trans b) y]; nlinarith

theorem loss_restrict_le (w : Weight P) (U) (A : P → K.Sub Unit) (C) (q : 0 < d) : loss (w.restrict U) A C d ≤ loss w A C d := by
  have : loss (w.restrict U) A C d + loss (w.restrict Uᶜ) A C d = loss w A C d := by
    simp only [loss, Weight.restrict_apply, ← w.map_add, Set.indicator_self_add_compl_apply]
  linarith [loss_nonneg (w.restrict Uᶜ) A C q]

namespace Agree

theorem piece (h : Agree S l v w π π' ⊤ B A) (i : C' ≤ C) (k : ∀ X ∈ [C, C'], On S X ∧ Tendsto (loss w A X) atTop (𝓝 0) ∧
    ∀ ε > 0, ∀ᶠ i in l, (v i).share B X ≤ w.share A X + ε) : Agree S l v w π π' C (B · ⊔ C') (A · ⊔ C') := fun U u d p ε e => by
  have e' : 0 < ε / 9 := by positivity
  obtain ⟨⟨o, t, s⟩, o', t', s'⟩ := And.intro (k C (by simp)) (k C' (by simp))
  obtain ⟨k, ⟨t, t'⟩, q⟩ := (((t.eventually_le_const e').and (t'.eventually_le_const e')).and (eventually_gt_atTop 1)).exists
  have k0 := one_pos.trans q
  filter_upwards [h .univ .univ k k0 _ e', h U u (k + (k + d)) (by positivity) _ e', s _ e', s' _ e'] with n a h s s'
  simp only [Set.preimage_univ, Weight.restrict_univ] at a
  have s := a.loss_le o k0 q le_rfl (by rwa [pow_unit])
  have s' := a.loss_le o' k0 q le_rfl (by rwa [pow_unit])
  simpa only [pow_unit] using h.piece zero_le_one k0 p.le i o' (η := ε) (by
    grw [loss_restrict_le _ _ _ _ k0, loss_restrict_le _ _ _ _ k0, loss_restrict_le _ _ _ _ k0, loss_restrict_le _ _ _ _ k0]; linarith)

variable [w.IsMean] [∀ i, (v i).IsMean]

theorem lenShare (h : Agree S l v w π π' C B A) (m : Measurable o) (r : ∀ x, o x ∈ Set.Icc 0 b) (p : 0 < d) (e : 0 < ε) : ∀ᶠ i in l, ∀ M Y, Lies S M → Lies S Y →
    twist d (lat C) ≤ M → M ≤ lat C → Y ≤ M → |(v i).lenShare (vanish M B (o ∘ π')) Y - w.lenShare (vanish M A (o ∘ π)) Y| ≤ ε := by
  obtain ⟨ε, e, three⟩ : ∃ η > 0, ε = 3 * η := ⟨ε / 3, by positivity, by ring⟩
  let c (x) := ⌊o x / ε⌋₊
  let N := ⌊b / ε⌋₊ + 1
  have lt (x) : c x ∈ range N := mem_range_succ_iff.2 (by simp only [c]; gcongr; exact (r x).2)
  filter_upwards [(eventually_all_finset (range N)).2 fun j _ => h (c ⁻¹' {j}) ((m.div_const ε).nat_floor (.singleton j)) (N * ε + d) (by positivity)
    (ε / N / (N * ε + 2)) (by positivity)] with i h M Y lm ly a t le
  have bd := t.trans (lat_le_ball _)
  have near {P : Type} (w : Weight P) [w.IsMean] (π : P → E) (A) : |w.lenShare (vanish M A (o ∘ π)) Y -
      ∑ j ∈ range N, w.restrict (π ⁻¹' (c ⁻¹' {j})) fun z => len Y (twist (j * ε) M ⊔ sub (A z))| ≤ ε := by
    classical
    simp only [Weight.restrict_apply, ← w.map_sum, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, sum_ite_eq, lt, ite_true, Weight.lenShare, ← w.map_sub]
    refine (w.abs_le_const (c := ε) fun z => ?_).trans (by simp [Weight.IsMean.mass_eq])
    have f (s t) (l : t - s ≤ ε) := (len_target_le_add Y M (A z) s t).trans (add_le_add_right
      (mul_le_mul (max_le l e.le) ((excess_le_rk₂ ..).trans (rk_le_one _)) (exc_nonneg ..) e.le) _)
    have x := (le_div_iff₀ e).1 (Nat.floor_le (div_nonneg (r (π z)).1 e.le))
    have y := (div_lt_iff₀ e).1 (Nat.lt_floor_add_one (o (π z) / ε))
    rw [abs_le, vanish, Function.comp]
    constructor <;> linarith [f (c (π z) * ε) (o (π z)) (by linarith), f (o (π z)) (c (π z) * ε) (by linarith)]
  have s := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul (range N) _ _ fun j k =>
    have l : j * ε ≤ N * ε := by gcongr; exact (mem_range.1 k).le
    have u := sup_le le (twist_le (t := j * ε) M (by positivity))
    h j k (N * ε + 2) (lt_add_of_nonneg_of_lt (by positivity) one_lt_two) (Y ⊔ twist (j * ε) M) (twist (j * ε) M) (by sites) (by sites)
      (by rw [← twist_twist]; exact twist_le_twist l a) le_sup_right (u.trans t) (twist_le_twist (by linarith) u))
  have k (X Y Z : K.Mod Unit) : len (X ⊔ Y) (Y ⊔ Z) = len X (Y ⊔ Z) := len_sup_of_le le_sup_left
  simp only [reading, pow_unit, k, sum_sub_distrib, card_range, nsmul_eq_mul] at s
  rw [div_mul_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at s
  have x := near w π A
  have y := near (v i) π' B
  rw [abs_le] at *
  constructor <;> linarith [s.1, s.2, x.1, x.2, y.1, y.2]

theorem sees [l.NeBot] {𝓡 : LimitClosedClass K} {N : K.Mod Unit} (h : Agree Sᶜ l v w π π' C B A) (c : Lies Sᶜ N) (n : 𝓡.Mem N) (le : N ≤ lat C) (ge : lat C ≲ N)
    (fn : ∀ z, 𝓡.Mem (sub (B z))) (m : Measurable o) (r : ∀ x, o x ∈ Set.Icc 0 b) : 𝓡.Sees S w N (vanish N A (o ∘ π)) := fun η e => by
  have bd := Bdd.of_mem r
  obtain ⟨d, p, ge⟩ := ge.exists_pos
  obtain ⟨i, h⟩ := (h.lenShare m r p e).exists
  refine ⟨_, _, inferInstance, v i, vanish N B (o ∘ π'), ball 0,
    ⟨by simp, le_rfl, .rfl, fun _ r => by simpa [pow_unit], fun _ _ h => by simpa [pow_unit]⟩, fun z => 𝓡.sup (𝓡.mem_twist _ n) (fn z), ?_⟩
  simp only [smul_ball_eq, twist_zero, pow_unit]
  exact ⟨.vanish (bd.comp π') .rfl, fun Y i y => h _ Y c y ge le i⟩

end Agree
end RankTwoForms.Integers.Frames
