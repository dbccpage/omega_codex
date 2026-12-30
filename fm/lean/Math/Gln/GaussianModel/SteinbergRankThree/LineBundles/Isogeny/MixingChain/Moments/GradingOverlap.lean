import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.KhintchineInequality
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Chain
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Lin.Sub Sheaf MeasureTheory Finset
open scoped UpperHalfPlane symmDiff
variable {K : Lin} [Ranked K] [Scalars K] {τ : Bool → ℍ} {ν ι : Type} [Fintype ν] [Fintype ι] {V : ι → Twist τ ν}

def overlap (c : Chain K V) (S : Set ι) : ℝ := (∑ i, (rk (c.gr i (summand S) ⊓ c.gr i (summand Sᶜ)) - rk (c.bot i))) / Fintype.card ι

variable (c : Chain K V) (S T S' T' : Set ι)

namespace Moments
section
variable {L : Lin}

theorem mem_summand {x} : x ∈ (summand S : L.Sub ι) ↔ ∀ i ∉ S, x i = 0 := by simp [summand, funext_iff]

theorem rk_summand [Ranked L] : rk (summand S : L.Sub ι) = S.ncard := by
  have h := rk_exact (.pull ((↑) : ↥Sᶜ → ι)) (⊤ : L.Sub ι)
  have e : (⊤ : L.Sub ι).map (.pull ((↑) : ↥Sᶜ → ι)) = ⊤ := top_unique fun y _ => by
    simpa [Function.comp_def] using Subtype.val_injective.surjective_comp_right y
  rw [e, top_inf_eq, rk_top, rk_top, Nat.card_coe_set_eq, ← S.ncard_add_ncard_compl] at h
  simpa [summand] using h

theorem excess_summand_eq_ncard [Ranked L] : exc (summand S : L.Sub ι) (summand T) = (S \ T).ncard := by
  have e : (summand S ⊓ summand T : L.Sub ι) = summand (S ∩ T) := by ext; simp [mem_summand]; grind
  rw [excess_eq_rank_sub_rank_inf₂, e, rk_summand, rk_summand, ← S.ncard_inter_add_ncard_sdiff_eq_ncard T]; simp
end

variable (X Y X' : Subsheaf K ν ι) (a b a' b' : ι → ℝ)

theorem bot_le_top (i) : c.bot i ≤ c.top i := c.mono i.castSucc_le_succ

theorem sum_gr : ∑ i, (rk (c.gr i X) - rk (c.bot i)) = rk X := by
  have e i : rk (c.gr i X) - rk (c.bot i) = rk (X ⊓ c.top i) - rk (X ⊓ c.bot i) := by
    rw [Chain.gr, ← exc, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (bot_le_top c i)]
  have := (Fin.sum_univ_succ fun i => rk (X ⊓ c.U i)).symm.trans (Fin.sum_univ_castSucc _)
  simp only [c.zero, c.last, inf_bot_eq, inf_top_eq, rk_bot] at this
  simp only [e]; simp only [sum_sub_distrib, Chain.top, Chain.bot]; linarith

theorem sum_inf_le : ∑ i, (rk (c.gr i X ⊓ c.gr i Y) - rk (c.bot i)) ≤ ∑ i, (rk (c.gr i X' ⊓ c.gr i Y) - rk (c.bot i)) + exc X X' := by
  rw [exc, ← sum_gr c (X ⊔ X'), ← sum_gr c X', ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have m : Monotone (c.gr i) := fun _ _ h => sup_le_sup_right (inf_le_inf_right _ h) _
  have u : rk (c.gr i X ⊓ c.gr i Y ⊔ c.gr i X') ≤ rk (c.gr i (X ⊔ X')) := rk_mono (sup_le (inf_le_left.trans (m le_sup_left)) (m le_sup_right))
  have d : rk (c.gr i X ⊓ c.gr i Y ⊓ c.gr i X') ≤ rk (c.gr i X' ⊓ c.gr i Y) := rk_mono (le_inf inf_le_right (inf_le_left.trans inf_le_right))
  linarith [rk_sup_add_inf (c.gr i X ⊓ c.gr i Y) (c.gr i X')]

def cross : ℝ := (∑ i, (rk (c.gr i (summand S) ⊓ c.gr i (summand T)) - rk (c.bot i))) / Fintype.card ι

theorem cross_comm : cross c S T = cross c T S := by simp only [cross, inf_comm]

theorem cross_nonneg : 0 ≤ cross c S T := div_nonneg (sum_nonneg fun _ _ => sub_nonneg.2 (rk_mono (le_inf le_sup_right le_sup_right))) (by simp)

@[simp] theorem empty_cross : cross c ∅ T = 0 := by
  have : (summand ∅ : Subsheaf K ν ι) = ⊥ := rk_eq_zero.1 (by rw [rk_summand]; simp)
  simp [cross, this, Chain.gr]

@[simp] theorem cross_empty : cross c S ∅ = 0 := by rw [cross_comm, empty_cross]

theorem cross_le : cross c S T ≤ cross c S' T' + (share (S \ S') + share (T \ T')) := by
  have h S S' T : cross c S T ≤ cross c S' T + share (S \ S') := by
    rw [cross, cross, share, ← add_div]; grw [sum_inf_le c _ _ (summand S'), excess_summand_eq_ncard]
  linarith [h S S' T, h T T' S', cross_comm c S' T, cross_comm c S' T']

def apart (u : ℝ) : ℝ := share ({j | u ≤ a j} \ {j | u ≤ a' j})

theorem apart_eq : apart a a' = fun u => (∑ j, (Set.Ioc (a' j) (a j)).indicator 1 u) / (Fintype.card ι : ℝ) := by
  classical
  ext u; simp only [apart, share, Set.indicator_apply, Pi.one_apply, sum_boole, ← Set.ncard_coe_finset]; congr 3; ext; simp [and_comm]

theorem integrable_Ioc (x y : ℝ) : Integrable ((Set.Ioc x y).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))

theorem integrable_apart : Integrable (apart a a') := by
  rw [apart_eq]; exact (integrable_finsetSum _ fun _ _ => integrable_Ioc ..).div_const _

theorem integral_apart : ∫ u, apart a a' u ≤ ∑ j, (Fintype.card ι : ℝ)⁻¹ * |a' j - a j| := by
  rw [apart_eq, integral_div, integral_finsetSum _ fun _ _ => integrable_Ioc .., div_eq_inv_mul, mul_sum]
  gcongr with j; rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)

theorem mixing_eq : c.mixing a b = ∫ u, cross c {j | u ≤ a j} {j | -u ≤ b j} := (integral_div ..).symm

theorem cross_zero : ∀ᵐ u : ℝ, cross c {_j | u ≤ 0} {_j | -u ≤ 0} = 0 :=
  (Measure.ae_ne _ 0).mono fun u h => by rcases h.lt_or_gt with h | h <;> simp [h.not_ge]

theorem integrable_cross : Integrable fun u => cross c {j | u ≤ a j} {j | -u ≤ b j} := by
  refine ((integrable_apart a 0).add (integrable_apart b 0).comp_neg).mono' (Measurable.aestronglyMeasurable ?_) ((cross_zero c).mono fun u h => ?_)
  · exact (measurable_of_finite fun p : (ι → Prop) × (ι → Prop) => cross c {j | p.1 j} {j | p.2 j}).comp
      (f := fun u : ℝ => (fun j => u ≤ a j, fun j => -u ≤ b j)) (by fun_prop)
  · rw [Real.norm_of_nonneg (cross_nonneg ..)]; exact (cross_le c _ _ {_j | u ≤ 0} {_j | -u ≤ 0}).trans_eq (by rw [h, zero_add]; rfl)

theorem mixing_le : c.mixing a b ≤ c.mixing a' b' + ∑ j, (Fintype.card ι : ℝ)⁻¹ * (|a' j - a j| + |b' j - b j|) := by
  have p := integrable_apart a a'
  have q := (integrable_apart b b').comp_neg
  rw [mixing_eq, mixing_eq]
  refine (integral_mono (integrable_cross c a b) ((integrable_cross c a' b').add (p.add q)) fun u => cross_le ..).trans ?_
  rw [integral_add' (integrable_cross c a' b') (p.add q), integral_add' p q, integral_neg_eq_self]
  grw [integral_apart, integral_apart]; simp [mul_add, sum_add_distrib]

theorem abs_mixing_sub : |c.mixing a b - c.mixing a' b'| ≤ ∑ j, (Fintype.card ι : ℝ)⁻¹ * (|a j - a' j| + |b j - b' j|) := by
  have := mixing_le c a b a' b'
  simp only [abs_sub_comm (a' _), abs_sub_comm (b' _)] at this
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith [mixing_le c a' b' a b]⟩

@[fun_prop] theorem modest_mixing {μ : Type} [Fintype μ] {a b : (μ → ℝ) → ι → ℝ} (p : Modest a) (q : Modest b) : Modest fun s => c.mixing (a s) (b s) := by
  have k : Continuous fun x : (ι → ℝ) × (ι → ℝ) => c.mixing x.1 x.2 := continuous_iff_continuousAt.2 fun y => tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ => norm_nonneg _) (fun x => abs_mixing_sub c x.1 x.2 y.1 y.2) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have p' j := (Modest.apply j).comp p
  have q' j := (Modest.apply j).comp q
  have := Modest.of_le (f := fun s => c.mixing (a s) (b s) - c.mixing 0 0) (g := fun s => ∑ j, (Fintype.card ι : ℝ)⁻¹ * (|a s j - 0| + |b s j - 0|))
    (by fun_prop) ((k.measurable.comp (p.1.prodMk q.1)).sub_const _) fun s => (abs_mixing_sub ..).trans (le_abs_self _)
  simpa using this.add (.const (c.mixing 0 0))

theorem lovasz_overlap : lovasz (overlap c) a = c.mixing a fun j => -a j := by
  rw [mixing_eq]
  refine integral_congr_ae ((ae_all_iff.2 fun j => Measure.ae_ne _ (a j)).mono fun u h => congrArg (cross c _) ?_)
  ext j; simp [(h j).symm.le_iff_lt]
end Moments

@[simp] theorem overlap_empty : overlap c ∅ = 0 := Moments.empty_cross c _

@[simp] theorem overlap_univ : overlap c .univ = 0 := (congrArg (Moments.cross c _) Set.compl_univ).trans (Moments.cross_empty c _)

theorem overlap_nonneg : 0 ≤ overlap c S := Moments.cross_nonneg c _ _

theorem overlap_le : overlap c S ≤ overlap c T + share (S ∆ T) := (Moments.cross_le c S Sᶜ T Tᶜ).trans_eq <| congrArg (overlap c T + ·) <| by
  simp only [share, compl_sdiff_compl, Set.symmDiff_def]; rw [Set.ncard_union_eq disjoint_sdiff_sdiff, Nat.cast_add, add_div]

theorem overlap_eq : overlap c S = (∑ i, (rk (c.top i) - rk (c.gr i (summand S) ⊔ c.gr i (summand Sᶜ)))) / Fintype.card ι := by
  have e : rk (summand S : Subsheaf K ν ι) + rk (summand Sᶜ : Subsheaf K ν ι) = rk (⊤ : Subsheaf K ν ι) := by
    rw [Moments.rk_summand, Moments.rk_summand, rk_top, ← Nat.cast_add, S.ncard_add_ncard_compl]
  have t i : c.gr i ⊤ = c.top i := by simp [Chain.gr, Moments.bot_le_top]
  have := Fintype.sum_congr _ _ fun i => rk_sup_add_inf (c.gr i (summand S)) (c.gr i (summand Sᶜ))
  rw [← Moments.sum_gr c ⊤, ← Moments.sum_gr c (summand S), ← Moments.sum_gr c (summand Sᶜ)] at e
  rw [overlap]; congr 1
  simp only [t, sum_sub_distrib, sum_add_distrib] at this e ⊢; linarith
