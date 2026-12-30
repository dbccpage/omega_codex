import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ComplementVolumeBound
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.TamePoints
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Defs

noncomputable section

open Finset Filter Real CatZeroCone EuclideanCone FontaineMazurTheory.Boxes FontaineMazurTheory.Registers FontaineMazurTheory.Character FontaineMazurTheory.Monodromy
open FontaineMazurTheory.Traces (window weight mem_window)
open FontaineMazurTheory.Traces.Galois (restrict)
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Fine

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {Λ : DepthSpace} {G : Ground Λ} [Registers G]
  {V : Places Λ} {U U' : Subgroup Gal(Ω/ℚ)} {p : ℕ} {α β A : Type} [Finite A] [Nonempty A] {a : Gal(Ω/ℚ) → α} {δ L X : ℝ}

theorem eventually_le_level (h : IsLevel bad U) : ∀ᶠ U' in deepLevels Ω bad, IsLevel bad U' ∧ U' ≤ U :=
  ⟨U, h, fun _ => And.intro⟩

variable (bad p a) in
def FactorsOver : Prop :=
  ∃ U, IsLevel bad U ∧ ∀ k ∈ U, ∀ φ, IsGoodFrobenius bad p φ → IsGoodFrobenius bad p (k * φ) → a (k * φ) = a φ

theorem FactorsOver.comp (h : FactorsOver bad p a) (level : IsLevel bad U) (z : Gal(Ω/ℚ) → α → β)
    (inv : ∀ k ∈ U, ∀ φ c, z (k * φ) c = z φ c) : FactorsOver bad p fun φ => z φ (a φ) :=
  let ⟨_, l, h⟩ := h
  ⟨_, l.inf level, fun k hk φ g g' => by simp only [h k hk.1 φ g g', inv k hk.2]⟩

theorem FactorsOver.eventually (h : FactorsOver bad p a) : ∀ᶠ U in deepLevels Ω bad, ∃ f : Gal(fieldOf U/ℚ) → α,
    ∀ φ, IsGoodFrobenius bad p φ → a φ = f (restrict Ω (fieldOf U) φ) := by
  obtain ⟨U₀, l₀, h⟩ := h
  filter_upwards [eventually_le_level l₀] with U ⟨l, le⟩
  refine ⟨fun g => a (Function.invFunOn (restrict Ω (fieldOf U)) {φ | IsGoodFrobenius bad p φ} g), fun φ good => ?_⟩
  obtain ⟨good', eq⟩ := Function.invFunOn_pos (f := restrict Ω (fieldOf U)) (s := {φ | IsGoodFrobenius bad p φ}) ⟨φ, good, rfl⟩
  simpa using h _ (le (l.normal.mem_comm (l.restrict_eq_iff.1 eq))) _ good' (by simpa)

section Means

variable (hp : p.Prime) (good : p ∉ bad)
include hp good

theorem sum_spot_pair (h : IsLevel bad U) (h' : IsLevel bad U') (le : U' ≤ U) (pos : 0 < δ) (y x : Gal(fieldOf U/ℚ) → Point G A) :
    ∑ v : Spot U p, size (spotDepth V v) * (G.pairingAt (δ • spotDepth V v)).pair (y v) (x v) =
      log p * 𝔼 v : Spot U' p, ((frobModel U' G V).atDepth (p := p) v δ).pair (y (restrict Ω _ (spotFrob v)))
        (x (restrict Ω _ (spotFrob v))) := by
  refine mul_left_cancel₀ pos.ne' (Eq.trans ?_ ((mul_assoc _ _ _).symm.trans (h'.mul_expect_pair (le.trans h.ker.ge) hp good
    (y' := fun g => (y g).filt) (x' := fun g => (x g).filt) pos (fun _ => rfl) fun _ => rfl)).symm)
  rw [← (V.galoisIn Ω (fieldOf U)).sum_frobenii hp (h.notMem_ramified good) _ fun g e => by simp [e], mul_sum]
  refine sum_congr rfl fun v _ => ?_
  obtain e | lt := ((V.galoisIn Ω (fieldOf U)).nonneg p v.1).eq_or_lt
  · simp [spotDepth, ← e]
  have := size_pos lt
  rw [Ground.pairingAt_pair (smul_pos_depth pos lt), size_smul, spotDepth]
  field_simp

theorem pairingAt_prime (h : IsLevel bad U) (pos : 0 < δ) (y x : Point G A) :
    (G.pairingAt (δ • V.primes p)).pair y x = 𝔼 v : Spot U p, ((frobModel U G V).atDepth (p := p) v δ).pair y x := by
  have := sum_spot_pair (V := V) hp good h h le_rfl pos (fun _ => y) fun _ => x
  rw [(Averages.pair pos y x).sum_eq (divides_spot V h hp good), V.primes.size_eq hp] at this
  exact mul_left_cancel₀ (log_pos (mod_cast hp.one_lt)).ne' this

variable (G V A) in
theorem FactorsOver.eventually_sum_spot (h : FactorsOver bad p a) :
    ∀ᶠ U in deepLevels Ω bad, ∀ᶠ U' in deepLevels Ω bad, ∀ δ > (0 : ℝ), ∀ (c : ℝ) (y x : α → Point G A),
      ∑ v : Spot U p, size (spotDepth V v) *
          (c - (G.pairingAt (δ • spotDepth V v)).pair (y (a (spotFrob v))) (x (a (spotFrob v)))) =
        (𝔼 v : Spot U' p, (c - ((frobModel U' G V).atDepth (p := p) v δ).pair (y (a (spotFrob v))) (x (a (spotFrob v))))) *
          log p := by
  filter_upwards [h.eventually, eventually_isLevel bad] with U ⟨f, hf⟩ l
  filter_upwards [eventually_le_level l] with U' ⟨l', le⟩ δ pos c y x
  simp only [fun v => hf _ (isGoodFrobenius_spot l hp good v), fun v => hf _ (isGoodFrobenius_spot l' hp good v),
    restrict_liftFrob, mul_sub, sum_sub_distrib, expect_sub_distrib, ← sum_mul]
  rw [sum_spot_pair hp good l l' le pos (fun g => y (f g)) fun g => x (f g), (divides_spot V l hp good).sum_size,
    V.primes.size_eq hp, Fintype.expect_const]
  ring

end Means

variable (bad V) in
def deepCentre (z : ℕ → Gal(Ω/ℚ) → Point G A) (X : ℝ) : Point G A :=
  Classical.epsilon fun η => ∀ᶠ U in deepLevels Ω bad, (frobModel U G V).barycentre (fun p v => z p (spotFrob v)) 1 1 X = η

variable (V) in
theorem eventually_eq_deepCentre {z : ℝ → ℕ → Gal(Ω/ℚ) → Point G A} (h : ∀ u p, FactorsOver bad p (z u p)) :
    ∀ᶠ u in atTop, ∀ᶠ U in deepLevels Ω bad,
      (frobModel U G V).barycentre (fun p v => z u p (spotFrob v)) 1 1 (exp u) = deepCentre bad V (z u) (exp u) := by
  filter_upwards [bad.eventually_all.2 fun p _ => tendsto_exp_atTop.eventually_gt_atTop (p : ℝ)] with u large
  obtain ⟨U₀, l₀, h⟩ := ((eventually_isLevel bad).and ((window 1 (exp u)).eventually_all.2 fun p _ => (h u p).eventually)).exists
  choose! f hf using h
  have key {U} (l : IsLevel bad U) (le : U ≤ U₀) := l.filt_barycentre (G := G) (V := V) (le.trans l₀.ker.ge) (w := 1)
    zero_le_one (exp_pos u).le large (z := fun p v => z u p (spotFrob v)) (z' := fun p g => (f p g).filt)
    fun p hp v => congrArg _ (hf p hp _ (isGoodFrobenius_spot l (mem_window.1 hp).1
      (fun mem => (large p mem).not_ge (mem_window.1 hp).2.1) v))
  exact Classical.epsilon_spec (p := fun η : Point G A => ∀ᶠ U in deepLevels Ω bad,
    (frobModel U G V).barycentre (fun p v => z u p (spotFrob v)) 1 1 (exp u) = η)
    ⟨_, (eventually_le_level l₀).mono fun U ⟨l, le⟩ => Point.ext ((key l le).trans (key l₀ le_rfl).symm)⟩

theorem dist_truncate_barycentre_le (E : EqualPlaces Λ) {z : ∀ p, E.Place p → Point G A} {R : ℝ≥0} {ε : ℝ} (pos : 0 < X)
    (hε : 0 ≤ ε) (h : ∀ p v, dist (z p v).filt ((z p v).filt.truncate R) ≤ ε) :
    dist (Point.filt ((G.model E).barycentre z 1 1 X)) ((Point.filt ((G.model E).barycentre z 1 1 X)).truncate (4 * R)) ≤ 8 * ε := by
  have apart := E.apart ((window 1 X).sigma fun _ => univ)
  have total {c : ℝ} (hc : 0 ≤ c) : (1 * X)⁻¹.toNNReal * ∑ v ∈ (window 1 X).sigma fun _ => univ,
      size (E.depth v.2) * ((1 * X / v.1).toNNReal * c) ≤ 4 * c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Traces.Window.weight_le_four le_rfl pos) hc)
    rw [sum_sigma, mul_sum, weight, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    simp only [E.size_eq (mem_window.1 hp).1, sum_const, card_univ, nsmul_eq_mul]
    rw [coe_toNNReal _ (by positivity), coe_toNNReal _ (by positivity)]
    field_simp
  obtain ⟨w, bounded, near⟩ : ∃ w : RealFiltration G.Sub, w.IsBounded (4 * R : ℝ≥0) ∧
      dist (Point.filt ((G.model E).barycentre z 1 1 X)) w ≤ 4 * ε := by
    refine ⟨_, (((isBounded_barycentre apart fun v _ =>
      ((z v.1 v.2).filt.isBounded_truncate R).smul (1 * X / v.1).toNNReal)).smul (1 * X)⁻¹.toNNReal).mono (total R.2), ?_⟩
    refine (dist_smul_smul _ _ _).trans_le (le_trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)) (total hε))
    exact (dist_barycentre_le apart _ _).trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      ((dist_smul_smul _ _ _).trans_le (mul_le_mul_of_nonneg_left (h _ _) (NNReal.coe_nonneg _))) (size_nonneg (E.nonneg _)))
  refine (dist_truncate_le_add _ w _).trans ?_
  rw [Pairing.truncate_eq_self bounded, dist_self]; linarith

def IsTameCentre (L : ℝ) (x : ℝ → Point G A) : Prop :=
  ∀ᶠ u in atTop, ∃ (E : EqualPlaces Λ) (z : _), (∀ p v, G.points.IsTame L (z p v)) ∧ (G.model E).barycentre z 1 1 (exp u) = x u

variable (V) in
theorem isTameCentre_deepCentre {z : ℝ → ℕ → Gal(Ω/ℚ) → Point G A} (h : ∀ u p, FactorsOver bad p (z u p))
    (tame : ∀ u p φ, G.points.IsTame L (z u p φ)) : IsTameCentre L fun u => deepCentre bad V (z u) (exp u) :=
  (eventually_eq_deepCentre V h).mono fun _ h => ⟨_, _, fun _ _ => tame _ _ _, h.exists.choose_spec⟩

variable (G L) in
theorem exists_truncate_of_isTameCentre {ε : ℝ} (pos : 0 < ε) : ∃ R : ℝ≥0, ∀ {A : Type} [Finite A] [Nonempty A]
    {x : ℝ → Point G A}, IsTameCentre L x → ∀ᶠ u in atTop, dist (x u).filt ((x u).filt.truncate R) ≤ ε := by
  obtain ⟨T, hT⟩ := exists_dist_truncate_le_of_isTame
  have small : 0 < min (ε / 8) 1 := by positivity
  refine ⟨4 * (T * L ^ 2 / min (ε / 8) 1 ^ 3).toNNReal, fun h => h.mono fun u ⟨E, z, tame, eq⟩ => ?_⟩
  rw [← eq]
  exact (dist_truncate_barycentre_le E (exp_pos u) small.le fun p v => hT (tame p v) small inf_le_right
    (le_coe_toNNReal _)).trans (by linarith [min_le_left (ε / 8) 1])

theorem IsTameCentre.isFamily {x : ℝ → Point G A} (h : IsTameCentre L x) : IsFamily fun u => (x u).filt := by
  refine ⟨fun ε pos => (exists_truncate_of_isTameCentre G L pos).imp fun _ k => k h, 4 * (L + 1) ^ 2,
    h.mono fun u ⟨E, z, tame, eq⟩ => ?_⟩
  rw [← eq]
  refine HtLE.mono (((G.model E).isBarycentre z 1 one_pos (exp_pos u)).heightLE fun p _ v => norm_le_of_isTame (tame p v)) ?_
  have := pow_le_pow_left₀ (Traces.Window.weight_nonneg _) (Traces.Window.weight_le_four le_rfl (exp_pos u)) 2
  linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ exp u * (L + 1) ^ 2)]

end FontaineMazurTheory.Fine
