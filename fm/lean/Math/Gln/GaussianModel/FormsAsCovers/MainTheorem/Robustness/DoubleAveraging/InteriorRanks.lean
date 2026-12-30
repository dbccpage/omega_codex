import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.SylvesterRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Lengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Partition

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {ν m x B : ℝ} {τ a b s T u w : ℚ}
  {Λ : Type} [Ring Λ] {k : ℕ} {G : Gauge Λ} {M : Presentation c.R Λ k} {𝔣 : Set ((ℚ × ℚ) × c.square.R)} {P Q : Formal c.R k} {κ : c.Cell} {𝓓 𝓓₁ : Finset ℚ}
  {σ : Bool → Formal c.R k → ℝ}

variable (M G) in
def IsMoved (κ : c.Cell) (ν : ℝ) (τ : ℚ) (β : Set c.𝔾) (𝓓 : Finset ℚ) (a b z T : ℚ) (ε S : ℝ) : Prop := ∀ g₀ ∈ β, ∀ᶠ l in atTop, ∀ᶠ F in atTop, ∀ᶠ Φ in images c ν τ,
  ∀ u ≥ 7 * b, ∀ σ, IsBracket M G 𝓓 u σ → ∀ j μ, (∀ g ∈ β, rank M G 𝓓 (σ j) (((interior c M a).along (c.act (g * g₀))).twist (2 * ((T - z) / 5) + a + z)) ≤ μ) →
    ∑ i, rank M G 𝓓 (σ j) ((Formal.blur (onX c) Φ (translate c M g₀) a (c.act g₀ (c.Θ a)) (T - z) (cosetEquations κ l F i)).twist z) ≤ gain κ ν * ((1 + ε) * μ + 𝓓.card * (3 * ε * S))

theorem smear_interior (g Φ e) : smear (onX c) Φ (T - s) 𝔣 (((interior c M a).along (c.act g)).twist e) = .blur (onX c) Φ (translate c M g) a (c.act g (c.Θ a)) (T - e - s) 𝔣 :=
  smear_image M (c.act g) _ (QuaternionForms.move_eq_self _ (lies_onX (S := ∅) (.of_fixed ((c.Θ_scalar a).map (c.act g)).fixed)) (by simp))

variable (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (room : Room n ν τ) (low : ∀ t ∈ 𝓓, t ≤ τ)
include fin room low

theorem isEventualWeakRank_average (h : IsBracket M G 𝓓 u σ) (pos : 0 ≤ u) (lt : u < τ) (crude : ∀ t ∈ 𝓓, HasBoundedAveragedLength G M κ ν τ b B t T) (narrow : w ≤ 3 * b) (mem : 4 * b ∈ 𝓓₁) {C : ℝ} (pC : 0 < C)
    (eq : 𝓓.card * (gain κ ν * B) = C) {𝓕} (le : 𝓕 ≤ images c ν τ) (j) : IsEventualWeakRank G M w 𝓓₁ (T - τ) (atTop.curry (atTop.curry 𝓕))
      fun i P => (∑ o, rank M G 𝓓 (σ j) (smear (onX c) i.2.2 T (cosetEquations κ i.1 i.2.1 o) P)) / C := by
  have all {p : Set _ → _ → Prop} (k : ∀ 𝔟, AreSquareEquations c 𝔟 → ∀ᶠ Φ in images c ν τ, p 𝔟 Φ) : ∀ᶠ i in atTop.curry (atTop.curry 𝓕), ∀ o, p (cosetEquations κ i.1 i.2.1 o) i.2.2 :=
    eventually_curry_iff.2 (.of_forall fun l => eventually_curry_iff.2 (.of_forall fun F => (eventually_all.2 fun o => k _ (areSquareEquations_few_mult (κ.𝓒.coset l o) F)).filter_mono le))
  refine ⟨fun p => (all fun _ b => fits_smear p b pos T).mono fun _ q => div_nonneg (Finset.sum_nonneg fun o _ => h.rank_nonneg fin (q o) j) pC.le, fun {P} top p ε pε => ?_,
    fun p => (all fun _ b => smear_ext fin h pos b p T j).mono fun _ q => ?_, fun p p' e => (all fun _ b => smear_sum fin h pos b p p' e T j).mono fun _ q => ?_,
    fun f p p' e => (all fun _ b => smear_onto fin h pos b f p p' e T j).mono fun _ q => div_le_div_of_nonneg_right (Finset.sum_le_sum fun o _ => q o) pC.le,
    fun top p p' x y z => (all fun _ b => smear_within fin h pos b room lt low (sub_le_comm.1 top) p p' x y z j).mono fun _ q =>
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun o _ => q o) pC.le⟩
  · obtain ⟨x, px, tiny⟩ := exists_pos_mul_lt (mul_pos pε pC) (2 * 𝓓.card)
    refine eventually_curry_iff.2 <| (𝓓.eventually_all.2 fun t m => crude t m (fits_mono p narrow) (sub_le_comm.1 top) x px).mono fun l k => eventually_curry_iff.2 <|
      (𝓓.eventually_all.2 k).mono fun F k => (((𝓓.eventually_all.2 k).and (eventually_all.2 fun o => fits_smear p (areSquareEquations_few_mult (κ.𝓒.coset l o) F) pos T)).filter_mono le).mono
        fun Φ ⟨k, q⟩ => (div_le_iff₀ pC).2 ((Finset.sum_le_sum fun o _ => h.rank_le fin (q o) j).trans ?_)
    replace k := 𝓓.sum_le_card_nsmul _ _ k
    have one : P.len M G (4 * b) ≤ P.mass M G 𝓓₁ := Finset.single_le_sum (f := P.len M G) (fun _ _ => Grading.zero_le_len P) mem
    rw [Finset.sum_comm, nsmul_eq_mul] at k
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left k zero_le_two).trans ?_
    linear_combination tiny.le + 2 * C * one + 2 * P.len M G (4 * b) * eq
  · rw [← add_div, ← Finset.sum_add_distrib]; exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun o _ => q o) pC.le
  rw [← add_div, ← Finset.sum_add_distrib]; exact congrArg (· / C) (Finset.sum_congr rfl fun o _ => q o)

theorem IsStencil.rank_le (f : IsStencil κ 𝓓 T s x 𝔣) (h : IsBracket M G 𝓓 u σ) (ms : s ∈ Icc 0 u) (lt : u < τ) (p : P.Fits (sections _) w) (top : T - P.e ≤ τ)
    (thick : IsEventuallyThickAtScale c G M m P) (pm : 0 ≤ m) (j l F) : ∀ᶠ Φ in images c ν τ, rank M G 𝓓 (σ j) (smear (onX c) Φ T 𝔣 P) ≤
      ∑ o, rank M G 𝓓 (σ j) ((smear (onX c) Φ (T - s) (cosetEquations κ l F o) P).twist s) + 𝓓.card * (gain κ ν * (m * (6 * x))) := by
  obtain ⟨C, small, big, fine⟩ := f.fine
  obtain ⟨χ, mem, near⟩ := (Fixed.isCut small l).exists_spread (Diagonal.isPure c.Q c.mem) (Diagonal.models c.Q c.mem).solves (NeZero.ne (2 * frank n - 2)) big fine
  have eqs (o) := areSquareEquations_few_mult (c := c) (κ.𝓒.coset l o) F
  have px := f.pos
  have two : slack κ x + slack κ x = slack κ (x + x) := by
    have := κ.ρ_pos; have := c.square.vol_pos; have := c.M.X.tower.v_pos
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, ← mul_add]
  filter_upwards [smear_parts fin h (ms.1.trans ms.2) f.eqs room lt low p top ms mem eqs j,
    𝓓.eventually_all.2 fun t m => len_le κ room fin p thick pm (add_nonneg px px) areSquareEquations_one ((areSquareEquations_iUnion fun o => areSquareEquations_one.times (mem o) ms.1).union f.eqs) top (low t m)
      ((near t m).1.trans_eq two),
    𝓓.eventually_all.2 fun t m => len_le κ room fin p thick pm px (areSquareEquations_iUnion fun o => (eqs o).times (mem o) ms.1) f.eqs top (low t m)
      ((near t m).2 _ fun o => few_mult_subset_eqs (κ.𝓒.coset l o) F)] with Φ key y z
  refine key.trans ((add_le_add_three le_rfl (mul_le_mul_of_nonneg_left (𝓓.sum_le_card_nsmul _ _ y) zero_le_two)
    (mul_le_mul_of_nonneg_left (𝓓.sum_le_card_nsmul _ _ z) zero_le_two)).trans_eq ((add_assoc ..).trans (congrArg _ ?_)))
  simp only [nsmul_eq_mul]; ring

theorem IsFirst.rank_le {β β₁ 𝓔 r ε ε₁ S} (h : IsFirst c M G β₁ 𝓓₁ 𝓔 a (b / 2) r m ε₁ S P) (zero : P.e = 0) (f : IsStencil κ 𝓓 T s x 𝔣) (ne : 𝓓.Nonempty)
    (fits : (interior c M a).Fits (sections _) 0) (pr : 0 ≤ r) (pm : 0 ≤ m) (pB : 0 < B) (ms : s ∈ Icc 0 (b / 2)) (ma : a ∈ Icc 0 b) (mT : T ∈ Icc b (6 * b)) (top : 7 * b < τ)
    (mem : 4 * b ∈ 𝓓₁) (sub : ∀ g ∈ β₁, ∀ g' ∈ β₁, g * g' ∈ (β : Set c.𝔾)) (crude : ∀ t ∈ 𝓓, HasBoundedAveragedLength G M κ ν τ b B (t - s) (T - s))
    (moved : ∀ e ∈ 𝓔, e ∈ Icc 0 (b / 2) ∧ IsMoved G M κ ν τ β₁ 𝓓 a b s (T - e) ε S) (eq : ∃ᶠ Φ in images c ν τ, smear (onX c) Φ T 𝔣 P = Q) :
    ∃ e ∈ Icc 0 (7 * b), ∀ u ≥ 7 * b, ∀ σ, IsBracket M G 𝓓 u σ → ∀ j μ, (∀ g ∈ β, rank M G 𝓓 (σ j) (((interior c M a).along (c.act g)).twist e) ≤ μ) →
      rank M G 𝓓 (σ j) Q ≤ gain κ ν * r * ((1 + ε) * μ + 𝓓.card * (3 * ε * S + B * ε₁ * S + 6 * (m * x))) := by
  obtain ⟨e, me, below⟩ := h.below
  obtain ⟨⟨pe, le⟩, moved⟩ := moved e me
  refine ⟨2 * ((T - e - s) / 5) + a + s, by constructor <;> linarith only [pe, le, ms.1, ms.2, ma.1, ma.2, mT.1, mT.2], fun u big σ bracket j μ bound => ?_⟩
  replace bracket := bracket_mono bracket big
  have ls : s ≤ 7 * b := by linarith only [ms.1, ms.2]
  obtain ⟨𝓕, _, inside, eq⟩ : ∃ 𝓕 : Filter _, 𝓕.NeBot ∧ 𝓕 ≤ images c ν τ ∧ ∀ᶠ Φ in 𝓕, smear (onX c) Φ T 𝔣 P = Q :=
    ⟨_, frequently_iff_neBot.1 eq, inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
  have : ((atTop : Filter (c.ℒ κ.m)).curry ((atTop : Filter (Finset ((ℚ × ℚ) × c.square.R))).curry 𝓕)).NeBot :=
    (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => (frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial)))
  have pC : 0 < 𝓓.card * (gain κ ν * B) := mul_pos (Nat.cast_pos.2 ne.card_pos) (mul_pos (gain_pos κ room) pB)
  obtain ⟨ρ, weak, lim⟩ := (isEventualWeakRank_average (w := b / 2) (𝓓 := 𝓓.image (· - s)) fin room (Finset.forall_mem_image.2 fun t m => (sub_le_self t ms.1).trans (low t m)) (bracket.twist ms.1)
    (sub_nonneg.2 ls) ((sub_le_self _ ms.1).trans_lt top) (Finset.forall_mem_image.2 crude) (by linarith only [pe, le]) mem pC
    (by rw [Finset.card_image_of_injective _ sub_left_injective]) inside j).exists_weak
  have twist (P : Formal c.R k) : rank M G (𝓓.image (· - s)) (fun P => σ j (P.twist s)) P = rank M G 𝓓 (σ j) (P.twist s) := congrArg (· + _) (mass_twist P)
  simp only [twist] at lim
  have one := (lim (by linarith only [zero, mT.2, top, ms.1, ms.2]) (fits_mono h.fits (pe.trans le))
    ((rank M G 𝓓 (σ j) Q - 𝓓.card * (gain κ ν * (r * m * (6 * x)))) / (𝓓.card * (gain κ ν * B)))).2 <| eventually_curry_iff.2 <| .of_forall fun l => eventually_curry_iff.2 <|
      .of_forall fun F => (((f.rank_le fin room low bracket ⟨ms.1, ls⟩ top h.fits (by linarith only [zero, mT.2, top, pe, le]) h.thick (mul_nonneg pr pm) j l F).filter_mono inside).and eq).mono
        fun Φ k => div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ((congrArg _ k.2).ge.trans k.1)) pC.le
  have two := below ρ weak (gain κ ν * ((1 + ε) * μ + 𝓓.card * (3 * ε * S)) / (𝓓.card * (gain κ ν * B))) fun g mg =>
    (lim (P := ((interior c M a).along (c.act g)).twist e) (show _ ≤ -a + e by linarith only [mT.2, top, ms.1, pe, ma.2])
      (((fits_mono fits (sub_nonneg.2 le)).along (c.act_mem g).2).twist pe) _).1 <| eventually_curry_iff.2 <| (moved g mg).mono fun l k => eventually_curry_iff.2 <|
        k.mono fun F k => (k.filter_mono inside).mono fun Φ k => div_le_div_of_nonneg_right ((Finset.sum_congr rfl fun o _ =>
          congrArg (fun P => rank M G 𝓓 (σ j) (P.twist s)) (smear_interior g Φ e)).trans_le (k _ le_rfl σ bracket j μ fun g' m => bound _ (sub g' m g mg))) pC.le
  have := mul_le_mul_of_nonneg_right (one.trans two) pC.le
  rw [div_mul_cancel₀ _ pC.ne', mul_assoc r (_ + _), add_mul (_ / _), div_mul_cancel₀ _ pC.ne'] at this
  linear_combination this

end FormsAsCovers.Summit.Robustness.Second
