import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Congruence
import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.FirstVariation
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Normalisation

noncomputable section

open Finset Real MeasureTheory FontaineMazurTheory.Registers FontaineMazurTheory.Fibres
open FontaineMazurTheory.Traces (window mem_window)
open FontaineMazurTheory.Traces.Galois (restrict restrict_surjective)
open scoped BigOperators

namespace FontaineMazurTheory.Boxes

theorem exists_values_of_jumps {J : Finset ℝ} {r : ℝ → ℝ}
    (step : ∀ u v, u ≤ v → (∀ t ∈ J, t ∉ Set.Icc u v) → r u = r v) :
    ∃ T : Finset ℝ, #T ≤ 2 * #J + 1 ∧ (∀ u, r u ∈ T) ∧ ∀ f : ℝ → ℝ, Measurable fun u => f (r u) := by
  let c (u t : ℝ) : ℕ := (if t ≤ u then 1 else 0) + if t < u then 1 else 0
  have mono {u v} (le : u ≤ v) (t) : c u t ≤ c v t := by clear step; grind
  have same {u v} (lt : u < v) (eq : ∑ t ∈ J, c u t = ∑ t ∈ J, c v t) : r u = r v :=
    step u v lt.le fun t ht m => (sum_lt_sum (fun t _ => mono lt.le t) ⟨t, ht, by clear step mono eq; grind⟩).ne eq
  obtain ⟨s, rfl⟩ := (Function.factorsThrough_iff (f := fun u => ∑ t ∈ J, c u t) r).1 fun u v eq => by
    obtain lt | rfl | lt := lt_trichotomy u v
    exacts [same lt eq, rfl, (same lt eq.symm).symm]
  refine ⟨(range (2 * #J + 1)).image s, card_image_le.trans (by simp), fun u => mem_image_of_mem _ ?_, fun f =>
    (measurable_from_nat (f := f ∘ s)).comp (Monotone.measurable fun _ _ le => sum_le_sum fun t _ => mono le t)⟩
  have := sum_le_card_nsmul J (c u) 2 fun t _ => by simp only [c]; split_ifs <;> simp
  simpa [mul_comm, Nat.lt_succ_iff] using this

def HasProfile (f : ℕ → ℝ → ℝ) (X ε : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ico 0 1) ∧
    ∀ y, X ≤ exp y → ∑ p ∈ window 1 (exp y), log p / p * |f p y - g (log p - y)| ≤ ε

theorem HasProfile.of_near {f f' : ℕ → ℝ → ℝ} {X X' ε ε' : ℝ} (h : HasProfile f X ε) (η : ℝ) (hη : 0 ≤ η)
    (le : X ≤ X') (le' : 4 * η + ε ≤ ε')
    (near : ∀ y, X' ≤ exp y → ∀ p ∈ window 1 (exp y), |f' p y - f p y| ≤ η) : HasProfile f' X' ε' := by
  obtain ⟨g, int, h⟩ := h
  refine ⟨g, int, fun y hy => ?_⟩
  grw [← le', ← h y (le.trans hy), ← Traces.Window.weight_le_four le_rfl (exp_pos y), Traces.weight, sum_mul,
    ← sum_add_distrib]
  exact sum_le_sum fun p hp => by grw [abs_sub_le _ (f p y), near y hy p hp, mul_add]

theorem HasProfile.hasMeanGain {f f' : ℕ → ℝ → ℝ} {X ε ε' : ℝ} (h : HasProfile f X ε) (h' : HasProfile f' X ε)
    (le : 2 * ε ≤ ε') : ∃ g, HasMeanGain (fun p y => f p y - f' p y) X ε' g := by
  obtain ⟨g, int, h⟩ := h
  obtain ⟨g', int', h'⟩ := h'
  refine ⟨_, fun _ u => g u - g' u, fun _ => int.sub int', fun _ => rfl, fun y hy => ?_⟩
  grw [← le, two_mul, ← add_le_add (h y hy) (h' y hy), ← sum_add_distrib]
  exact sum_le_sum fun p _ => by grw [sub_sub_sub_comm, abs_sub, mul_add]

theorem exists_hasProfile (C : ℕ) : ∃ e ≥ 1, ∀ {Λ : DepthSpace} {K : Type} [Group K] [Fintype K] {P : PrimeDepths Λ}
    {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {G : Ground Λ} {γ b M : ℝ}
    {z z' : Marking K G.toBundle}, HasVariation V G.toBundle C γ → 2 ≤ M → γ ≤ M → (∀ p ∈ bad, (p : ℝ) < M) → 0 < b →
    HasSize b M z → HasSize b M z' →
    HasProfile (fun p y => meanPairing V p (b * exp y / p) (eta V b z y) (z' (y - log p))) (M ^ e) M⁻¹ := by
  obtain ⟨C₀, hC₀, spread⟩ := exists_spread
  obtain ⟨n, hn⟩ := exists_nat_ge C₀
  refine ⟨19 * C + (n + 14) * 20 + 2, by omega, fun {Λ K} _ _ P bad law V G γ b M z z' variation two le small hb h h' => ?_⟩
  have one : 1 ≤ M := by linarith
  have pos : 0 < M := by linarith
  have pow {i j : ℕ} (h : i ≤ j) : M ^ i ≤ M ^ j := pow_le_pow_right₀ one h
  have self {i : ℕ} (h : i ≠ 0) : M ≤ M ^ i := le_self_pow₀ one h
  have exp_le : exp 1 ≤ M ^ 2 := by nlinarith [exp_one_lt_d9]
  obtain ⟨J, card, jumps⟩ := h'.jumps
  obtain ⟨J', r, card', -, -, step, near⟩ := exists_rounding (J.image (-·)) (Nat.ceil_pos.2 (pow_pos pos 14))
  obtain ⟨T, card'', mem, measurable⟩ := exists_values_of_jumps step
  have few : (#T : ℝ) ≤ 2 ^ 3 * M ^ 14 := by
    grw [card'', card', card_image_le]
    push_cast
    linarith [Nat.ceil_lt_add_one (pow_pos pos 14).le, self (i := 14) (by simp)]
  have big := self (i := 19) (by simp)
  choose! g hg using fun u (hu : u ∈ Set.Ico (0 : ℝ) 1) => variation hb (le.trans big) (h.mono hb.le pos big)
    ((h'.mono hb.le pos big).isBounded (-u)) ((h'.mono hb.le pos big).htLE (-u)) (-u)
    ⟨neg_le_neg (hu.2.le.trans ((le_log_iff_exp_le (by positivity)).2 (exp_le.trans (pow (by simp))))), by linarith [hu.1]⟩
  have inside {y p} (hp : p ∈ window 1 (exp y)) : log p - y ∈ Set.Ico 0 1 := by
    simpa only [log_exp] using ((mem_window_iff_log (exp_pos y)).1 hp).2
  have grid : HasProfile (fun p y => gain V b z (z' (-r (log p - y))) (-r (log p - y)) p) ((M ^ 19) ^ C) (M ^ 2)⁻¹ := by
    refine ⟨fun u => g (r u), Measure.integrableOn_of_bounded (M := ∑ t ∈ T, ‖g t‖) (by simp)
      (measurable g).aestronglyMeasurable (.of_forall fun u => single_le_sum (f := (‖g ·‖)) (by simp) (mem u)),
      fun y hy => ?_⟩
    calc _ ≤ ∑ p ∈ window 1 (exp y), ∑ u ∈ T with u ∈ Set.Ico 0 1, log p / p * |gain V b z (z' (-u)) (-u) p - g u| :=
          sum_le_sum fun p hp => single_le_sum (f := fun u => log p / p * |gain V b z (z' (-u)) (-u) p - g u|)
            (fun _ _ => by positivity) (mem_filter.2 ⟨mem _, (near _ (inside hp)).1⟩)
      _ ≤ ∑ u ∈ T with u ∈ Set.Ico 0 1, 1 / M ^ 19 := sum_comm.le.trans <| sum_le_sum fun u hu =>
          (sum_le_sum_of_subset_of_nonneg Traces.Window.subset_between fun _ _ _ => by positivity).trans
            (hg u (mem_filter.1 hu).2 _ hy)
      _ ≤ _ := by
          grw [sum_const, nsmul_eq_mul, card_filter_le, few, two]
          exact le_of_eq (by field_simp)
  refine grid.of_near (76 * M ^ 3 * (M ^ 14)⁻¹) (by positivity) (by rw [← pow_mul]; exact pow (by omega)) ?_
    fun y hy p hp => ?_
  · field_simp
    nlinarith [pow_le_pow_left₀ zero_le_two two 9]
  obtain ⟨prime, ge, -⟩ := mem_window.1 hp
  obtain ⟨-, abs, cross⟩ := near _ (inside hp)
  generalize r (log p - y) = u at abs cross ⊢
  replace abs : |u - (log p - y)| ≤ (M ^ 14)⁻¹ := by grw [abs, ← Nat.le_ceil]
  have mesh : (M ^ 14)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  have eq : z' (y - log p) = z' (-u) := by
    rw [forall_mem_image] at cross
    obtain lt | eq | lt := lt_trichotomy (y - log p) (-u)
    · exact jumps _ _ lt.le fun t ht => by have := cross ht; clear * - this lt; grind
    · rw [eq]
    · exact .symm (jumps _ _ lt.le fun t ht => by have := cross ht; clear * - this lt; grind)
  have far : Spread (M ^ 14)⁻¹ (y - 1) := spread (by positivity) <| by
    grw [exp_sub, le_div_iff₀ (exp_pos 1), ← hy, exp_le, hn, natCast_le_pow two n, div_inv_eq_mul, ← pow_add,
      ← pow_mul, ← pow_add]
    exact pow (by omega)
  obtain ⟨low, high⟩ := abs_le.1 abs
  rw [eq, show b * exp y / p = b * exp (y - log p) by rw [exp_sub, exp_log (mod_cast prime.pos), mul_div_assoc]]
  exact h.abs_meanPairing_sub_gain_le G.dim_eq hb one (h'.isBounded _) prime
    (fun m => (small p m).not_ge (((self (by omega)).trans hy).trans ge)) (abs_le.2 ⟨by linarith, by linarith⟩) mesh
    fun κ => (h.dist_eta_le V G.dim_eq hb one far mesh (by linarith) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩) κ).trans (by gcongr; norm_num)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {U H : Subgroup Gal(Ω/ℚ)}

variable (U) in
def levelSheets : Finset Gal(Ω/ℚ) :=
  univ.map ⟨liftFrob (F := fieldOf U) Ω 0, Function.LeftInverse.injective (restrict_liftFrob 0)⟩

theorem IsLevel.expect_levelSheets (h : IsLevel bad U) [H.Normal] (le : U ≤ H) (f : Gal(fieldOf H/ℚ) → ℝ) :
    𝔼 γ ∈ levelSheets U, f (restrict Ω (fieldOf H) γ) = 𝔼 κ, f κ := by
  have lift := h.apply_liftFrob (f := restrict Ω (fieldOf H)) fun k hk g => by
    rw [map_mul, (h.mono le).ker.ge (le hk), one_mul]
  have shift (κ) : 𝔼 k : Gal(fieldOf U/ℚ), f (κ * restrict Ω (fieldOf H) (liftFrob Ω 0 k)) =
      𝔼 k : Gal(fieldOf U/ℚ), f (restrict Ω (fieldOf H) (liftFrob Ω 0 k)) := by
    obtain ⟨γ, rfl⟩ := restrict_surjective Ω (fieldOf H) κ
    refine Fintype.expect_equiv (Equiv.mulLeft (restrict Ω (fieldOf U) γ)) _ _ fun k => ?_
    rw [← map_mul, ← lift, map_mul, restrict_liftFrob]; rfl
  have shift' (k) : 𝔼 κ, f (κ * k) = 𝔼 κ, f κ := Fintype.expect_equiv (Equiv.mulRight k) _ _ fun _ => rfl
  have := expect_comm univ univ fun κ (k : Gal(fieldOf U/ℚ)) => f (κ * restrict Ω (fieldOf H) (liftFrob Ω 0 k))
  simp only [shift] at this
  simp only [shift', Fintype.expect_const] at this
  rw [← this, levelSheets, expect, card_map, sum_map]
  rfl

theorem IsLevel.localTerm_eq (h : IsLevel bad U) [H.Normal] (le : U ≤ H) {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    {V : Places Λ} {A : Type} [Finite A] [Nonempty A] {z : ℝ → Gal(Ω/ℚ) → Point G A} {x : Gal(Ω/ℚ) → Point G A}
    (hz : ∀ k ∈ H, ∀ u g, z u (k * g) = z u g) (hx : ∀ k ∈ H, ∀ g, x (k * g) = x g) {b X : ℝ} (hb : 0 < b) (hX : 0 < X)
    (large : ∀ p ∈ bad, (p : ℝ) < X) {p : ℕ} (hp : p.Prime) (good : p ∉ bad) :
    (frobModel U G V).localTerm (levelSheets U) z b X p x = meanPairing (V.galoisIn Ω (fieldOf H)) p (b * X / p)
      (eta (V.galoisIn Ω (fieldOf H)) b (windowMarking fun u κ => (z u (liftFrob Ω 0 κ)).filt) (log X))
      fun κ => (x (liftFrob Ω 0 κ⁻¹)).filt := by
  have pos : 0 < b * X / p := by have := hp.pos; positivity
  rw [meanPairing, eq_div_iff (mul_pos pos (Primes.log_prime_pos hp)).ne', mul_comm, FrobModel.localTerm, mul_expect,
    ← h.expect_levelSheets le]
  exact expect_congr rfl fun γ _ => h.mul_expect_pair (le.trans (h.mono le).ker.ge) hp good pos
    (fun _ => h.filt_centre le hz hb hX large γ) fun v => by
      rw [mul_inv_rev, inv_inv, ← map_inv, ← map_mul, (h.mono le).apply_liftFrob hx]

variable (Ω bad) in
theorem eventually_hasMeanGain (C : ℕ × ℕ) :
    ∀ᶠ e : ℕ in .atTop, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V : Places Λ}
    {U : Subgroup Gal(Ω/ℚ)}, G.HasGaloisFibres Ω V C → IsLevel bad U → ∃ sheets : Finset Gal(Ω/ℚ), sheets.Nonempty ∧
    ∀ {A : Type} [Finite A] [Nonempty A] {z z' : ℝ → Gal(Ω/ℚ) → Point G A} {L b : ℝ}, IsMarking G.points U L L z →
    IsMarking G.points U L L z' → 0 < b →
    ∃ g, HasMeanGain ((frobModel U G V).primeGain sheets z z' b) (L ^ e) L⁻¹ g := by
  obtain ⟨a, conductor⟩ := exists_conductor_le Ω bad
  obtain ⟨m, hm, step⟩ := exists_isStepNear (a + 10)
  obtain ⟨e₀, he₀, profile⟩ := exists_hasProfile C.2
  filter_upwards [Filter.eventually_ge_atTop (m * e₀)] with e he Λ G _ V U fibres h
  refine ⟨levelSheets U, univ_nonempty.map, fun {A} _ _ z z' L b marking marking' hb => ?_⟩
  have two := marking.two_le
  have pos : 0 < L := by linarith
  have pow {i j : ℕ} (h : i ≤ j) : L ^ i ≤ L ^ j := pow_le_pow_right₀ (by linarith) h
  suffices key : ∀ z' : ℝ → Gal(Ω/ℚ) → Point G A, IsMarking G.points U L L z' → HasProfile
      (fun p y => (frobModel U G V).localTerm (levelSheets U) z b (exp y) p (z' (log p - y))) (L ^ e) (L ^ 2)⁻¹ from
    (key z' marking').hasMeanGain (key z marking) (by grw [two]; exact le_of_eq (by field_simp))
  intro z' marking'
  obtain ⟨H₁, _, le₁, index₁, invariant₁⟩ := marking.invariant
  obtain ⟨H₂, _, le₂, index₂, invariant₂⟩ := marking'.invariant
  have hH := h.mono (le_inf le₁ le₂)
  obtain ⟨c₁, c₂, c₃⟩ := conductor (c := L ^ 2) hH (by nlinarith) <| by
    have := Nat.pos_of_ne_zero hH.finiteIndex.1
    grw [Subgroup.index_inf_le, Nat.cast_mul, log_mul (mod_cast (h.mono le₁).finiteIndex.1)
      (mod_cast (h.mono le₂).finiteIndex.1)]
    nlinarith
  have size : a * L ^ 2 ≤ L ^ m := by grw [natCast_le_pow two a, ← pow_add]; exact pow (by omega)
  have ramified (p hp) := c₂ p (hH.ramified_subset hH.ker.ge hp)
  obtain ⟨w, near⟩ := step (marking.isTameMarking (liftFrob (F := fieldOf (H₁ ⊓ H₂)) Ω 0))
  obtain ⟨w', near'⟩ := step (marking'.isTameMarking (liftFrob (F := fieldOf (H₁ ⊓ H₂)) Ω 0))
  refine (profile (fibres _ hH.normal hH.isOpen _ c₁ (fun p hp => (ramified p hp).le) c₃).2 (c₁.trans size) size
    (fun p hp => (ramified p hp).trans_le size) hb (near.hasSize hb le_rfl) (near'.hasSize hb le_rfl)).of_near
    (16 * L * (L ^ (a + 10))⁻¹) (by positivity) (by rw [← pow_mul]; exact pow he) ?_ fun y hy p mem => ?_
  · grw [← pow hm, ← pow (Nat.le_add_left 10 a)]
    field_simp
    nlinarith [pow_le_pow_left₀ zero_le_two two 7]
  have large (p) (hp : p ∈ bad) : p < exp y :=
    (c₂ p hp).trans_le (size.trans ((pow ((Nat.le_mul_of_pos_right m he₀).trans he)).trans hy))
  obtain ⟨hp, inside⟩ := (mem_window_iff_log (exp_pos y)).1 mem
  have good : p ∉ bad := fun m => (large p m).not_ge (mem_window.1 mem).2.1
  have bound := abs_meanPairing_sub_le (V.galoisIn Ω (fieldOf (H₁ ⊓ H₂))) hp (hH.notMem_ramified good)
    (δ := b * exp y / p) (by have := hp.pos; positivity) (fun κ => near'.norm_le' _ inside κ⁻¹)
    (norm_eta_windowMarking_le (V.galoisIn Ω _) hb (exp_pos y) near.norm_le)
    (dist_eta_windowMarking_le _ hb (exp_pos y) near.dist_le) fun κ => near'.dist_le _ inside κ⁻¹
  rw [log_exp] at inside bound
  rw [h.localTerm_eq (le_inf le₁ le₂) (fun k hk => invariant₁ k hk.1) (fun k hk => invariant₂ k hk.2 _) hb (exp_pos y)
    large hp good, log_exp, abs_sub_comm, show windowMarking w' (y - log p) = fun κ => w' (log p - y) κ⁻¹ from
      funext fun κ => by rw [windowMarking, neg_sub, if_pos inside]]
  exact bound.trans (le_of_eq (by ring))

end FontaineMazurTheory.Boxes
