import Gln.Reciprocity.FontaineMazur.Traces.Torus.DigitSet
import Gln.Reciprocity.FontaineMazur.Traces.Torus.Characters
import Gln.Reciprocity.FontaineMazur.Traces.Poles.RandomSeeds

noncomputable section

open Finset Real Filter PadicInt
open scoped BigOperators

namespace FontaineMazurTheory.Traces.Poles

theorem exists_torsion_character {M : Type} [AddCommGroup M] (O : AddSubgroup M) (a : M) :
    ∃ ω : M →+ UnitAddCircle, (∀ b ∈ O, ω b = 0) ∧ (∀ b, IsOfFinAddOrder (ω b)) ∧ (ω a = 0 → a ∈ O) := by
  by_cases ha : a ∈ O
  · exact ⟨0, by simp, by simp, fun _ => ha⟩
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff a).1 ha)
  let j : AddCircle (1 : ℚ) →+ UnitAddCircle := QuotientAddGroup.map _ _
    (Rat.castHom ℝ).toAddMonoidHom (AddSubgroup.zmultiples_le.2 (by simp))
  have hj (q : ℚ) : j q = ((q : ℝ) : UnitAddCircle) := rfl
  have torsion (x) : IsOfFinAddOrder (j x) := by
    induction x using QuotientAddGroup.induction_on with | H q =>
    exact hj q ▸ AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.2 ⟨q, by simp⟩
  have injective (x) (h : j x = 0) : x = 0 := by
    induction x using QuotientAddGroup.induction_on with | H q =>
    rw [hj, AddCircle.coe_eq_zero_iff] at h
    refine (AddCircle.coe_eq_zero_iff _).2 (h.imp fun n hn => ?_)
    rw [zsmul_one] at hn ⊢
    exact_mod_cast hn
  refine ⟨(j.comp c).comp (QuotientAddGroup.mk' O), fun b hb => ?_, fun b => torsion _,
    fun h => (hc (injective _ h)).elim⟩
  rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff b).2 hb, map_zero]

theorem exists_finite_values {M κ : Type} [AddCommGroup M] [Fintype κ] (O : AddSubgroup M) (b : κ → M)
    (B : ℝ) : ∃ T : AddSubgroup (κ → UnitAddCircle), Finite T ∧
      (∀ x : T, ∃ ω : M →+ UnitAddCircle, (∀ o ∈ O, ω o = 0) ∧ ∀ j, ω (b j) = x.1 j) ∧
      ∀ c : κ → ℤ, (∀ j, |(c j : ℝ)| ≤ B) → (∀ x : T, ∑ j, c j • x.1 j = 0) → ∑ j, c j • b j ∈ O := by
  classical
  choose ω zero torsion detects using exists_torsion_character O
  obtain ⟨P, hP, -⟩ := exists_finset_boundedSpan b (le_max_right B 1)
  let s : Finset (κ → UnitAddCircle) := P.image fun a j => ω a (b j)
  refine ⟨.closure s, AddCommGroup.finite_of_fg_torsion _ fun x => ?_, fun ⟨x, hx⟩ => ?_,
    fun c hc h => detects _ ?_⟩
  · have : AddSubgroup.closure s ≤ AddCommGroup.torsion (κ → UnitAddCircle) :=
      (AddSubgroup.closure_le _).2 (forall_mem_image.2 fun a _ => IsOfFinAddOrder.pi fun j => torsion ..)
    exact AddSubmonoid.isOfFinAddOrder_coe.1 (this x.2)
  · change ∃ ω : M →+ UnitAddCircle, (∀ o ∈ O, ω o = 0) ∧ ∀ j, ω (b j) = x j
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact ⟨ω a, zero a, fun _ => rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, f₀, hf⟩ := hx
      obtain ⟨g, g₀, hg⟩ := hy
      exact ⟨f + g, by simp +contextual [f₀, g₀, hf, hg]⟩
    | neg x _ hx =>
      obtain ⟨f, f₀, hf⟩ := hx
      exact ⟨-f, by simp +contextual [f₀, hf]⟩
  · simpa using h ⟨_, AddSubgroup.subset_closure
      (mem_image_of_mem _ (hP ⟨c, rfl, fun j => (hc j).trans (le_max_left ..)⟩))⟩

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {B Λ : ℝ}

theorem ncard_sum_near_le (T : ι → AddSubgroup (κ → UnitAddCircle)) [∀ p, Finite (T p)] (t : Finset ι)
    (hB : 0 < B) (detects : ∀ c : κ → ℤ, (∀ j, |(c j : ℝ)| ≤ B) →
      (∀ p ∈ t, ∀ x : T p, ∑ j, c j • x.1 j = 0) → c = 0)
    {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (y : κ → Fin m → UnitAddCircle) :
    ({x : ∀ p, Fin m → T p | 𝔼 j, 𝔼 i, ‖∑ p ∈ t, (x p i).1 j - y j i‖ ≤ ρ}.ncard : ℝ) ≤
      Nat.card (∀ p, Fin m → T p) * (6 * (ρ + 1 / B)) ^ (Fintype.card κ * m) := by
  let f : (∀ p, Fin m → T p) →+ κ × Fin m → UnitAddCircle :=
    .mk' (fun x y => ∑ p ∈ t, (x p y.2).1 y.1) fun _ _ => by ext; simp [sum_add_distrib]
  have fills : Fills f B := fun c hc h => funext fun ⟨j, i⟩ => by
    refine congrFun (detects (fun j => c (j, i)) (fun _ => hc _) fun p hp x => ?_) j
    have single (X y) : f (Pi.single p X) y = (X y.2).1 y.1 :=
      (sum_eq_single_of_mem p hp fun q _ ne => by simp [ne]).trans (by simp)
    rw [← h (Pi.single p (Pi.single i x)), Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_eq_single i fun i' ne => by simp [single, ne]]
    simp [single]
  have := fills.ncard_near_le hB hρ fun z => y z.1 z.2
  simp only [Torus.expect_prod, Fintype.card_prod, Fintype.card_fin] at this
  exact this

variable {ℓ : ℕ} [Fact ℓ.Prime] [Nonempty ι] [Nonempty κ] {μ : κ → ℤ_[ℓ]} {A : Set ℚ_[ℓ]}

theorem eventually_exists_shifts (a : ι → ℤ_[ℓ]) (O : ι → AddSubgroup ℤ_[ℓ]) (small : IsSmall Λ A)
    (hΛ : 1 ≤ Λ) (logB : log B ≤ Λ) (mem : ∀ p j, ↑(a p * μ j) ∈ A)
    (cancels : ∀ t : Finset ι, Fintype.card ι < 2 * #t → ∀ c : κ → ℤ, (∀ j, |(c j : ℝ)| ≤ B) →
      (∀ p ∈ t, a p * ∑ j, c j • μ j ∈ O p) → c = 0) :
    ∀ᶠ ξ in generic ℓ, ∀ (n : ℕ) (S : Digits ℓ n), 8 * Λ ^ 2 * ξ.m ≤ n → S.IsShort ξ μ B →
      ∀ (Seed : Type) [Fintype Seed] [Nonempty Seed],
      2 * S.logCardTops ≤ Fintype.card ι * log (Fintype.card Seed) → ∃ u : ι → Seed → ZMod (ℓ ^ n),
        (∀ p s b, (∀ j, ↑(b * μ j) ∈ A) → (∀ j, b * μ j ∈ O p) →
          ξ.length μ (toZModPow n b * u p s) ≤ 1 / B) ∧
        collision (fun s : ι → Seed => ∑ p, S.top (toZModPow n (a p) * u p (s p))) ≤
          exp (22 * (Fintype.card ι * (Fintype.card κ * ξ.m)) - S.logCardTops) := by
  filter_upwards [small.eventually_exists_near hΛ] with ξ near n S hn short Seed _ _ large
  have hB := short.pos
  let coe : ℤ_[ℓ] →+ ℚ_[ℓ] := PadicInt.Coe.ringHom.toAddMonoidHom
  choose T finite character detects using fun p =>
    exists_finite_values ((O p).map coe) (fun j => coe (a p * μ j)) B
  choose ω zero value using character
  choose u hu using fun p (x : Fin ξ.m → T p) => near n hn fun i => ω p (x i)
  replace hu (p x b) (hb : ∀ j, ↑(b * μ j) ∈ A) : 𝔼 j, 𝔼 i,
      ‖ξ.point (toZModPow n (μ j) * (toZModPow n b * u p x)) i - ω p (x i) (coe (b * μ j))‖ ≤ 1 / B := by
    refine expect_le univ_nonempty fun j _ => ?_
    rw [mul_left_comm, ← mul_assoc, ← map_mul]
    exact (hu p x _ (hb j)).trans (by grw [← logB, exp_neg, exp_log hB, one_div])
  let z (p x) := S.top (toZModPow n (a p) * u p x)
  have top (p x) : 𝔼 j, 𝔼 i, ‖(x i).1 j - ξ.point (toZModPow n (μ j) * z p x) i‖ ≤ 1 / B + 1 / B := by
    refine le_trans ?_ (add_le_add (short.length_low_le (toZModPow n (a p) * u p x)) (hu p x _ (mem p)))
    simp only [ξ.length_apply, ← expect_add_distrib]
    refine expect_le_expect fun j _ => expect_le_expect fun i _ => le_of_eq_of_le ?_ (norm_sub_le ..)
    simp only [z, Digits.top, mul_sub, map_sub, Pi.sub_apply, value]
    congr 1
    abel
  let := fun p => Fintype.ofFinite (T p)
  let := Classical.decEq Seed
  set N := (Fintype.card ι : ℝ) with hN
  obtain ⟨seed, rare⟩ := exists_seeds Seed z
      (q := (6 * (N * (1 / B + 1 / B) + 1 / B)) ^ (Fintype.card κ * ξ.m)) (by positivity) large
      fun t ht g => by
    refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_)) (ncard_sum_near_le T t hB
      (fun c hc h => cancels t ht c hc fun p hp => ?_) (by positivity)
      fun j => ξ.point (toZModPow n (μ j) * g))
    · rintro x rfl
      simp only [Set.mem_setOf_eq, mul_sum, map_sum, Finset.sum_apply, ← sum_sub_distrib]
      refine (expect_le_expect fun j _ => expect_le_expect fun i _ => norm_sum_le _ _).trans ?_
      simp only [expect_sum_comm]
      refine (sum_le_sum fun p _ => top p (x p)).trans ?_
      grw [sum_const, nsmul_eq_mul, card_le_univ]
    · refine (AddSubgroup.mem_map_iff_mem (f := coe) Subtype.val_injective).1 ?_
      simpa only [mul_sum, mul_smul_comm, map_sum, map_zsmul] using detects p c hc (h p hp)
  refine ⟨fun p s => u p (seed p s), fun p s b hb regular => ?_, rare.trans ?_⟩
  · have vanish (j x) := zero p x _ (AddSubgroup.mem_map_of_mem coe (regular j))
    simpa only [vanish, sub_zero, ξ.length_apply] using hu p (seed p s) b hb
  have one_le : 1 ≤ N := Nat.one_le_cast.2 Fintype.card_pos
  have tops := short.logCardTops_le
  set d := (Fintype.card κ * ξ.m : ℝ) with hd
  have one_le' : 1 ≤ d := one_le_mul_of_one_le_of_one_le (mod_cast Fintype.card_pos) (mod_cast ξ.pos)
  have two : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have base : 6 * (N * (1 / B + 1 / B) + 1 / B) ≤ exp (18 * N - log B) := by
    rw [exp_sub, exp_log hB]
    field_simp
    linarith [add_one_le_exp (N * 18)]
  calc _ ≤ exp (18 * N - log B) ^ (Fintype.card κ * ξ.m) + exp (-S.logCardTops) * exp 1 ^ Fintype.card ι := by
        gcongr
    _ ≤ exp (21 * (N * d) - S.logCardTops) + exp (21 * (N * d) - S.logCardTops) := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, Nat.cast_mul, ← hd, ← hN]
        gcongr exp ?_ + exp ?_ <;> nlinarith
    _ ≤ _ := by
        grw [← two_mul, two, ← exp_add]
        exact exp_le_exp.2 (by nlinarith)

end FontaineMazurTheory.Traces.Poles
