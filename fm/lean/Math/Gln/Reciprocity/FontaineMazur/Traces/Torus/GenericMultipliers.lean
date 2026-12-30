import Gln.Reciprocity.FontaineMazur.Traces.Torus.TorusSubgroups
import Gln.Reciprocity.FontaineMazur.Traces.Torus.BoundedSpan

noncomputable section

open Finset Real Filter PadicInt
open scoped BigOperators

namespace FontaineMazurTheory.Traces

structure Multipliers (ℓ : ℕ) [Fact ℓ.Prime] where
  m : ℕ
  pos : 0 < m
  val : Fin m → ℤ_[ℓ]

variable {ℓ n k t : ℕ} [hℓ : Fact ℓ.Prime] {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℤ_[ℓ]}
  {B L : ℝ}

instance (ξ : Multipliers ℓ) : NeZero ξ.m := ⟨ξ.pos.ne'⟩

def Multipliers.IsGeneric (ξ : Multipliers ℓ) (P : Set ℤ_[ℓ]) (t : ℕ) : Prop :=
  ∀ ψ : Fin ξ.m → ℤ_[ℓ], (∀ i, ψ i ∈ P) → (ℓ : ℤ_[ℓ]) ^ t ∣ ∑ i, ξ.val i * ψ i → ψ = 0

variable (ℓ) in
def generic : Filter (Multipliers ℓ) := ⨅ s : ℕ × Finset (Finset ℤ_[ℓ]),
  𝓟 {ξ | s.1 ≤ ξ.m ∧ ∀ P ∈ s.2, ∀ t, (2 * #P) ^ ξ.m ≤ ℓ ^ t → ξ.IsGeneric P t}

namespace Torus

theorem log_seven_le : log 7 ≤ 2 := by
  rw [log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  nlinarith [exp_one_gt_d9]

theorem log_le_two {x : ℝ} (pos : 0 < x) (le : x ≤ 7) : log x ≤ 2 :=
  (log_le_log pos le).trans log_seven_le

theorem inv_le_norm_natCast (a : ℕ) : (a : ℝ)⁻¹ ≤ ‖(a : ℤ_[ℓ])‖ := by
  rcases a.eq_zero_or_pos with rfl | pos
  · simp
  have e := norm_eq_zpow_neg_valuation (x := (a : ℤ_[ℓ])) (mod_cast pos.ne')
  have dvd := (norm_int_le_pow_iff_dvd (p := ℓ) (k := a)).1 (by simpa only [Int.cast_natCast] using e.le)
  rw [e, zpow_neg, zpow_natCast]
  exact inv_anti₀ (pow_pos (mod_cast hℓ.out.pos) _) (mod_cast Nat.le_of_dvd pos (mod_cast dvd))

theorem exists_subgroup {m : ℕ} (ψ : Fin m → ℤ_[ℓ]) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ H : AddSubgroup (Fin m → ℤ_[ℓ]), (∀ ξ, ‖∑ i, ξ i * ψ i‖ ≤ ε → ξ ∈ H) ∧
      ∀ i, (H.index : ℝ)⁻¹ * ‖ψ i‖ ≤ ε := by
  let H : AddSubgroup (Fin m → ℤ_[ℓ]) :=
    { carrier := {ξ | ‖∑ i, ξ i * ψ i‖ ≤ ε}
      zero_mem' := by simpa
      add_mem' := fun ha hb => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, sum_add_distrib]
        exact (PadicInt.nonarchimedean _ _).trans (max_le ha hb)
      neg_mem' := fun h => by simpa using h }
  refine ⟨H, fun _ h => h, fun i => ?_⟩
  have : ‖∑ j, (H.index • Pi.single i 1 : Fin m → ℤ_[ℓ]) j * ψ j‖ ≤ ε := H.nsmul_index_mem _
  refine (mul_le_mul_of_nonneg_right (inv_le_norm_natCast (ℓ := ℓ) _) (norm_nonneg _)).trans ?_
  simpa [Pi.single_apply] using this

theorem exists_generic (m₀ : ℕ) (s : Finset (Finset ℤ_[ℓ])) :
    ∃ ξ : Multipliers ℓ, m₀ ≤ ξ.m ∧ ∀ P ∈ s, ∀ t, (2 * #P) ^ ξ.m ≤ ℓ ^ t → ξ.IsGeneric P t := by
  classical
  obtain ⟨m, large, hm⟩ := ((eventually_gt_atTop m₀).and ((tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_gt_atTop (∑ P ∈ s, ∑ a ∈ P, ‖a‖⁻¹))).exists
  choose H mem index using fun x : (_ : Finset ℤ_[ℓ]) × (Fin m → ℤ_[ℓ]) =>
    exists_subgroup x.2 (ε := ((2 * #x.1) ^ m)⁻¹) (by positivity)
  by_contra! none
  have cover := AddSubgroup.one_le_sum_inv_index_of_leftCoset_cover (H := H) (g := fun _ => 0)
    (s := s.sigma fun P => (Fintype.piFinset fun _ : Fin m => P).erase 0) <| by
      refine Set.eq_univ_of_forall fun ξ => ?_
      obtain ⟨P, hP, t, le, not⟩ := none ⟨m, by omega, ξ⟩ large.le
      simp only [Multipliers.IsGeneric, not_forall] at not
      obtain ⟨ψ, hψ, dvd, ne⟩ := not
      refine Set.mem_iUnion₂.2 ⟨⟨P, ψ⟩, mem_sigma.2 ⟨hP, mem_erase.2 ⟨ne, Fintype.mem_piFinset.2 hψ⟩⟩,
        ξ, mem _ _ ?_, zero_add _⟩
      refine ((norm_le_pow_iff_mem_span_pow _ t).2 (Ideal.mem_span_singleton.2 dvd)).trans ?_
      have : 0 < #P := card_pos.2 ⟨_, hψ ⟨0, by omega⟩⟩
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) (mod_cast le)
  replace cover := (Rat.cast_le (K := ℝ)).2 cover
  push_cast at cover
  refine cover.not_gt (lt_of_le_of_lt ?_ ((div_lt_one (by positivity)).2 hm))
  rw [sum_sigma, sum_div]
  refine sum_le_sum fun P _ => ?_
  calc _ ≤ ∑ ψ ∈ (Fintype.piFinset fun _ : Fin m => P).erase 0,
        ((2 * #P : ℝ) ^ m)⁻¹ * ∑ a ∈ P, ‖a‖⁻¹ := sum_le_sum fun ψ hψ => by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_mem_erase hψ)
        refine ((le_mul_inv_iff₀ (norm_pos_iff.2 hi)).2 (index ⟨P, ψ⟩ i)).trans ?_
        exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun a : ℤ_[ℓ] => ‖a‖⁻¹)
          (fun _ _ => by positivity) (Fintype.mem_piFinset.1 (mem_of_mem_erase hψ) i)) (by positivity)
    _ ≤ ∑ ψ ∈ Fintype.piFinset fun _ : Fin m => P, ((2 * #P : ℝ) ^ m)⁻¹ * ∑ a ∈ P, ‖a‖⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = (#P : ℝ) ^ m / (#P : ℝ) ^ m * ((∑ a ∈ P, ‖a‖⁻¹) / 2 ^ m) := by
        rw [sum_const, Fintype.card_piFinset_const, nsmul_eq_mul, mul_pow, _root_.mul_inv]; push_cast; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_self_le_one _)

theorem expect_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := expect_product univ univ f

theorem expect_norm_sum_le {ι : Type*} [Fintype ι] {c : κ → ℤ} (hc : ∀ k, |(c k : ℝ)| ≤ L)
    (x : κ → ι → UnitAddCircle) :
    𝔼 i, ‖∑ k, c k • x k i‖ ≤ Fintype.card κ * L * 𝔼 k, 𝔼 i, ‖x k i‖ := by
  rw [mul_right_comm, Fintype.card_mul_expect, ← expect_sum_comm, expect_mul]
  refine expect_le_expect fun i _ => ?_
  rw [mul_comm, mul_sum]
  exact norm_sum_le_of_le _ fun k _ =>
    (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _))

end Torus

open Torus

instance : (generic ℓ).NeBot := by
  classical
  refine iInf_neBot_of_directed' (Antitone.directed_ge fun s s' le => principal_mono.2 ?_)
    fun s => principal_neBot_iff.2 (exists_generic s.1 s.2)
  exact fun ξ h => ⟨le.1.trans h.1, fun P hP => h.2 P (le.2 hP)⟩

namespace Multipliers

variable (ℓ) in
theorem eventually_le (C : ℝ) : ∀ᶠ ξ in generic ℓ, C ≤ ξ.m :=
  mem_iInf_of_mem (⌈C⌉₊, ∅) fun _ h => Nat.ceil_le.1 h.1

variable (ℓ) in
theorem tendsto_m : Tendsto (fun ξ : Multipliers ℓ => (ξ.m : ℝ)) (generic ℓ) atTop :=
  tendsto_atTop.2 (eventually_le ℓ)

theorem IsGeneric.mono {ξ : Multipliers ℓ} {P P' : Set ℤ_[ℓ]} (h : ξ.IsGeneric P t) (sub : P' ⊆ P) :
    ξ.IsGeneric P' t := fun ψ mem => h ψ fun i => sub (mem i)

theorem eventually_isGeneric (μ : κ → ℤ_[ℓ]) (hB : 1 ≤ B) : ∀ᶠ ξ in generic ℓ, ∀ t : ℕ,
    Fintype.card κ * ξ.m * (log B + 2) ≤ t * log ℓ → ξ.IsGeneric (boundedSpan μ B) t := by
  cases isEmpty_or_nonempty κ
  · exact .of_forall fun ξ t _ ψ mem _ => funext fun i => by simpa [boundedSpan] using mem i
  obtain ⟨P, sub, card⟩ := exists_finset_boundedSpan μ hB
  refine mem_iInf_of_mem (0, {P}) fun ξ h t le => (h.2 P (mem_singleton_self P) t ?_).mono sub
  have pos : (0 : ℝ) < ℓ := mod_cast hℓ.out.pos
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  calc _ ≤ (2 ^ Fintype.card κ * (3 * B) ^ Fintype.card κ) ^ ξ.m := by
        gcongr; exact le_self_pow₀ one_le_two Fintype.card_ne_zero
    _ ≤ _ := by
        rw [← mul_pow, ← pow_mul, ← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow,
          ← mul_assoc, log_mul (by positivity) (by positivity), add_comm, Nat.cast_mul]
        refine le_trans ?_ le
        gcongr
        exact log_le_two (by norm_num) (by norm_num)

variable (ξ : Multipliers ℓ)

def point : ZMod (ℓ ^ n) →+ Fin ξ.m → UnitAddCircle :=
  .mk' (fun u i => ZMod.toAddCircle (toZModPow n (ξ.val i) * u)) fun _ _ => by ext; simp [mul_add]

theorem point_apply (u : ZMod (ℓ ^ n)) (i) :
    ξ.point u i = ZMod.toAddCircle (toZModPow n (ξ.val i) * u) := rfl

def length (μ : κ → ℤ_[ℓ]) : AddGroupSeminorm (ZMod (ℓ ^ n)) where
  toFun u := 𝔼 k, 𝔼 i, ‖ξ.point (toZModPow n (μ k) * u) i‖
  map_zero' := by simp
  add_le' u v := by
    simp only [← expect_add_distrib, mul_add, map_add, Pi.add_apply]
    exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => norm_add_le (E := UnitAddCircle) _ _
  neg' := by simp

theorem length_apply (μ : κ → ℤ_[ℓ]) (u : ZMod (ℓ ^ n)) :
    ξ.length μ u = 𝔼 k, 𝔼 i, ‖ξ.point (toZModPow n (μ k) * u) i‖ := rfl

theorem length_mul (μ : κ → ℤ_[ℓ]) (a : ℤ_[ℓ]) (u : ZMod (ℓ ^ n)) :
    ξ.length μ (toZModPow n a * u) = ξ.length (fun k => μ k * a) u := by
  simp only [length_apply, map_mul, mul_assoc]

theorem point_sum (c : κ → ℤ) (μ : κ → ℤ_[ℓ]) (u : ZMod (ℓ ^ n)) (i) :
    ξ.point (toZModPow n (∑ k, c k • μ k) * u) i = ∑ k, c k • ξ.point (toZModPow n (μ k) * u) i := by
  simp only [map_sum, map_zsmul, sum_mul, smul_mul_assoc, Finset.sum_apply, Pi.smul_apply]

theorem length_le_of_mem {ν : κ' → ℤ_[ℓ]} (hL : 0 ≤ L) (h : ∀ j, ν j ∈ boundedSpan μ L)
    (u : ZMod (ℓ ^ n)) : ξ.length ν u ≤ Fintype.card κ * L * ξ.length μ u := by
  cases isEmpty_or_nonempty κ'
  · rw [length_apply, univ_eq_empty, expect_empty]
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  rw [length_apply, length_apply]
  refine expect_le univ_nonempty fun j _ => ?_
  obtain ⟨c, e, hc⟩ := h j
  simp only [e, point_sum]
  exact expect_norm_sum_le hc _

def points (μ : κ → ℤ_[ℓ]) (T : Ideal (ZMod (ℓ ^ n))) : T →+ κ × Fin ξ.m → UnitAddCircle :=
  .mk' (fun u x => ξ.point (toZModPow n (μ x.1) * u.1) x.2) fun _ _ => by ext; simp [mul_add]

variable {ξ} {T : Ideal (ZMod (ℓ ^ n))} (h : ξ.IsGeneric (boundedSpan μ B) (n - k))
  (indep : IndependentUpTo μ B) (mem : (ℓ : ZMod (ℓ ^ n)) ^ k ∈ T)

include h indep mem

theorem IsGeneric.fills : Fills (ξ.points μ T) B := by
  intro c hc zero
  have := h (fun i => ∑ j, c (j, i) • μ j) (fun i => ⟨_, rfl, fun _ => hc _⟩) <| by
    rcases le_total n k with le | le
    · simp [Nat.sub_eq_zero_of_le le]
    rw [← mul_dvd_mul_iff_right (pow_ne_zero k (Nat.cast_ne_zero.2 hℓ.out.ne_zero)), ← pow_add,
      Nat.sub_add_cancel le, ← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker,
      ← ZMod.toAddCircle_eq_zero, ← zero ⟨_, mem⟩, Fintype.sum_prod_type_right, sum_mul, map_sum,
      map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, map_mul, ← point_apply, map_mul, point_sum, map_pow, map_natCast]
    rfl
  ext ⟨j, i⟩
  exact congrFun (indep _ (fun _ => hc _) (congrFun this i)) j

theorem IsGeneric.exists_near (hB : 0 < B) (x : κ → Fin ξ.m → UnitAddCircle) :
    ∃ z ∈ T, 𝔼 j, 𝔼 i, ‖ξ.point (toZModPow n (μ j) * z) i - x j i‖ ≤ 1 / B := by
  obtain ⟨z, hz⟩ := (h.fills indep mem).exists_near hB fun a => x a.1 a.2
  rw [expect_prod] at hz
  exact ⟨z, z.2, hz⟩

theorem IsGeneric.log_ncard_le (hB : 0 < B) {x : ℝ} (hx : 0 ≤ x) {K : Set (ZMod (ℓ ^ n))}
    (hK : ∀ z ∈ K, z ∈ T ∧ ξ.length μ z ≤ x / B) :
    log K.ncard ≤ log (Nat.card T) + Fintype.card κ * ξ.m * (2 + log (x + 1) - log B) := by
  have le := (h.fills indep mem).ncard_near_le hB (div_nonneg hx hB.le) 0
  simp only [Pi.zero_apply, sub_zero, expect_prod] at le
  change ({z : T | ξ.length μ z.1 ≤ x / B}.ncard : ℝ) ≤ _ at le
  have pos : 0 < {z : T | ξ.length μ z.1 ≤ x / B}.ncard :=
    (Set.ncard_pos).2 ⟨0, by simpa using div_nonneg hx hB.le⟩
  have sub : K.ncard ≤ {z : T | ξ.length μ z.1 ≤ x / B}.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard fun z hz => ⟨⟨z, (hK z hz).1⟩, (hK z hz).2, rfl⟩
  refine le_trans ?_ ((log_le_log (mod_cast pos) le).trans ?_)
  · rcases K.ncard.eq_zero_or_pos with e | e
    · simpa only [e, Nat.cast_zero, log_zero] using log_natCast_nonneg _
    · exact log_le_log (mod_cast e) (mod_cast sub)
  rw [log_mul (mod_cast Nat.card_pos.ne') (by positivity), log_pow, ← add_div,
    log_mul (by positivity) (by positivity), log_div (by positivity) hB.ne', Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, add_sub_assoc]
  gcongr
  exact log_le_two (by norm_num) (by norm_num)

end Multipliers

end FontaineMazurTheory.Traces
