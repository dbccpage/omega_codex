import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Order.OrderIsoNat

namespace RamanujanBound.Jacobian

open Module Submodule Filter Pointwise

theorem exists_slack {f : ℕ → ℕ} (pos : ∀ n, 0 < f n) (mono : Monotone f) {n₀ : ℕ} (conc : ∀ n ≥ n₀, f (n + 2) + f n ≤ 2 * f (n + 1)) :
    ∃ C, ∀ β, ∀ N ≥ C, f (N + (β + 1)) < f C + f N + f β := by
  obtain ⟨n₁, h⟩ := WellFoundedLT.antitone_chain_condition (f := fun n => f (n₀ + n + 1) - f (n₀ + n)) <|
    antitone_nat_of_succ_le fun n => by have := conc (n₀ + n) (by omega); simp only [← add_assoc]; grind
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ j, f (n₀ + n₁ + j) = f (n₀ + n₁) + δ * j := by
    refine ⟨f (n₀ + n₁ + 1) - f (n₀ + n₁), fun j => ?_⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have a := h (n₁ + j) (by omega)
      have b := mono (Nat.le_add_right (n₀ + n₁ + j) 1)
      simp only [← add_assoc, mul_add] at a ⊢
      omega
  generalize n₀ + n₁ = m at hδ
  refine ⟨m + (m + 1), fun β N hN => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ N by omega)
  rw [add_assoc m j, hδ, hδ, hδ]
  have := pos m
  rcases le_total β m with l | l
  · nlinarith [Nat.mul_le_mul_left δ l, pos β]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
    nlinarith [hδ i]

variable {F D : Type*} [Field F] [CommRing D] [IsDomain D] [Algebra F D] {V : Submodule F D} {t u : D} {n₀ : ℕ}

theorem finrank_map_mul (W : Submodule F D) (h : t ≠ 0) : finrank F (W.map (LinearMap.mulLeft F t)) = finrank F W :=
  (W.equivMapOfInjective _ (mul_right_injective₀ h)).finrank_eq.symm

structure Pencil (V : Submodule F D) (t u : D) : Prop where
  fg : V.FG
  t_mem : t ∈ V
  u_mem : u ∈ V
  t_ne : t ≠ 0
  u_ne : u ≠ 0
  le : ∃ n, V ^ (n + 1) ≤ span F {t, u} * V ^ n

namespace Pencil

variable (H : Pencil V t u)

include H

theorem riemann : ∃ C, ∀ β, ∀ N ≥ C, finrank F ↥(V ^ (N + (β + 1))) < finrank F ↥(V ^ C) + finrank F ↥(V ^ N) + finrank F ↥(V ^ β) := by
  have (n : ℕ) : FiniteDimensional F ↥(V ^ n) := Module.Finite.iff_fg.2 (H.fg.pow n)
  have step {a} (h : a ∈ V) (n) : (V ^ n).map (LinearMap.mulLeft F a) ≤ V ^ (n + 1) :=
    map_le_iff_le_comap.2 fun b hb => pow_succ' V n ▸ mul_mem_mul h hb
  obtain ⟨n₀, le⟩ := H.le
  refine exists_slack (f := fun n => finrank F ↥(V ^ n)) (n₀ := n₀) (fun n => ?_) (monotone_nat_of_le_succ fun n => ?_) fun n hn => ?_
  · exact finrank_pos_iff_exists_ne_zero.2 ⟨⟨t ^ n, pow_mem_pow V H.t_mem n⟩, by simp [H.t_ne]⟩
  · exact (finrank_map_mul _ H.t_ne).ge.trans (finrank_mono (step H.t_mem n))
  have e := finrank_sup_add_finrank_inf_eq ((V ^ (n + 1)).map (LinearMap.mulLeft F t)) ((V ^ (n + 1)).map (LinearMap.mulLeft F u))
  rw [finrank_map_mul _ H.t_ne, finrank_map_mul _ H.u_ne, ← two_mul] at e
  refine e ▸ add_le_add (finrank_mono ?_) ((finrank_map_mul _ (mul_ne_zero H.t_ne H.u_ne)).ge.trans (finrank_mono ?_))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc V ^ (n₀ + j + 2) = V ^ (n₀ + 1) * V ^ (j + 1) := by ring
      _ ≤ span F {t, u} * V ^ n₀ * V ^ (j + 1) := by gcongr
      _ = span F {t, u} * V ^ (n₀ + j + 1) := by ring
      _ ≤ _ := by
        rw [span_insert, Submodule.sup_mul]
        exact sup_le_sup (fun _ => mem_span_singleton_mul.1) fun _ => mem_span_singleton_mul.1
  · rintro _ ⟨a, h, rfl⟩
    exact ⟨⟨_, step H.u_mem n ⟨a, h, rfl⟩, by simp⟩, _, step H.t_mem n ⟨a, h, rfl⟩, by simp [mul_left_comm]⟩

theorem divide : ∃ C, ∀ β, ∀ b ∈ V ^ (β + 1), b ≠ 0 → ∀ n > β, ∀ a ∈ V ^ n,
    ∃ r ∈ V ^ C, ∃ w ∈ V ^ β, ∃ (q : D) (j : ℕ), (r ≠ 0 ∨ w ≠ 0) ∧ a * r + b * q + t ^ j * w = 0 := by
  have (n : ℕ) : FiniteDimensional F ↥(V ^ n) := Module.Finite.iff_fg.2 (H.fg.pow n)
  obtain ⟨C, hC⟩ := H.riemann
  refine ⟨C, fun β b hb b0 n hn a ha => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hn
  let m {c : D} {i l : ℕ} (h : c ∈ V ^ i) (e : i + l = C + j + (β + 1)) : ↥(V ^ l) →ₗ[F] ↥(V ^ (C + j + (β + 1))) :=
    (LinearMap.mulLeft F c).restrict fun d hd => by rw [← e, pow_add]; exact mul_mem_mul h hd
  let φ := ((m (l := C) ha (by omega)).coprod (m (l := C + j) hb (by omega))).coprod
    (m (l := β) (pow_mem_pow V H.t_mem (C + j + 1)) (by omega))
  obtain ⟨⟨⟨r, q⟩, w⟩, z, ne⟩ := exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by simpa using hC β (C + j) (by omega)))
  have e : a * r + b * q + t ^ (C + j + 1) * w = 0 := congrArg Subtype.val z
  refine ⟨r, r.2, w, w.2, q, _, ?_, e⟩
  contrapose! ne
  simp_all

theorem principal [Finite F] : ∃ γ, ∃ M ∈ V ^ γ, M ≠ 0 ∧ ∀ I : Ideal D, I ≠ ⊤ → (∀ (j : ℕ) (w), t ^ j * w ∈ I → w ∈ I) → u ∈ I.radical →
    ∃ β, ∃ b ∈ V ^ β, b ≠ 0 ∧ b ∈ I ∧ ∀ n ≥ β, ∀ a ∈ V ^ n, a ∈ I → b ∣ M * a := by
  classical
  obtain ⟨C, hC⟩ := H.divide
  have : FiniteDimensional F ↥(V ^ C) := Module.Finite.iff_fg.2 (H.fg.pow C)
  have fin : ((V ^ C : Submodule F D) : Set D).Finite := Module.finite_of_finite F (M := ↥(V ^ C))
  let s := fin.toFinset.erase 0
  refine ⟨C * s.card, ∏ r ∈ s, r, ?_, by simp +contextual [Finset.prod_eq_zero_iff, s], fun I top sat ⟨i, hi⟩ => ?_⟩
  · have : ∀ r ∈ s, r ∈ V ^ C := by simp [s]
    clear_value s
    induction s using Finset.cons_induction with
    | empty => simpa using one_le.1 le_rfl
    | cons r s _ ih =>
      rw [Finset.prod_cons, Finset.card_cons, mul_add, mul_one, add_comm, pow_add]
      exact mul_mem_mul (this r (by simp)) (ih fun r h => this r (by simp [h]))
  have ex : ∃ β, ∃ b ∈ V ^ β, b ≠ 0 ∧ b ∈ I := ⟨i, _, pow_mem_pow V H.u_mem i, pow_ne_zero _ H.u_ne, hi⟩
  obtain ⟨b, hb, b0, bI⟩ := Nat.find_spec ex
  have least := @Nat.find_min _ _ ex
  generalize Nat.find ex = β at hb least
  refine ⟨β, b, hb, b0, bI, fun n hn a ha aI => ?_⟩
  rcases β with _ | β
  · obtain ⟨c, rfl⟩ := mem_one.1 hb
    exact (top (I.eq_top_of_isUnit_mem bI ((IsUnit.mk0 c (by simpa using b0)).map _))).elim
  obtain ⟨r, hr, w, hw, q, j, ne, e⟩ := hC β b hb b0 n hn a ha
  obtain rfl : w = 0 := by_contra fun w0 => least β.lt_succ_self ⟨w, hw, w0, sat j w <|
    (I.add_mem_iff_right (add_mem (I.mul_mem_right r aI) (I.mul_mem_right q bI))).1 (e ▸ I.zero_mem)⟩
  exact Dvd.dvd.trans ⟨-q, by linear_combination e⟩ (mul_dvd_mul_right (Finset.dvd_prod_of_mem (fun r => r) (a := r) (by simpa [s, hr] using ne)) a)

theorem frequently [Finite F] [IsNoetherianRing D] (P : Ideal D) [hP : P.IsPrime] (ht : t ∉ P) (hu : u ∈ P) :
    ∃ γ, ∃ M ∈ V ^ γ, M ≠ 0 ∧ ∃ᶠ β in atTop, ∃ b ∈ V ^ β, b ≠ 0 ∧ ∀ v ∈ V, v ∈ P → ∃ j : ℕ, b ∣ M * v ^ j := by
  obtain ⟨γ, M, hM, M0, h⟩ := H.principal
  refine ⟨γ, M, hM, M0, frequently_atTop.2 fun β₀ => ?_⟩
  let R := Localization.AtPrime P
  let I (n : ℕ) : Ideal D := (IsLocalRing.maximalIdeal R ^ n).comap (algebraMap D R)
  have mem {v} (hv : v ∈ P) (n) : v ^ n ∈ I n := by
    simpa [I] using Ideal.pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff R P v).2 hv) n
  have krull {b : D} (b0 : b ≠ 0) : ∀ᶠ n in atTop, b ∉ I n := by
    obtain ⟨n, hn⟩ : ∃ n, b ∉ I n := by
      by_contra! c
      have := (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top).le (Ideal.mem_iInf.2 c)
      simp [b0] at this
    exact eventually_atTop.2 ⟨n, fun m l c => hn (Ideal.pow_le_pow_right l c)⟩
  have small : ∀ᶠ n in atTop, ∀ β : Fin β₀, ∀ b : ↥(V ^ β.1), b.1 ≠ 0 → b.1 ∉ I n := eventually_all.2 fun β => by
    have : FiniteDimensional F ↥(V ^ β.1) := Module.Finite.iff_fg.2 (H.fg.pow _)
    have := Module.finite_of_finite F (M := ↥(V ^ β.1))
    exact eventually_all.2 fun b => eventually_imp_distrib_left.2 krull
  obtain ⟨n, small, one⟩ := (small.and (krull one_ne_zero)).exists
  obtain ⟨β, b, hb, b0, bI, dvd⟩ := h (I n) ((Ideal.ne_top_iff_one _).2 one) (fun j w c => by
    rw [Ideal.mem_comap, map_mul, map_pow] at c
    exact (Ideal.unit_mul_mem_iff_mem _ (((IsLocalization.AtPrime.isUnit_to_map_iff R P t).2 ht).pow j)).1 c) ⟨n, mem hu n⟩
  exact ⟨β, not_lt.1 fun l => small ⟨β, l⟩ ⟨b, hb⟩ b0 bI, b, hb, b0, fun v hv vP =>
    ⟨β + n, dvd _ (by omega) _ (pow_mem_pow V hv (β + n)) (pow_add v β n ▸ Ideal.mul_mem_left _ _ (mem vP n))⟩⟩

end Pencil

theorem exists_subfield (hF : ∀ u : Fˣ, IsOfFinOrder u) (s : Finset F) : ∃ E : Subfield F, Finite E ∧ ∀ a ∈ s, a ∈ E := by
  have root {a : F} (h : a ≠ 0) : ∃ n, 0 < n ∧ a ^ n = 1 := by
    simpa [Units.ext_iff] using isOfFinOrder_iff_pow_eq_one.1 (hF (.mk0 a h))
  obtain _ | ⟨p, _, _⟩ := CharP.exists' F
  · obtain ⟨n, h, e⟩ := root two_ne_zero
    exact ((Nat.one_lt_two_pow h.ne').ne' (by exact_mod_cast e)).elim
  let _ := ZMod.algebra F p
  have := IntermediateField.finiteDimensional_adjoin (K := ZMod p) (S := (s : Set F)) fun a _ => by
    obtain rfl | a0 := eq_or_ne a 0
    · exact isIntegral_zero
    obtain ⟨n, h, e⟩ := root a0
    exact .of_pow h (e ▸ isIntegral_one)
  exact ⟨(IntermediateField.adjoin (ZMod p) (s : Set F)).toSubfield,
    Module.finite_of_finite (ZMod p) (M := IntermediateField.adjoin (ZMod p) (s : Set F)), fun a h => IntermediateField.subset_adjoin _ _ h⟩

theorem Pencil.frequently' (H : Pencil V t u) (hF : ∀ u : Fˣ, IsOfFinOrder u) [IsNoetherianRing D] (P : Ideal D) [P.IsPrime] (ht : t ∉ P) (hu : u ∈ P)
    {v : D} (hv : v ∈ V) (vP : v ∈ P) :
    ∃ γ, ∃ M ∈ V ^ γ, M ≠ 0 ∧ ∃ᶠ β in atTop, ∃ b ∈ V ^ β, b ≠ 0 ∧ (∃ j : ℕ, b ∣ M * u ^ j) ∧ ∃ j : ℕ, b ∣ M * v ^ j := by
  classical
  obtain ⟨S, hS, tS, uS, vS⟩ : ∃ S : Finset D, span F (S : Set D) = V ∧ t ∈ S ∧ u ∈ S ∧ v ∈ S := by
    obtain ⟨S, hS⟩ := H.fg
    exact ⟨{t, u, v} ∪ S, by rw [Finset.coe_union, span_union, hS]; simp [span_le, Set.insert_subset_iff, H.t_mem, H.u_mem, hv], by simp⟩
  obtain ⟨n, le⟩ := H.le
  have coef : ∀ a ∈ S ^ (n + 1), ∃ c : D → F, ∑ b ∈ {t, u} * S ^ n, c b • b = a := fun a ha => by
    rw [← hS, span_pow, span_pow, span_mul_span] at le
    exact (mem_span_finset.1 (by simpa using le (subset_span (by exact_mod_cast ha)))).imp fun _ h => h.2
  choose! c hc using coef
  obtain ⟨E, _, hE⟩ := exists_subfield hF (.image₂ c (S ^ (n + 1)) ({t, u} * S ^ n))
  have H' : Pencil (span E (S : Set D)) t u := ⟨⟨S, rfl⟩, subset_span tS, subset_span uS, H.t_ne, H.u_ne, n, by
    rw [span_pow, span_pow, span_mul_span, span_le]
    intro a ha
    have ha : a ∈ S ^ (n + 1) := by exact_mod_cast ha
    rw [← hc a ha]
    exact sum_mem fun b hb => smul_mem _ (⟨c a b, hE _ (Finset.mem_image₂_of_mem ha hb)⟩ : E) (subset_span (by simpa using Finset.mem_coe.2 hb))⟩
  have sub {i : ℕ} {b : D} (h : b ∈ span E (S : Set D) ^ i) : b ∈ V ^ i := by
    rw [← hS]
    rw [span_pow] at h ⊢
    exact span_le_restrictScalars E F _ h
  obtain ⟨γ, M, hM, M0, h⟩ := H'.frequently P ht hu
  exact ⟨γ, M, sub hM, M0, h.mono fun β ⟨b, hb, b0, d⟩ => ⟨b, sub hb, b0, d u (subset_span uS) hu, d v (subset_span vS) vP⟩⟩

end RamanujanBound.Jacobian
