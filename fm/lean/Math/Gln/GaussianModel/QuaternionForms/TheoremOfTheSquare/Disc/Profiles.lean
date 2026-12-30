import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.Disc.PowersOfEquations
import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.CommutingEquations.Hartogs

noncomputable section
namespace QuaternionForms.Square
open Finset
open scoped ENNReal

variable {F D R G G' : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {Δ : Disc S}
  [CommMonoid R] [Stage R] [Group G] [Fintype G] {P : G → Profile D} {κ r : ℝ} {B K m n t : ℕ}

structure System (P : G → Profile D) (m : ℕ) : Prop where
  comp_sum {A B C : Finset G} : (∀ a ∈ A, ∀ b ∈ B, a * b ∈ C) → Comp (∑ σ ∈ A, P σ) (∑ σ ∈ B, P σ) (∑ σ ∈ C, P σ)
  adj (σ) : (P σ).adj = P σ⁻¹
  mass (σ) : (P σ).mass = m
  inside (σ) {a b : ℝ} : a < b → a • P σ ⋐ b • P σ

namespace System
variable (h : System P m)
include h

omit [Fintype G] in
theorem comp {a b c : G} (e : a * b = c) : Comp (P a) (P b) (P c) := by
  have : Comp _ _ _ := h.comp_sum (A := {a}) (B := {b}) (C := {c}) (by simpa)
  rwa [sum_singleton, sum_singleton, sum_singleton] at this

omit [Fintype G] in
theorem adj_sum {A : Finset G} (k : ∀ a, a ∈ A ↔ a⁻¹ ∈ A) : (∑ σ ∈ A, P σ).adj = ∑ σ ∈ A, P σ :=
  (map_sum (⟨⟨Profile.adj, Profile.adj_zero⟩, Profile.adj_add⟩ : Profile D →+ _) P A).trans (sum_equiv (.inv G) k fun σ _ => h.adj σ)

variable {M : Space F R} {f : Edge → G → R} {w : Option (Fin 3) → R} (near : ∀ e σ, M.Near Δ e (f e σ) (P σ) κ) (num : ∀ j, M.Num Δ j (w j) κ)
  {μ : Edge → G → ℝ} (is : ∀ e σ, M.IsEquationOfMass e.fst (f e σ) (μ e σ)) (ew : M.w = w none)
include near num is ew

theorem sides {d : G → ℕ} (hd : ∀ σ ≠ 1, Δ.G (P σ) (.id F) (.id F) ∈ Set.Icc (d σ : ℝ≥0∞) (d σ + 2 : ℕ)) (one : m = 1) (card : Fintype.card G ≤ n)
    (pK : 1 ≤ K) (k : Fine κ (B + (n + 1) * K)) :
    Sides K B ((n + 1) * K) (fun σ ρ => d (ρ⁻¹ * σ)) (f .x) (f .z) (f .u) (f .v) (w none) (w (some 0)) (w (some 1)) := by
  have k' : Fine κ B := k.mono (by simp)
  have sheets (e) : Sheets B (fun σ ρ => d (ρ⁻¹ * σ)) (f e) (w e.snd) := by
    refine ⟨fun σ ρ => ?_, fun {σ ρ} o => ?_⟩
    · obtain rfl | o := eq_or_ne ρ σ
      exacts [.self, Space.bin_near k' (h.comp (by simp)) (hd _ (by simpa [inv_mul_eq_one])).1 (near ..) (near ..) (num _)]
    · exact Space.bin_far k' (T := P (ρ⁻¹ * σ)) (by rw [h.adj]; exact h.comp rfl)
        ((hd _ (by simpa [inv_mul_eq_one] using o.symm)).2.trans (ENNReal.ofReal_natCast _).ge) (by positivity)
        (fun _ _ => by gcongr; norm_num) (near ..) (near ..) (num _)
  have comp : Comp _ _ _ := h.comp_sum (A := univ) (B := univ) (C := univ) (by simp)
  have adj := h.adj_sum (A := univ) (by simp)
  have pos : 0 < (∑ σ, P σ).mass := by rw [Profile.mass_sum]; simp [h.mass, one, Fintype.card_pos]
  have le : K * (∑ σ, P σ).mass + 1 ≤ ((n + 1) * K : ℕ) := by simp [h.mass, one]; norm_cast; nlinarith
  have seq (e) (o : Edge.fst e = 2) (A A' A'' : Finset G) :=
    ew ▸ (Space.seq (.prod (t := A) (is .x)) (.prod (t := A') (is .z)) (o ▸ Space.IsEquationOfMass.prod (t := A'') (is e))).1
  exact ⟨sheets .x, sheets .z, sheets .u, sheets .v, seq .u rfl, seq .v rfl,
    fun o => (Space.tri k' (h.comp rfl) (by rw [h.adj]; exact h.comp (mul_inv_eq_of_eq_mul o.symm))).1 (near ..) (near ..) (near ..) (near ..),
    fun _ => (Space.origin k comp adj pos (.prod (near .x) _) (num _) (num _) le (by omega)).1,
    fun _ => (Space.origin k comp adj pos (.prod (near .z) _) (num _) (num _) le (by omega)).1,
    Space.origin_sub k' comp adj pos (.prod (near .x) _) (num _) (num _) le⟩

theorem witness {d : ℕ} {Q : Profile D} {g : Edge → R} (hr : ∀ σ ≠ 1, Δ.G (P σ) (.id F) (.id F) = .ofReal r) (pole : Δ.G (P 1) (.id F) (.id F) = ∞)
    (hd : r ∈ Set.Icc (d : ℝ) (d + 1)) (big : (m + 4) * t ^ 4 ≤ d) (pm : 0 < m) (ht : 6 ≤ t) (card : t ^ 2 ≤ Fintype.card G)
    (mean : ∑ σ, P σ = (Fintype.card G : ℝ) • Q) (base : ∀ e, M.Near Δ e (g e) Q κ) (k : Fine κ (d * t ^ 4))
    (hμ : ∀ e, m ≤ μ e 1) (le : mult (w none) (g .x) (g .z) (g .v) ≤ .ofReal ((κ * m) ^ 3) * len (M.w₀ : F)) : Witness t d (w none) (g .x) (g .z) (g .u) (g .v) := by
  have z := k.pos
  have t₃ : t ≤ t ^ 3 := Nat.le_self_pow (by simp) _
  have t₄ : 6 * t ^ 3 ≤ t ^ 4 := by rw [pow_succ' t 3]; gcongr
  rw [add_mul] at big
  have k' : Fine κ (2 * t ^ 4) := k.mono (by gcongr; omega)
  have low (σ) : .ofReal d ≤ Δ.G (P σ) (.id F) (.id F) := by obtain rfl | o := eq_or_ne σ 1; exacts [by simp [pole], by grw [hr σ o, hd.1]]
  have bin (e σ ρ) : Bin (2 * t ^ 4) (f e σ) (f e ρ) (w e.snd ^ d) :=
    Space.bin_near k' (h.comp (mul_inv_cancel_left ρ σ)) (by simpa using low _) (near ..) (near ..) (num _)
  have origin (e : Edge) {c} (l : c ≤ t ^ 4) : ⟪(w e.fst ^ d) ^ c⟫ ≤ ⟪f e 1 ^ t ^ 4⟫ ⊔ ⟪(w e.snd ^ d) ^ (c - 1)⟫ := by
    rw [← pow_mul, ← pow_mul, Nat.mul_sub_one]
    exact Space.origin_sub k (h.comp (mul_one 1)) (by simp [h.adj]) (by simpa [h.mass]) (near ..) (num _) (num _)
      (by rw [h.mass, mul_comm]; norm_cast; omega) (by gcongr)
  have seq (e) (o : Edge.fst e = 2) (σ ρ) := ew ▸ Space.seq (is .x σ) (is .z 1) (o ▸ is e ρ)
  refine ⟨G, inferInstance, 1, f .x, f .u, f .z 1, f .v 1, card, ⟨⟨bin .x, fun {σ ρ} o => ?_⟩, fun _ => (seq .u rfl ..).1.pow d,
    fun _ => (seq .v rfl ..).1.pow d,
    fun _ => (Space.tri k' (h.comp rfl) (by rw [h.adj]; exact h.comp (by simp))).1 (near ..) (near ..) (near ..) (near ..),
    fun _ => (Space.tri k' (h.comp rfl) (by rw [h.adj]; exact h.comp (by simp))).2 (near ..) (near ..) (near ..) (near ..),
    fun σ a c l => ?_⟩, ?_, ?_⟩
  · refine Space.bin_far k' (T := P (ρ⁻¹ * σ)) (s := d + 1) (by rw [h.adj]; exact h.comp rfl)
      (by grw [hr _ (by simpa [inv_mul_eq_one] using o.symm), hd.2]) (by positivity) (fun a l => ?_) (near ..) (near ..) (num _)
    linarith only [show (2 * a + 1 : ℝ) ≤ d by norm_cast; omega]
  · exact ((bin .u 1 σ).sub a (by omega)).trans (sup_le (by sups) ((origin .z (by omega)).trans (by simp only [Edge.snd]; sups)))
  · have e := (seq .v rfl 1 1).1.mult_pow d 1 1 1
    have cube : t * κ ^ 3 ≤ t + 1 := by
      have p : (6 : ℝ) ≤ t := mod_cast ht
      have q : (12 * t : ℝ) ≤ (2 * t ^ 4 : ℕ) := by norm_cast; omega
      have h₁ := k'.le (x := 2 * t) (by linarith)
      have h₂ := k'.le (x := 2 * t * κ) (by linarith)
      linarith [k'.le (x := 2 * t * κ * κ) (by linarith)]
    have p (e) : 0 ≤ μ e 1 := m.cast_nonneg.trans (hμ e)
    have : t * (κ * m) ^ 3 ≤ (t + 1 : ℕ) * (μ .x 1 * μ .z 1 * μ .v 1) := by
      grw [mul_pow, ← mul_assoc, cube, pow_three', Nat.cast_succ]; gcongr <;> first | exact hμ _ | exact p _ | exact mul_nonneg (p _) (p _)
    replace := ENNReal.ofReal_le_ofReal this
    simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, pow_one] at this e
    grw [le, e, (seq .v rfl 1 1).2, mul_left_comm, ← mul_assoc (t : ℝ≥0∞), this]; exact le_of_eq (by push_cast; ring)
  have key (e : Edge) (a) (l : a ≤ t ^ 4) : ⟪g e ^ a⟫ ≤ ⟪f e 1 ^ (a - 2 * t ^ 3)⟫ ⊔ ⟪(w e.snd ^ d) ^ (t ^ 3 + 1)⟫ := by
    obtain o | o := le_total a (2 * t ^ 3)
    · simp [o]
    rw [← pow_mul]; refine ((base e).btw z a).le ((near e 1).btw z _) ((num _).snd _) ?_
    rw [Nat.cast_mul, mul_rotate (d : ℝ)]
    refine gauss 1 h.inside (fun σ => ⟨P σ, h.comp (one_mul σ), low σ⟩) mean (by norm_cast; omega) (by positivity) (by positivity) ?_
    rw [← add_mul]; refine (k'.le (by norm_cast; omega)).trans_lt ?_
    linarith only [show ((t ^ 3 + 1 : ℕ) + (a - 2 * t ^ 3 : ℕ) + 1 : ℝ) ≤ a by norm_cast; omega]
  have ox := origin .x (c := t ^ 3 + 1) (by omega); have oz := origin .z (c := t ^ 3 + 1) (by omega)
  simp only [List.forall_mem_cons, Edge.fst, Edge.snd] at ox oz ⊢
  refine ⟨?_, ?_, ?_, ?_, by simp⟩ <;> refine fun a l => (key _ a l).trans ?_ <;> simp only [Edge.snd] <;> sups
  exacts [oz.trans (by sups), ox.trans (by sups)]

end System

set_option maxHeartbeats 600000 in
theorem square_system (n S₀ : ℕ) : ∃ n₀ : ℕ, ∀ {F D G G' : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
    {S : Scaling F D} (Δ : Disc S) [Group G] [Fintype G] [Group G'] [Fintype G'] {P : G → Profile D} {P' : G' → Profile D} {A : Finset G} {σ τ : G}
    {d : G → ℕ} {i s : ℕ} {r : ℝ}, System P 1 → System P' #A → Fintype.card G ≤ n → n₀ ≤ Fintype.card G' → n₀ ≤ r →
    (∀ σ ≠ 1, Δ.G (P σ) (.id F) (.id F) ∈ Set.Icc (d σ : ℝ≥0∞) (d σ + 2 : ℕ)) → (∀ σ ≠ 1, Δ.G (P' σ) (.id F) (.id F) = .ofReal r) →
    Δ.G (P' 1) (.id F) (.id F) = ∞ → ∑ σ, P' σ = (Fintype.card G' : ℝ) • ∑ σ ∈ A, P σ → Abelian A τ → Break (fun σ ρ => d (ρ⁻¹ * σ)) A n s → s ≤ S₀ →
    σ ∈ A → i + (2 * n + 5) ≤ d σ → s ≤ ∑ ρ ∈ A, min i (d (σ⁻¹ * ρ)) + ∑ ρ ∈ A, d (τ⁻¹ * ρ) → τ * σ * τ⁻¹ = σ := by
  obtain ⟨t, B, ht, main⟩ := square n S₀
  refine ⟨t ^ 2 + B + (n + 4) * t ^ 4, @fun F D G G' _ _ _ _ _ _ S Δ _ _ _ _ P P' A σ τ d i s r h h' card card' big hd hr pole mean ab br hs hσ hi sum => ?_⟩
  have pr : 0 ≤ r := le_trans (by positivity) big
  replace big := Nat.le_floor big
  obtain ⟨κ, k⟩ := exists_fine (B + (n + 1) * t ^ 4 + ⌊r⌋₊ * t ^ 4 + 1)
  have one (P : Profile D) : (1 : ℝ) • P = P := by ext; simp
  obtain ⟨R, _, _, M, f, w, ew, num, all⟩ := exists_space Δ (P := Sum.elim P P') (Q := fun i => κ • Sum.elim P P' i)
    (by rintro (σ | σ); exacts [by simpa [one] using h.inside σ k.one, by simpa [one] using h'.inside σ k.one]) k.one
  choose near μ mem is using all
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Profile.mass_smul, h.mass, h'.mass, max_eq_left k.pos.le, Nat.cast_one, mul_one] at mem
  have le : mult (w none) (∏ σ ∈ A, f .x (.inl σ)) (∏ σ ∈ A, f .z (.inl σ)) (∏ σ ∈ A, f .v (.inl σ)) ≤ .ofReal ((κ * #A) ^ 3) * len (M.w₀ : F) := by
    have p (e) : 0 ≤ ∑ σ ∈ A, μ e (.inl σ) := sum_nonneg fun σ _ => zero_le_one.trans ((mem e).1 σ).1
    have q (e) : ∑ σ ∈ A, μ e (.inl σ) ≤ κ * #A := (sum_le_card_nsmul _ _ _ fun σ _ => ((mem e).1 σ).2).trans (by simp [mul_comm])
    have z := k.pos; have i (e) := Space.IsEquationOfMass.prod (t := A) fun σ => is e (.inl σ)
    rw [← ew, (Space.seq (i .x) (i .z) (i .v)).2, pow_three']
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul (q .x) (q .z) (p .z) (by positivity)) (q .v) (p .v) (by positivity))) le_rfl
  have ge : len (M.w₀ : F) ≤ mult (w none) (f .x (.inl 1)) (f .z (.inl τ)) (f .v (.inl τ)) := by
    rw [← ew, (Space.seq (is .x (.inl 1)) (is .z (.inl τ)) (is .v (.inl τ))).2]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ((mem _).1 _).1 ((mem _).1 _).1) ((mem _).1 _).1))
  have pos : len (M.w₀ : F) ≠ 0 := by
    obtain ⟨u, -, e, l⟩ := num none
    rw [← ew, M.eq, val, NHom.coe_toAct, up_apply, up_apply, up_apply, PowerSeries.C_injective.eq_iff, PowerSeries.C_injective.eq_iff,
      PowerSeries.C_injective.eq_iff] at e
    rw [e]; exact (lt_of_lt_of_le (by simp) (le_len l.le)).ne'
  have base (e) := Space.Near.prod (fun σ => near e (.inl σ)) A
  have comp : Comp _ _ _ := h.comp_sum (A := A) (B := A) (C := A) fun a p b q => by simpa using ab.mem q ab.one p
  have inv {a} (p : a ∈ A) : a⁻¹ ∈ A := by simpa using ab.mem ab.one p ab.one
  have sides := h.sides (B := B) (K := t ^ 4) (fun e σ => near e (.inl σ)) num (fun e σ => is e (.inl σ)) ew hd rfl card (Nat.one_le_pow _ _ (by omega))
    (k.mono (by omega))
  have witness := h'.witness (fun e σ => near e (.inr σ)) num (fun e σ => is e (.inr σ)) ew hr pole ⟨Nat.floor_le pr, (Nat.lt_floor_add_one r).le⟩ (t := t)
    (by grw [br.card]; omega) (card_pos.2 ⟨σ, hσ⟩) ht (by omega) mean base (k.mono (by omega)) (fun e => ((mem e).2 1).1) le
  have tri := (Space.tri (k.mono (d := t ^ 4) (by rw [add_mul n]; omega)) comp (P' := ∑ σ ∈ A, P σ) (T := ∑ σ ∈ A, P σ)
    (by rw [h.adj_sum fun a => ⟨inv, fun p => by simpa using inv p⟩]; exact comp)).2 (base .v) (base .x) (base .z) (base .u)
  refine main sides ab br hs witness (by omega) tri (pos.bot_lt.trans_le ge).ne' (le.trans (mul_le_mul' ?_ ge)) hσ (i := i) (by simpa using hi) sum
  have z := k.pos
  have four : κ ≤ 4 := by linarith only [(k.mono (Nat.le_add_left 1 _)).le (x := 1) (by simp)]
  calc _ ≤ ENNReal.ofReal ((4 * n) ^ 3 : ℕ) := ENNReal.ofReal_le_ofReal (by push_cast; gcongr; exact br.card)
    _ = _ := by rw [ENNReal.ofReal_natCast]; push_cast; rfl

end QuaternionForms.Square
