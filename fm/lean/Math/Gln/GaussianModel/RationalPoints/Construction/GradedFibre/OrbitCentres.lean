import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.DirectSummands

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset GaussianFoundations.Flag
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {Γ I σ : Type*} [AddCommGroup Γ]

namespace Action
variable (τ : Action α Γ) (a b : Γ) (F G : Flag α)

@[simp] theorem moves_nonneg : 0 ≤ τ.moves a F := d2_nonneg ..
@[simp] theorem moves_zero : τ.moves 0 F = 0 := by simp [moves]
theorem moves_eq_zero : τ.moves a F = 0 ↔ F.map (τ a) = F := d2_eq_zero
@[simp] theorem moves_comp {Γ' : Type*} [AddCommGroup Γ'] (φ : Γ' →+ Γ) (a) : (τ.comp φ).moves a F = τ.moves (φ a) F := rfl

theorem moves_le : τ.moves a F ≤ τ.moves a G + 2 * d2 F G := by
  unfold moves
  linarith [d2_triangle (F.map (τ a)) (G.map (τ a)) F, d2_triangle (G.map (τ a)) G F, τ.d2_map a F G, d2_comm F G]

theorem moves_add (h : b + b = 0) : τ.moves (a + b) F ^ 2 ≤ τ.moves a F ^ 2 + τ.moves b F ^ 2 := by
  have q := quadrilateral (F.map (τ (a + b))) (F.map (τ a)) F (F.map (τ b))
  have e : d2 (F.map (τ a)) (F.map (τ b)) = τ.moves (a + b) F := by rw [← τ.d2_map b, ← map_add, ← map_add, h, add_comm, map_zero, moves]
  have e₁ : d2 (F.map (τ (a + b))) (F.map (τ a)) = τ.moves b F := by rw [map_add, d2_map, moves]
  have e₂ : d2 (F.map (τ b)) (F.map (τ (a + b))) = τ.moves a F := by rw [add_comm, map_add, d2_map, d2_comm, moves]
  rw [e, e₁, e₂, d2_comm F] at q; unfold moves at *; linarith

theorem moves_sum (h : ∀ b : Γ, b + b = 0) (s : Finset I) (a : I → Γ) : τ.moves (∑ i ∈ s, a i) F ^ 2 ≤ ∑ i ∈ s, τ.moves (a i) F ^ 2 :=
  le_sum_of_subadditive (τ.moves · F ^ 2) (by simp) (fun a b => τ.moves_add a b F (h b)) s a

theorem moves_le_mean [Fintype Γ] (h : ∀ b : Γ, b + b = 0) : Fintype.card Γ * τ.moves a F ^ 2 ≤ 2 * ∑ b, τ.moves b F ^ 2 := by
  have := sum_le_sum fun b (_ : b ∈ univ) => τ.moves_add (a + b) b F (h b)
  rw [sum_add_distrib, show ∑ b, τ.moves (a + b) F ^ 2 = _ from Equiv.sum_comp (.addLeft a) (τ.moves · F ^ 2)] at this
  simpa [add_assoc, h, two_mul] using this

end Action

theorem bits_add_self (a : I → ZMod 2) : a + a = 0 := funext fun _ => CharTwo.add_self_eq_zero _

variable [CompleteSpace α] (F F' G G' : Flag α)

def mid : Flag α := (2⁻¹ : ℝ) • (F + G)

theorem mid_comm : mid F G = mid G F := by rw [mid, add_comm, mid]

theorem d2_mid_sq : d2 (mid F F') G ^ 2 + d2 F F' ^ 2 / 4 ≤ (d2 F G ^ 2 + d2 F' G ^ 2) / 2 := by
  simp only [d2_sq, mid]
  rw [pair_smul_left _ _ (by norm_num), Flag.norm_smul _ (by norm_num), mul_pow, Flag.norm_add_sq]
  linarith [le_pair_add_left F F' G]

theorem d2_mid_mid : d2 (mid F G) (mid F' G') ≤ (d2 F F' + d2 G G') / 2 := by
  rw [mid, mid, d2_smul _ _ (by norm_num)]
  have := d2_add_le G G' F'; rw [add_comm G, add_comm G'] at this
  linarith [d2_triangle (F + G) (F' + G) (F' + G'), d2_add_le F F' G]

@[simp] theorem mid_self : mid F F = F := by rw [mid, Flag.add_self, Flag.smul_smul _ (by norm_num) (by norm_num)]; simp

namespace Action
variable (τ : Action α Γ) (a b : Γ)

theorem map_mid : (mid F G).map (τ a) = mid (F.map (τ a)) (G.map (τ a)) := by simp [mid, (τ.isEmb a).map_add]

def halve : Flag α := mid (F.map (τ a)) F

theorem d2_halve : d2 (τ.halve F a) F ≤ τ.moves a F / 2 := by simpa [halve, moves] using d2_mid_mid (F.map (τ a)) F F F

theorem moves_halve_self (h : a + a = 0) : τ.moves a (τ.halve F a) = 0 := by
  rw [moves_eq_zero, halve, map_mid, ← map_add, h, map_zero, mid_comm]

theorem moves_halve (υ : Action α Γ) (h : ∀ X, υ b (τ a X) = τ a (υ b X)) : υ.moves b (τ.halve F a) ≤ υ.moves b F := by
  rw [moves, halve, map_mid, show (F.map (τ a)).map (υ b) = (F.map (υ b)).map (τ a) from Flag.ext fun _ => h _]
  exact (d2_mid_mid ..).trans (by simp [moves])

theorem exists_centre [Fintype Γ] (h : ∀ b : Γ, b + b = 0) :
    ∃ G : Flag α, (∀ a, G.map (τ a) = G) ∧ Fintype.card Γ * d2 G F ^ 2 ≤ ∑ a, τ.moves a F ^ 2 := by
  have (s : Finset Γ) : ∃ G : Flag α, (∀ a ∈ s, τ.moves a G ≤ 0) ∧ ∑ a, d2 (G.map (τ a)) F ^ 2 ≤ ∑ a, τ.moves a F ^ 2 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨F, by simp, le_rfl⟩
    | cons b s _ H =>
      obtain ⟨G, f, l⟩ := H
      refine ⟨τ.halve G b, (forall_mem_cons _ _).2 ⟨(τ.moves_halve_self G b (h b)).le, fun a m =>
        (τ.moves_halve G b a τ (by simp [← add, add_comm])).trans (f a m)⟩, ?_⟩
      have e : ∑ a, d2 (G.map (τ (a + b))) F ^ 2 = _ := Equiv.sum_comp (.addRight b) fun a => d2 (G.map (τ a)) F ^ 2
      calc _ ≤ ∑ a, (d2 (G.map (τ (a + b))) F ^ 2 + d2 (G.map (τ a)) F ^ 2) / 2 := sum_le_sum fun a _ => by
              rw [halve, map_mid, map_add]; exact le_trans (le_add_of_nonneg_right (by positivity)) (d2_mid_sq ..)
        _ ≤ _ := by rw [← sum_div, sum_add_distrib]; linarith
  obtain ⟨G, f, l⟩ := this univ
  have f (a) : G.map (τ a) = G := (τ.moves_eq_zero ..).1 ((f a (mem_univ a)).antisymm (by simp))
  exact ⟨G, f, by simpa [f] using l⟩

theorem exists_centre_le [Finite Γ] (h : ∀ b : Γ, b + b = 0) {η : ℝ} (l : ∀ a, τ.moves a F ≤ η) :
    ∃ G : Flag α, (∀ a, G.map (τ a) = G) ∧ d2 G F ≤ η := by
  have := Fintype.ofFinite Γ
  obtain ⟨G, f, d⟩ := τ.exists_centre F h
  have := d.trans (sum_le_sum fun a _ => pow_le_pow_left₀ (by simp) (l a) 2)
  exact ⟨G, f, le_of_sq_le_sq (by simpa [Fintype.card_pos] using this) (by simpa using l 0)⟩

end Action

variable [Fintype I] [DecidableEq I] (τ : σ → Action α (I → ZMod 2)) {p : Flag α → Prop} {F G}
  (comm : ∀ s s' i j, i ≠ j → ∀ X, τ s (Pi.single i 1) (τ s' (Pi.single j 1) X) = τ s' (Pi.single j 1) (τ s (Pi.single i 1) X))
  (keep : ∀ F, p F → ∀ s i, p ((τ s).halve F (Pi.single i 1)))
include comm keep

theorem exists_round (s : σ) (hF : p F) (hG : ∀ a, G.map (τ s a) = G) (T : Finset I) : ∃ (F' : Flag α) (t : I → ℝ), p F' ∧
    4 * d2 F' G ^ 2 + ∑ i ∈ T, t i ^ 2 ≤ 4 * d2 F G ^ 2 ∧ (∀ i ∈ T, (τ s).moves (Pi.single i 1) F' ≤ 0) ∧
      ∀ s i, (τ s).moves (Pi.single i 1) F' ≤ (τ s).moves (Pi.single i 1) F + if i ∈ T then t i else 0 := by
  induction T using Finset.induction with
  | empty => exact ⟨F, 0, hF, by simp⟩
  | insert j T n H =>
    obtain ⟨F', t, h, d, z, m⟩ := H
    have other (s' i) (n : i ≠ j) := (τ s).moves_halve F' _ _ (τ s') (comm s' s i j n)
    refine ⟨_, Function.update t j ((τ s).moves (Pi.single j 1) F'), keep F' h s j, ?_, ?_, fun s' i => ?_⟩
    · have q := d2_mid_sq (F'.map (τ s (Pi.single j 1))) F' G
      have e := (τ s).d2_map (Pi.single j 1) F' G
      rw [hG] at e; rw [e] at q
      rw [sum_insert n, Function.update_self, sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)]]
      unfold Action.halve Action.moves; linarith
    · exact (forall_mem_insert ..).2 ⟨(Action.moves_halve_self _ _ _ (bits_add_self _)).le,
        fun i m => (other s i (ne_of_mem_of_not_mem m n)).trans (z i m)⟩
    · obtain rfl | ne := eq_or_ne i j
      · have := m s' i
        simp only [n, ite_false, mem_insert_self, ite_true, Function.update_self] at this ⊢
        linarith [(τ s').moves_le (Pi.single i 1) ((τ s).halve F' (Pi.single i 1)) F', (τ s).d2_halve F' (Pi.single i 1)]
      · simpa [ne] using (other s' i ne).trans (m s' i)

theorem exists_shared (hF : p F) {η : ℝ} (pos : 0 ≤ η) (h : ∀ s a, (τ s).moves a F ≤ η) (S : Finset σ) : ∃ F' : Flag α, p F' ∧
    d2 F' F ≤ 2 * #S * η ∧ ∀ s ∈ S, ∑ i, (τ s).moves (Pi.single i 1) F' ^ 2 ≤ (8 ^ #S * η) ^ 2 := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨F, hF, by simp⟩
  | cons s S n H =>
    obtain ⟨F₁, h₁, d₁, m₁⟩ := H
    obtain ⟨G, hG, dG⟩ := (τ s).exists_centre_le F bits_add_self (h s)
    obtain ⟨F₂, t, h₂, d, z, m⟩ := exists_round τ comm keep s h₁ hG univ
    have d' : d2 F₁ G ≤ (2 * #S + 1) * η := by linarith [d2_triangle F₁ F G, d2_comm F G]
    have d₂ : d2 F₂ G ≤ d2 F₁ G := le_of_sq_le_sq (by linarith [show 0 ≤ ∑ i, t i ^ 2 by positivity]) (by simp)
    refine ⟨F₂, h₂, by rw [card_cons]; push_cast; linarith [d2_triangle F₂ G F], (forall_mem_cons _ _).2 ⟨?_, fun s' k => ?_⟩⟩
    · simp [fun i => (z i (mem_univ i)).antisymm (by simp), sq_nonneg]
    have b : (2 * #S + 1 : ℝ) ≤ 8 ^ #S := by
      have := one_add_mul_le_pow (a := (7 : ℝ)) (by norm_num) #S; norm_num at this; linarith [(#S).cast_nonneg (α := ℝ)]
    have := pow_le_pow_left₀ (by simp) (d'.trans (mul_le_mul_of_nonneg_right b pos)) 2
    calc _ ≤ ∑ i, 2 * ((τ s').moves (Pi.single i 1) F₁ ^ 2 + t i ^ 2) :=
          sum_le_sum fun i _ => (pow_le_pow_left₀ (by simp) (by simpa using m s' i) 2).trans add_sq_le
      _ ≤ _ := by
          rw [← mul_sum, sum_add_distrib, card_cons, pow_succ (8 : ℝ)]
          linarith [m₁ s' k, sq_nonneg (d2 F₂ G), sq_nonneg (8 ^ #S * η)]

end GaussianFoundations.Points.Construction.Recording
